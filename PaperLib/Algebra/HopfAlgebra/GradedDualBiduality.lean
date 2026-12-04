module

public import PaperLib.Algebra.Bialgebra.SkewPairing
public import PaperLib.Algebra.HopfAlgebra.GradedDual
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.LinearAlgebra.TensorProduct.Projective

/-!
# Graded Dual Coalgebras, Hopf Structures, and Sweedler Double Graded Duality

Over a commutative semiring $k$ (and commutative ring for Hopf structures), when every homogeneous
component $\mathscr{H}_n$ of a graded $k$-bialgebra $(H, \mathscr{H})$ is finitely generated and
projective over $k$, we construct the coalgebra, bialgebra, and Hopf algebra structures on
`Bialgebra.GradedDual k ℋ`, prove Sweedler's double graded dual bialgebra isomorphism
$H \simeq_{\mathrm{bialg}} (H^g)^g$ (`Bialgebra.GradedDual.doubleDualEquiv`), and verify
non-vacuity and sharpness witnesses on $\mathbb{Q}[X]$ and $\mathbb{Q}[X_0, X_1, \dots]$.

## Main declarations

- `Bialgebra.GradedDual.gradedComul`, `Bialgebra.GradedDual.gradedCounit`,
  `Bialgebra.GradedDual.instCoalgebraStruct`, `Bialgebra.GradedDual.instCoalgebra`,
  `Bialgebra.GradedDual.instBialgebra`, `Bialgebra.GradedDual.instIsGraded`,
  `Bialgebra.GradedDual.isCocomm_of_commSemiring`,
  `Bialgebra.GradedDual.tensorPairing_comul_tmul`.
- `Bialgebra.GradedDual.gradedAntipode`, `Bialgebra.GradedDual.instHopfAlgebra`,
  `Bialgebra.GradedDual.pairing_antipode`, `Bialgebra.GradedDual.instHopfAlgebraIsGraded`.
- `Bialgebra.GradedDual.doubleDualLinearEquiv`, `Bialgebra.GradedDual.doubleDualAlgEquiv`,
  `Bialgebra.GradedDual.doubleDualEquiv`, `Bialgebra.GradedDual.pairing_doubleDualEquiv`,
  `Bialgebra.GradedDual.mem_pieceSubmodule_doubleDualEquiv_iff`.
- `Bialgebra.GradedDual.rat_polynomial_witness`,
  `Bialgebra.GradedDual.not_isLocallyFiniteGraded_mvPolynomial_nat_rat`.
-/

public section

open scoped Coalgebra DirectSum TensorProduct

universe u v

namespace Bialgebra.GradedDual

/-! ### 1. Coalgebra and bialgebra structures on `Bialgebra.GradedDual` -/

section CoalgebraAndBialgebra

variable {k : Type u} {H : Type v} [CommSemiring k] [Semiring H] [Bialgebra k H]
variable {ℋ : ℕ → Submodule k H} [GradedAlgebra ℋ]
variable [IsLocallyFiniteGraded k ℋ] [∀ n : ℕ, Module.Projective k (ℋ n)]

omit [IsLocallyFiniteGraded k ℋ] [∀ n : ℕ, Module.Projective k (ℋ n)] in
private def mulPieceHom (p q : ℕ) : ℋ p ⊗[k] ℋ q →ₗ[k] ℋ (p + q) :=
  TensorProduct.lift <| LinearMap.mk₂ k
    (fun u v ↦ ⟨(u : H) * (v : H), SetLike.GradedMul.mul_mem u.2 v.2⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _))
    (fun _ _ _ ↦ Subtype.ext (Algebra.smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _))
    (fun _ _ _ ↦ Subtype.ext (Algebra.mul_smul_comm _ _ _))

omit [IsLocallyFiniteGraded k ℋ] [∀ n : ℕ, Module.Projective k (ℋ n)] in
@[simp] private lemma coe_mulPieceHom_tmul (p q : ℕ) (u : ℋ p) (v : ℋ q) :
    (mulPieceHom (ℋ := ℋ) p q (u ⊗ₜ[k] v) : H) = (u : H) * (v : H) := rfl

private noncomputable def comulPiece (p q : ℕ) :
    Module.Dual k (ℋ (p + q)) →ₗ[k] Module.Dual k (ℋ p) ⊗[k] Module.Dual k (ℋ q) :=
  have _ : Module.Finite k (ℋ p) := IsLocallyFiniteGraded.finite_piece p
  have _ : Module.Finite k (ℋ q) := IsLocallyFiniteGraded.finite_piece q
  (TensorProduct.dualDistribEquiv k (ℋ p) (ℋ q)).symm.toLinearMap ∘ₗ
    (mulPieceHom (ℋ := ℋ) p q).dualMap

private noncomputable def comulPieceAt (n p q : ℕ) (hpq : p + q = n) :
    Module.Dual k (ℋ n) →ₗ[k] Module.Dual k (ℋ p) ⊗[k] Module.Dual k (ℋ q) :=
  comulPiece p q ∘ₗ (LinearEquiv.ofEq (ℋ (p + q)) (ℋ n) (congrArg ℋ hpq)).dualMap.toLinearMap

private noncomputable def comulOnGrade (n : ℕ) :
    Module.Dual k (ℋ n) →ₗ[k] GradedDual k ℋ ⊗[k] GradedDual k ℋ :=
  ∑ pq ∈ (Finset.antidiagonal n).attach,
    _root_.TensorProduct.map (lof k ℋ pq.1.1) (lof k ℋ pq.1.2) ∘ₗ
      comulPieceAt n pq.1.1 pq.1.2 (Finset.mem_antidiagonal.mp pq.2)

variable (k ℋ) in
/-- Degreewise comultiplication linear map on `Bialgebra.GradedDual k ℋ`. -/
noncomputable def gradedComul :
    GradedDual k ℋ →ₗ[k] GradedDual k ℋ ⊗[k] GradedDual k ℋ :=
  (DirectSum.toModule k ℕ (GradedDual k ℋ ⊗[k] GradedDual k ℋ) comulOnGrade) ∘ₗ
    (toDirectSumLinearEquiv k ℋ).toLinearMap

variable (k ℋ) in
/-- Evaluation-at-`1` counit linear functional on `Bialgebra.GradedDual k ℋ`. -/
def gradedCounit : GradedDual k ℋ →ₗ[k] k :=
  (LinearMap.applyₗ (1 : H)).comp (pairing k ℋ)

/-- Coalgebra structure axioms on `Bialgebra.GradedDual k ℋ`. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct k (GradedDual k ℋ) where
  comul := gradedComul k ℋ
  counit := gradedCounit k ℋ

/-- Evaluation of `Coalgebra.counit` on `GradedDual k ℋ` at `f`. -/
@[simp, grind =] theorem counit_apply (f : GradedDual k ℋ) :
    Coalgebra.counit (R := k) f = pairing k ℋ f 1 := (rfl)

private lemma comul_lof (n : ℕ) (φ : Module.Dual k (ℋ n)) :
    Coalgebra.comul (R := k) (lof k ℋ n φ) = comulOnGrade n φ := by
  change gradedComul k ℋ (lof k ℋ n φ) = comulOnGrade n φ
  rw [gradedComul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    toDirectSumLinearEquiv_apply, toDirectSum_lof, DirectSum.toModule_lof]

private noncomputable def tensorDualEquiv :
    GradedDual k ℋ ⊗[k] GradedDual k ℋ ≃ₗ[k]
      ⨁ pq : ℕ × ℕ, Module.Dual k (ℋ pq.1 ⊗[k] ℋ pq.2) :=
  (_root_.TensorProduct.congr (toDirectSumLinearEquiv k ℋ) (toDirectSumLinearEquiv k ℋ)).trans <|
    (_root_.TensorProduct.directSum k k (fun n ↦ Module.Dual k (ℋ n))
      (fun n ↦ Module.Dual k (ℋ n))).trans <|
      DirectSum.congrLinearEquiv fun pq ↦
        have _ : Module.Finite k (ℋ pq.1) := IsLocallyFiniteGraded.finite_piece pq.1
        have _ : Module.Finite k (ℋ pq.2) := IsLocallyFiniteGraded.finite_piece pq.2
        TensorProduct.dualDistribEquiv k (ℋ pq.1) (ℋ pq.2)

omit [GradedAlgebra ℋ] in
private lemma tensorDualEquiv_lof_tmul_lof (p q : ℕ) (α : Module.Dual k (ℋ p))
    (β : Module.Dual k (ℋ q)) :
    have _ : Module.Finite k (ℋ p) := IsLocallyFiniteGraded.finite_piece p
    have _ : Module.Finite k (ℋ q) := IsLocallyFiniteGraded.finite_piece q
    tensorDualEquiv (k := k) (ℋ := ℋ) (lof k ℋ p α ⊗ₜ[k] lof k ℋ q β) =
      DirectSum.lof k (ℕ × ℕ) (fun pq ↦ Module.Dual k (ℋ pq.1 ⊗[k] ℋ pq.2)) (p, q)
        (TensorProduct.dualDistribEquiv k (ℋ p) (ℋ q) (α ⊗ₜ[k] β)) := by
  have _ : Module.Finite k (ℋ p) := IsLocallyFiniteGraded.finite_piece p
  have _ : Module.Finite k (ℋ q) := IsLocallyFiniteGraded.finite_piece q
  simp only [tensorDualEquiv, LinearEquiv.trans_apply, _root_.TensorProduct.congr_tmul,
    toDirectSumLinearEquiv_apply, toDirectSum_lof, TensorProduct.directSum_lof_tmul_lof]
  rw [← LinearEquiv.coe_toLinearMap, DirectSum.congrLinearEquiv_toLinearMap, DirectSum.lmap_lof]
  rfl

private noncomputable def tensorPairing2 :
    (GradedDual k ℋ ⊗[k] GradedDual k ℋ) →ₗ[k] (H ⊗[k] H) →ₗ[k] k :=
  Bialgebra.tensorPairing (pairing k ℋ) (pairing k ℋ)

omit [IsLocallyFiniteGraded k ℋ] [∀ n : ℕ, Module.Projective k (ℋ n)] in
@[simp] private lemma tensorPairing2_tmul (f g : GradedDual k ℋ) (x y : H) :
    tensorPairing2 (k := k) (ℋ := ℋ) (f ⊗ₜ[k] g) (x ⊗ₜ[k] y) =
      pairing k ℋ f x * pairing k ℋ g y := by
  simp [tensorPairing2]

omit [IsLocallyFiniteGraded k ℋ] [∀ n : ℕ, Module.Projective k (ℋ n)] in
private lemma tensorPairing2_lof_tmul_mem (p q r s : ℕ) (φ : Module.Dual k (ℋ p))
    (ψ : Module.Dual k (ℋ q)) {x y : H} (hx : x ∈ ℋ r) (hy : y ∈ ℋ s) :
    tensorPairing2 (k := k) (ℋ := ℋ) (lof k ℋ p φ ⊗ₜ[k] lof k ℋ q ψ) (x ⊗ₜ[k] y) =
      if h : r = p ∧ s = q then φ ⟨x, h.1 ▸ hx⟩ * ψ ⟨y, h.2 ▸ hy⟩ else 0 := by
  rw [tensorPairing2_tmul]
  by_cases hp : r = p
  · by_cases hq : s = q
    · subst hp; subst hq
      rw [pairing_lof_mem r φ hx, pairing_lof_mem s ψ hy,
        dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)]
    · rw [pairing_lof_mem_ne hq ψ hy, mul_zero,
        dite_eq_right_of_eq_false (eq_false fun h ↦ hq h.2)]
  · rw [pairing_lof_mem_ne hp φ hx, zero_mul,
      dite_eq_right_of_eq_false (eq_false fun h ↦ hp h.1)]

omit [GradedAlgebra ℋ] in
private lemma tensorDualEquiv_map_lof {p q : ℕ} (w : Module.Dual k (ℋ p) ⊗[k] Module.Dual k (ℋ q)) :
    have _ : Module.Finite k (ℋ p) := IsLocallyFiniteGraded.finite_piece p
    have _ : Module.Finite k (ℋ q) := IsLocallyFiniteGraded.finite_piece q
    tensorDualEquiv (k := k) (ℋ := ℋ)
        (_root_.TensorProduct.map (lof k ℋ p) (lof k ℋ q) w) =
      DirectSum.lof k (ℕ × ℕ) (fun pq ↦ Module.Dual k (ℋ pq.1 ⊗[k] ℋ pq.2)) (p, q)
        (TensorProduct.dualDistribEquiv k (ℋ p) (ℋ q) w) := by
  have _ : Module.Finite k (ℋ p) := IsLocallyFiniteGraded.finite_piece p
  have _ : Module.Finite k (ℋ q) := IsLocallyFiniteGraded.finite_piece q
  induction w using _root_.TensorProduct.inductionOn with
  | tmul α β => exact tensorDualEquiv_lof_tmul_lof p q α β
  | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]

private lemma tensorPairing2_eq_tensorDualEquiv (z : GradedDual k ℋ ⊗[k] GradedDual k ℋ)
    (r s : ℕ) {x y : H} (hx : x ∈ ℋ r) (hy : y ∈ ℋ s) :
    tensorPairing2 (k := k) (ℋ := ℋ) z (x ⊗ₜ[k] y) =
      (tensorDualEquiv z (r, s)) (⟨x, hx⟩ ⊗ₜ[k] ⟨y, hy⟩) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul f g =>
    induction f using induction_on with
    | hzero => simp [tensorPairing2]
    | hlof p φ =>
      induction g using induction_on with
      | hzero => simp [tensorPairing2]
      | hlof q ψ =>
        have _ : Module.Finite k (ℋ p) := IsLocallyFiniteGraded.finite_piece p
        have _ : Module.Finite k (ℋ q) := IsLocallyFiniteGraded.finite_piece q
        rw [tensorPairing2_lof_tmul_mem p q r s φ ψ hx hy, tensorDualEquiv_lof_tmul_lof]
        by_cases hpq : (p, q) = (r, s)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_same,
            TensorProduct.dualDistribEquiv_tmul_tmul, mul_comm,
            dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)]
        · have hnot : ¬ (r = p ∧ s = q) := fun ⟨h1, h2⟩ ↦ hpq (Prod.ext h1.symm h2.symm)
          rw [DirectSum.lof_eq_of,
            DirectSum.of_eq_of_ne (β := fun pq ↦ Module.Dual k (ℋ pq.1 ⊗[k] ℋ pq.2))
              (p, q) (r, s) _ (Ne.symm hpq),
            dite_eq_right_of_eq_false (eq_false hnot)]
          rfl
      | hadd g₁ g₂ hg₁ hg₂ =>
        simp only [_root_.TensorProduct.tmul_add, map_add, LinearMap.add_apply, DirectSum.add_apply,
          hg₁, hg₂]
    | hadd f₁ f₂ hf₁ hf₂ =>
      simp only [_root_.TensorProduct.add_tmul, map_add, LinearMap.add_apply, DirectSum.add_apply,
        hf₁, hf₂]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, LinearMap.add_apply, DirectSum.add_apply, hz₁, hz₂]

private lemma tensorPairing2_injective :
    Function.Injective (tensorPairing2 (k := k) (ℋ := ℋ)) := fun z₁ z₂ h ↦ by
  apply (tensorDualEquiv (k := k) (ℋ := ℋ)).injective
  apply DirectSum.ext; intro ⟨r, s⟩
  refine LinearMap.ext fun u ↦ ?_
  induction u using _root_.TensorProduct.inductionOn with
  | tmul x y =>
    have hm := DFunLike.congr_fun h (x.1 ⊗ₜ[k] y.1)
    simp only [tensorPairing2_eq_tensorDualEquiv _ r s x.2 y.2] at hm
    exact hm
  | add a b ha hb => simp [map_add, ha, hb]

private lemma tensorPairing2_map_lof_comulPieceAt (n p q : ℕ) (hpq : p + q = n)
    (φ : Module.Dual k (ℋ n)) (r s : ℕ) {x y : H} (hx : x ∈ ℋ r) (hy : y ∈ ℋ s) :
    tensorPairing2 (k := k) (ℋ := ℋ)
        (_root_.TensorProduct.map (lof k ℋ p) (lof k ℋ q) (comulPieceAt n p q hpq φ))
        (x ⊗ₜ[k] y) =
      if h : r = p ∧ s = q then
        φ ⟨x * y, hpq ▸ h.1 ▸ h.2 ▸ SetLike.GradedMul.mul_mem hx hy⟩
      else 0 := by
  have _ : Module.Finite k (ℋ p) := IsLocallyFiniteGraded.finite_piece p
  have _ : Module.Finite k (ℋ q) := IsLocallyFiniteGraded.finite_piece q
  rw [tensorPairing2_eq_tensorDualEquiv _ r s hx hy, tensorDualEquiv_map_lof]
  have hback : TensorProduct.dualDistribEquiv k (ℋ p) (ℋ q) (comulPieceAt n p q hpq φ) =
      (mulPieceHom (ℋ := ℋ) p q).dualMap
        ((LinearEquiv.ofEq (ℋ (p + q)) (ℋ n) (congrArg ℋ hpq)).dualMap φ) := by
    rw [comulPieceAt, comulPiece, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    rfl
  rw [hback]
  by_cases hpq' : (p, q) = (r, s)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq'
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)]
    simp only [LinearMap.dualMap_apply, LinearEquiv.dualMap_apply]
    exact congrArg φ (Subtype.ext rfl)
  · have hnot : ¬ (r = p ∧ s = q) := fun ⟨h1, h2⟩ ↦ hpq' (Prod.ext h1.symm h2.symm)
    rw [DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne (β := fun pq ↦ Module.Dual k (ℋ pq.1 ⊗[k] ℋ pq.2))
        (p, q) (r, s) _ (Ne.symm hpq'),
      dite_eq_right_of_eq_false (eq_false hnot)]
    rfl

private lemma tensorPairing2_comul_tmul (f : GradedDual k ℋ) (x y : H) :
    tensorPairing2 (k := k) (ℋ := ℋ) (Coalgebra.comul (R := k) f) (x ⊗ₜ[k] y) =
      pairing k ℋ f (x * y) := by
  classical
  induction f using induction_on with
  | hzero => simp [tensorPairing2]
  | hlof n φ =>
    rw [comul_lof]
    rw [← DirectSum.sum_support_decompose ℋ x, ← DirectSum.sum_support_decompose ℋ y,
      _root_.TensorProduct.sum_tmul, Finset.sum_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [_root_.TensorProduct.tmul_sum, Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hr := (DirectSum.decompose ℋ x r).2
    have hs := (DirectSum.decompose ℋ y s).2
    have hrs : (DirectSum.decompose ℋ x r : H) * (DirectSum.decompose ℋ y s : H) ∈ ℋ (r + s) :=
      SetLike.GradedMul.mul_mem hr hs
    rw [comulOnGrade, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
    simp_rw [LinearMap.comp_apply]
    have hsum :
        (∑ pq ∈ (Finset.antidiagonal n).attach,
          tensorPairing2 (k := k) (ℋ := ℋ)
            (_root_.TensorProduct.map (lof k ℋ pq.1.1) (lof k ℋ pq.1.2)
              (comulPieceAt n pq.1.1 pq.1.2 (Finset.mem_antidiagonal.mp pq.2) φ))
            ((DirectSum.decompose ℋ x r : H) ⊗ₜ[k] (DirectSum.decompose ℋ y s : H))) =
          if hsum_eq : r + s = n then
            φ ⟨(DirectSum.decompose ℋ x r : H) * (DirectSum.decompose ℋ y s : H),
              hsum_eq ▸ hrs⟩
          else 0 := by
      simp_rw [fun pq : ↥(Finset.antidiagonal n) ↦
        tensorPairing2_map_lof_comulPieceAt n pq.1.1 pq.1.2
          (Finset.mem_antidiagonal.mp pq.2) φ r s hr hs]
      by_cases hsum_eq : r + s = n
      · rw [dite_eq_left_of_eq_true (eq_true hsum_eq)]
        let p₀ : ↥(Finset.antidiagonal n) := ⟨(r, s), Finset.mem_antidiagonal.mpr hsum_eq⟩
        rw [Finset.sum_eq_single p₀]
        · simp [p₀]
        · intro q _ hqp
          have hne : ¬ (r = q.1.1 ∧ s = q.1.2) := fun ⟨h1, h2⟩ ↦
            hqp (Subtype.ext (Prod.ext h1.symm h2.symm))
          simp [hne]
        · intro hp₀; exact absurd (Finset.mem_attach _ p₀) hp₀
      · rw [dite_eq_right_of_eq_false (eq_false hsum_eq)]
        exact Finset.sum_eq_zero fun q _ ↦ by
          have hne : ¬ (r = q.1.1 ∧ s = q.1.2) := fun ⟨h1, h2⟩ ↦
            hsum_eq (by rw [h1, h2, Finset.mem_antidiagonal.mp q.2])
          simp [hne]
    rw [hsum]
    by_cases hsum_eq : r + s = n
    · rw [dite_eq_left_of_eq_true (eq_true hsum_eq)]
      exact (pairing_lof_mem n φ (hsum_eq ▸ hrs)).symm
    · rw [dite_eq_right_of_eq_false (eq_false hsum_eq)]
      exact (pairing_lof_mem_ne hsum_eq φ hrs).symm
  | hadd f₁ f₂ hf₁ hf₂ =>
    simp only [map_add, LinearMap.add_apply, hf₁, hf₂]

/-- Pairing `Coalgebra.comul f` against `x ⊗ₜ[k] y` evaluates `pairing k ℋ f (x * y)`. -/
theorem tensorPairing_comul_tmul (f : GradedDual k ℋ) (x y : H) :
    Bialgebra.tensorPairing (pairing k ℋ) (pairing k ℋ)
        (Coalgebra.comul (R := k) f) (x ⊗ₜ[k] y) = pairing k ℋ f (x * y) :=
  tensorPairing2_comul_tmul f x y

private noncomputable def tensorDualEquiv3 :
    ((GradedDual k ℋ ⊗[k] GradedDual k ℋ) ⊗[k] GradedDual k ℋ) ≃ₗ[k]
      ⨁ pqr : (ℕ × ℕ) × ℕ, Module.Dual k ((ℋ pqr.1.1 ⊗[k] ℋ pqr.1.2) ⊗[k] ℋ pqr.2) :=
  (_root_.TensorProduct.congr tensorDualEquiv (toDirectSumLinearEquiv k ℋ)).trans <|
    (_root_.TensorProduct.directSum k k
      (fun pq : ℕ × ℕ ↦ Module.Dual k (ℋ pq.1 ⊗[k] ℋ pq.2))
      (fun r : ℕ ↦ Module.Dual k (ℋ r))).trans <|
      DirectSum.congrLinearEquiv fun pqr ↦
        have _ : Module.Finite k (ℋ pqr.1.1) := IsLocallyFiniteGraded.finite_piece pqr.1.1
        have _ : Module.Finite k (ℋ pqr.1.2) := IsLocallyFiniteGraded.finite_piece pqr.1.2
        have _ : Module.Finite k (ℋ pqr.2) := IsLocallyFiniteGraded.finite_piece pqr.2
        have _ : Module.Finite k (ℋ pqr.1.1 ⊗[k] ℋ pqr.1.2) := inferInstance
        have _ : Module.Projective k (ℋ pqr.1.1 ⊗[k] ℋ pqr.1.2) := inferInstance
        TensorProduct.dualDistribEquiv k (ℋ pqr.1.1 ⊗[k] ℋ pqr.1.2) (ℋ pqr.2)

omit [GradedAlgebra ℋ] in
private lemma tensorDualEquiv3_lof_tmul_lof (i j l : ℕ) (α : Module.Dual k (ℋ i))
    (β : Module.Dual k (ℋ j)) (γ : Module.Dual k (ℋ l)) :
    have _ : Module.Finite k (ℋ i) := IsLocallyFiniteGraded.finite_piece i
    have _ : Module.Finite k (ℋ j) := IsLocallyFiniteGraded.finite_piece j
    have _ : Module.Finite k (ℋ l) := IsLocallyFiniteGraded.finite_piece l
    tensorDualEquiv3 (k := k) (ℋ := ℋ)
        ((lof k ℋ i α ⊗ₜ[k] lof k ℋ j β) ⊗ₜ[k] lof k ℋ l γ) =
      DirectSum.lof k ((ℕ × ℕ) × ℕ) _ ((i, j), l)
        (TensorProduct.dualDistribEquiv k (ℋ i ⊗[k] ℋ j) (ℋ l)
          (TensorProduct.dualDistribEquiv k (ℋ i) (ℋ j) (α ⊗ₜ[k] β) ⊗ₜ[k] γ)) := by
  have _ : Module.Finite k (ℋ i) := IsLocallyFiniteGraded.finite_piece i
  have _ : Module.Finite k (ℋ j) := IsLocallyFiniteGraded.finite_piece j
  have _ : Module.Finite k (ℋ l) := IsLocallyFiniteGraded.finite_piece l
  simp only [tensorDualEquiv3, LinearEquiv.trans_apply, _root_.TensorProduct.congr_tmul,
    tensorDualEquiv_lof_tmul_lof, toDirectSumLinearEquiv_apply, toDirectSum_lof,
    TensorProduct.directSum_lof_tmul_lof]
  rw [← LinearEquiv.coe_toLinearMap, DirectSum.congrLinearEquiv_toLinearMap, DirectSum.lmap_lof]
  rfl

private noncomputable def tensorPairing3 :
    ((GradedDual k ℋ ⊗[k] GradedDual k ℋ) ⊗[k] GradedDual k ℋ) →ₗ[k]
      ((H ⊗[k] H) ⊗[k] H) →ₗ[k] k :=
  Bialgebra.tensorPairing (tensorPairing2 (k := k) (ℋ := ℋ)) (pairing k ℋ)

private lemma tensorPairing3_eq_tensorDualEquiv3
    (w : (GradedDual k ℋ ⊗[k] GradedDual k ℋ) ⊗[k] GradedDual k ℋ) (p q r : ℕ) {x y z : H}
    (hx : x ∈ ℋ p) (hy : y ∈ ℋ q) (hz : z ∈ ℋ r) :
    tensorPairing3 (k := k) (ℋ := ℋ) w ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      (tensorDualEquiv3 w ((p, q), r)) ((⟨x, hx⟩ ⊗ₜ[k] ⟨y, hy⟩) ⊗ₜ[k] ⟨z, hz⟩) := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul u f =>
    induction u using _root_.TensorProduct.inductionOn with
    | tmul a b =>
      induction a using induction_on with
      | hzero => simp [tensorPairing3, tensorPairing2]
      | hlof i α =>
        induction b using induction_on with
        | hzero => simp [tensorPairing3, tensorPairing2]
        | hlof j β =>
          induction f using induction_on with
          | hzero => simp [tensorPairing3]
          | hlof l γ =>
            have _ : Module.Finite k (ℋ i) := IsLocallyFiniteGraded.finite_piece i
            have _ : Module.Finite k (ℋ j) := IsLocallyFiniteGraded.finite_piece j
            have _ : Module.Finite k (ℋ l) := IsLocallyFiniteGraded.finite_piece l
            rw [tensorDualEquiv3_lof_tmul_lof]
            change (pairing k ℋ (lof k ℋ i α) x * pairing k ℋ (lof k ℋ j β) y) *
                pairing k ℋ (lof k ℋ l γ) z = _
            by_cases hmatch : ((i, j), l) = ((p, q), r)
            · obtain ⟨h12, rfl⟩ := Prod.mk.inj hmatch
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj h12
              rw [pairing_lof_mem i α hx, pairing_lof_mem j β hy, pairing_lof_mem l γ hz,
                DirectSum.lof_eq_of, DirectSum.of_eq_same,
                TensorProduct.dualDistribEquiv_tmul_tmul,
                TensorProduct.dualDistribEquiv_tmul_tmul,
                mul_comm (γ ⟨z, hz⟩), mul_comm (β ⟨y, hy⟩), mul_assoc]
            · rw [DirectSum.lof_eq_of,
                DirectSum.of_eq_of_ne (β := fun pqr ↦ Module.Dual k
                  ((ℋ pqr.1.1 ⊗[k] ℋ pqr.1.2) ⊗[k] ℋ pqr.2))
                  ((i, j), l) ((p, q), r) _ (Ne.symm hmatch)]
              change _ = (0 : k)
              by_cases hi : i = p
              · by_cases hj : j = q
                · have hl : l ≠ r := fun h ↦ hmatch (by simp [hi, hj, h])
                  rw [pairing_lof_mem_ne (Ne.symm hl) γ hz, mul_zero]
                · rw [pairing_lof_mem_ne (Ne.symm hj) β hy, mul_zero, zero_mul]
              · rw [pairing_lof_mem_ne (Ne.symm hi) α hx, zero_mul, zero_mul]
          | hadd f₁ f₂ hf₁ hf₂ =>
            simp only [_root_.TensorProduct.tmul_add, map_add, LinearMap.add_apply,
              DirectSum.add_apply, hf₁, hf₂]
        | hadd b₁ b₂ hb₁ hb₂ =>
          simp only [_root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul, map_add,
            LinearMap.add_apply, DirectSum.add_apply, hb₁, hb₂]
      | hadd a₁ a₂ ha₁ ha₂ =>
        simp only [_root_.TensorProduct.add_tmul, map_add, LinearMap.add_apply, DirectSum.add_apply,
          ha₁, ha₂]
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [_root_.TensorProduct.add_tmul, map_add, LinearMap.add_apply, DirectSum.add_apply,
        hu₁, hu₂]
  | add w₁ w₂ hw₁ hw₂ =>
    simp only [map_add, LinearMap.add_apply, DirectSum.add_apply, hw₁, hw₂]

private lemma tensorPairing3_injective :
    Function.Injective (tensorPairing3 (k := k) (ℋ := ℋ)) := fun w₁ w₂ h ↦ by
  apply (tensorDualEquiv3 (k := k) (ℋ := ℋ)).injective
  apply DirectSum.ext; intro ⟨⟨p, q⟩, r⟩
  refine LinearMap.ext fun t ↦ ?_
  induction t using _root_.TensorProduct.inductionOn with
  | tmul u z =>
    induction u using _root_.TensorProduct.inductionOn with
    | tmul x y =>
      have hm := DFunLike.congr_fun h ((x.1 ⊗ₜ[k] y.1) ⊗ₜ[k] z.1)
      simp only [tensorPairing3_eq_tensorDualEquiv3 _ p q r x.2 y.2 z.2] at hm
      exact hm
    | add u₁ u₂ hu₁ hu₂ => simp [_root_.TensorProduct.add_tmul, map_add, hu₁, hu₂]
  | add t₁ t₂ ht₁ ht₂ => simp [map_add, ht₁, ht₂]

private lemma tensorPairing3_rTensor_comul (f : GradedDual k ℋ) (x y z : H) :
    tensorPairing3 (k := k) (ℋ := ℋ)
        ((Coalgebra.comul (R := k)).rTensor (GradedDual k ℋ) (Coalgebra.comul f))
        ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      pairing k ℋ f (x * y * z) := by
  have h1 : ∀ w : GradedDual k ℋ ⊗[k] GradedDual k ℋ,
      tensorPairing3 (k := k) (ℋ := ℋ) ((Coalgebra.comul (R := k)).rTensor (GradedDual k ℋ) w)
          ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
        tensorPairing2 (k := k) (ℋ := ℋ) w ((x * y) ⊗ₜ[k] z) := fun w ↦ by
    induction w using _root_.TensorProduct.inductionOn with
    | tmul a b =>
      have hl : tensorPairing3 (k := k) (ℋ := ℋ)
            ((Coalgebra.comul (R := k)).rTensor (GradedDual k ℋ) (a ⊗ₜ[k] b))
            ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
          tensorPairing2 (k := k) (ℋ := ℋ) (Coalgebra.comul a) (x ⊗ₜ[k] y) *
            pairing k ℋ b z := by
        rw [LinearMap.rTensor_tmul]
        simp [tensorPairing3]
      rw [hl, tensorPairing2_comul_tmul, tensorPairing2_tmul]
    | add w₁ w₂ hw₁ hw₂ =>
      simp only [map_add, LinearMap.add_apply, hw₁, hw₂]
  rw [h1, tensorPairing2_comul_tmul]

private lemma tensorPairing3_assoc_symm_lTensor_comul (f : GradedDual k ℋ) (x y z : H) :
    tensorPairing3 (k := k) (ℋ := ℋ)
        ((_root_.TensorProduct.assoc k (GradedDual k ℋ) (GradedDual k ℋ)
            (GradedDual k ℋ)).symm
          ((Coalgebra.comul (R := k)).lTensor (GradedDual k ℋ) (Coalgebra.comul f)))
        ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      pairing k ℋ f (x * (y * z)) := by
  have h1 : ∀ w : GradedDual k ℋ ⊗[k] GradedDual k ℋ,
      tensorPairing3 (k := k) (ℋ := ℋ)
          ((_root_.TensorProduct.assoc k (GradedDual k ℋ) (GradedDual k ℋ)
              (GradedDual k ℋ)).symm
            ((Coalgebra.comul (R := k)).lTensor (GradedDual k ℋ) w))
          ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
        tensorPairing2 (k := k) (ℋ := ℋ) w (x ⊗ₜ[k] (y * z)) := fun w ↦ by
    induction w using _root_.TensorProduct.inductionOn with
    | tmul a b =>
      have hl : ∀ v : GradedDual k ℋ ⊗[k] GradedDual k ℋ,
          tensorPairing3 (k := k) (ℋ := ℋ)
              ((_root_.TensorProduct.assoc k (GradedDual k ℋ) (GradedDual k ℋ)
                  (GradedDual k ℋ)).symm
                (a ⊗ₜ[k] v))
              ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
            pairing k ℋ a x * tensorPairing2 (k := k) (ℋ := ℋ) v (y ⊗ₜ[k] z) := fun v ↦ by
        induction v using _root_.TensorProduct.inductionOn with
        | tmul b₁ b₂ =>
          rw [_root_.TensorProduct.assoc_symm_tmul]
          simp [tensorPairing3, tensorPairing2, mul_assoc]
        | add v₁ v₂ hv₁ hv₂ =>
          simp only [_root_.TensorProduct.tmul_add, map_add, LinearMap.add_apply, hv₁, hv₂, mul_add]
      rw [LinearMap.lTensor_tmul, hl, tensorPairing2_comul_tmul, tensorPairing2_tmul]
    | add w₁ w₂ hw₁ hw₂ =>
      simp only [map_add, LinearMap.add_apply, hw₁, hw₂]
  rw [h1, tensorPairing2_comul_tmul]

/-- Coalgebra structure on `Bialgebra.GradedDual k ℋ`. -/
noncomputable instance instCoalgebra : Coalgebra k (GradedDual k ℋ) where
  coassoc := by
    refine LinearMap.ext fun f ↦
      (_root_.TensorProduct.assoc k (GradedDual k ℋ) (GradedDual k ℋ)
        (GradedDual k ℋ)).symm.injective <|
        tensorPairing3_injective (k := k) (ℋ := ℋ) <|
          _root_.TensorProduct.ext' (R := k) fun u z ↦ ?_
    induction u using _root_.TensorProduct.inductionOn with
    | tmul x y =>
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        tensorPairing3_rTensor_comul, tensorPairing3_assoc_symm_lTensor_comul, mul_assoc]
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [_root_.TensorProduct.add_tmul, map_add, hu₁, hu₂]
  rTensor_counit_comp_comul := by
    refine LinearMap.ext fun f ↦
      (_root_.TensorProduct.lid k (GradedDual k ℋ)).injective <| pairing_injective <|
        LinearMap.ext fun x ↦ ?_
    have hl (w : GradedDual k ℋ ⊗[k] GradedDual k ℋ) :
        pairing k ℋ ((_root_.TensorProduct.lid k (GradedDual k ℋ))
            (Coalgebra.counit.rTensor (GradedDual k ℋ) w)) x =
          tensorPairing2 (k := k) (ℋ := ℋ) w (1 ⊗ₜ[k] x) := by
      induction w using _root_.TensorProduct.inductionOn with
      | tmul a b => simp [tensorPairing2]
      | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
    rw [LinearMap.comp_apply, hl, tensorPairing2_comul_tmul, one_mul]
    simp [_root_.TensorProduct.mk_apply]
  lTensor_counit_comp_comul := by
    refine LinearMap.ext fun f ↦
      (_root_.TensorProduct.rid k (GradedDual k ℋ)).injective <| pairing_injective <|
        LinearMap.ext fun x ↦ ?_
    have hl (w : GradedDual k ℋ ⊗[k] GradedDual k ℋ) :
        pairing k ℋ ((_root_.TensorProduct.rid k (GradedDual k ℋ))
            (Coalgebra.counit.lTensor (GradedDual k ℋ) w)) x =
          tensorPairing2 (k := k) (ℋ := ℋ) w (x ⊗ₜ[k] 1) := by
      induction w using _root_.TensorProduct.inductionOn with
      | tmul a b => simp [tensorPairing2, mul_comm]
      | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
    rw [LinearMap.comp_apply, hl, tensorPairing2_comul_tmul, mul_one]
    simp [_root_.TensorProduct.mk_apply]

section GradedBialgebra

variable [Bialgebra.IsGraded k ℋ]

omit [IsLocallyFiniteGraded k ℋ] [∀ n : ℕ, Module.Projective k (ℋ n)] in
private lemma tensorPairing2_mul (w₁ w₂ : GradedDual k ℋ ⊗[k] GradedDual k ℋ) (x y : H) :
    tensorPairing2 (k := k) (ℋ := ℋ) (w₁ * w₂) (x ⊗ₜ[k] y) =
      tensorPairing (tensorPairing2 (k := k) (ℋ := ℋ)) (tensorPairing2 (k := k) (ℋ := ℋ))
        (w₁ ⊗ₜ[k] w₂)
        (_root_.TensorProduct.tensorTensorTensorComm k H H H H
          (Coalgebra.comul (R := k) x ⊗ₜ[k] Coalgebra.comul (R := k) y)) := by
  induction w₁ using _root_.TensorProduct.inductionOn with
  | tmul a₁ b₁ =>
    induction w₂ using _root_.TensorProduct.inductionOn with
    | tmul a₂ b₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, tensorPairing2_tmul,
        pairing_mul_eq_sum a₁ a₂ (ℛ k x), pairing_mul_eq_sum b₁ b₂ (ℛ k y), Finset.sum_mul_sum,
        ← (ℛ k x).eq, ← (ℛ k y).eq, _root_.TensorProduct.sum_tmul, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [_root_.TensorProduct.tmul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [_root_.TensorProduct.tensorTensorTensorComm_tmul, tensorPairing_tmul,
        tensorPairing2_tmul, tensorPairing2_tmul]
      ring
    | add u v hu hv =>
      simp only [mul_add, map_add, LinearMap.add_apply, _root_.TensorProduct.tmul_add, hu, hv]
  | add u v hu hv =>
    simp only [add_mul, map_add, LinearMap.add_apply, _root_.TensorProduct.add_tmul, hu, hv]

/-- Bialgebra structure on `Bialgebra.GradedDual k ℋ`. -/
noncomputable instance instBialgebra : Bialgebra k (GradedDual k ℋ) :=
  Bialgebra.mk' k (GradedDual k ℋ)
    (by rw [counit_apply, pairing_one, Bialgebra.counit_one])
    (by
      intro f g
      rw [counit_apply, counit_apply, counit_apply,
        pairing_mul_eq_sum f g ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by
          simp [Algebra.TensorProduct.one_def]⟩, Finset.sum_singleton])
    (by
      refine tensorPairing2_injective <| _root_.TensorProduct.ext' fun x y ↦ ?_
      rw [tensorPairing2_comul_tmul, pairing_one, Bialgebra.counit_mul,
        Algebra.TensorProduct.one_def, tensorPairing2_tmul, pairing_one, pairing_one])
    (by
      intro f g
      refine tensorPairing2_injective <| _root_.TensorProduct.ext' fun x y ↦ ?_
      let rx := ℛ k x
      let ry := ℛ k y
      let rxy : Coalgebra.Repr k (x * y) ((H × H) × (H × H)) :=
        { index := rx.index ×ˢ ry.index
          left := fun p ↦ rx.left p.1 * ry.left p.2
          right := fun p ↦ rx.right p.1 * ry.right p.2
          eq := by
            rw [Bialgebra.comul_mul, ← rx.eq, ← ry.eq, Finset.sum_mul_sum, Finset.sum_product]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm }
      rw [tensorPairing2_comul_tmul, pairing_mul_eq_sum f g rxy, tensorPairing2_mul,
        ← rx.eq, ← ry.eq, Finset.sum_product]
      have hR :
          tensorPairing (tensorPairing2 (k := k) (ℋ := ℋ)) (tensorPairing2 (k := k) (ℋ := ℋ))
              (Coalgebra.comul f ⊗ₜ[k] Coalgebra.comul g)
              (_root_.TensorProduct.tensorTensorTensorComm k H H H H
                ((∑ i ∈ rx.index, rx.left i ⊗ₜ[k] rx.right i) ⊗ₜ[k]
                  (∑ j ∈ ry.index, ry.left j ⊗ₜ[k] ry.right j))) =
            ∑ i ∈ rx.index, ∑ j ∈ ry.index,
              pairing k ℋ f (rx.left i * ry.left j) * pairing k ℋ g (rx.right i * ry.right j) := by
        rw [_root_.TensorProduct.sum_tmul, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [_root_.TensorProduct.tmul_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [_root_.TensorProduct.tensorTensorTensorComm_tmul, tensorPairing_tmul,
          tensorPairing2_comul_tmul, tensorPairing2_comul_tmul]
      exact hR.symm)

/-- Evaluating `Bialgebra.GradedDual.pieceSubmodule k ℋ` yields a graded `k`-bialgebra. -/
instance instIsGraded : Bialgebra.IsGraded k (pieceSubmodule k ℋ) where
  counit_eq_zero_of_ne_zero := by
    intro n hn f hf
    rw [mem_pieceSubmodule_iff] at hf
    rw [hf, counit_apply]
    exact pairing_lof_mem_ne hn.symm _ SetLike.GradedOne.one_mem
  comul_mem_antidiagonal := by
    intro n f hf
    rw [mem_pieceSubmodule_iff] at hf
    rw [hf, comul_lof, comulOnGrade, LinearMap.sum_apply]
    refine sum_mem fun pq _ ↦ ?_
    have hpq : pq.1 ∈ Finset.antidiagonal n := pq.2
    refine (Finset.single_le_sum (f := fun ij : ℕ × ℕ ↦
      LinearMap.range (_root_.TensorProduct.map (pieceSubmodule k ℋ ij.1).subtype
        (pieceSubmodule k ℋ ij.2).subtype)) (fun _ _ ↦ bot_le) hpq) ?_
    refine ⟨_root_.TensorProduct.map (pieceEquiv (k := k) (ℋ := ℋ) pq.1.1).toLinearMap
        (pieceEquiv (k := k) (ℋ := ℋ) pq.1.2).toLinearMap
        (comulPieceAt n pq.1.1 pq.1.2 (Finset.mem_antidiagonal.mp hpq) (proj k ℋ n f)), ?_⟩
    change (_root_.TensorProduct.map (pieceSubmodule k ℋ pq.1.1).subtype
        (pieceSubmodule k ℋ pq.1.2).subtype ∘ₗ
      _root_.TensorProduct.map (pieceEquiv (k := k) (ℋ := ℋ) pq.1.1).toLinearMap
        (pieceEquiv (k := k) (ℋ := ℋ) pq.1.2).toLinearMap) _ = _
    rw [← _root_.TensorProduct.map_comp]
    have hcomp (m : ℕ) : (pieceSubmodule k ℋ m).subtype ∘ₗ
        (pieceEquiv (k := k) (ℋ := ℋ) m).toLinearMap = lof k ℋ m :=
      LinearMap.ext fun ψ ↦ by simp
    rw [hcomp pq.1.1, hcomp pq.1.2]
    rfl

end GradedBialgebra

/-- When `H` is commutative, `GradedDual k ℋ` is cocommutative. -/
theorem isCocomm_of_commSemiring (hcomm : ∀ x y : H, x * y = y * x) :
    Coalgebra.IsCocomm k (GradedDual k ℋ) where
  comm_comp_comul := by
    refine LinearMap.ext fun f ↦ tensorPairing2_injective <| _root_.TensorProduct.ext' fun x y ↦ ?_
    have hswap (w : GradedDual k ℋ ⊗[k] GradedDual k ℋ) :
        tensorPairing2 (k := k) (ℋ := ℋ) (_root_.TensorProduct.comm k _ _ w) (x ⊗ₜ[k] y) =
          tensorPairing2 (k := k) (ℋ := ℋ) w (y ⊗ₜ[k] x) := by
      induction w using _root_.TensorProduct.inductionOn with
      | tmul a b => simp [tensorPairing2, mul_comm]
      | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
    change tensorPairing2 (k := k) (ℋ := ℋ) (_root_.TensorProduct.comm k _ _ (Coalgebra.comul f))
        (x ⊗ₜ[k] y) =
      tensorPairing2 (k := k) (ℋ := ℋ) (Coalgebra.comul f) (x ⊗ₜ[k] y)
    rw [hswap, tensorPairing2_comul_tmul, tensorPairing2_comul_tmul, hcomm y x]

end CoalgebraAndBialgebra

/-! ### 2. Graded dual Hopf algebra structure -/

section HopfStructure

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [HopfAlgebra k H]
variable {ℋ : ℕ → Submodule k H} [GradedAlgebra ℋ] [HopfAlgebra.IsGraded k ℋ]

private def antipodePiece (n : ℕ) : ℋ n →ₗ[k] ℋ n where
  toFun x := ⟨HopfAlgebra.antipode k x.1, HopfAlgebra.IsGraded.antipode_mem x.2⟩
  map_add' x y := Subtype.ext (map_add (HopfAlgebra.antipode k) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (HopfAlgebra.antipode k) r x.1)

variable (k ℋ) in
/-- Degreewise dual antipode linear endomorphism of `Bialgebra.GradedDual k ℋ`. -/
noncomputable def gradedAntipode : GradedDual k ℋ →ₗ[k] GradedDual k ℋ :=
  (DirectSum.toModule k ℕ (GradedDual k ℋ) fun n ↦
    lof k ℋ n ∘ₗ (antipodePiece (k := k) (ℋ := ℋ) n).dualMap) ∘ₗ
    (toDirectSumLinearEquiv k ℋ).toLinearMap

private lemma gradedAntipode_lof (n : ℕ) (φ : Module.Dual k (ℋ n)) :
    gradedAntipode k ℋ (lof k ℋ n φ) =
      lof k ℋ n ((antipodePiece (k := k) (ℋ := ℋ) n).dualMap φ) := by
  rw [gradedAntipode, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    toDirectSumLinearEquiv_apply, toDirectSum_lof, DirectSum.toModule_lof]
  rfl

private lemma pairing_gradedAntipode (f : GradedDual k ℋ) (x : H) :
    pairing k ℋ (gradedAntipode k ℋ f) x = pairing k ℋ f (HopfAlgebra.antipode k x) := by
  classical
  induction f using induction_on with
  | hzero => simp
  | hlof n φ =>
    rw [← DirectSum.sum_support_decompose ℋ x, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm := (DirectSum.decompose ℋ x m).2
    have hSm : HopfAlgebra.antipode k (DirectSum.decompose ℋ x m : H) ∈ ℋ m :=
      HopfAlgebra.IsGraded.antipode_mem hm
    rw [gradedAntipode_lof]
    by_cases hmn : m = n
    · subst hmn
      rw [pairing_lof_mem m _ hm, pairing_lof_mem m _ hSm]
      rfl
    · rw [pairing_lof_mem_ne hmn _ hm, pairing_lof_mem_ne hmn _ hSm]
  | hadd f₁ f₂ hf₁ hf₂ =>
    simp only [map_add, LinearMap.add_apply, hf₁, hf₂]

private lemma pairing_mul_gradedAntipode_rTensor (w : GradedDual k ℋ ⊗[k] GradedDual k ℋ)
    (x : H) :
    pairing k ℋ (LinearMap.mul' k (GradedDual k ℋ)
        ((gradedAntipode k ℋ).rTensor (GradedDual k ℋ) w)) x =
      ∑ i ∈ (ℛ k x).index, tensorPairing2 (k := k) (ℋ := ℋ) w
        (HopfAlgebra.antipode k ((ℛ k x).left i) ⊗ₜ[k] (ℛ k x).right i) := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul a b =>
    rw [LinearMap.rTensor_tmul, LinearMap.mul'_apply, pairing_mul_eq_sum _ b (ℛ k x)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [pairing_gradedAntipode, tensorPairing2_tmul]
  | add w₁ w₂ hw₁ hw₂ =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, hw₁, hw₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, LinearMap.add_apply]

private lemma pairing_mul_gradedAntipode_lTensor (w : GradedDual k ℋ ⊗[k] GradedDual k ℋ)
    (x : H) :
    pairing k ℋ (LinearMap.mul' k (GradedDual k ℋ)
        ((gradedAntipode k ℋ).lTensor (GradedDual k ℋ) w)) x =
      ∑ i ∈ (ℛ k x).index, tensorPairing2 (k := k) (ℋ := ℋ) w
        ((ℛ k x).left i ⊗ₜ[k] HopfAlgebra.antipode k ((ℛ k x).right i)) := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, LinearMap.mul'_apply, pairing_mul_eq_sum a _ (ℛ k x)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [pairing_gradedAntipode, tensorPairing2_tmul]
  | add w₁ w₂ hw₁ hw₂ =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, hw₁, hw₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, LinearMap.add_apply]

variable [IsLocallyFiniteGraded k ℋ] [∀ n : ℕ, Module.Projective k (ℋ n)]

/-- Hopf algebra structure on `Bialgebra.GradedDual k ℋ` when `(H, ℋ)` is a locally finite
projective graded Hopf algebra. -/
noncomputable instance instHopfAlgebra : HopfAlgebra k (GradedDual k ℋ) :=
  HopfAlgebra.ofConvInverse (gradedAntipode k ℋ)
    (WithConv.ext <| LinearMap.ext fun f ↦ pairing_injective <| LinearMap.ext fun x ↦ by
      have hconv : pairing k ℋ (LinearMap.mul' k _ ((gradedAntipode k ℋ).rTensor _
            (Coalgebra.comul f))) x =
          ∑ i ∈ (ℛ k x).index, pairing k ℋ f
            (HopfAlgebra.antipode k ((ℛ k x).left i) * (ℛ k x).right i) := by
        rw [pairing_mul_gradedAntipode_rTensor]
        exact Finset.sum_congr rfl fun _ _ ↦ tensorPairing2_comul_tmul f _ _
      change pairing k ℋ (LinearMap.mul' k _ ((gradedAntipode k ℋ).rTensor _ (Coalgebra.comul f)))
          x = pairing k ℋ (algebraMap k (GradedDual k ℋ) (Coalgebra.counit f)) x
      rw [hconv, ← map_sum, HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit (ℛ k x),
        Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul,
        Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, smul_eq_mul,
        pairing_one, ← counit_apply, mul_comm])
    (WithConv.ext <| LinearMap.ext fun f ↦ pairing_injective <| LinearMap.ext fun x ↦ by
      have hconv : pairing k ℋ (LinearMap.mul' k _ ((gradedAntipode k ℋ).lTensor _
            (Coalgebra.comul f))) x =
          ∑ i ∈ (ℛ k x).index, pairing k ℋ f
            ((ℛ k x).left i * HopfAlgebra.antipode k ((ℛ k x).right i)) := by
        rw [pairing_mul_gradedAntipode_lTensor]
        exact Finset.sum_congr rfl fun _ _ ↦ tensorPairing2_comul_tmul f _ _
      change pairing k ℋ (LinearMap.mul' k _ ((gradedAntipode k ℋ).lTensor _ (Coalgebra.comul f)))
          x = pairing k ℋ (algebraMap k (GradedDual k ℋ) (Coalgebra.counit f)) x
      rw [hconv, ← map_sum, HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit (ℛ k x),
        Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul,
        Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, smul_eq_mul,
        pairing_one, ← counit_apply, mul_comm])

/-- Evaluation of the antipode on `Bialgebra.GradedDual k ℋ` via `pairing`. -/
@[simp, grind =] theorem pairing_antipode (f : GradedDual k ℋ) (x : H) :
    pairing k ℋ (HopfAlgebra.antipode k f) x = pairing k ℋ f (HopfAlgebra.antipode k x) :=
  pairing_gradedAntipode f x

/-- `GradedDual k ℋ` is a graded `k`-Hopf algebra under `pieceSubmodule k ℋ`. -/
instance instHopfAlgebraIsGraded : HopfAlgebra.IsGraded k (pieceSubmodule k ℋ) where
  antipode_mem := by
    intro n f hf
    rw [mem_pieceSubmodule_iff] at hf
    rw [hf, mem_pieceSubmodule_iff]
    change gradedAntipode k ℋ (lof k ℋ n (proj k ℋ n f)) =
      lof k ℋ n (proj k ℋ n (gradedAntipode k ℋ (lof k ℋ n (proj k ℋ n f))))
    rw [gradedAntipode_lof, proj_lof_same]

end HopfStructure

/-! ### 3. Sweedler's double graded dual bialgebra isomorphism -/

section DoubleDual

variable {k : Type u} {H : Type v} [CommSemiring k] [Semiring H] [Bialgebra k H]
variable {ℋ : ℕ → Submodule k H} [GradedAlgebra ℋ]
variable [IsLocallyFiniteGraded k ℋ] [∀ n : ℕ, Module.Projective k (ℋ n)]

private noncomputable def doubleDualPieceEquiv (n : ℕ) :
    ℋ n ≃ₗ[k] Module.Dual k (pieceSubmodule k ℋ n) :=
  have _ : Module.Finite k (ℋ n) := IsLocallyFiniteGraded.finite_piece n
  (Module.evalEquiv k (ℋ n)).trans (pieceEquiv (k := k) (ℋ := ℋ) n).symm.dualMap

variable (k ℋ) in
/-- Canonical `k`-linear reflexivity map `H ≃ₗ[k] GradedDual k (pieceSubmodule k ℋ)`. -/
noncomputable def doubleDualLinearEquiv :
    H ≃ₗ[k] GradedDual k (pieceSubmodule k ℋ) :=
  (DirectSum.decomposeLinearEquiv ℋ).trans <|
    (DirectSum.congrLinearEquiv (doubleDualPieceEquiv (k := k) (ℋ := ℋ))).trans
      (toDirectSumLinearEquiv k (pieceSubmodule k ℋ)).symm

private lemma doubleDualLinearEquiv_decompose (x : H) (n : ℕ) :
    doubleDualLinearEquiv k ℋ (DirectSum.decompose ℋ x n : H) =
      lof k (pieceSubmodule k ℋ) n (doubleDualPieceEquiv n (DirectSum.decompose ℋ x n)) := by
  rw [doubleDualLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    DirectSum.decomposeLinearEquiv_apply_coe, lof_def, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  congr 1
  rw [← LinearEquiv.coe_toLinearMap, DirectSum.congrLinearEquiv_toLinearMap, DirectSum.lmap_lof,
    LinearEquiv.coe_coe]

private lemma proj_doubleDualLinearEquiv (m : ℕ) (x : H) :
    proj k (pieceSubmodule k ℋ) m (doubleDualLinearEquiv k ℋ x) =
      doubleDualPieceEquiv m (DirectSum.decompose ℋ x m) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose ℋ x]
  rw [map_sum, map_sum]
  have hterm : ∀ n ∈ (DirectSum.decompose ℋ x).support,
      proj k (pieceSubmodule k ℋ) m
          (doubleDualLinearEquiv k ℋ (DirectSum.decompose ℋ x n : H)) =
        if n = m then doubleDualPieceEquiv m (DirectSum.decompose ℋ x m) else 0 := by
    intro n _
    rw [doubleDualLinearEquiv_decompose]
    by_cases hnm : n = m
    · subst hnm; simp
    · simp [proj_lof_of_ne hnm, hnm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [DFinsupp.notMem_support_iff.mp hm, map_zero]

variable [Bialgebra.IsGraded k ℋ]

private lemma doubleDualLinearEquiv_symm_pairing (x : H) (f : GradedDual k ℋ) :
    pairing k (pieceSubmodule k ℋ) (doubleDualLinearEquiv k ℋ x) f = pairing k ℋ f x := by
  classical
  rw [← DirectSum.sum_support_decompose ℋ x, map_sum, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hn := (DirectSum.decompose ℋ x n).2
  rw [doubleDualLinearEquiv_decompose, ← sum_support_lof f, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmemf : lof k ℋ m (proj k ℋ m f) ∈ pieceSubmodule k ℋ m :=
    mem_pieceSubmodule_iff.mpr (by simp)
  by_cases hnm : m = n
  · subst hnm
    rw [pairing_lof_mem m _ hmemf, pairing_lof_mem m _ hn]
    simp [doubleDualPieceEquiv, Module.evalEquiv_apply]
  · rw [pairing_lof_mem_ne hnm _ hmemf, pairing_lof_mem_ne (Ne.symm hnm) _ hn]

private lemma tensorPairing2_doubleDual_map (w : H ⊗[k] H) (f g : GradedDual k ℋ) :
    tensorPairing2 (k := k) (ℋ := pieceSubmodule k ℋ)
        (_root_.TensorProduct.map (doubleDualLinearEquiv k ℋ).toLinearMap
          (doubleDualLinearEquiv k ℋ).toLinearMap w)
        (f ⊗ₜ[k] g) =
      tensorPairing2 (k := k) (ℋ := ℋ) (f ⊗ₜ[k] g) w := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul x y =>
    simp only [_root_.TensorProduct.map_tmul, LinearEquiv.coe_coe, tensorPairing2_tmul,
      doubleDualLinearEquiv_symm_pairing]
  | add w₁ w₂ hw₁ hw₂ =>
    simp only [map_add, LinearMap.add_apply, hw₁, hw₂]

variable (k ℋ) in
/-- Canonical `k`-algebra equivalence underlying `Bialgebra.GradedDual.doubleDualEquiv`. -/
noncomputable def doubleDualAlgEquiv :
    H ≃ₐ[k] GradedDual k (pieceSubmodule k ℋ) :=
  AlgEquiv.ofLinearEquiv (doubleDualLinearEquiv k ℋ)
    (pairing_injective <| LinearMap.ext fun f ↦ by
      rw [doubleDualLinearEquiv_symm_pairing, pairing_one, counit_apply])
    (fun x y ↦ pairing_injective <| LinearMap.ext fun f ↦ by
      rw [doubleDualLinearEquiv_symm_pairing,
        pairing_mul_eq_sum (doubleDualLinearEquiv k ℋ x) (doubleDualLinearEquiv k ℋ y) (ℛ k f),
        ← tensorPairing2_comul_tmul f x y, ← (ℛ k f).eq, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [tensorPairing2_tmul, doubleDualLinearEquiv_symm_pairing,
          doubleDualLinearEquiv_symm_pairing])

/-- Sweedler's double graded dual bialgebra isomorphism $H \simeq_{\mathrm{bialg}} (H^g)^g$
for any locally finite projective graded $k$-bialgebra $(H, \mathscr{H})$. -/
noncomputable def doubleDualEquiv :
    H ≃ₐc[k] GradedDual k (pieceSubmodule k ℋ) :=
  BialgEquiv.ofAlgEquiv (doubleDualAlgEquiv k ℋ)
    (AlgHom.ext fun x ↦ by
      simp [doubleDualAlgEquiv, doubleDualLinearEquiv_symm_pairing])
    (AlgHom.toLinearMap_injective <| LinearMap.ext fun x ↦
      (tensorPairing2_injective (k := k) (ℋ := pieceSubmodule k ℋ)) <|
        _root_.TensorProduct.ext' fun f g ↦ by
          have hL :
              tensorPairing2 (k := k) (ℋ := pieceSubmodule k ℋ)
                  (Coalgebra.comul (doubleDualLinearEquiv k ℋ x)) (f ⊗ₜ[k] g) =
                pairing k ℋ (f * g) x := by
            rw [tensorPairing2_comul_tmul, doubleDualLinearEquiv_symm_pairing]
          have hR :
              tensorPairing2 (k := k) (ℋ := pieceSubmodule k ℋ)
                  (_root_.TensorProduct.map (doubleDualLinearEquiv k ℋ).toLinearMap
                    (doubleDualLinearEquiv k ℋ).toLinearMap (Coalgebra.comul x))
                  (f ⊗ₜ[k] g) =
                pairing k ℋ (f * g) x := by
            rw [tensorPairing2_doubleDual_map, pairing_mul_eq_sum f g (ℛ k x), ← (ℛ k x).eq,
              map_sum]
            exact Finset.sum_congr rfl fun i _ ↦ (tensorPairing2_tmul f g _ _).symm
          change tensorPairing2 (k := k) (ℋ := pieceSubmodule k ℋ)
              (_root_.TensorProduct.map (doubleDualLinearEquiv k ℋ).toLinearMap
                (doubleDualLinearEquiv k ℋ).toLinearMap (Coalgebra.comul x)) (f ⊗ₜ[k] g) =
            tensorPairing2 (k := k) (ℋ := pieceSubmodule k ℋ)
              (Coalgebra.comul (doubleDualLinearEquiv k ℋ x)) (f ⊗ₜ[k] g)
          exact hR.trans hL.symm)

/-- Canonical evaluation of `Bialgebra.GradedDual.doubleDualEquiv` against `f : GradedDual k ℋ`. -/
@[simp, grind =] theorem pairing_doubleDualEquiv (x : H) (f : GradedDual k ℋ) :
    pairing k (pieceSubmodule k ℋ) (doubleDualEquiv (k := k) (ℋ := ℋ) x) f =
      pairing k ℋ f x :=
  doubleDualLinearEquiv_symm_pairing x f

/-- `Bialgebra.GradedDual.doubleDualEquiv` preserves the $\mathbb{N}$-grading:
`x ∈ ℋ n ↔ doubleDualEquiv x ∈ pieceSubmodule k (pieceSubmodule k ℋ) n`. -/
theorem mem_pieceSubmodule_doubleDualEquiv_iff (n : ℕ) (x : H) :
    doubleDualEquiv (k := k) (ℋ := ℋ) x ∈ pieceSubmodule k (pieceSubmodule k ℋ) n ↔ x ∈ ℋ n := by
  classical
  have hcoe : (doubleDualEquiv (k := k) (ℋ := ℋ) x : GradedDual k (pieceSubmodule k ℋ)) =
      doubleDualLinearEquiv k ℋ x := rfl
  rw [hcoe]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hx' := mem_pieceSubmodule_iff.mp hx
    have hcomp : ∀ m : ℕ, m ≠ n → DirectSum.decompose ℋ x m = 0 := fun m hm ↦ by
      have hp := congrArg (proj k (pieceSubmodule k ℋ) m) hx'
      rw [proj_lof_of_ne hm.symm, proj_doubleDualLinearEquiv] at hp
      exact (doubleDualPieceEquiv m).injective (by simpa using hp)
    rw [← DirectSum.sum_support_decompose ℋ x]
    exact sum_mem fun m _ ↦ by
      by_cases hmn : m = n
      · subst hmn; exact (DirectSum.decompose ℋ x m).2
      · rw [hcomp m hmn]; simp
  · rw [mem_pieceSubmodule_iff]
    apply ext_proj; intro m
    by_cases hmn : n = m
    · subst hmn; simp
    · have hdec : DirectSum.decompose ℋ x m = 0 :=
        Subtype.ext (DirectSum.decompose_of_mem_ne ℋ hx hmn)
      rw [proj_lof_of_ne hmn, proj_doubleDualLinearEquiv, hdec, map_zero]

end DoubleDual

/-! ### 4. Polynomial non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness: `ℚ[X]` graded by `Polynomial.monomialSubmodule ℚ` is a nontrivial locally
finite graded Hopf algebra, its graded dual is nontrivial, and `doubleDualEquiv` preserves
the grading. -/
theorem rat_polynomial_witness :
    Nontrivial (Polynomial ℚ) ∧
      Bialgebra.IsLocallyFiniteGraded ℚ (Polynomial.monomialSubmodule ℚ) ∧
      (let _ : HopfAlgebra ℚ (Polynomial ℚ) :=
        Bialgebra.hopfAlgebraOfConnectedGraded (Polynomial.monomialSubmodule ℚ)
       HopfAlgebra.IsGraded ℚ (Polynomial.monomialSubmodule ℚ)) ∧
      Nontrivial (GradedDual ℚ (Polynomial.monomialSubmodule ℚ)) := by
  let _ : HopfAlgebra ℚ (Polynomial ℚ) :=
    Bialgebra.hopfAlgebraOfConnectedGraded (Polynomial.monomialSubmodule ℚ)
  have hloc : Bialgebra.IsLocallyFiniteGraded ℚ (Polynomial.monomialSubmodule ℚ) := ⟨fun n ↦ by
    let φ : ℚ →ₗ[ℚ] Polynomial.monomialSubmodule ℚ n :=
      { toFun := fun c ↦ ⟨Polynomial.monomial n c, Polynomial.monomial_mem_monomialSubmodule ℚ n c⟩
        map_add' := fun a b ↦ Subtype.ext (map_add (Polynomial.monomial n) a b)
        map_smul' := fun r a ↦ Subtype.ext (map_smul (Polynomial.monomial n) r a) }
    refine Module.Finite.of_surjective φ fun ⟨p, hp⟩ ↦ ?_
    rcases hp with ⟨c, rfl⟩
    exact ⟨c, rfl⟩⟩
  refine ⟨inferInstance, hloc, inferInstance, ⟨⟨1, 0, fun h ↦ ?_⟩⟩⟩
  have h1 := congrArg (fun f ↦ pairing ℚ _ f (1 : Polynomial ℚ)) h
  simp [pairing_one, Bialgebra.counit_one] at h1

/-- Negative sharpness witness: `MvPolynomial ℕ ℚ` graded by homogeneous degree is not locally
finite in degree `1`. -/
theorem not_isLocallyFiniteGraded_mvPolynomial_nat_rat :
    ¬ Bialgebra.IsLocallyFiniteGraded ℚ (MvPolynomial.homogeneousSubmodule ℕ ℚ) := by
  intro h
  have _ : Module.Finite ℚ (MvPolynomial.homogeneousSubmodule ℕ ℚ 1) := h.finite_piece 1
  let N : ℕ := Module.finrank ℚ (MvPolynomial.homogeneousSubmodule ℕ ℚ 1) + 1
  let f : Fin N → MvPolynomial.homogeneousSubmodule ℕ ℚ 1 := fun i ↦
    ⟨MvPolynomial.X i.1, (MvPolynomial.mem_homogeneousSubmodule 1
      (MvPolynomial.X i.1 : MvPolynomial ℕ ℚ)).mpr (MvPolynomial.isHomogeneous_X ℚ i.1)⟩
  have hli : LinearIndependent ℚ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hcoeff := congrArg (fun p : MvPolynomial.homogeneousSubmodule ℕ ℚ 1 ↦
      p.1.coeff (Finsupp.single i.1 1)) hg
    simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_smul, smul_eq_mul, ZeroMemClass.coe_zero] at hcoeff
    change ∑ x ∈ Finset.univ, g x * (f x).1.coeff (Finsupp.single i.1 1) =
      (0 : MvPolynomial ℕ ℚ).coeff (Finsupp.single i.1 1) at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · simpa [f, MvPolynomial.coeff_X] using hcoeff
    · intro j _ hji
      have hne : Finsupp.single j.1 1 ≠ Finsupp.single i.1 1 := fun h ↦
        hji (Fin.ext ((Finsupp.single_left_inj (one_ne_zero)).mp h))
      simp [f, MvPolynomial.coeff_X, hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hcard : Fintype.card (Fin N) ≤
      Module.finrank ℚ (MvPolynomial.homogeneousSubmodule ℕ ℚ 1) :=
    hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

end Witnesses

end Bialgebra.GradedDual
