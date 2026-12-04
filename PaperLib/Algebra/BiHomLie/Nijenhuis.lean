module

public import PaperLib.Algebra.BiHomLie.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Nijenhuis Operators and BiHom-NS-Lie Algebras

Characteristic-free theory of Nijenhuis operators on multiplicative BiHom-Lie algebras, compatible
BiHom-algebra pencils, the polynomial operator hierarchy, and BiHom-NS-Lie algebras over an
arbitrary commutative ring `R`.

## Main declarations

- `PaperLib.BiHomAlgebra.IsNijenhuis`, `PaperLib.BiHomAlgebra.isNijenhuis_def`,
  `PaperLib.BiHomAlgebra.isNijenhuis_iff`, `PaperLib.BiHomAlgebra.isNijenhuis_basis_iff`,
  `PaperLib.BiHomAlgebraEquiv.isNijenhuis_conj_iff`: Nijenhuis operator predicate, closure under
  scalar shifts and inversion, equivalence conjugation, and basis verification criterion.
- `PaperLib.BiHomAlgebra.IsCompatibleNijenhuis`,
  `PaperLib.BiHomAlgebra.isNijenhuis_add_iff_compatible`: compatible pairs of Nijenhuis operators
  characterizing when `P + Q` is Nijenhuis.
- `PaperLib.BiHomAlgebra.deformedBracket`, `PaperLib.BiHomAlgebra.deformedAlgebra`,
  `PaperLib.BiHomAlgebra.nijenhuisHom`,
  `PaperLib.BiHomAlgebra.IsNijenhuis.isBiHomLieAlgebra_deformedAlgebra`: deformed bracket
  $[x, y]_N = [N x, y] + [x, N y] - N[x, y]$, Nijenhuis morphism $N : B_N \to B$, and the
  characteristic-free proof that $B_N$ is a multiplicative BiHom-Lie algebra.
- `PaperLib.BiHomAlgebra.pencil`, `PaperLib.BiHomAlgebra.mixedJacobi`,
  `PaperLib.BiHomAlgebra.deformedPencil`,
  `PaperLib.BiHomAlgebra.IsNijenhuis.isBiHomLieAlgebra_deformedPencil`: compatible BiHom-Lie
  algebra pencils and compatibility of $B$ with $B_N$.
- `PaperLib.BiHomAlgebra.IsNijenhuis.bracket_pow_pow`, `PaperLib.BiHomAlgebra.IsNijenhuis.pow`,
  `PaperLib.BiHomAlgebra.IsNijenhuis.aeval`, `PaperLib.BiHomAlgebra.deformedAlgebraPow`,
  `PaperLib.BiHomAlgebra.IsNijenhuis.isNijenhuis_pow_deformedAlgebra_pow`,
  `PaperLib.BiHomAlgebra.nijenhuisPowHom`: characteristic-free Nijenhuis hierarchy for powers
  $N^k$, polynomial evaluations $P(N)$, and iterated deformations.
- `PaperLib.BiHomNSLieAlgebra`, `PaperLib.BiHomNSLieAlgebra.IsBiHomNSLieAlgebra`,
  `PaperLib.BiHomNSLieAlgebra.IsRegular`, `PaperLib.BiHomNSLieAlgebra.nsBracket`,
  `PaperLib.BiHomNSLieAlgebra.toBiHomAlgebra`, `PaperLib.BiHomAlgebra.toBiHomNSLieAlgebra`:
  BiHom-NS-Lie algebras, the induced BiHom-Lie algebra on a regular BiHom-NS-Lie algebra, and the
  BiHom-NS-Lie structure induced by a Nijenhuis operator.
- Nontrivial positive, negative, and separation witnesses on $\mathrm{aff}(1)$ and the
  3-dimensional Heisenberg BiHom-Lie algebra over $\mathbb{Z}$.
-/

@[expose] public section

namespace PaperLib

universe u v w

namespace BiHomAlgebra

/-! ### 1. Nijenhuis Operators and Compatible Pairs on BiHom-Algebras -/

section NijenhuisDef

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

/-- An `R`-linear endomorphism `N : L →ₗ[R] L` of a BiHom-algebra `B` is a *Nijenhuis operator*
if it commutes with both twists ($\alpha, \beta$) and satisfies
$[N x, N y] = N([N x, y] + [x, N y] - N[x, y])$ for all $x, y \in L$. -/
def IsNijenhuis (B : BiHomAlgebra R L) (N : L →ₗ[R] L) : Prop :=
  (∀ x : L, N (B.leftTwist x) = B.leftTwist (N x)) ∧
  (∀ x : L, N (B.rightTwist x) = B.rightTwist (N x)) ∧
  (∀ x y : L,
    B.mul (N x) (N y) =
      N (B.mul (N x) y + B.mul x (N y) - N (B.mul x y)))

/-- Definitional unfolding of `BiHomAlgebra.IsNijenhuis`. -/
theorem isNijenhuis_def (B : BiHomAlgebra R L) (N : L →ₗ[R] L) :
    B.IsNijenhuis N =
      ((∀ x : L, N (B.leftTwist x) = B.leftTwist (N x)) ∧
      (∀ x : L, N (B.rightTwist x) = B.rightTwist (N x)) ∧
      (∀ x y : L, B.mul (N x) (N y) =
        N (B.mul (N x) y + B.mul x (N y) - N (B.mul x y)))) := rfl

@[simp, grind =] theorem isNijenhuis_iff (B : BiHomAlgebra R L) (N : L →ₗ[R] L) :
    B.IsNijenhuis N ↔
      (∀ x : L, N (B.leftTwist x) = B.leftTwist (N x)) ∧
      (∀ x : L, N (B.rightTwist x) = B.rightTwist (N x)) ∧
      (∀ x y : L, B.mul (N x) (N y) =
        N (B.mul (N x) y + B.mul x (N y) - N (B.mul x y))) := Iff.rfl

theorem IsNijenhuis.map_leftTwist {B : BiHomAlgebra R L} {N : L →ₗ[R] L}
    (hN : B.IsNijenhuis N) (x : L) : N (B.leftTwist x) = B.leftTwist (N x) := hN.1 x
theorem IsNijenhuis.map_rightTwist {B : BiHomAlgebra R L} {N : L →ₗ[R] L}
    (hN : B.IsNijenhuis N) (x : L) : N (B.rightTwist x) = B.rightTwist (N x) := hN.2.1 x
theorem IsNijenhuis.nijenhuis_eq {B : BiHomAlgebra R L} {N : L →ₗ[R] L}
    (hN : B.IsNijenhuis N) (x y : L) :
    B.mul (N x) (N y) = N (B.mul (N x) y + B.mul x (N y) - N (B.mul x y)) :=
  hN.2.2 x y

/-- The zero endomorphism is a Nijenhuis operator on any BiHom-algebra. -/
theorem isNijenhuis_zero (B : BiHomAlgebra R L) : B.IsNijenhuis 0 :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- The identity endomorphism is a Nijenhuis operator on any BiHom-algebra. -/
theorem isNijenhuis_id (B : BiHomAlgebra R L) : B.IsNijenhuis LinearMap.id :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun x y ↦ by simp only [LinearMap.id_apply, add_sub_cancel_right]⟩

/-- Any scalar multiple `c • N` of a Nijenhuis operator `N` is a Nijenhuis operator. -/
theorem IsNijenhuis.smul {B : BiHomAlgebra R L} {N : L →ₗ[R] L}
    (hN : B.IsNijenhuis N) (c : R) : B.IsNijenhuis (c • N) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
  · simp only [LinearMap.smul_apply, hN.map_leftTwist, map_smul]
  · simp only [LinearMap.smul_apply, hN.map_rightTwist, map_smul]
  · calc B.mul ((c • N) x) ((c • N) y)
        = c • c • B.mul (N x) (N y) := by simp only [LinearMap.smul_apply, map_smul]
      _ = c • c • N (B.mul (N x) y + B.mul x (N y) - N (B.mul x y)) := by
            rw [hN.nijenhuis_eq]
      _ = (c • N) (B.mul ((c • N) x) y + B.mul x ((c • N) y) -
            (c • N) (B.mul x y)) := by
            simp only [LinearMap.smul_apply, map_smul, map_add, map_sub, smul_add, smul_sub]

/-- Scaling by a unit `u : Rˣ` preserves and reflects `BiHomAlgebra.IsNijenhuis`. -/
theorem isNijenhuis_units_smul_iff (B : BiHomAlgebra R L) (N : L →ₗ[R] L) (u : Rˣ) :
    B.IsNijenhuis ((u : R) • N) ↔ B.IsNijenhuis N := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul (u : R)⟩
  simpa only [smul_smul, Units.inv_mul, one_smul] using h.smul ((u⁻¹ : Rˣ) : R)

/-- Negation preserves and reflects `BiHomAlgebra.IsNijenhuis`. -/
theorem isNijenhuis_neg_iff (B : BiHomAlgebra R L) (N : L →ₗ[R] L) :
    B.IsNijenhuis (-N) ↔ B.IsNijenhuis N := by
  have h := B.isNijenhuis_units_smul_iff N (-1 : Rˣ)
  rwa [Units.val_neg, Units.val_one, neg_one_smul] at h

/-- Every scalar multiple `c • LinearMap.id` is a Nijenhuis operator on any BiHom-algebra. -/
theorem isNijenhuis_smul_id (B : BiHomAlgebra R L) (c : R) :
    B.IsNijenhuis (c • (LinearMap.id : L →ₗ[R] L)) := B.isNijenhuis_id.smul c

/-- Two `R`-linear endomorphisms `P, Q : L →ₗ[R] L` form a *compatible Nijenhuis pair* on `B` if
their linearized Nijenhuis cross-term vanishes identically. -/
def IsCompatibleNijenhuis (B : BiHomAlgebra R L) (P Q : L →ₗ[R] L) : Prop :=
  ∀ x y : L,
    B.mul (P x) (Q y) + B.mul (Q x) (P y) =
      P (B.mul (Q x) y + B.mul x (Q y) - Q (B.mul x y)) +
      Q (B.mul (P x) y + B.mul x (P y) - P (B.mul x y))

/-- Definitional unfolding of `BiHomAlgebra.IsCompatibleNijenhuis`. -/
theorem isCompatibleNijenhuis_def (B : BiHomAlgebra R L) (P Q : L →ₗ[R] L) :
    B.IsCompatibleNijenhuis P Q =
      ∀ x y : L, B.mul (P x) (Q y) + B.mul (Q x) (P y) =
        P (B.mul (Q x) y + B.mul x (Q y) - Q (B.mul x y)) +
        Q (B.mul (P x) y + B.mul x (P y) - P (B.mul x y)) := rfl

@[grind =] theorem isCompatibleNijenhuis_iff (B : BiHomAlgebra R L) (P Q : L →ₗ[R] L) :
    B.IsCompatibleNijenhuis P Q ↔
      ∀ x y : L, B.mul (P x) (Q y) + B.mul (Q x) (P y) =
        P (B.mul (Q x) y + B.mul x (Q y) - Q (B.mul x y)) +
        Q (B.mul (P x) y + B.mul x (P y) - P (B.mul x y)) := Iff.rfl

theorem IsCompatibleNijenhuis.symm {B : BiHomAlgebra R L} {P Q : L →ₗ[R] L}
    (h : B.IsCompatibleNijenhuis P Q) : B.IsCompatibleNijenhuis Q P :=
  fun x y ↦ by rw [add_comm (B.mul (Q x) (P y)), h x y, add_comm]
theorem isCompatibleNijenhuis_comm (B : BiHomAlgebra R L) (P Q : L →ₗ[R] L) :
    B.IsCompatibleNijenhuis P Q ↔ B.IsCompatibleNijenhuis Q P :=
  ⟨IsCompatibleNijenhuis.symm, IsCompatibleNijenhuis.symm⟩
theorem isCompatibleNijenhuis_zero_left (B : BiHomAlgebra R L) (Q : L →ₗ[R] L) :
    B.IsCompatibleNijenhuis 0 Q := by dsimp only [IsCompatibleNijenhuis]; intro _ _; simp
theorem isCompatibleNijenhuis_zero_right (B : BiHomAlgebra R L) (P : L →ₗ[R] L) :
    B.IsCompatibleNijenhuis P 0 := by dsimp only [IsCompatibleNijenhuis]; intro _ _; simp
theorem isCompatibleNijenhuis_id_left (B : BiHomAlgebra R L) (Q : L →ₗ[R] L) :
    B.IsCompatibleNijenhuis LinearMap.id Q := by
  intro x y; simp only [LinearMap.id_apply, map_add, map_sub]; abel
theorem isCompatibleNijenhuis_id_right (B : BiHomAlgebra R L) (P : L →ₗ[R] L) :
    B.IsCompatibleNijenhuis P LinearMap.id := (B.isCompatibleNijenhuis_id_left P).symm

theorem IsCompatibleNijenhuis.add_left {B : BiHomAlgebra R L} {P₁ P₂ Q : L →ₗ[R] L}
    (h₁ : B.IsCompatibleNijenhuis P₁ Q) (h₂ : B.IsCompatibleNijenhuis P₂ Q) :
    B.IsCompatibleNijenhuis (P₁ + P₂) Q := by
  intro x y; have e₁ := h₁ x y; have e₂ := h₂ x y
  simp only [LinearMap.add_apply, map_add, map_sub] at e₁ e₂ ⊢
  calc (B.mul (P₁ x) (Q y) + B.mul (P₂ x) (Q y)) +
        (B.mul (Q x) (P₁ y) + B.mul (Q x) (P₂ y))
      = (B.mul (P₁ x) (Q y) + B.mul (Q x) (P₁ y)) +
          (B.mul (P₂ x) (Q y) + B.mul (Q x) (P₂ y)) := by abel
    _ = _ := by rw [e₁, e₂]; abel

theorem IsCompatibleNijenhuis.add_right {B : BiHomAlgebra R L} {P Q₁ Q₂ : L →ₗ[R] L}
    (h₁ : B.IsCompatibleNijenhuis P Q₁) (h₂ : B.IsCompatibleNijenhuis P Q₂) :
    B.IsCompatibleNijenhuis P (Q₁ + Q₂) := (h₁.symm.add_left h₂.symm).symm

theorem IsCompatibleNijenhuis.smul_left {B : BiHomAlgebra R L} {P Q : L →ₗ[R] L}
    (h : B.IsCompatibleNijenhuis P Q) (c : R) : B.IsCompatibleNijenhuis (c • P) Q := by
  intro x y
  calc B.mul ((c • P) x) (Q y) + B.mul (Q x) ((c • P) y)
      = c • (B.mul (P x) (Q y) + B.mul (Q x) (P y)) := by
          simp only [LinearMap.smul_apply, map_smul, smul_add]
    _ = (c • P) (B.mul (Q x) y + B.mul x (Q y) - Q (B.mul x y)) +
          Q (B.mul ((c • P) x) y + B.mul x ((c • P) y) - (c • P) (B.mul x y)) := by
          rw [h x y, smul_add]
          simp only [LinearMap.smul_apply, map_smul, map_add, map_sub, smul_add, smul_sub]

theorem IsCompatibleNijenhuis.smul_right {B : BiHomAlgebra R L} {P Q : L →ₗ[R] L}
    (h : B.IsCompatibleNijenhuis P Q) (c : R) : B.IsCompatibleNijenhuis P (c • Q) :=
  (h.symm.smul_left c).symm

/-- For two Nijenhuis operators `P` and `Q` on `B`, `P + Q` is Nijenhuis iff `P, Q` are
compatible on `B`. -/
theorem isNijenhuis_add_iff_compatible {B : BiHomAlgebra R L} {P Q : L →ₗ[R] L}
    (hP : B.IsNijenhuis P) (hQ : B.IsNijenhuis Q) :
    B.IsNijenhuis (P + Q) ↔ B.IsCompatibleNijenhuis P Q := by
  refine ⟨fun hPQ x y ↦ ?_, fun hcomp ↦ ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩⟩
  · have h := hPQ.nijenhuis_eq x y; have eP := hP.nijenhuis_eq x y; have eQ := hQ.nijenhuis_eq x y
    simp only [LinearMap.add_apply, map_add, map_sub] at h eP eQ ⊢
    have h' :
        B.mul (P x) (P y) + (B.mul (P x) (Q y) + B.mul (Q x) (P y)) +
            B.mul (Q x) (Q y) =
          B.mul (P x) (P y) +
            (P (B.mul (Q x) y + B.mul x (Q y) - Q (B.mul x y)) +
              Q (B.mul (P x) y + B.mul x (P y) - P (B.mul x y))) +
            B.mul (Q x) (Q y) := by
      calc _ = (B.mul (P x) (P y) + B.mul (Q x) (P y)) +
              (B.mul (P x) (Q y) + B.mul (Q x) (Q y)) := by abel
        _ = _ := by rw [h, eP, eQ]; simp only [map_add, map_sub]; abel
    have h'' := add_left_cancel (add_right_cancel h')
    simp only [map_add, map_sub] at h''; exact h''
  · simp only [LinearMap.add_apply, hP.map_leftTwist, hQ.map_leftTwist, map_add]
  · simp only [LinearMap.add_apply, hP.map_rightTwist, hQ.map_rightTwist, map_add]
  · have eP := hP.nijenhuis_eq x y; have eQ := hQ.nijenhuis_eq x y; have ec := hcomp x y
    simp only [LinearMap.add_apply, map_add, map_sub] at eP eQ ec ⊢
    calc _ = B.mul (P x) (P y) + (B.mul (P x) (Q y) + B.mul (Q x) (P y)) +
            B.mul (Q x) (Q y) := by abel
      _ = _ := by rw [eP, ec, eQ]; abel

/-- Shifting an endomorphism `N` by `c • LinearMap.id` preserves and reflects `IsNijenhuis`. -/
theorem isNijenhuis_add_smul_id_iff (B : BiHomAlgebra R L) (N : L →ₗ[R] L) (c : R) :
    B.IsNijenhuis (N + c • LinearMap.id) ↔ B.IsNijenhuis N := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsum := (isNijenhuis_add_iff_compatible h (B.isNijenhuis_smul_id (-c))).mpr
      ((B.isCompatibleNijenhuis_id_right (N + c • LinearMap.id)).smul_right (-c))
    have heq : N + c • (LinearMap.id : L →ₗ[R] L) + (-c) • LinearMap.id = N := by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    rwa [heq] at hsum
  · exact (isNijenhuis_add_iff_compatible h (B.isNijenhuis_smul_id c)).mpr
      ((B.isCompatibleNijenhuis_id_right N).smul_right c)

/-- Complementary reflection `LinearMap.id - N` preserves and reflects `IsNijenhuis`. -/
theorem isNijenhuis_id_sub_iff (B : BiHomAlgebra R L) (N : L →ₗ[R] L) :
    B.IsNijenhuis (LinearMap.id - N) ↔ B.IsNijenhuis N := by
  have heq : (LinearMap.id : L →ₗ[R] L) - N = -N + (1 : R) • LinearMap.id := by
    rw [one_smul, sub_eq_neg_add]
  rw [heq, B.isNijenhuis_add_smul_id_iff, B.isNijenhuis_neg_iff]

private lemma isNijenhuis_symm_of_linearEquiv {B : BiHomAlgebra R L} (e : L ≃ₗ[R] L)
    (he : B.IsNijenhuis e.toLinearMap) : B.IsNijenhuis e.symm.toLinearMap := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
  · apply e.injective; have hL := he.map_leftTwist (e.symm x)
    simp only [LinearEquiv.coe_toLinearMap, e.apply_symm_apply] at hL ⊢; exact hL.symm
  · apply e.injective; have hR := he.map_rightTwist (e.symm x)
    simp only [LinearEquiv.coe_toLinearMap, e.apply_symm_apply] at hR ⊢; exact hR.symm
  · apply e.injective; apply e.injective
    have h := he.nijenhuis_eq (e.symm x) (e.symm y)
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h ⊢
    rw [map_sub, map_add] at h; rw [map_sub, map_add, LinearEquiv.apply_symm_apply]
    calc e (e (B.mul (e.symm x) (e.symm y)))
        = e (B.mul x (e.symm y)) + e (B.mul (e.symm x) y) -
            (e (B.mul x (e.symm y)) + e (B.mul (e.symm x) y) -
              e (e (B.mul (e.symm x) (e.symm y)))) := by abel
      _ = e (B.mul (e.symm x) y) + e (B.mul x (e.symm y)) - B.mul x y := by
            rw [← h]; abel

/-- An `R`-linear automorphism `e : L ≃ₗ[R] L` is Nijenhuis on `B` iff `e.symm` is. -/
theorem isNijenhuis_linearEquiv_symm_iff (B : BiHomAlgebra R L) (e : L ≃ₗ[R] L) :
    B.IsNijenhuis e.symm.toLinearMap ↔ B.IsNijenhuis e.toLinearMap :=
  ⟨isNijenhuis_symm_of_linearEquiv e.symm, isNijenhuis_symm_of_linearEquiv e⟩

/-- Basis verification criterion for `BiHomAlgebra.IsNijenhuis`: it suffices to check twist
equivariance and the Nijenhuis identity on the basis vectors of `b : Module.Basis ι R L`. -/
theorem isNijenhuis_basis_iff {ι : Type*} (B : BiHomAlgebra R L) (N : L →ₗ[R] L)
    (b : Module.Basis ι R L) :
    B.IsNijenhuis N ↔
      (∀ i : ι, N (B.leftTwist (b i)) = B.leftTwist (N (b i))) ∧
      (∀ i : ι, N (B.rightTwist (b i)) = B.rightTwist (N (b i))) ∧
      (∀ i j : ι,
        B.mul (N (b i)) (N (b j)) =
          N (B.mul (N (b i)) (b j) + B.mul (b i) (N (b j)) -
            N (B.mul (b i) (b j)))) := by
  refine ⟨fun h ↦ ⟨fun i ↦ h.map_leftTwist (b i), fun i ↦ h.map_rightTwist (b i),
    fun i j ↦ h.nijenhuis_eq (b i) (b j)⟩, fun ⟨hL, hR, hN⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · have hcomp : N ∘ₗ B.leftTwist = B.leftTwist ∘ₗ N :=
      b.ext fun i ↦ by simpa only [LinearMap.comp_apply] using hL i
    exact fun x ↦ DFunLike.congr_fun hcomp x
  · have hcomp : N ∘ₗ B.rightTwist = B.rightTwist ∘ₗ N :=
      b.ext fun i ↦ by simpa only [LinearMap.comp_apply] using hR i
    exact fun x ↦ DFunLike.congr_fun hcomp x
  · let Lhs : L →ₗ[R] (L →ₗ[R] L) :=
      { toFun := fun u ↦ (B.mul (N u)).comp N
        map_add' := fun u₁ u₂ ↦ by ext v; simp only [LinearMap.comp_apply, map_add,
          LinearMap.add_apply]
        map_smul' := fun c u ↦ by ext v; simp only [LinearMap.comp_apply, map_smul,
          LinearMap.smul_apply, RingHom.id_apply] }
    let Rhs : L →ₗ[R] (L →ₗ[R] L) :=
      { toFun := fun u ↦ N.comp ((B.mul (N u)) + (B.mul u).comp N - N.comp (B.mul u))
        map_add' := fun u₁ u₂ ↦ by
          ext v; simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
            map_add, map_sub]; abel
        map_smul' := fun c u ↦ by
          ext v; simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
            LinearMap.smul_apply, map_smul, map_add, map_sub, RingHom.id_apply, smul_add,
            smul_sub] }
    have hx : ∀ i : ι, Lhs (b i) = Rhs (b i) := fun i ↦ b.ext fun j ↦ by
      simp only [Lhs, Rhs, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        LinearMap.sub_apply, LinearMap.add_apply]
      exact hN i j
    intro x y; exact DFunLike.congr_fun (DFunLike.congr_fun (b.ext hx) x) y

/-- Conjugating a Nijenhuis operator along a BiHom-algebra equivalence preserves `IsNijenhuis`. -/
theorem IsNijenhuis.of_equiv {L₁ : Type v} [AddCommGroup L₁] [Module R L₁]
    {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
    {B₁ : BiHomAlgebra R L₁} {B₂ : BiHomAlgebra R L₂}
    (e : BiHomAlgebraEquiv B₁ B₂) {N : L₁ →ₗ[R] L₁} (hN : B₁.IsNijenhuis N) :
    B₂.IsNijenhuis (e.toLinearEquiv.toLinearMap ∘ₗ N ∘ₗ e.toLinearEquiv.symm.toLinearMap) := by
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    change e (N (e.symm (B₂.leftTwist y))) = B₂.leftTwist (e (N (e.symm y)))
    rw [e.symm.map_leftTwist, hN.map_leftTwist, e.map_leftTwist]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    change e (N (e.symm (B₂.rightTwist y))) = B₂.rightTwist (e (N (e.symm y)))
    rw [e.symm.map_rightTwist, hN.map_rightTwist, e.map_rightTwist]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    change B₂.mul (e (N (e.symm x))) (e (N (e.symm y))) =
      e (N (e.symm (B₂.mul (e (N (e.symm x))) y + B₂.mul x (e (N (e.symm y))) -
        e (N (e.symm (B₂.mul x y))))))
    calc B₂.mul (e (N (e.symm x))) (e (N (e.symm y)))
        = e (B₁.mul (N (e.symm x)) (N (e.symm y))) := (e.map_mul _ _).symm
      _ = e (N (B₁.mul (N (e.symm x)) (e.symm y) + B₁.mul (e.symm x) (N (e.symm y)) -
            N (B₁.mul (e.symm x) (e.symm y)))) := congrArg e (hN.nijenhuis_eq _ _)
      _ = _ := by
            simp only [e.symm.map_sub, e.symm.map_add, e.symm.map_mul, e.symm_apply_apply]

end NijenhuisDef

end BiHomAlgebra

namespace BiHomAlgebraEquiv

variable {R : Type u} [CommRing R]
variable {L₁ : Type v} [AddCommGroup L₁] [Module R L₁]
variable {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
variable {B₁ : BiHomAlgebra R L₁} {B₂ : BiHomAlgebra R L₂}

/-- Conjugation by a BiHom-algebra equivalence `e : B₁ ≃ B₂` preserves and reflects
`BiHomAlgebra.IsNijenhuis`. -/
theorem isNijenhuis_conj_iff (e : BiHomAlgebraEquiv B₁ B₂) {N : L₁ →ₗ[R] L₁} :
    B₂.IsNijenhuis (e.toLinearEquiv.toLinearMap ∘ₗ N ∘ₗ e.toLinearEquiv.symm.toLinearMap) ↔
      B₁.IsNijenhuis N := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_equiv e⟩
  have h' := h.of_equiv e.symm
  have hcomp :
      e.symm.toLinearEquiv.toLinearMap ∘ₗ
          (e.toLinearEquiv.toLinearMap ∘ₗ N ∘ₗ e.toLinearEquiv.symm.toLinearMap) ∘ₗ
          e.symm.toLinearEquiv.symm.toLinearMap = N := by
    ext x; change e.symm (e (N (e.symm (e x)))) = N x; rw [e.symm_apply_apply, e.symm_apply_apply]
  rwa [hcomp] at h'

end BiHomAlgebraEquiv

namespace BiHomAlgebra

/-! ### 2. Deformed Bracket, Nijenhuis Morphism, and Compatible Pencils -/

section DeformedBracket

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

/-- The deformed Nijenhuis bracket `[x, y]_N = [N x, y] + [x, N y] - N[x, y]` of `N` on `B`. -/
def deformedBracket (B : BiHomAlgebra R L) (N : L →ₗ[R] L) : L →ₗ[R] L →ₗ[R] L where
  toFun x :=
    { toFun := fun y ↦ B.mul (N x) y + B.mul x (N y) - N (B.mul x y)
      map_add' := fun y₁ y₂ ↦ by simp only [map_add]; abel
      map_smul' := fun c y ↦ by simp only [map_smul, smul_add, smul_sub, RingHom.id_apply] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; abel
  map_smul' c x := LinearMap.ext fun y ↦ by
    simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_add,
      smul_sub, RingHom.id_apply]

@[simp, grind =] theorem deformedBracket_apply (B : BiHomAlgebra R L) (N : L →ₗ[R] L)
    (x y : L) :
    B.deformedBracket N x y = B.mul (N x) y + B.mul x (N y) - N (B.mul x y) := rfl

@[simp] theorem deformedBracket_zero (B : BiHomAlgebra R L) : B.deformedBracket 0 = 0 := by
  ext x y; simp
@[simp] theorem deformedBracket_id (B : BiHomAlgebra R L) :
    B.deformedBracket LinearMap.id = B.mul := by ext x y; simp
theorem deformedBracket_add (B : BiHomAlgebra R L) (P Q : L →ₗ[R] L) :
    B.deformedBracket (P + Q) = B.deformedBracket P + B.deformedBracket Q := by
  ext x y; simp only [deformedBracket_apply, LinearMap.add_apply, map_add]; abel
theorem deformedBracket_smul (B : BiHomAlgebra R L) (c : R) (N : L →ₗ[R] L) :
    B.deformedBracket (c • N) = c • B.deformedBracket N := by
  ext x y; simp only [deformedBracket_apply, LinearMap.smul_apply, map_smul, smul_add, smul_sub]

/-- A Nijenhuis operator `N` intertwines `deformedBracket` with `B.mul`:
`N([x, y]_N) = [N x, N y]`. -/
theorem IsNijenhuis.map_deformedBracket {B : BiHomAlgebra R L} {N : L →ₗ[R] L}
    (hN : B.IsNijenhuis N) (x y : L) :
    N (B.deformedBracket N x y) = B.mul (N x) (N y) := (hN.nijenhuis_eq x y).symm

/-- The *deformed BiHom-algebra* `B.deformedAlgebra N` keeping the twists of `B` and replacing
the bracket by `B.deformedBracket N`. -/
def deformedAlgebra (B : BiHomAlgebra R L) (N : L →ₗ[R] L) : BiHomAlgebra R L where
  toBiHomModule := B.toBiHomModule
  mul := B.deformedBracket N

theorem deformedAlgebra_def (B : BiHomAlgebra R L) (N : L →ₗ[R] L) :
    B.deformedAlgebra N = ⟨B.toBiHomModule, B.deformedBracket N⟩ := rfl
@[simp, grind =] theorem deformedAlgebra_leftTwist (B : BiHomAlgebra R L) (N : L →ₗ[R] L)
    (x : L) : (B.deformedAlgebra N).leftTwist x = B.leftTwist x := rfl
@[simp, grind =] theorem deformedAlgebra_rightTwist (B : BiHomAlgebra R L) (N : L →ₗ[R] L)
    (x : L) : (B.deformedAlgebra N).rightTwist x = B.rightTwist x := rfl
@[simp, grind =] theorem deformedAlgebra_mul (B : BiHomAlgebra R L) (N : L →ₗ[R] L)
    (x y : L) : (B.deformedAlgebra N).mul x y = B.deformedBracket N x y := rfl
@[simp] theorem deformedAlgebra_id (B : BiHomAlgebra R L) :
    B.deformedAlgebra LinearMap.id = B := by ext <;> simp

theorem isRegular_deformedAlgebra (B : BiHomAlgebra R L) (N : L →ₗ[R] L) [hReg : B.IsRegular]
    (hN : B.IsNijenhuis N) : (B.deformedAlgebra N).IsRegular where
  map_mul_left x y := by
    simp only [deformedAlgebra_leftTwist, deformedAlgebra_mul, deformedBracket_apply,
      map_sub, map_add, IsMultiplicative.leftTwist_mul, hN.map_leftTwist]
    rw [← hN.map_leftTwist (B.mul x y), IsMultiplicative.leftTwist_mul]
  map_mul_right x y := by
    simp only [deformedAlgebra_rightTwist, deformedAlgebra_mul, deformedBracket_apply,
      map_sub, map_add, IsMultiplicative.rightTwist_mul, hN.map_rightTwist]
    rw [← hN.map_rightTwist (B.mul x y), IsMultiplicative.rightTwist_mul]
  bijective_leftTwist := hReg.bijective_leftTwist
  bijective_rightTwist := hReg.bijective_rightTwist

/-- When `N` is a Nijenhuis operator on `B`, `N` itself is a BiHom-algebra morphism
`B.deformedAlgebra N → B`. -/
def nijenhuisHom (B : BiHomAlgebra R L) (N : L →ₗ[R] L) (hN : B.IsNijenhuis N) :
    BiHomAlgebraHom (B.deformedAlgebra N) B where
  toLinearMap := N
  map_leftTwist' := hN.map_leftTwist
  map_rightTwist' := hN.map_rightTwist
  map_mul' := hN.map_deformedBracket

@[simp, grind =] theorem nijenhuisHom_apply (B : BiHomAlgebra R L) (N : L →ₗ[R] L)
    (hN : B.IsNijenhuis N) (x : L) : B.nijenhuisHom N hN x = N x := rfl

private lemma deformedBracket_nested_expansion {B : BiHomAlgebra R L} {N : L →ₗ[R] L}
    (hN : B.IsNijenhuis N) (u v w : L) :
    B.deformedBracket N u (B.deformedBracket N v w) =
      (B.mul (N u) (B.mul (N v) w) + B.mul (N u) (B.mul v (N w)) +
          B.mul u (B.mul (N v) (N w))) -
        N (B.mul (N u) (B.mul v w) + B.mul u (B.mul (N v) w) +
          B.mul u (B.mul v (N w))) +
        N (N (B.mul u (B.mul v w))) := by
  have h1 := hN.nijenhuis_eq v w; have h2 := hN.nijenhuis_eq u (B.mul v w)
  simp only [deformedBracket_apply]; rw [← h1]; simp only [map_add, map_sub]
  rw [h2, map_sub, map_add]; abel

/-- **Characteristic-free Nijenhuis deformation theorem**: if `B` is a multiplicative BiHom-Lie
algebra over any commutative ring `R` and `N` is a Nijenhuis operator on `B`, then
`B.deformedAlgebra N` is again a multiplicative BiHom-Lie algebra. -/
theorem IsNijenhuis.isBiHomLieAlgebra_deformedAlgebra {B : BiHomAlgebra R L}
    [B.IsBiHomLieAlgebra] {N : L →ₗ[R] L} (hN : B.IsNijenhuis N) :
    (B.deformedAlgebra N).IsBiHomLieAlgebra where
  map_mul_left x y := by
    simp only [deformedAlgebra_leftTwist, deformedAlgebra_mul, deformedBracket_apply,
      map_sub, map_add, IsMultiplicative.leftTwist_mul, hN.map_leftTwist]
    rw [← hN.map_leftTwist (B.mul x y), IsMultiplicative.leftTwist_mul]
  map_mul_right x y := by
    simp only [deformedAlgebra_rightTwist, deformedAlgebra_mul, deformedBracket_apply,
      map_sub, map_add, IsMultiplicative.rightTwist_mul, hN.map_rightTwist]
    rw [← hN.map_rightTwist (B.mul x y), IsMultiplicative.rightTwist_mul]
  bihom_skew x y := by
    simp only [deformedAlgebra_rightTwist, deformedAlgebra_leftTwist, deformedAlgebra_mul,
      deformedBracket_apply]
    rw [hN.map_rightTwist, hN.map_leftTwist, hN.map_rightTwist, hN.map_leftTwist,
      B.mul_rightTwist_leftTwist (N x) y, B.mul_rightTwist_leftTwist x (N y),
      B.mul_rightTwist_leftTwist x y, map_neg]
    abel
  bihom_jacobi x y z := by
    simp only [jacobi_def, deformedAlgebra_rightTwist, deformedAlgebra_leftTwist,
      deformedAlgebra_mul]
    rw [deformedBracket_nested_expansion hN, deformedBracket_nested_expansion hN,
      deformedBracket_nested_expansion hN]
    simp only [hN.map_rightTwist, hN.map_leftTwist]
    have hj :
        (B.jacobi (N x) (N y) z + B.jacobi (N x) y (N z) + B.jacobi x (N y) (N z)) -
          N (B.jacobi (N x) y z + B.jacobi x (N y) z + B.jacobi x y (N z)) +
          N (N (B.jacobi x y z)) = 0 := by
      simp only [B.jacobi_eq_zero, add_zero, map_zero, sub_self]
    rw [← hj]; simp only [jacobi_def, map_add]; abel

/-- Canonical conversion from `B.IsNijenhuis N` on a multiplicative BiHom-Lie algebra `B` to
`BiHomLieAlgebra.NijenhuisOperator B.toBiHomLieAlgebra`. -/
def IsNijenhuis.toNijenhuisOperator {B : BiHomAlgebra R L} [B.IsBiHomLieAlgebra]
    {N : L →ₗ[R] L} (hN : B.IsNijenhuis N) :
    BiHomLieAlgebra.NijenhuisOperator B.toBiHomLieAlgebra where
  toLinearMap := N
  comm_leftTwist' := hN.map_leftTwist
  comm_rightTwist' := hN.map_rightTwist
  nijenhuis' := hN.nijenhuis_eq

end DeformedBracket

section CompatiblePencils

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

/-- Linear pencil `c₁ • B₁ + c₂ • B₂` keeping `B₁.toBiHomModule` and taking bracket
`c₁ • B₁.mul + c₂ • B₂.mul`. -/
def pencil (B₁ B₂ : BiHomAlgebra R L) (c₁ c₂ : R) : BiHomAlgebra R L where
  toBiHomModule := B₁.toBiHomModule
  mul := c₁ • B₁.mul + c₂ • B₂.mul

@[simp, grind =] theorem pencil_leftTwist (B₁ B₂ : BiHomAlgebra R L) (c₁ c₂ : R) (x : L) :
    (B₁.pencil B₂ c₁ c₂).leftTwist x = B₁.leftTwist x := rfl
@[simp, grind =] theorem pencil_rightTwist (B₁ B₂ : BiHomAlgebra R L) (c₁ c₂ : R) (x : L) :
    (B₁.pencil B₂ c₁ c₂).rightTwist x = B₁.rightTwist x := rfl
@[simp, grind =] theorem pencil_mul (B₁ B₂ : BiHomAlgebra R L) (c₁ c₂ : R) (x y : L) :
    (B₁.pencil B₂ c₁ c₂).mul x y = c₁ • B₁.mul x y + c₂ • B₂.mul x y := rfl

/-- The mixed BiHom-Jacobi expression of `B₁` and `B₂` (with `B₁`'s twists). -/
def mixedJacobi (B₁ B₂ : BiHomAlgebra R L) (x y z : L) : L :=
  (B₁.mul (B₁.rightTwist (B₁.rightTwist x)) (B₂.mul (B₁.rightTwist y) (B₁.leftTwist z)) +
    B₂.mul (B₁.rightTwist (B₁.rightTwist x))
      (B₁.mul (B₁.rightTwist y) (B₁.leftTwist z))) +
  (B₁.mul (B₁.rightTwist (B₁.rightTwist y)) (B₂.mul (B₁.rightTwist z) (B₁.leftTwist x)) +
    B₂.mul (B₁.rightTwist (B₁.rightTwist y))
      (B₁.mul (B₁.rightTwist z) (B₁.leftTwist x))) +
  (B₁.mul (B₁.rightTwist (B₁.rightTwist z)) (B₂.mul (B₁.rightTwist x) (B₁.leftTwist y)) +
    B₂.mul (B₁.rightTwist (B₁.rightTwist z))
      (B₁.mul (B₁.rightTwist x) (B₁.leftTwist y)))

theorem mixedJacobi_def (B₁ B₂ : BiHomAlgebra R L) (x y z : L) :
    B₁.mixedJacobi B₂ x y z =
      (B₁.mul (B₁.rightTwist (B₁.rightTwist x))
          (B₂.mul (B₁.rightTwist y) (B₁.leftTwist z)) +
        B₂.mul (B₁.rightTwist (B₁.rightTwist x))
          (B₁.mul (B₁.rightTwist y) (B₁.leftTwist z))) +
      (B₁.mul (B₁.rightTwist (B₁.rightTwist y))
          (B₂.mul (B₁.rightTwist z) (B₁.leftTwist x)) +
        B₂.mul (B₁.rightTwist (B₁.rightTwist y))
          (B₁.mul (B₁.rightTwist z) (B₁.leftTwist x))) +
      (B₁.mul (B₁.rightTwist (B₁.rightTwist z))
          (B₂.mul (B₁.rightTwist x) (B₁.leftTwist y)) +
        B₂.mul (B₁.rightTwist (B₁.rightTwist z))
          (B₁.mul (B₁.rightTwist x) (B₁.leftTwist y))) := rfl

private lemma pencil_jacobi_term (B₁ B₂ : BiHomAlgebra R L) (c₁ c₂ : R) (u v w : L) :
    (B₁.pencil B₂ c₁ c₂).mul u ((B₁.pencil B₂ c₁ c₂).mul v w) =
      (c₁ * c₁) • B₁.mul u (B₁.mul v w) +
      (c₁ * c₂) • (B₁.mul u (B₂.mul v w) + B₂.mul u (B₁.mul v w)) +
      (c₂ * c₂) • B₂.mul u (B₂.mul v w) := by
  simp only [pencil_mul, map_add, map_smul, smul_add, mul_smul]
  rw [smul_comm c₂ c₁ (B₁.mul u (B₂.mul v w))]; abel

/-- Quadratic expansion of `jacobi` on a pencil `B₁.pencil B₂ c₁ c₂`. -/
theorem pencil_jacobi (B₁ B₂ : BiHomAlgebra R L) (htwist : B₁.toBiHomModule = B₂.toBiHomModule)
    (c₁ c₂ : R) (x y z : L) :
    (B₁.pencil B₂ c₁ c₂).jacobi x y z =
      (c₁ * c₁) • B₁.jacobi x y z + (c₁ * c₂) • B₁.mixedJacobi B₂ x y z +
        (c₂ * c₂) • B₂.jacobi x y z := by
  have hL : B₂.leftTwist = B₁.leftTwist := congrArg BiHomModule.leftTwist htwist.symm
  have hR : B₂.rightTwist = B₁.rightTwist := congrArg BiHomModule.rightTwist htwist.symm
  simp only [jacobi_def, mixedJacobi, pencil_leftTwist, pencil_rightTwist, hL, hR]
  rw [pencil_jacobi_term, pencil_jacobi_term, pencil_jacobi_term]; simp only [smul_add]; abel

/-- Compatible multiplicative BiHom-Lie algebras (`mixedJacobi = 0`) generate BiHom-Lie pencils. -/
theorem IsBiHomLieAlgebra.pencil_of_mixedJacobi (B₁ B₂ : BiHomAlgebra R L)
    [B₁.IsBiHomLieAlgebra] [B₂.IsBiHomLieAlgebra]
    (htwist : B₁.toBiHomModule = B₂.toBiHomModule)
    (hmix : ∀ x y z : L, B₁.mixedJacobi B₂ x y z = 0) (c₁ c₂ : R) :
    (B₁.pencil B₂ c₁ c₂).IsBiHomLieAlgebra := by
  have hL : B₂.leftTwist = B₁.leftTwist := congrArg BiHomModule.leftTwist htwist.symm
  have hR : B₂.rightTwist = B₁.rightTwist := congrArg BiHomModule.rightTwist htwist.symm
  refine
    { map_mul_left := fun x y ↦ ?_
      map_mul_right := fun x y ↦ ?_
      bihom_skew := fun x y ↦ ?_
      bihom_jacobi := fun x y z ↦ ?_ }
  · simp only [pencil_leftTwist, pencil_mul, map_add, map_smul, IsMultiplicative.leftTwist_mul]
    have hb2 := IsMultiplicative.leftTwist_mul (H := B₂) x y; rw [hL] at hb2; rw [hb2]
  · simp only [pencil_rightTwist, pencil_mul, map_add, map_smul, IsMultiplicative.rightTwist_mul]
    have hb2 := IsMultiplicative.rightTwist_mul (H := B₂) x y; rw [hR] at hb2; rw [hb2]
  · simp only [pencil_rightTwist, pencil_leftTwist, pencil_mul]
    have hb2 := B₂.mul_rightTwist_leftTwist x y; rw [hL, hR] at hb2
    rw [B₁.mul_rightTwist_leftTwist, hb2, smul_neg, smul_neg, neg_add]
  · rw [B₁.pencil_jacobi B₂ htwist, B₁.jacobi_eq_zero, B₂.jacobi_eq_zero, hmix,
      smul_zero, smul_zero, smul_zero, add_zero, add_zero]

/-- Two BiHom-Lie algebras sharing twists are compatible iff `B₁.mixedJacobi B₂ = 0`. -/
theorem isBiHomLieAlgebra_pencil_iff (B₁ B₂ : BiHomAlgebra R L)
    [B₁.IsBiHomLieAlgebra] [B₂.IsBiHomLieAlgebra]
    (htwist : B₁.toBiHomModule = B₂.toBiHomModule) :
    (∀ c₁ c₂ : R, (B₁.pencil B₂ c₁ c₂).IsBiHomLieAlgebra) ↔
      ∀ x y z : L, B₁.mixedJacobi B₂ x y z = 0 := by
  refine ⟨fun h x y z ↦ ?_, fun hmix c₁ c₂ ↦
    IsBiHomLieAlgebra.pencil_of_mixedJacobi B₁ B₂ htwist hmix c₁ c₂⟩
  have hj := (h 1 1).bihom_jacobi x y z
  rw [B₁.pencil_jacobi B₂ htwist, B₁.jacobi_eq_zero, B₂.jacobi_eq_zero] at hj
  simpa using hj

/-- The deformed BiHom-Lie pencil `c₁ • B.mul + c₂ • B.deformedBracket N`. -/
def deformedPencil (B : BiHomAlgebra R L) (N : L →ₗ[R] L) (c₁ c₂ : R) : BiHomAlgebra R L :=
  B.pencil (B.deformedAlgebra N) c₁ c₂

@[simp, grind =] theorem deformedPencil_leftTwist (B : BiHomAlgebra R L) (N : L →ₗ[R] L)
    (c₁ c₂ : R) (x : L) : (B.deformedPencil N c₁ c₂).leftTwist x = B.leftTwist x := rfl
@[simp, grind =] theorem deformedPencil_rightTwist (B : BiHomAlgebra R L) (N : L →ₗ[R] L)
    (c₁ c₂ : R) (x : L) : (B.deformedPencil N c₁ c₂).rightTwist x = B.rightTwist x := rfl
@[simp, grind =] theorem deformedPencil_mul (B : BiHomAlgebra R L) (N : L →ₗ[R] L)
    (c₁ c₂ : R) (x y : L) :
    (B.deformedPencil N c₁ c₂).mul x y = c₁ • B.mul x y + c₂ • B.deformedBracket N x y :=
  rfl

/-- `B.deformedPencil N c₁ c₂` equals `B.deformedAlgebra (c₂ • N + c₁ • LinearMap.id)`. -/
theorem deformedPencil_eq_deformedAlgebra (B : BiHomAlgebra R L) (N : L →ₗ[R] L) (c₁ c₂ : R) :
    B.deformedPencil N c₁ c₂ = B.deformedAlgebra (c₂ • N + c₁ • LinearMap.id) := by
  ext <;> simp [deformedPencil, pencil, deformedAlgebra, deformedBracket_add,
    deformedBracket_smul, add_comm]

/-- If `B` is BiHom-Lie and `N` is Nijenhuis, every `B.deformedPencil N c₁ c₂` is BiHom-Lie. -/
theorem IsNijenhuis.isBiHomLieAlgebra_deformedPencil {B : BiHomAlgebra R L}
    [B.IsBiHomLieAlgebra] {N : L →ₗ[R] L} (hN : B.IsNijenhuis N) (c₁ c₂ : R) :
    (B.deformedPencil N c₁ c₂).IsBiHomLieAlgebra := by
  rw [deformedPencil_eq_deformedAlgebra]
  exact ((B.isNijenhuis_add_smul_id_iff (c₂ • N) c₁).mpr
    (hN.smul c₂)).isBiHomLieAlgebra_deformedAlgebra

/-- A Nijenhuis operator `N` yields `B.mixedJacobi (B.deformedAlgebra N) = 0`. -/
theorem IsNijenhuis.mixedJacobi_deformedAlgebra {B : BiHomAlgebra R L}
    [B.IsBiHomLieAlgebra] {N : L →ₗ[R] L} (hN : B.IsNijenhuis N) (x y z : L) :
    B.mixedJacobi (B.deformedAlgebra N) x y z = 0 := by
  have _ : (B.deformedAlgebra N).IsBiHomLieAlgebra := hN.isBiHomLieAlgebra_deformedAlgebra
  exact (isBiHomLieAlgebra_pencil_iff B (B.deformedAlgebra N) rfl).mp
    (fun c₁ c₂ ↦ hN.isBiHomLieAlgebra_deformedPencil c₁ c₂) x y z

end CompatiblePencils

/-! ### 3. Powers, Iterated Deformations, and Polynomial Hierarchy -/

section PolynomialHierarchy

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

private lemma pow_succ_apply_left (N : L →ₗ[R] L) (k : ℕ) (x : L) :
    (N ^ (k + 1)) x = N ((N ^ k) x) := by rw [pow_succ', mul_apply_eq_comp]
private lemma pow_succ_apply_right (N : L →ₗ[R] L) (k : ℕ) (x : L) :
    (N ^ (k + 1)) x = (N ^ k) (N x) := by rw [pow_succ, mul_apply_eq_comp]
private lemma pow_apply_comm (N : L →ₗ[R] L) (k : ℕ) (x : L) :
    (N ^ k) (N x) = N ((N ^ k) x) :=
  (pow_succ_apply_right N k x).symm.trans (pow_succ_apply_left N k x)
private lemma pow_add_apply (N : L →ₗ[R] L) (i j : ℕ) (x : L) :
    (N ^ (i + j)) x = (N ^ i) ((N ^ j) x) := by rw [pow_add, mul_apply_eq_comp]

private lemma bracket_one_pow {B : BiHomAlgebra R L} {N : L →ₗ[R] L} (hN : B.IsNijenhuis N) :
    ∀ j : ℕ, ∀ x y : L,
      B.mul (N x) ((N ^ j) y) =
        (N ^ j) (B.mul (N x) y) + N (B.mul x ((N ^ j) y)) -
          (N ^ (j + 1)) (B.mul x y)
  | 0, x, y => by
    simp only [pow_zero, Module.End.one_eq_id, LinearMap.id_apply, zero_add, pow_one,
      add_sub_cancel_right]
  | j + 1, x, y => by
    have ih := bracket_one_pow hN j x y
    rw [pow_succ_apply_left N j y, hN.nijenhuis_eq x ((N ^ j) y), ih]
    simp only [map_sub, map_add, pow_succ_apply_left]; abel

/-- **Bilateral Nijenhuis hierarchy identity**: for any Nijenhuis operator `N` on `B` and all
$i, j \in \mathbb{N}$, `[N^i x, N^j y] = N^j [N^i x, y] + N^i [x, N^j y] - N^{i+j} [x, y]`. -/
theorem IsNijenhuis.bracket_pow_pow {B : BiHomAlgebra R L} {N : L →ₗ[R] L}
    (hN : B.IsNijenhuis N) :
    ∀ i j : ℕ, ∀ x y : L,
      B.mul ((N ^ i) x) ((N ^ j) y) =
        (N ^ j) (B.mul ((N ^ i) x) y) + (N ^ i) (B.mul x ((N ^ j) y)) -
          (N ^ (i + j)) (B.mul x y)
  | 0, j, x, y => by
    simp only [pow_zero, Module.End.one_eq_id, LinearMap.id_apply, zero_add, add_sub_cancel_left]
  | i + 1, j, x, y => by
    have ih := IsNijenhuis.bracket_pow_pow hN i j x y
    have h1 := bracket_one_pow hN j ((N ^ i) x) y
    rw [pow_succ_apply_left N i x, h1, ih, show i + 1 + j = i + j + 1 by omega]
    simp only [map_sub, map_add, pow_succ_apply_left]; abel

private lemma isNijenhuis_pow_leftTwist {B : BiHomAlgebra R L} {N : L →ₗ[R] L}
    (hN : B.IsNijenhuis N) : ∀ k : ℕ, ∀ x : L, (N ^ k) (B.leftTwist x) = B.leftTwist ((N ^ k) x)
  | 0, _ => rfl
  | k + 1, x => by
    rw [pow_succ_apply_left, pow_succ_apply_left, isNijenhuis_pow_leftTwist hN k x,
      hN.map_leftTwist]
private lemma isNijenhuis_pow_rightTwist {B : BiHomAlgebra R L} {N : L →ₗ[R] L}
    (hN : B.IsNijenhuis N) : ∀ k : ℕ, ∀ x : L, (N ^ k) (B.rightTwist x) = B.rightTwist ((N ^ k) x)
  | 0, _ => rfl
  | k + 1, x => by
    rw [pow_succ_apply_left, pow_succ_apply_left, isNijenhuis_pow_rightTwist hN k x,
      hN.map_rightTwist]

/-- Every natural power `N ^ k` of a Nijenhuis operator `N` on `B` is again Nijenhuis. -/
theorem IsNijenhuis.pow {B : BiHomAlgebra R L} {N : L →ₗ[R] L} (hN : B.IsNijenhuis N)
    (k : ℕ) : B.IsNijenhuis (N ^ k) := by
  refine ⟨isNijenhuis_pow_leftTwist hN k, isNijenhuis_pow_rightTwist hN k, fun x y ↦ ?_⟩
  rw [hN.bracket_pow_pow k k x y, map_sub, map_add, ← pow_add_apply N k k, ← two_mul]

/-- Any two powers `N ^ i` and `N ^ j` of a Nijenhuis operator `N` form a compatible pair. -/
theorem IsNijenhuis.isCompatibleNijenhuis_pow {B : BiHomAlgebra R L} {N : L →ₗ[R] L}
    (hN : B.IsNijenhuis N) (i j : ℕ) : B.IsCompatibleNijenhuis (N ^ i) (N ^ j) := by
  intro x y
  rw [hN.bracket_pow_pow i j x y, hN.bracket_pow_pow j i x y, map_sub, map_add, map_sub, map_add,
    ← pow_add_apply N i j, ← pow_add_apply N j i, add_comm j i]
  abel

/-- Any two finite `R`-linear combinations of powers of `N` form a compatible Nijenhuis pair. -/
theorem IsNijenhuis.isCompatibleNijenhuis_sum_smul_pow {ι κ : Type*} {B : BiHomAlgebra R L}
    {N : L →ₗ[R] L} (hN : B.IsNijenhuis N) (s : Finset ι) (c : ι → R) (e : ι → ℕ)
    (t : Finset κ) (d : κ → R) (f : κ → ℕ) :
    B.IsCompatibleNijenhuis (∑ i ∈ s, c i • N ^ e i) (∑ j ∈ t, d j • N ^ f j) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact B.isCompatibleNijenhuis_zero_left _
  | insert i₀ s hi₀ ihs =>
    rw [Finset.sum_insert hi₀]; refine IsCompatibleNijenhuis.add_left ?_ ihs; clear hi₀ ihs
    induction t using Finset.induction with
    | empty => rw [Finset.sum_empty]; exact B.isCompatibleNijenhuis_zero_right _
    | insert j₀ t hj₀ iht =>
      rw [Finset.sum_insert hj₀]
      exact (((hN.isCompatibleNijenhuis_pow (e i₀) (f j₀)).smul_left (c i₀)).smul_right
        (d j₀)).add_right iht

/-- Every finite `R`-linear combination of powers of a Nijenhuis operator `N` is Nijenhuis. -/
theorem IsNijenhuis.sum_smul_pow {ι : Type*} {B : BiHomAlgebra R L} {N : L →ₗ[R] L}
    (hN : B.IsNijenhuis N) (s : Finset ι) (c : ι → R) (e : ι → ℕ) :
    B.IsNijenhuis (∑ i ∈ s, c i • N ^ e i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact B.isNijenhuis_zero
  | insert i₀ s hi₀ ihs =>
    rw [Finset.sum_insert hi₀]
    have hterm : B.IsNijenhuis (c i₀ • N ^ e i₀) := (hN.pow (e i₀)).smul (c i₀)
    refine (isNijenhuis_add_iff_compatible hterm ihs).mpr ?_
    simpa only [Finset.sum_singleton] using hN.isCompatibleNijenhuis_sum_smul_pow {i₀} c e s c e

/-- Any two polynomial evaluations `p(N)` and `q(N)` form a compatible Nijenhuis pair. -/
theorem IsNijenhuis.isCompatibleNijenhuis_aeval {B : BiHomAlgebra R L} {N : L →ₗ[R] L}
    (hN : B.IsNijenhuis N) (p q : Polynomial R) :
    B.IsCompatibleNijenhuis
      (Polynomial.aeval (R := R) (A := L →ₗ[R] L) N p)
      (Polynomial.aeval (R := R) (A := L →ₗ[R] L) N q) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  exact hN.isCompatibleNijenhuis_sum_smul_pow _ _ (fun i ↦ i) _ _ (fun j ↦ j)

/-- **Characteristic-free polynomial Nijenhuis theorem**: for any Nijenhuis operator `N` on `B`
and any polynomial `p : Polynomial R`, `Polynomial.aeval N p` is a Nijenhuis operator on `B`. -/
theorem IsNijenhuis.aeval {B : BiHomAlgebra R L} {N : L →ₗ[R] L}
    (hN : B.IsNijenhuis N) (p : Polynomial R) :
    B.IsNijenhuis (Polynomial.aeval (R := R) (A := L →ₗ[R] L) N p) := by
  rw [Polynomial.aeval_eq_sum_range]; exact hN.sum_smul_pow _ _ (fun i ↦ i)

/-- Every polynomial deformation `B.deformedAlgebra (Polynomial.aeval N p)` is BiHom-Lie. -/
theorem IsNijenhuis.isBiHomLieAlgebra_deformedAlgebra_aeval {B : BiHomAlgebra R L}
    [B.IsBiHomLieAlgebra] {N : L →ₗ[R] L} (hN : B.IsNijenhuis N) (p : Polynomial R) :
    (B.deformedAlgebra (Polynomial.aeval (R := R) (A := L →ₗ[R] L) N p)).IsBiHomLieAlgebra :=
  (hN.aeval p).isBiHomLieAlgebra_deformedAlgebra

/-- Any two polynomial deformations `B.deformedAlgebra (aeval N p)` and
`B.deformedAlgebra (aeval N q)` form a compatible BiHom-Lie pencil. -/
theorem IsNijenhuis.isBiHomLieAlgebra_pencil_aeval {B : BiHomAlgebra R L}
    [B.IsBiHomLieAlgebra] {N : L →ₗ[R] L} (hN : B.IsNijenhuis N)
    (p q : Polynomial R) (c₁ c₂ : R) :
    ((B.deformedAlgebra (Polynomial.aeval (R := R) (A := L →ₗ[R] L) N p)).pencil
      (B.deformedAlgebra (Polynomial.aeval (R := R) (A := L →ₗ[R] L) N q))
      c₁ c₂).IsBiHomLieAlgebra := by
  have heq :
      (B.deformedAlgebra (Polynomial.aeval (R := R) (A := L →ₗ[R] L) N p)).pencil
          (B.deformedAlgebra (Polynomial.aeval (R := R) (A := L →ₗ[R] L) N q)) c₁ c₂ =
        B.deformedAlgebra (Polynomial.aeval (R := R) (A := L →ₗ[R] L) N
          (Polynomial.C c₁ * p + Polynomial.C c₂ * q)) := by
    ext x y
    · rfl
    · rfl
    · simp only [pencil_mul, deformedAlgebra_mul, map_add, map_mul, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, deformedBracket_add,
        deformedBracket_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [heq]; exact hN.isBiHomLieAlgebra_deformedAlgebra_aeval _

/-- The `k`-th iterated Nijenhuis deformation `B.deformedAlgebraPow N k`. -/
def deformedAlgebraPow (B : BiHomAlgebra R L) (N : L →ₗ[R] L) : ℕ → BiHomAlgebra R L
  | 0 => B
  | k + 1 => (deformedAlgebraPow B N k).deformedAlgebra N

/-- The `k`-th iterated deformed bracket `[·, ·]_k` associated with `N`. -/
def deformedBracketPow (B : BiHomAlgebra R L) (N : L →ₗ[R] L) (k : ℕ) : L →ₗ[R] L →ₗ[R] L :=
  (B.deformedAlgebraPow N k).mul

@[simp, grind =] theorem deformedAlgebraPow_zero (B : BiHomAlgebra R L) (N : L →ₗ[R] L) :
    B.deformedAlgebraPow N 0 = B := rfl
@[simp, grind =] theorem deformedAlgebraPow_succ (B : BiHomAlgebra R L) (N : L →ₗ[R] L) (k : ℕ) :
    B.deformedAlgebraPow N (k + 1) = (B.deformedAlgebraPow N k).deformedAlgebra N := rfl
@[simp, grind =] theorem deformedAlgebraPow_one (B : BiHomAlgebra R L) (N : L →ₗ[R] L) :
    B.deformedAlgebraPow N 1 = B.deformedAlgebra N := rfl
@[simp, grind =] theorem deformedAlgebraPow_leftTwist (B : BiHomAlgebra R L) (N : L →ₗ[R] L) :
    ∀ k : ℕ, (B.deformedAlgebraPow N k).leftTwist = B.leftTwist
  | 0 => rfl | k + 1 => deformedAlgebraPow_leftTwist B N k
@[simp, grind =] theorem deformedAlgebraPow_rightTwist (B : BiHomAlgebra R L) (N : L →ₗ[R] L) :
    ∀ k : ℕ, (B.deformedAlgebraPow N k).rightTwist = B.rightTwist
  | 0 => rfl | k + 1 => deformedAlgebraPow_rightTwist B N k
@[simp, grind =] theorem deformedBracketPow_zero (B : BiHomAlgebra R L) (N : L →ₗ[R] L) :
    B.deformedBracketPow N 0 = B.mul := rfl
@[simp, grind =] theorem deformedBracketPow_succ (B : BiHomAlgebra R L) (N : L →ₗ[R] L)
    (k : ℕ) (x y : L) :
    B.deformedBracketPow N (k + 1) x y =
      B.deformedBracketPow N k (N x) y + B.deformedBracketPow N k x (N y) -
        N (B.deformedBracketPow N k x y) := rfl

/-- For a Nijenhuis operator `N`, `B.deformedAlgebraPow N k = B.deformedAlgebra (N ^ k)`. -/
theorem IsNijenhuis.deformedAlgebraPow_eq_deformedAlgebra_pow {B : BiHomAlgebra R L}
    {N : L →ₗ[R] L} (hN : B.IsNijenhuis N) :
    ∀ k : ℕ, B.deformedAlgebraPow N k = B.deformedAlgebra (N ^ k)
  | 0 => by simp [Module.End.one_eq_id]
  | k + 1 => by
    have ih := hN.deformedAlgebraPow_eq_deformedAlgebra_pow k
    ext x y
    · simp
    · simp
    · change B.deformedBracketPow N (k + 1) x y = B.deformedBracket (N ^ (k + 1)) x y
      rw [deformedBracketPow_succ]
      have hbr : ∀ u v : L, B.deformedBracketPow N k u v = B.deformedBracket (N ^ k) u v :=
        fun u v ↦ by simp [deformedBracketPow, ih]
      rw [hbr (N x) y, hbr x (N y), hbr x y]; simp only [deformedBracket_apply]
      have h1k := hN.bracket_pow_pow 1 k x y; have hk1 := hN.bracket_pow_pow k 1 x y
      simp only [pow_one] at h1k hk1
      rw [h1k, hk1]
      simp only [map_sub, map_add, pow_succ_apply_left, pow_apply_comm, show 1 + k = k + 1 by omega]
      abel

/-- Explicit formula `[x, y]_k = [N^k x, y] + [x, N^k y] - N^k [x, y]`. -/
theorem IsNijenhuis.deformedBracketPow_apply {B : BiHomAlgebra R L} {N : L →ₗ[R] L}
    (hN : B.IsNijenhuis N) (k : ℕ) (x y : L) :
    B.deformedBracketPow N k x y =
      B.mul ((N ^ k) x) y + B.mul x ((N ^ k) y) - (N ^ k) (B.mul x y) := by
  change (B.deformedAlgebraPow N k).mul x y = _
  rw [hN.deformedAlgebraPow_eq_deformedAlgebra_pow k]; rfl

private lemma map_pow_deformedBracket_pow {B : BiHomAlgebra R L} {N : L →ₗ[R] L}
    (hN : B.IsNijenhuis N) (k m : ℕ) (x y : L) :
    (N ^ m) (B.deformedBracket (N ^ (k + m)) x y) =
      B.deformedBracket (N ^ k) ((N ^ m) x) ((N ^ m) y) := by
  simp only [deformedBracket_apply, map_sub, map_add, ← pow_add_apply]
  rw [hN.bracket_pow_pow (k + m) m, hN.bracket_pow_pow m (k + m), hN.bracket_pow_pow m m]
  simp only [map_sub, map_add, ← pow_add_apply]
  rw [show k + (m + m) = k + m + m by omega, show m + (k + m) = k + m + m by omega]
  abel

/-- Every power `N ^ m` is Nijenhuis on `B.deformedAlgebra (N ^ k)`. -/
theorem IsNijenhuis.isNijenhuis_pow_deformedAlgebra_pow {B : BiHomAlgebra R L}
    {N : L →ₗ[R] L} (hN : B.IsNijenhuis N) (k m : ℕ) :
    (B.deformedAlgebra (N ^ k)).IsNijenhuis (N ^ m) := by
  refine ⟨(hN.pow m).map_leftTwist, (hN.pow m).map_rightTwist, fun x y ↦ ?_⟩
  simp only [deformedAlgebra_mul]; rw [← map_pow_deformedBracket_pow hN k m x y]
  simp only [deformedBracket_apply, map_sub, map_add, ← pow_add_apply]
  rw [hN.bracket_pow_pow m k x y, hN.bracket_pow_pow k m x y]
  simp only [map_sub, map_add, ← pow_add_apply]
  rw [show k + m = m + k by omega, show m + (m + k) = m + k + m by omega]
  abel

/-- Every power `N ^ m` is Nijenhuis on `B.deformedAlgebraPow N k`. -/
theorem IsNijenhuis.isNijenhuis_deformedAlgebraPow {B : BiHomAlgebra R L}
    {N : L →ₗ[R] L} (hN : B.IsNijenhuis N) (k m : ℕ) :
    (B.deformedAlgebraPow N k).IsNijenhuis (N ^ m) := by
  rw [hN.deformedAlgebraPow_eq_deformedAlgebra_pow k]
  exact hN.isNijenhuis_pow_deformedAlgebra_pow k m

/-- A Nijenhuis operator `N` on `B` is also Nijenhuis on `B.deformedAlgebra N`. -/
theorem IsNijenhuis.isNijenhuis_self_deformedAlgebra {B : BiHomAlgebra R L}
    {N : L →ₗ[R] L} (hN : B.IsNijenhuis N) : (B.deformedAlgebra N).IsNijenhuis N := by
  simpa only [pow_one] using hN.isNijenhuis_pow_deformedAlgebra_pow 1 1

/-- Every power `N ^ m` is Nijenhuis on `B.deformedAlgebra N`. -/
theorem IsNijenhuis.isNijenhuis_pow_deformedAlgebra {B : BiHomAlgebra R L}
    {N : L →ₗ[R] L} (hN : B.IsNijenhuis N) (m : ℕ) :
    (B.deformedAlgebra N).IsNijenhuis (N ^ m) := by
  simpa only [pow_one] using hN.isNijenhuis_pow_deformedAlgebra_pow 1 m

/-- Every iterated deformed BiHom-algebra `B.deformedAlgebraPow N k` is BiHom-Lie. -/
theorem IsNijenhuis.isBiHomLieAlgebra_deformedAlgebraPow {B : BiHomAlgebra R L}
    [B.IsBiHomLieAlgebra] {N : L →ₗ[R] L} (hN : B.IsNijenhuis N) (k : ℕ) :
    (B.deformedAlgebraPow N k).IsBiHomLieAlgebra := by
  rw [hN.deformedAlgebraPow_eq_deformedAlgebra_pow k]
  exact (hN.pow k).isBiHomLieAlgebra_deformedAlgebra

/-- For a Nijenhuis operator `N`, `N ^ m` is a BiHom-algebra morphism
`B.deformedAlgebraPow N (k + m) → B.deformedAlgebraPow N k`. -/
def nijenhuisPowHom (B : BiHomAlgebra R L) (N : L →ₗ[R] L) (hN : B.IsNijenhuis N) (k m : ℕ) :
    BiHomAlgebraHom (B.deformedAlgebraPow N (k + m)) (B.deformedAlgebraPow N k) where
  toLinearMap := N ^ m
  map_leftTwist' x := by simp only [deformedAlgebraPow_leftTwist]; exact (hN.pow m).map_leftTwist x
  map_rightTwist' x := by
    simp only [deformedAlgebraPow_rightTwist]; exact (hN.pow m).map_rightTwist x
  map_mul' x y := by
    change (N ^ m) (B.deformedBracketPow N (k + m) x y) =
      B.deformedBracketPow N k ((N ^ m) x) ((N ^ m) y)
    rw [hN.deformedBracketPow_apply (k + m), hN.deformedBracketPow_apply k]
    exact map_pow_deformedBracket_pow hN k m x y

@[simp, grind =] theorem nijenhuisPowHom_apply (B : BiHomAlgebra R L) (N : L →ₗ[R] L)
    (hN : B.IsNijenhuis N) (k m : ℕ) (x : L) : B.nijenhuisPowHom N hN k m x = (N ^ m) x := rfl

/-- Composition criterion via deformed Nijenhuis operators: if `M` is Nijenhuis on `B`, `T` is
Nijenhuis on `B.deformedAlgebra M`, and `M, T` are Nijenhuis-compatible, then `M ∘ₗ T` is
Nijenhuis on `B`. -/
theorem IsNijenhuis.comp_of_deformed {B : BiHomAlgebra R L} {M T : L →ₗ[R] L}
    (hM : B.IsNijenhuis M) (hTM : (B.deformedAlgebra M).IsNijenhuis T)
    (hcomp : B.IsCompatibleNijenhuis M T) : B.IsNijenhuis (M ∘ₗ T) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [← deformedAlgebra_leftTwist B M, hTM.map_leftTwist, deformedAlgebra_leftTwist,
      hM.map_leftTwist]
  · simp only [LinearMap.comp_apply]
    rw [← deformedAlgebra_rightTwist B M, hTM.map_rightTwist, deformedAlgebra_rightTwist,
      hM.map_rightTwist]
  · have hMT := hM.nijenhuis_eq (T x) (T y); have hTdef := hTM.nijenhuis_eq x y
    have hMTcomp := hcomp x y
    simp only [deformedAlgebra_mul, deformedBracket_apply] at hTdef
    simp only [LinearMap.comp_apply]; rw [hMT, hTdef]
    refine congrArg M (congrArg T ?_)
    simp only [map_add, map_sub] at hMTcomp ⊢
    calc _ = B.mul (M (T x)) y + B.mul x (M (T y)) +
            (B.mul (M x) (T y) + B.mul (T x) (M y)) -
            (M (B.mul (T x) y) + M (B.mul x (T y)) +
              T (B.mul (M x) y) + T (B.mul x (M y)) - T (M (B.mul x y))) := by abel
      _ = B.mul (M (T x)) y + B.mul x (M (T y)) - M (T (B.mul x y)) := by
            rw [hMTcomp]; abel

end PolynomialHierarchy

end BiHomAlgebra

/-! ### 4. BiHom-NS-Lie Algebras -/

/-- A *BiHom-NS-Lie algebra* carrier over a commutative ring `R`: a BiHom-module `(L, α, β)`
equipped with two `R`-bilinear operations `op` ($\diamond$) and `bracket` ($\curlyvee$). -/
@[ext]
structure BiHomNSLieAlgebra (R : Type u) (L : Type v) [CommRing R] [AddCommGroup L] [Module R L]
    extends BiHomModule R L where
  /-- The `R`-bilinear operation $x \diamond y$. -/
  op : L →ₗ[R] L →ₗ[R] L
  /-- The `R`-bilinear skew operation $x \curlyvee y$. -/
  bracket : L →ₗ[R] L →ₗ[R] L

namespace BiHomNSLieAlgebra

section Defs

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

variable (R L) in
/-- The zero BiHom-NS-Lie algebra on `L` with identity twists and zero operations. -/
def zero : BiHomNSLieAlgebra R L where
  leftTwist := LinearMap.id
  rightTwist := LinearMap.id
  comm_twist' _ := rfl
  op := 0
  bracket := 0

instance : Inhabited (BiHomNSLieAlgebra R L) := ⟨BiHomNSLieAlgebra.zero R L⟩

/-- The `x`-summand in the second BiHom-NS-Lie identity. -/
def nsJacobiAux (A : BiHomNSLieAlgebra R L) (x y z : L) : L :=
  A.op (A.rightTwist (A.rightTwist x)) (A.bracket (A.rightTwist y) (A.leftTwist z)) +
    A.bracket (A.rightTwist (A.rightTwist x)) (A.op (A.rightTwist y) (A.leftTwist z)) +
    A.bracket (A.rightTwist (A.rightTwist x)) (A.bracket (A.rightTwist y) (A.leftTwist z)) -
    A.bracket (A.rightTwist (A.rightTwist x)) (A.op (A.rightTwist z) (A.leftTwist y))

theorem nsJacobiAux_def (A : BiHomNSLieAlgebra R L) (x y z : L) :
    A.nsJacobiAux x y z =
      A.op (A.rightTwist (A.rightTwist x)) (A.bracket (A.rightTwist y) (A.leftTwist z)) +
        A.bracket (A.rightTwist (A.rightTwist x)) (A.op (A.rightTwist y) (A.leftTwist z)) +
        A.bracket (A.rightTwist (A.rightTwist x)) (A.bracket (A.rightTwist y) (A.leftTwist z)) -
        A.bracket (A.rightTwist (A.rightTwist x)) (A.op (A.rightTwist z) (A.leftTwist y)) := rfl

/-- Typeclass asserting that `(A : BiHomNSLieAlgebra R L)` is a *BiHom-NS-Lie algebra*. -/
class IsBiHomNSLieAlgebra (A : BiHomNSLieAlgebra R L) : Prop where
  map_op_left : ∀ x y : L, A.leftTwist (A.op x y) = A.op (A.leftTwist x) (A.leftTwist y)
  map_op_right : ∀ x y : L, A.rightTwist (A.op x y) = A.op (A.rightTwist x) (A.rightTwist y)
  map_bracket_left : ∀ x y : L,
    A.leftTwist (A.bracket x y) = A.bracket (A.leftTwist x) (A.leftTwist y)
  map_bracket_right : ∀ x y : L,
    A.rightTwist (A.bracket x y) = A.bracket (A.rightTwist x) (A.rightTwist y)
  bihom_skew : ∀ x y : L,
    A.bracket (A.rightTwist x) (A.leftTwist y) = -A.bracket (A.rightTwist y) (A.leftTwist x)
  ns_axiom1 : ∀ x y z : L,
    A.op (A.leftTwist (A.rightTwist (A.rightTwist x)))
        (A.op (A.leftTwist (A.rightTwist y)) (A.leftTwist z)) -
      A.op (A.leftTwist (A.rightTwist (A.rightTwist y)))
        (A.op (A.leftTwist (A.rightTwist x)) (A.leftTwist z)) =
      A.op (A.rightTwist (A.op (A.rightTwist x) (A.leftTwist y) -
          A.op (A.rightTwist y) (A.leftTwist x) + A.bracket (A.rightTwist x) (A.leftTwist y)))
        (A.leftTwist (A.rightTwist z))
  ns_axiom2 : ∀ x y z : L,
    A.nsJacobiAux x y z + A.nsJacobiAux y z x + A.nsJacobiAux z x y = 0

@[grind =] theorem isBiHomNSLieAlgebra_iff (A : BiHomNSLieAlgebra R L) :
    A.IsBiHomNSLieAlgebra ↔
      (∀ x y : L, A.leftTwist (A.op x y) = A.op (A.leftTwist x) (A.leftTwist y)) ∧
      (∀ x y : L, A.rightTwist (A.op x y) = A.op (A.rightTwist x) (A.rightTwist y)) ∧
      (∀ x y : L, A.leftTwist (A.bracket x y) = A.bracket (A.leftTwist x) (A.leftTwist y)) ∧
      (∀ x y : L, A.rightTwist (A.bracket x y) = A.bracket (A.rightTwist x) (A.rightTwist y)) ∧
      (∀ x y : L, A.bracket (A.rightTwist x) (A.leftTwist y) =
        -A.bracket (A.rightTwist y) (A.leftTwist x)) ∧
      (∀ x y z : L, A.op (A.leftTwist (A.rightTwist (A.rightTwist x)))
          (A.op (A.leftTwist (A.rightTwist y)) (A.leftTwist z)) -
        A.op (A.leftTwist (A.rightTwist (A.rightTwist y)))
          (A.op (A.leftTwist (A.rightTwist x)) (A.leftTwist z)) =
        A.op (A.rightTwist (A.op (A.rightTwist x) (A.leftTwist y) -
            A.op (A.rightTwist y) (A.leftTwist x) + A.bracket (A.rightTwist x) (A.leftTwist y)))
          (A.leftTwist (A.rightTwist z))) ∧
      (∀ x y z : L, A.nsJacobiAux x y z + A.nsJacobiAux y z x + A.nsJacobiAux z x y = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

instance : (BiHomNSLieAlgebra.zero R L).IsBiHomNSLieAlgebra :=
  ⟨fun _ _ ↦ by simp [zero], fun _ _ ↦ by simp [zero], fun _ _ ↦ by simp [zero],
    fun _ _ ↦ by simp [zero], fun _ _ ↦ by simp [zero], fun _ _ _ ↦ by simp [zero],
    fun _ _ _ ↦ by simp [nsJacobiAux, zero]⟩

section BasicProps
variable (A : BiHomNSLieAlgebra R L) [A.IsBiHomNSLieAlgebra]

@[simp, grind =] theorem leftTwist_op (x y : L) :
    A.leftTwist (A.op x y) = A.op (A.leftTwist x) (A.leftTwist y) :=
  IsBiHomNSLieAlgebra.map_op_left x y
@[simp, grind =] theorem rightTwist_op (x y : L) :
    A.rightTwist (A.op x y) = A.op (A.rightTwist x) (A.rightTwist y) :=
  IsBiHomNSLieAlgebra.map_op_right x y
@[simp, grind =] theorem leftTwist_bracket (x y : L) :
    A.leftTwist (A.bracket x y) = A.bracket (A.leftTwist x) (A.leftTwist y) :=
  IsBiHomNSLieAlgebra.map_bracket_left x y
@[simp, grind =] theorem rightTwist_bracket (x y : L) :
    A.rightTwist (A.bracket x y) = A.bracket (A.rightTwist x) (A.rightTwist y) :=
  IsBiHomNSLieAlgebra.map_bracket_right x y
theorem bracket_rightTwist_leftTwist (x y : L) :
    A.bracket (A.rightTwist x) (A.leftTwist y) = -A.bracket (A.rightTwist y) (A.leftTwist x) :=
  IsBiHomNSLieAlgebra.bihom_skew x y
end BasicProps

/-- A BiHom-NS-Lie algebra `A` is *regular* if both twisting maps are bijective. -/
class IsRegular (A : BiHomNSLieAlgebra R L) : Prop where
  bijective_left : Function.Bijective A.leftTwist
  bijective_right : Function.Bijective A.rightTwist

@[simp, grind =] theorem isRegular_iff (A : BiHomNSLieAlgebra R L) :
    A.IsRegular ↔ Function.Bijective A.leftTwist ∧ Function.Bijective A.rightTwist :=
  ⟨fun h ↦ ⟨h.bijective_left, h.bijective_right⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

instance : (BiHomNSLieAlgebra.zero R L).IsRegular where
  bijective_left := Function.bijective_id
  bijective_right := Function.bijective_id

section Regular
variable (A : BiHomNSLieAlgebra R L) [A.IsRegular]

/-- Linear equivalence $\alpha : L \simeq_R L$ of a regular BiHom-NS-Lie algebra. -/
noncomputable def equivLeft : L ≃ₗ[R] L :=
  LinearEquiv.ofBijective A.leftTwist IsRegular.bijective_left

/-- Linear equivalence $\beta : L \simeq_R L$ of a regular BiHom-NS-Lie algebra. -/
noncomputable def equivRight : L ≃ₗ[R] L :=
  LinearEquiv.ofBijective A.rightTwist IsRegular.bijective_right

@[simp, grind =] theorem equivLeft_apply (x : L) : A.equivLeft x = A.leftTwist x := rfl
@[simp, grind =] theorem equivRight_apply (x : L) : A.equivRight x = A.rightTwist x := rfl
@[simp, grind =] theorem leftTwist_equivLeft_symm (x : L) :
    A.leftTwist (A.equivLeft.symm x) = x := A.equivLeft.apply_symm_apply x
@[simp, grind =] theorem equivLeft_symm_leftTwist (x : L) :
    A.equivLeft.symm (A.leftTwist x) = x := A.equivLeft.symm_apply_apply x
@[simp, grind =] theorem rightTwist_equivRight_symm (x : L) :
    A.rightTwist (A.equivRight.symm x) = x := A.equivRight.apply_symm_apply x
@[simp, grind =] theorem equivRight_symm_rightTwist (x : L) :
    A.equivRight.symm (A.rightTwist x) = x := A.equivRight.symm_apply_apply x

theorem equivLeft_symm_rightTwist (x : L) :
    A.equivLeft.symm (A.rightTwist x) = A.rightTwist (A.equivLeft.symm x) := by
  apply A.equivLeft.injective; simp only [equivLeft_apply, leftTwist_equivLeft_symm,
    A.comm_twist]
theorem equivRight_symm_leftTwist (x : L) :
    A.equivRight.symm (A.leftTwist x) = A.leftTwist (A.equivRight.symm x) := by
  apply A.equivRight.injective; simp only [equivRight_apply, rightTwist_equivRight_symm,
    ← A.comm_twist]

section RegularNS
variable [A.IsBiHomNSLieAlgebra]
theorem equivLeft_symm_op (x y : L) :
    A.equivLeft.symm (A.op x y) = A.op (A.equivLeft.symm x) (A.equivLeft.symm y) := by
  apply A.equivLeft.injective; simp only [equivLeft_apply, leftTwist_equivLeft_symm, leftTwist_op]
theorem equivLeft_symm_bracket (x y : L) :
    A.equivLeft.symm (A.bracket x y) =
      A.bracket (A.equivLeft.symm x) (A.equivLeft.symm y) := by
  apply A.equivLeft.injective; simp only [equivLeft_apply, leftTwist_equivLeft_symm,
    leftTwist_bracket]
end RegularNS

/-- The induced BiHom-Lie bracket on a regular BiHom-NS-Lie algebra `A`:
`[x, y] = x ◇ y - (α⁻¹ (β y)) ◇ (β⁻¹ (α x)) + x ⋎ y`. -/
noncomputable def nsBracket : L →ₗ[R] L →ₗ[R] L where
  toFun x :=
    { toFun := fun y ↦
        A.op x y - A.op (A.equivLeft.symm (A.rightTwist y)) (A.equivRight.symm (A.leftTwist x)) +
          A.bracket x y
      map_add' := fun y₁ y₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel
      map_smul' := fun c y ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub, RingHom.id_apply] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; abel
  map_smul' c x := LinearMap.ext fun y ↦ by
    simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_add,
      smul_sub, RingHom.id_apply]

@[simp, grind =] theorem nsBracket_apply (x y : L) :
    A.nsBracket x y =
      A.op x y - A.op (A.equivLeft.symm (A.rightTwist y)) (A.equivRight.symm (A.leftTwist x)) +
        A.bracket x y := rfl

theorem nsBracket_rightTwist_leftTwist (x y : L) :
    A.nsBracket (A.rightTwist x) (A.leftTwist y) =
      A.op (A.rightTwist x) (A.leftTwist y) - A.op (A.rightTwist y) (A.leftTwist x) +
        A.bracket (A.rightTwist x) (A.leftTwist y) := by
  simp only [nsBracket_apply]
  rw [← A.comm_twist y, A.equivLeft_symm_leftTwist, A.comm_twist x, A.equivRight_symm_rightTwist]

/-- Underlying BiHom-algebra of a regular BiHom-NS-Lie algebra `A` with bracket `A.nsBracket`. -/
noncomputable def toBiHomAlgebra : BiHomAlgebra R L where
  toBiHomModule := A.toBiHomModule
  mul := A.nsBracket

@[simp, grind =] theorem toBiHomAlgebra_leftTwist (x : L) :
    A.toBiHomAlgebra.leftTwist x = A.leftTwist x := rfl
@[simp, grind =] theorem toBiHomAlgebra_rightTwist (x : L) :
    A.toBiHomAlgebra.rightTwist x = A.rightTwist x := rfl
@[simp, grind =] theorem toBiHomAlgebra_mul (x y : L) :
    A.toBiHomAlgebra.mul x y = A.nsBracket x y := rfl

/-- **BiHom-NS-Lie to BiHom-Lie theorem**: every regular BiHom-NS-Lie algebra `A` induces a
multiplicative BiHom-Lie algebra `A.toBiHomAlgebra` via `A.nsBracket`. -/
theorem IsBiHomNSLieAlgebra.isBiHomLieAlgebra_toBiHomAlgebra [A.IsBiHomNSLieAlgebra] :
    A.toBiHomAlgebra.IsBiHomLieAlgebra where
  map_mul_left x y := by
    simp only [toBiHomAlgebra_leftTwist, toBiHomAlgebra_mul, nsBracket_apply,
      map_add, map_sub, A.leftTwist_op, A.leftTwist_bracket, A.equivRight_symm_leftTwist]
    rw [A.leftTwist_equivLeft_symm, ← A.comm_twist y, A.equivLeft_symm_leftTwist]
  map_mul_right x y := by
    simp only [toBiHomAlgebra_rightTwist, toBiHomAlgebra_mul, nsBracket_apply,
      map_add, map_sub, A.rightTwist_op, A.rightTwist_bracket, A.equivLeft_symm_rightTwist]
    rw [A.rightTwist_equivRight_symm, A.comm_twist x, A.equivRight_symm_rightTwist]
  bihom_skew x y := by
    simp only [toBiHomAlgebra_rightTwist, toBiHomAlgebra_leftTwist, toBiHomAlgebra_mul]
    rw [A.nsBracket_rightTwist_leftTwist, A.nsBracket_rightTwist_leftTwist,
      A.bracket_rightTwist_leftTwist]; abel
  bihom_jacobi x y z := by
    have hterm (p q r : L) :
        A.nsBracket (A.rightTwist (A.rightTwist p))
            (A.nsBracket (A.rightTwist q) (A.leftTwist r)) =
          (A.op (A.rightTwist (A.rightTwist p)) (A.op (A.rightTwist q) (A.leftTwist r)) -
            A.op (A.rightTwist (A.rightTwist p)) (A.op (A.rightTwist r) (A.leftTwist q)) -
            A.op (A.rightTwist (A.rightTwist q)) (A.op (A.rightTwist r) (A.leftTwist p)) +
            A.op (A.rightTwist (A.rightTwist r)) (A.op (A.rightTwist q) (A.leftTwist p))) +
          A.nsJacobiAux p q r := by
      rw [A.nsBracket_rightTwist_leftTwist q r, nsBracket_apply]
      have hmid :
          A.op (A.equivLeft.symm (A.rightTwist (A.op (A.rightTwist q) (A.leftTwist r) -
              A.op (A.rightTwist r) (A.leftTwist q) + A.bracket (A.rightTwist q) (A.leftTwist r))))
              (A.equivRight.symm (A.leftTwist (A.rightTwist (A.rightTwist p)))) =
            A.op (A.rightTwist (A.rightTwist q)) (A.op (A.rightTwist r) (A.leftTwist p)) -
              A.op (A.rightTwist (A.rightTwist r)) (A.op (A.rightTwist q) (A.leftTwist p)) := by
        have hax := IsBiHomNSLieAlgebra.ns_axiom1 (A := A)
          (A.equivLeft.symm q) (A.equivLeft.symm r) p
        simp only [A.comm_twist, leftTwist_equivLeft_symm, map_sub, map_add,
          A.equivLeft_symm_rightTwist, A.equivLeft_symm_op, A.equivLeft_symm_bracket,
          equivLeft_symm_leftTwist] at hax ⊢
        rw [A.equivRight_symm_rightTwist]; exact hax.symm
      rw [hmid]; simp only [map_add, map_sub, nsJacobiAux]; abel
    simp only [BiHomAlgebra.jacobi_def, toBiHomAlgebra_rightTwist, toBiHomAlgebra_leftTwist,
      toBiHomAlgebra_mul]
    rw [hterm x y z, hterm y z x, hterm z x y, ← IsBiHomNSLieAlgebra.ns_axiom2 (A := A) x y z]
    abel

theorem isRegular_toBiHomAlgebra [A.IsBiHomNSLieAlgebra] : A.toBiHomAlgebra.IsRegular :=
  { (IsBiHomNSLieAlgebra.isBiHomLieAlgebra_toBiHomAlgebra (A := A)).toIsMultiplicative with
    bijective_leftTwist := IsRegular.bijective_left (A := A)
    bijective_rightTwist := IsRegular.bijective_right (A := A) }

end Regular
end Defs
end BiHomNSLieAlgebra

namespace BiHomAlgebra
section ToBiHomNSLie
variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

/-- Given a BiHom-algebra `B` and `N : L →ₗ[R] L`, the BiHom-NS-Lie carrier `(L, ◇, ⋎, α, β)`
with $x \diamond y = [N x, y]$ and $x \curlyvee y = -N[x, y]$. -/
def toBiHomNSLieAlgebra (B : BiHomAlgebra R L) (N : L →ₗ[R] L) : BiHomNSLieAlgebra R L where
  toBiHomModule := B.toBiHomModule
  op := B.mul.comp N
  bracket :=
    { toFun := fun x ↦
        { toFun := fun y ↦ -N (B.mul x y)
          map_add' := fun y₁ y₂ ↦ by simp only [map_add, neg_add]
          map_smul' := fun c y ↦ by simp only [map_smul, smul_neg, RingHom.id_apply] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, neg_add]
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_neg,
          RingHom.id_apply] }

@[simp, grind =] theorem toBiHomNSLieAlgebra_leftTwist (B : BiHomAlgebra R L)
    (N : L →ₗ[R] L) (x : L) : (B.toBiHomNSLieAlgebra N).leftTwist x = B.leftTwist x := rfl
@[simp, grind =] theorem toBiHomNSLieAlgebra_rightTwist (B : BiHomAlgebra R L)
    (N : L →ₗ[R] L) (x : L) : (B.toBiHomNSLieAlgebra N).rightTwist x = B.rightTwist x := rfl
@[simp, grind =] theorem toBiHomNSLieAlgebra_op (B : BiHomAlgebra R L)
    (N : L →ₗ[R] L) (x y : L) : (B.toBiHomNSLieAlgebra N).op x y = B.mul (N x) y := rfl
@[simp, grind =] theorem toBiHomNSLieAlgebra_bracket (B : BiHomAlgebra R L)
    (N : L →ₗ[R] L) (x y : L) : (B.toBiHomNSLieAlgebra N).bracket x y = -N (B.mul x y) := rfl

theorem isRegular_toBiHomNSLieAlgebra (B : BiHomAlgebra R L) (N : L →ₗ[R] L)
    [hReg : B.IsRegular] : (B.toBiHomNSLieAlgebra N).IsRegular :=
  ⟨hReg.bijective_leftTwist, hReg.bijective_rightTwist⟩

/-- **Nijenhuis to BiHom-NS-Lie theorem**: every Nijenhuis operator `N` on a multiplicative
BiHom-Lie algebra `B` equips `L` with a BiHom-NS-Lie algebra structure. -/
theorem IsNijenhuis.isBiHomNSLieAlgebra_toBiHomNSLieAlgebra {B : BiHomAlgebra R L}
    [B.IsBiHomLieAlgebra] {N : L →ₗ[R] L} (hN : B.IsNijenhuis N) :
    (B.toBiHomNSLieAlgebra N).IsBiHomNSLieAlgebra where
  map_op_left x y := by simp only [toBiHomNSLieAlgebra_leftTwist, toBiHomNSLieAlgebra_op,
    IsMultiplicative.leftTwist_mul, hN.map_leftTwist]
  map_op_right x y := by simp only [toBiHomNSLieAlgebra_rightTwist, toBiHomNSLieAlgebra_op,
    IsMultiplicative.rightTwist_mul, hN.map_rightTwist]
  map_bracket_left x y := by simp only [toBiHomNSLieAlgebra_leftTwist,
    toBiHomNSLieAlgebra_bracket, map_neg]; rw [← hN.map_leftTwist (B.mul x y),
    IsMultiplicative.leftTwist_mul]
  map_bracket_right x y := by simp only [toBiHomNSLieAlgebra_rightTwist,
    toBiHomNSLieAlgebra_bracket, map_neg]; rw [← hN.map_rightTwist (B.mul x y),
    IsMultiplicative.rightTwist_mul]
  bihom_skew x y := by simp only [toBiHomNSLieAlgebra_rightTwist, toBiHomNSLieAlgebra_leftTwist,
    toBiHomNSLieAlgebra_bracket]; rw [B.mul_rightTwist_leftTwist, map_neg, neg_neg]
  ns_axiom1 x y z := by
    simp only [toBiHomNSLieAlgebra_leftTwist, toBiHomNSLieAlgebra_rightTwist,
      toBiHomNSLieAlgebra_op, toBiHomNSLieAlgebra_bracket]
    have hj := B.jacobi_eq_zero (B.leftTwist (N x)) (B.leftTwist (N y)) z
    simp only [jacobi_def] at hj
    have h1 :
        B.mul (N (B.leftTwist (B.rightTwist (B.rightTwist x))))
            (B.mul (N (B.leftTwist (B.rightTwist y))) (B.leftTwist z)) =
          B.mul (B.rightTwist (B.rightTwist (B.leftTwist (N x))))
            (B.mul (B.rightTwist (B.leftTwist (N y))) (B.leftTwist z)) := by
      simp only [hN.map_leftTwist, hN.map_rightTwist, B.comm_twist]
    have h2 :
        B.mul (N (B.leftTwist (B.rightTwist (B.rightTwist y))))
            (B.mul (N (B.leftTwist (B.rightTwist x))) (B.leftTwist z)) =
          -B.mul (B.rightTwist (B.rightTwist (B.leftTwist (N y))))
            (B.mul (B.rightTwist z) (B.leftTwist (B.leftTwist (N x)))) := by
      rw [B.mul_rightTwist_leftTwist z (B.leftTwist (N x)), map_neg, neg_neg]
      simp only [hN.map_leftTwist, hN.map_rightTwist, B.comm_twist]
    have hskew : B.mul (N (B.rightTwist y)) (B.leftTwist x) =
        -B.mul (B.rightTwist x) (N (B.leftTwist y)) := by
      rw [hN.map_rightTwist, B.mul_rightTwist_leftTwist, hN.map_leftTwist]
    have hNxy : N (B.mul (N (B.rightTwist x)) (B.leftTwist y) -
        B.mul (N (B.rightTwist y)) (B.leftTwist x) +
        (-N (B.mul (B.rightTwist x) (B.leftTwist y)))) =
        B.mul (N (B.rightTwist x)) (N (B.leftTwist y)) := by
      rw [hskew, sub_neg_eq_add, ← sub_eq_add_neg, ← hN.nijenhuis_eq]
    have h3 :
        B.mul (N (B.rightTwist (B.mul (N (B.rightTwist x)) (B.leftTwist y) -
            B.mul (N (B.rightTwist y)) (B.leftTwist x) +
            (-N (B.mul (B.rightTwist x) (B.leftTwist y))))))
            (B.leftTwist (B.rightTwist z)) =
          -B.mul (B.rightTwist (B.rightTwist z))
            (B.mul (B.rightTwist (B.leftTwist (N x))) (B.leftTwist (B.leftTwist (N y)))) := by
      rw [hN.map_rightTwist, hNxy, B.comm_twist, ← B.comm_twist z,
        B.mul_rightTwist_leftTwist (B.mul (N (B.rightTwist x)) (N (B.leftTwist y)))
          (B.rightTwist z)]
      simp only [hN.map_rightTwist, hN.map_leftTwist, IsMultiplicative.leftTwist_mul, B.comm_twist]
    rw [h1, h2, h3, sub_neg_eq_add]; exact eq_neg_of_add_eq_zero_left hj
  ns_axiom2 x y z := by
    have hterm (p q r : L) :
        (B.toBiHomNSLieAlgebra N).nsJacobiAux p q r =
      -N (B.mul (B.rightTwist (B.rightTwist (N p))) (B.mul (B.rightTwist q) (B.leftTwist r)) +
          B.mul (B.rightTwist (B.rightTwist p)) (B.mul (B.rightTwist (N q)) (B.leftTwist r)) +
          B.mul (B.rightTwist (B.rightTwist p)) (B.mul (B.rightTwist q) (B.leftTwist (N r)))) +
        N (N (B.mul (B.rightTwist (B.rightTwist p)) (B.mul (B.rightTwist q) (B.leftTwist r)))) := by
      simp only [BiHomNSLieAlgebra.nsJacobiAux, toBiHomNSLieAlgebra_leftTwist,
        toBiHomNSLieAlgebra_rightTwist, toBiHomNSLieAlgebra_op, toBiHomNSLieAlgebra_bracket]
      have hN1 := hN.nijenhuis_eq (B.rightTwist (B.rightTwist p))
        (B.mul (B.rightTwist q) (B.leftTwist r))
      have hskew : B.mul (N (B.rightTwist r)) (B.leftTwist q) =
          -B.mul (B.rightTwist q) (B.leftTwist (N r)) := by
        rw [hN.map_rightTwist, B.mul_rightTwist_leftTwist]
      rw [hskew]; simp only [map_neg, neg_neg]
      rw [hN1]; simp only [hN.map_rightTwist, map_sub, map_add]; abel
    rw [hterm x y z, hterm y z x, hterm z x y]
    have hj : -N (B.jacobi (N x) y z + B.jacobi x (N y) z + B.jacobi x y (N z)) +
        N (N (B.jacobi x y z)) = 0 := by simp only [B.jacobi_eq_zero, add_zero, map_zero, neg_zero]
    rw [← hj]; simp only [jacobi_def, map_add]; abel

/-- For a regular multiplicative BiHom-Lie algebra `B` and Nijenhuis operator `N`,
`(B.toBiHomNSLieAlgebra N).toBiHomAlgebra = B.deformedAlgebra N`. -/
theorem toBiHomAlgebra_toBiHomNSLieAlgebra (B : BiHomAlgebra R L) [B.IsRegular]
    [B.IsBiHomLieAlgebra] (N : L →ₗ[R] L) (hN : B.IsNijenhuis N) :
    let _ : (B.toBiHomNSLieAlgebra N).IsRegular := B.isRegular_toBiHomNSLieAlgebra N
    (B.toBiHomNSLieAlgebra N).toBiHomAlgebra = B.deformedAlgebra N := by
  let _ : (B.toBiHomNSLieAlgebra N).IsRegular := B.isRegular_toBiHomNSLieAlgebra N
  ext x y
  · rfl
  · rfl
  · simp only [deformedAlgebra_mul, deformedBracket_apply]
    have hL : (B.toBiHomNSLieAlgebra N).equivLeft.symm = B.equivLeft.symm := rfl
    have hR : (B.toBiHomNSLieAlgebra N).equivRight.symm = B.equivRight.symm := rfl
    change B.mul (N x) y - B.mul (N ((B.toBiHomNSLieAlgebra N).equivLeft.symm (B.rightTwist y)))
      ((B.toBiHomNSLieAlgebra N).equivRight.symm (B.leftTwist x)) + -N (B.mul x y) = _
    rw [hL, hR]
    have hN_symmL : ∀ u : L, N (B.equivLeft.symm u) = B.equivLeft.symm (N u) := fun u ↦ by
      apply B.equivLeft.injective
      change B.leftTwist (N (B.equivLeft.symm u)) = B.leftTwist (B.equivLeft.symm (N u))
      rw [← hN.map_leftTwist, B.leftTwist_equivLeft_symm, B.leftTwist_equivLeft_symm]
    have hterm : -B.mul (N (B.equivLeft.symm (B.rightTwist y))) (B.equivRight.symm (B.leftTwist x))
        = B.mul x (N y) := by
      rw [B.equivLeft_symm_rightTwist, hN.map_rightTwist, hN_symmL,
        B.equivRight_symm_leftTwist, B.mul_rightTwist_leftTwist,
        B.rightTwist_equivRight_symm, B.leftTwist_equivLeft_symm, neg_neg]
    rw [sub_eq_add_neg, hterm]; abel

end ToBiHomNSLie

/-! ### 5. Nontrivial Separation Witnesses -/

section SeparationWitnesses

private def affWitness : BiHomAlgebra ℤ (ℤ × ℤ) where
  leftTwist :=
    { toFun := fun p ↦ (-p.1, p.2)
      map_add' := fun _ _ ↦ by ext <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext <;> simp }
  rightTwist := LinearMap.id
  comm_twist' _ := rfl
  mul :=
    { toFun := fun p ↦
        { toFun := fun q ↦ (-p.1 * q.2 - p.2 * q.1, 0)
          map_add' := fun _ _ ↦ by ext <;> simp; ring
          map_smul' := fun _ _ ↦ by ext <;> simp; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp; ring }
private lemma isBiHomLieAlgebra_affWitness : affWitness.IsBiHomLieAlgebra where
  map_mul_left x y := by ext <;> simp [affWitness]; ring
  map_mul_right _ _ := rfl
  bihom_skew x y := by ext <;> simp [affWitness]; ring
  bihom_jacobi x y z := by ext <;> simp [jacobi_def, affWitness]; ring
private def affNijenhuisMap : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ where
  toFun p := (p.1, 2 * p.2)
  map_add' _ _ := by ext <;> simp [mul_add]
  map_smul' _ _ := by ext <;> simp [mul_left_comm]
private lemma isNijenhuis_affNijenhuisMap : affWitness.IsNijenhuis affNijenhuisMap := by
  refine ⟨fun x ↦ ?_, fun _ ↦ rfl, fun x y ↦ ?_⟩
  · ext <;> simp [affWitness, affNijenhuisMap]
  · ext <;> simp [affWitness, affNijenhuisMap]; ring
/-- Nontrivial non-scalar positive witness for `BiHomAlgebra.IsNijenhuis` and `BiHomNSLieAlgebra`
on a regular non-abelian multiplicative BiHom-Lie algebra over `ℤ`. -/
theorem exists_nontrivial_bihomNSLie_of_nijenhuis :
    ∃ (B : BiHomAlgebra ℤ (ℤ × ℤ)) (N : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ),
      B.IsBiHomLieAlgebra ∧ B.IsRegular ∧ B.IsNijenhuis N ∧
        (∀ c : ℤ, N ≠ c • LinearMap.id) ∧ (B.toBiHomNSLieAlgebra N).IsBiHomNSLieAlgebra ∧
        (B.toBiHomNSLieAlgebra N).IsRegular ∧ (∃ x y, (B.toBiHomNSLieAlgebra N).op x y ≠ 0) ∧
        (∃ x y, (B.toBiHomNSLieAlgebra N).bracket x y ≠ 0) := by
  have _ : affWitness.IsBiHomLieAlgebra := isBiHomLieAlgebra_affWitness
  have hreg : affWitness.IsRegular :=
    { isBiHomLieAlgebra_affWitness.toIsMultiplicative with
      bijective_leftTwist := ⟨fun p q h ↦ by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        dsimp [affWitness] at h1 h2; ext <;> omega,
        fun p ↦ ⟨(-p.1, p.2), by ext <;> simp [affWitness]⟩⟩
      bijective_rightTwist := Function.bijective_id }
  refine ⟨affWitness, affNijenhuisMap, isBiHomLieAlgebra_affWitness, hreg,
    isNijenhuis_affNijenhuisMap, ?_,
    isNijenhuis_affNijenhuisMap.isBiHomNSLieAlgebra_toBiHomNSLieAlgebra,
    affWitness.isRegular_toBiHomNSLieAlgebra affNijenhuisMap, ?_, ?_⟩
  · intro c hc
    have h1 := congrArg (fun f : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ ↦ (f (1, 0)).1) hc
    have h2 := congrArg (fun f : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ ↦ (f (0, 1)).2) hc
    dsimp [affNijenhuisMap] at h1 h2; omega
  · refine ⟨(1, 0), (0, 1), fun h0 ↦ ?_⟩
    have hf := congrArg Prod.fst h0; simp [affWitness, affNijenhuisMap] at hf
  · refine ⟨(1, 0), (0, 1), fun h0 ↦ ?_⟩
    have hf := congrArg Prod.fst h0; simp [affWitness, affNijenhuisMap] at hf
private def heisWitness : BiHomAlgebra ℤ (ℤ × ℤ × ℤ) where
  leftTwist :=
    { toFun := fun p ↦ (-p.1, -p.2.1, p.2.2)
      map_add' := fun _ _ ↦ by ext <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext <;> simp }
  rightTwist := LinearMap.id
  comm_twist' _ := rfl
  mul :=
    { toFun := fun p ↦
        { toFun := fun q ↦ (0, 0, -p.1 * q.2.1 + p.2.1 * q.1)
          map_add' := fun _ _ ↦ by ext <;> simp; ring
          map_smul' := fun _ _ ↦ by ext <;> simp; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp; ring }
private lemma isBiHomLieAlgebra_heisWitness : heisWitness.IsBiHomLieAlgebra where
  map_mul_left x y := by ext <;> simp [heisWitness]
  map_mul_right _ _ := rfl
  bihom_skew x y := by ext <;> simp [heisWitness]; ring
  bihom_jacobi x y z := by ext <;> simp [jacobi_def, heisWitness]
private def heisProjP : ℤ × ℤ × ℤ →ₗ[ℤ] ℤ × ℤ × ℤ :=
  { toFun := fun p ↦ (p.1, 0, p.2.2), map_add' := fun _ _ ↦ by ext <;> simp,
    map_smul' := fun _ _ ↦ by ext <;> simp }
private def heisProjQ : ℤ × ℤ × ℤ →ₗ[ℤ] ℤ × ℤ × ℤ :=
  { toFun := fun p ↦ (0, p.2.1, p.2.2), map_add' := fun _ _ ↦ by ext <;> simp,
    map_smul' := fun _ _ ↦ by ext <;> simp }
private lemma isNijenhuis_heisProjP : heisWitness.IsNijenhuis heisProjP :=
  ⟨fun _ ↦ by ext <;> simp [heisWitness, heisProjP], fun _ ↦ rfl,
    fun _ _ ↦ by ext <;> simp [heisWitness, heisProjP]⟩
private lemma isNijenhuis_heisProjQ : heisWitness.IsNijenhuis heisProjQ :=
  ⟨fun _ ↦ by ext <;> simp [heisWitness, heisProjQ], fun _ ↦ rfl,
    fun _ _ ↦ by ext <;> simp [heisWitness, heisProjQ]; ring⟩
/-- Separation witness showing that two commuting Nijenhuis operators `P, Q` (even with `Q`
Nijenhuis on `B.deformedAlgebra P`) need not be compatible (`¬ IsNijenhuis (P + Q)` and
`¬ IsNijenhuis (P ∘ₗ Q)`), and that an equivariant map `T = P ∘ₗ Q` can generate a compatible
BiHom-Lie pencil for all `c₁, c₂ : ℤ` despite failing `IsNijenhuis`. -/
theorem exists_commuting_nijenhuis_not_compatible_and_pencil_without_nijenhuis :
    ∃ (B : BiHomAlgebra ℤ (ℤ × ℤ × ℤ)) (P Q : ℤ × ℤ × ℤ →ₗ[ℤ] ℤ × ℤ × ℤ),
      B.IsBiHomLieAlgebra ∧ B.IsNijenhuis P ∧ B.IsNijenhuis Q ∧ P ∘ₗ Q = Q ∘ₗ P ∧
        (B.deformedAlgebra P).IsNijenhuis Q ∧ ¬ B.IsCompatibleNijenhuis P Q ∧
        ¬ B.IsNijenhuis (P + Q) ∧ ¬ B.IsNijenhuis (P ∘ₗ Q) ∧
        (∀ x, (P ∘ₗ Q) (B.leftTwist x) = B.leftTwist ((P ∘ₗ Q) x)) ∧
        (∀ x, (P ∘ₗ Q) (B.rightTwist x) = B.rightTwist ((P ∘ₗ Q) x)) ∧
        (∀ c₁ c₂ : ℤ, (B.deformedPencil (P ∘ₗ Q) c₁ c₂).IsBiHomLieAlgebra) := by
  have _ : heisWitness.IsBiHomLieAlgebra := isBiHomLieAlgebra_heisWitness
  have hcomm : heisProjP ∘ₗ heisProjQ = heisProjQ ∘ₗ heisProjP := by
    ext <;> simp [heisProjP, heisProjQ]
  have hQP : (heisWitness.deformedAlgebra heisProjP).IsNijenhuis heisProjQ := by
    have hzero : ∀ x y : ℤ × ℤ × ℤ, heisWitness.deformedBracket heisProjP x y = 0 := fun x y ↦ by
      ext <;> simp [heisWitness, heisProjP]
    refine ⟨fun x ↦ isNijenhuis_heisProjQ.map_leftTwist x, fun _ ↦ rfl, fun x y ↦ ?_⟩
    simp only [deformedAlgebra_mul, hzero, map_zero, add_zero, sub_zero]
  have hnc : ¬ heisWitness.IsCompatibleNijenhuis heisProjP heisProjQ := fun h ↦ by
    have h01 := congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.2) (h (1, 0, 0) (0, 1, 0))
    simp [heisWitness, heisProjP, heisProjQ] at h01
  have hnPQ : ¬ heisWitness.IsNijenhuis (heisProjP ∘ₗ heisProjQ) := fun h ↦ by
    have h01 := congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.2) (h.nijenhuis_eq (1, 0, 0) (0, 1, 0))
    simp [heisWitness, heisProjP, heisProjQ] at h01
  have hpencil : ∀ c₁ c₂ : ℤ,
      (heisWitness.deformedPencil (heisProjP ∘ₗ heisProjQ) c₁ c₂).IsBiHomLieAlgebra := by
    intro c₁ c₂
    have hbr : ∀ x y : ℤ × ℤ × ℤ,
        (heisWitness.deformedPencil (heisProjP ∘ₗ heisProjQ) c₁ c₂).mul x y =
          (c₁ - c₂) • heisWitness.mul x y := fun x y ↦ by
      ext <;> simp [deformedPencil, pencil, deformedAlgebra, heisWitness, heisProjP, heisProjQ];
        ring
    refine { map_mul_left := fun x y ↦ ?_, map_mul_right := fun x y ↦ ?_,
             bihom_skew := fun x y ↦ ?_, bihom_jacobi := fun x y z ↦ ?_ }
    · simp only [deformedPencil_leftTwist, hbr, map_smul, IsMultiplicative.leftTwist_mul]
    · simp only [deformedPencil_rightTwist, hbr, map_smul, IsMultiplicative.rightTwist_mul]
    · simp only [deformedPencil_rightTwist, deformedPencil_leftTwist, hbr]
      rw [heisWitness.mul_rightTwist_leftTwist, smul_neg]
    · simp only [jacobi_def, deformedPencil_rightTwist, deformedPencil_leftTwist, hbr, map_smul,
        smul_smul]
      have hj := heisWitness.jacobi_eq_zero x y z; simp only [jacobi_def] at hj
      rw [← smul_add, ← smul_add, hj, smul_zero]
  refine ⟨heisWitness, heisProjP, heisProjQ, isBiHomLieAlgebra_heisWitness,
    isNijenhuis_heisProjP, isNijenhuis_heisProjQ, hcomm, hQP, hnc,
    fun hsum ↦ hnc ((isNijenhuis_add_iff_compatible isNijenhuis_heisProjP
      isNijenhuis_heisProjQ).mp hsum), hnPQ,
    fun x ↦ by simp [heisWitness, heisProjP, heisProjQ], fun _ ↦ rfl, hpencil⟩

end SeparationWitnesses
end BiHomAlgebra
end PaperLib
