module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.Polynomial.Vieta
public import TauCeti.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Capelli Identities and the Howe-Przebinda Center Correspondence

Polynomial oscillator realization of `(GL_n, GL_M)` and `(U(p, q), U(m, m))` (`n = p + q`, `M = 2m`)
on `MvPolynomial (Fin n × Fin M) K`, establishing the Howe-Capelli central correspondence and
Przebinda's infinitesimal character matching theorem (Howe 1989, Przebinda 1996).
-/
@[expose] public section
namespace RepresentationTheory.WeilRepresentation.CapelliCenterMatch
section OscillatorOperators
private theorem pderiv_X_pair (K : Type*) [CommRing K] {n M : ℕ} (a c : Fin n) (k l : Fin M) :
    MvPolynomial.pderiv (a, k) (MvPolynomial.X (c, l) : MvPolynomial (Fin n × Fin M) K) =
      if a = c ∧ k = l then 1 else 0 := by
  by_cases h : a = c ∧ k = l
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have hne : (c, l) ≠ (a, k) := fun heq =>
      h ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
    simp [h, MvPolynomial.pderiv_X_of_ne hne]
/-- Left multiplication by `X (a, k)` on `MvPolynomial (Fin n × Fin M) K`. -/
noncomputable def coordMul (K : Type*) [CommRing K] (n M : ℕ) (a : Fin n) (k : Fin M) :
    Module.End K (MvPolynomial (Fin n × Fin M) K) := LinearMap.mulLeft K (MvPolynomial.X (a, k))
/-- Formal partial differentiation `pderiv (a, k)` on `MvPolynomial (Fin n × Fin M) K`. -/
noncomputable def coordDeriv (K : Type*) [CommRing K] (n M : ℕ) (a : Fin n) (k : Fin M) :
    Module.End K (MvPolynomial (Fin n × Fin M) K) := (MvPolynomial.pderiv (a, k)).toLinearMap
/-- Pairwise commutativity of `coordMul`, `coordDeriv`, and Heisenberg bracket `[∂, x] = δ`. -/
theorem coord_heisenberg_comm (K : Type*) [CommRing K] (n M : ℕ) (a b : Fin n) (k l : Fin M) :
    coordMul K n M a k * coordMul K n M b l = coordMul K n M b l * coordMul K n M a k ∧
      coordDeriv K n M a k * coordDeriv K n M b l = coordDeriv K n M b l * coordDeriv K n M a k ∧
      coordDeriv K n M a k * coordMul K n M b l - coordMul K n M b l * coordDeriv K n M a k =
        if a = b ∧ k = l then 1 else 0 := by
  refine ⟨LinearMap.ext fun P => ?_,
    LinearMap.ext fun P => MvPolynomial.pderiv_comm (a, k) (b, l) P, LinearMap.ext fun P => ?_⟩
  · change MvPolynomial.X (a, k) * (MvPolynomial.X (b, l) * P) =
      MvPolynomial.X (b, l) * (MvPolynomial.X (a, k) * P)
    ring
  · change MvPolynomial.pderiv (a, k) (MvPolynomial.X (b, l) * P) -
        MvPolynomial.X (b, l) * MvPolynomial.pderiv (a, k) P =
      (if a = b ∧ k = l then (1 : Module.End K _) else 0) P
    rw [MvPolynomial.pderiv_mul, pderiv_X_pair]
    by_cases h : a = b ∧ k = l
    · simp [h]
    · simp [h]
/-- Unshifted left `gl_n` polarization generator `E^{(L)}_{a,b} = ∑_k x_{a,k} ∂_{b,k}`. -/
noncomputable def leftGen (K : Type*) [CommRing K] (n M : ℕ) (a b : Fin n) :
    Module.End K (MvPolynomial (Fin n × Fin M) K) :=
  ∑ k : Fin M, coordMul K n M a k * coordDeriv K n M b k
private theorem leftGen_apply (K : Type*) [CommRing K] (n M : ℕ) (a b : Fin n)
    (P : MvPolynomial (Fin n × Fin M) K) :
    leftGen K n M a b P = ∑ k : Fin M, MvPolynomial.X (a, k) * MvPolynomial.pderiv (b, k) P := by
  simp [leftGen, coordMul, coordDeriv, LinearMap.sum_apply, mul_apply_eq_comp]
/-- Unshifted right `gl_M` polarization generator `E^{(R)}_{k,l} = ∑_a x_{a,k} ∂_{a,l}`. -/
noncomputable def rightGen (K : Type*) [CommRing K] (n M : ℕ) (k l : Fin M) :
    Module.End K (MvPolynomial (Fin n × Fin M) K) :=
  ∑ a : Fin n, coordMul K n M a k * coordDeriv K n M a l
private theorem rightGen_apply (K : Type*) [CommRing K] (n M : ℕ) (k l : Fin M)
    (P : MvPolynomial (Fin n × Fin M) K) :
    rightGen K n M k l P = ∑ a : Fin n, MvPolynomial.X (a, k) * MvPolynomial.pderiv (a, l) P := by
  simp [rightGen, coordMul, coordDeriv, LinearMap.sum_apply, mul_apply_eq_comp]
/-- Metaplectic-shifted left `gl_n` generator `L_{a,b} = E^{(L)}_{a,b} + (M / 2) δ_{a,b}`. -/
noncomputable def leftShiftGen (K : Type*) [Field K] [CharZero K] (n M : ℕ) (a b : Fin n) :
    Module.End K (MvPolynomial (Fin n × Fin M) K) :=
  leftGen K n M a b + algebraMap K _ (if a = b then (M : K) * ⅟(2 : K) else 0)
/-- Metaplectic-shifted right `gl_M` generator `R_{k,l} = E^{(R)}_{k,l} + (n / 2) δ_{k,l}`. -/
noncomputable def rightShiftGen (K : Type*) [Field K] [CharZero K] (n M : ℕ) (k l : Fin M) :
    Module.End K (MvPolynomial (Fin n × Fin M) K) :=
  rightGen K n M k l + algebraMap K _ (if k = l then (n : K) * ⅟(2 : K) else 0)
/-- Contragredient unitary right `gl_M` generator `R̃_{k,l} = -E^{(R)}_{l,k} - (n / 2) δ_{k,l}`. -/
noncomputable def rightContraGen (K : Type*) [Field K] [CharZero K] (n M : ℕ) (k l : Fin M) :
    Module.End K (MvPolynomial (Fin n × Fin M) K) :=
  -(rightGen K n M l k) - algebraMap K _ (if k = l then (n : K) * ⅟(2 : K) else 0)
private theorem rightContra_eq_neg_shift (K : Type*) [Field K] [CharZero K] (n M : ℕ)
    (k l : Fin M) : rightContraGen K n M k l = -(rightShiftGen K n M l k) := by
  by_cases hkl : k = l
  · subst hkl
    simp only [rightContraGen, rightShiftGen, ↓reduceIte]
    abel
  · simp [rightContraGen, rightShiftGen, hkl, Ne.symm hkl]
private theorem frame_comp {K α β σ : Type*} [CommRing K] [Fintype β] [DecidableEq α]
    (idx : α → β → σ) (hinj : ∀ a₁ a₂ x₁ x₂, idx a₁ x₁ = idx a₂ x₂ → a₁ = a₂ ∧ x₁ = x₂)
    (a b c d : α) (P : MvPolynomial σ K) :
    (∑ x : β, MvPolynomial.X (idx a x) * MvPolynomial.pderiv (idx b x)
      (∑ y : β, MvPolynomial.X (idx c y) * MvPolynomial.pderiv (idx d y) P)) =
      (if b = c then ∑ x : β, MvPolynomial.X (idx a x) * MvPolynomial.pderiv (idx d x) P else 0) +
        ∑ x : β, ∑ y : β, MvPolynomial.X (idx a x) * MvPolynomial.X (idx c y) *
          MvPolynomial.pderiv (idx b x) (MvPolynomial.pderiv (idx d y) P) := by
  classical
  have hexp : ∀ x : β, MvPolynomial.X (idx a x) * MvPolynomial.pderiv (idx b x)
        (∑ y : β, MvPolynomial.X (idx c y) * MvPolynomial.pderiv (idx d y) P) =
      (∑ y : β, MvPolynomial.X (idx a x) * ((if b = c ∧ x = y then 1 else 0) *
        MvPolynomial.pderiv (idx d y) P)) +
      ∑ y : β, MvPolynomial.X (idx a x) * MvPolynomial.X (idx c y) *
        MvPolynomial.pderiv (idx b x) (MvPolynomial.pderiv (idx d y) P) := fun x => by
    rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [MvPolynomial.pderiv_mul]
    have hp : MvPolynomial.pderiv (idx b x) (MvPolynomial.X (idx c y) : MvPolynomial σ K) =
        if b = c ∧ x = y then 1 else 0 := by
      by_cases h : b = c ∧ x = y
      · rcases h with ⟨rfl, rfl⟩
        simp
      · have hne : idx c y ≠ idx b x := fun heq =>
          h ⟨(hinj _ _ _ _ heq).1.symm, (hinj _ _ _ _ heq).2.symm⟩
        simp [h, MvPolynomial.pderiv_X_of_ne hne]
    rw [hp]
    ring
  simp_rw [hexp, Finset.sum_add_distrib]
  congr 1
  by_cases hbc : b = c
  · subst hbc
    simp only [↓reduceIte, true_and]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp
    · exact fun y _ hyx => by simp [hyx.symm]
    · exact fun hx => absurd (Finset.mem_univ x) hx
  · simp [hbc]
private theorem leftGen_comp_apply (K : Type*) [CommRing K] {n M : ℕ} (a b c d : Fin n)
    (P : MvPolynomial (Fin n × Fin M) K) :
    (leftGen K n M a b * leftGen K n M c d) P = (if b = c then leftGen K n M a d P else 0) +
      ∑ k : Fin M, ∑ l : Fin M, MvPolynomial.X (a, k) * MvPolynomial.X (c, l) *
        MvPolynomial.pderiv (b, k) (MvPolynomial.pderiv (d, l) P) := by
  rw [mul_apply_eq_comp, leftGen_apply, leftGen_apply,
    frame_comp Prod.mk (fun _ _ _ _ h => Prod.mk.inj h) a b c d P]
  by_cases h : b = c
  · simp [h, leftGen_apply]
  · simp [h]
private theorem rightGen_comp_apply (K : Type*) [CommRing K] {n M : ℕ} (k l r s : Fin M)
    (P : MvPolynomial (Fin n × Fin M) K) :
    (rightGen K n M k l * rightGen K n M r s) P = (if l = r then rightGen K n M k s P else 0) +
      ∑ a : Fin n, ∑ b : Fin n, MvPolynomial.X (a, k) * MvPolynomial.X (b, r) *
        MvPolynomial.pderiv (a, l) (MvPolynomial.pderiv (b, s) P) := by
  rw [mul_apply_eq_comp, rightGen_apply, rightGen_apply,
    frame_comp (fun x a => (a, x)) (fun _ _ _ _ h => ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩)
      k l r s P]
  by_cases h : l = r
  · simp [h, rightGen_apply]
  · simp [h]
private theorem frame_lie {K α β σ : Type*} [CommRing K] [Fintype β] [DecidableEq α]
    (idx : α → β → σ) (hinj : ∀ a₁ a₂ x₁ x₂, idx a₁ x₁ = idx a₂ x₂ → a₁ = a₂ ∧ x₁ = x₂)
    (E : α → α → Module.End K (MvPolynomial σ K))
    (hE : ∀ a b P, E a b P = ∑ x : β, MvPolynomial.X (idx a x) * MvPolynomial.pderiv (idx b x) P)
    (a b c d : α) :
    E a b * E c d - E c d * E a b =
      (if b = c then E a d else 0) - (if d = a then E c b else 0) := by
  classical
  refine LinearMap.ext fun P => ?_
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hE, hE, hE, hE,
    frame_comp idx hinj a b c d P, frame_comp idx hinj c d a b P]
  have hquad : (∑ x : β, ∑ y : β, MvPolynomial.X (idx a x) * MvPolynomial.X (idx c y) *
        MvPolynomial.pderiv (idx b x) (MvPolynomial.pderiv (idx d y) P)) =
      ∑ y : β, ∑ x : β, MvPolynomial.X (idx c y) * MvPolynomial.X (idx a x) *
        MvPolynomial.pderiv (idx d y) (MvPolynomial.pderiv (idx b x) P) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [MvPolynomial.pderiv_comm (idx b x) (idx d y) P]
    ring
  rw [hquad]
  by_cases hbc : b = c
  · by_cases hda : d = a
    · simp only [hbc, hda, ↓reduceIte, LinearMap.sub_apply, hE]
      ring
    · simp [hbc, hda, hE]
  · by_cases hda : d = a
    · simp [hbc, hda, hE]
    · simp [hbc, hda]
private theorem add_alg_lie {K E : Type*} [CommRing K] [Ring E] [Algebra K E]
    (X Y : E) (α β : K) :
    (X + algebraMap K E α) * (Y + algebraMap K E β) -
      (Y + algebraMap K E β) * (X + algebraMap K E α) = X * Y - Y * X := by
  simp only [add_mul, mul_add, Algebra.commutes α Y, Algebra.commutes β X,
    ← RingHom.map_mul, mul_comm α β]
  abel
private theorem add_alg_comm {K E : Type*} [CommRing K] [Ring E] [Algebra K E]
    {X Y : E} (h : X * Y = Y * X) (α β : K) :
    (X + algebraMap K E α) * (Y + algebraMap K E β) =
      (Y + algebraMap K E β) * (X + algebraMap K E α) := by
  simp only [add_mul, mul_add, h, Algebra.commutes α Y, Algebra.commutes β X,
    ← RingHom.map_mul, mul_comm α β]
  abel
private theorem end_neg_mul_neg {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (A B : Module.End K V) : (-A) * (-B) = A * B :=
  LinearMap.ext fun _ => by simp [mul_apply_eq_comp]
private theorem shift_gen_lie {K A α : Type*} [CommRing K] [Ring A] [Algebra K A] [DecidableEq α]
    (E : α → α → A)
    (hE : ∀ a b c d, E a b * E c d - E c d * E a b =
      (if b = c then E a d else 0) - (if d = a then E c b else 0))
    (s : K) (a b c d : α) :
    (E a b + algebraMap K A (if a = b then s else 0)) *
        (E c d + algebraMap K A (if c = d then s else 0)) -
      (E c d + algebraMap K A (if c = d then s else 0)) *
        (E a b + algebraMap K A (if a = b then s else 0)) =
      (if b = c then E a d + algebraMap K A (if a = d then s else 0) else 0) -
        (if d = a then E c b + algebraMap K A (if c = b then s else 0) else 0) := by
  rw [add_alg_lie, hE]
  by_cases hbc : b = c
  · subst hbc
    by_cases hda : d = a
    · subst hda
      simp only [↓reduceIte]
      abel
    · have had : a ≠ d := Ne.symm hda
      simp only [hda, had, ↓reduceIte, map_zero, add_zero, sub_zero]
  · by_cases hda : d = a
    · subst hda
      have hcb : c ≠ b := Ne.symm hbc
      simp only [hbc, hcb, ↓reduceIte, map_zero, add_zero, zero_sub]
    · simp only [hbc, hda, ↓reduceIte]
/-- Exact `gl_n` Lie bracket for `leftGen`. -/
theorem leftGen_comm (K : Type*) [CommRing K] (n M : ℕ) (a b c d : Fin n) :
    leftGen K n M a b * leftGen K n M c d - leftGen K n M c d * leftGen K n M a b =
      (if b = c then leftGen K n M a d else 0) - (if d = a then leftGen K n M c b else 0) :=
  frame_lie Prod.mk (fun _ _ _ _ h => Prod.mk.inj h) (leftGen K n M) (leftGen_apply K n M) a b c d
/-- Exact `gl_M` Lie bracket for `rightGen`. -/
theorem rightGen_comm (K : Type*) [CommRing K] (n M : ℕ) (k l r s : Fin M) :
    rightGen K n M k l * rightGen K n M r s - rightGen K n M r s * rightGen K n M k l =
      (if l = r then rightGen K n M k s else 0) - (if s = k then rightGen K n M r l else 0) :=
  frame_lie (fun x u => (u, x)) (fun _ _ _ _ h => ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩)
    (rightGen K n M) (rightGen_apply K n M) k l r s
/-- Exact Lie brackets for `leftShiftGen`, `rightShiftGen`, and `rightContraGen`. -/
theorem shiftGen_comm (K : Type*) [Field K] [CharZero K] (n M : ℕ)
    (a b c d : Fin n) (k l r s : Fin M) :
    leftShiftGen K n M a b * leftShiftGen K n M c d -
        leftShiftGen K n M c d * leftShiftGen K n M a b =
      (if b = c then leftShiftGen K n M a d else 0) -
        (if d = a then leftShiftGen K n M c b else 0) ∧
    rightShiftGen K n M k l * rightShiftGen K n M r s -
        rightShiftGen K n M r s * rightShiftGen K n M k l =
      (if l = r then rightShiftGen K n M k s else 0) -
        (if s = k then rightShiftGen K n M r l else 0) ∧
    rightContraGen K n M k l * rightContraGen K n M r s -
        rightContraGen K n M r s * rightContraGen K n M k l =
      (if l = r then rightContraGen K n M k s else 0) -
        (if s = k then rightContraGen K n M r l else 0) := by
  have hRS : ∀ u v w x : Fin M, rightShiftGen K n M u v * rightShiftGen K n M w x -
      rightShiftGen K n M w x * rightShiftGen K n M u v =
      (if v = w then rightShiftGen K n M u x else 0) -
        (if x = u then rightShiftGen K n M w v else 0) :=
    shift_gen_lie (rightGen K n M) (rightGen_comm K n M) ((n : K) * (2 : K)⁻¹)
  refine ⟨shift_gen_lie (leftGen K n M) (leftGen_comm K n M) ((M : K) * (2 : K)⁻¹) a b c d,
    hRS k l r s, ?_⟩
  simp only [rightContra_eq_neg_shift, end_neg_mul_neg, hRS]
  by_cases hlr : l = r
  · subst hlr
    by_cases hsk : s = k
    · subst hsk
      simp only [↓reduceIte]
      abel
    · simp [hsk, Ne.symm hsk]
  · by_cases hsk : s = k
    · subst hsk
      simp [hlr, Ne.symm hlr]
    · simp [hlr, hsk, Ne.symm hlr, Ne.symm hsk]
private theorem cross_comp {K α β σ : Type*} [CommRing K] [Fintype α] [Fintype β]
    (idx : α → β → σ) (hinj : ∀ a₁ a₂ x₁ x₂, idx a₁ x₁ = idx a₂ x₂ → a₁ = a₂ ∧ x₁ = x₂)
    (a b : α) (k l : β) (P : MvPolynomial σ K) :
    (∑ x : β, MvPolynomial.X (idx a x) * MvPolynomial.pderiv (idx b x)
      (∑ c : α, MvPolynomial.X (idx c k) * MvPolynomial.pderiv (idx c l) P)) =
      MvPolynomial.X (idx a k) * MvPolynomial.pderiv (idx b l) P + ∑ x : β, ∑ c : α,
        MvPolynomial.X (idx a x) * MvPolynomial.X (idx c k) *
          MvPolynomial.pderiv (idx b x) (MvPolynomial.pderiv (idx c l) P) := by
  classical
  have hexp : ∀ x : β, MvPolynomial.X (idx a x) * MvPolynomial.pderiv (idx b x)
        (∑ c : α, MvPolynomial.X (idx c k) * MvPolynomial.pderiv (idx c l) P) =
      (∑ c : α, MvPolynomial.X (idx a x) * ((if b = c ∧ x = k then 1 else 0) *
        MvPolynomial.pderiv (idx c l) P)) +
      ∑ c : α, MvPolynomial.X (idx a x) * MvPolynomial.X (idx c k) *
        MvPolynomial.pderiv (idx b x) (MvPolynomial.pderiv (idx c l) P) := fun x => by
    rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [MvPolynomial.pderiv_mul]
    have hp : MvPolynomial.pderiv (idx b x) (MvPolynomial.X (idx c k) : MvPolynomial σ K) =
        if b = c ∧ x = k then 1 else 0 := by
      by_cases h : b = c ∧ x = k
      · rcases h with ⟨rfl, rfl⟩
        simp
      · have hne : idx c k ≠ idx b x := fun heq =>
          h ⟨(hinj _ _ _ _ heq).1.symm, (hinj _ _ _ _ heq).2.symm⟩
        simp [h, MvPolynomial.pderiv_X_of_ne hne]
    rw [hp]
    ring
  simp_rw [hexp, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single b]
    · simp
    · exact fun c _ hcb => by simp [hcb.symm]
    · exact fun hb => absurd (Finset.mem_univ b) hb
  · exact fun x _ hxk => by simp [hxk]
  · exact fun hk => absurd (Finset.mem_univ k) hk
/-- Mutual commutativity `[E^{(L)}_{a,b}, E^{(R)}_{k,l}] = 0` of left and right generators. -/
theorem leftGen_comm_rightGen (K : Type*) [CommRing K] (n M : ℕ) (a b : Fin n) (k l : Fin M) :
    leftGen K n M a b * rightGen K n M k l = rightGen K n M k l * leftGen K n M a b := by
  refine LinearMap.ext fun P => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, leftGen_apply, rightGen_apply, rightGen_apply]
  simp_rw [leftGen_apply]
  rw [cross_comp Prod.mk (fun _ _ _ _ h => Prod.mk.inj h) a b k l P,
    cross_comp (fun x c => (c, x)) (fun _ _ _ _ h => ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩)
      k l a b P, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
  rw [MvPolynomial.pderiv_comm (b, x) (c, l) P]
  ring
/-- Mutual commutativity of `leftShiftGen` with both `rightShiftGen` and `rightContraGen`. -/
theorem leftShift_comm_right (K : Type*) [Field K] [CharZero K] (n M : ℕ)
    (a b : Fin n) (k l : Fin M) :
    leftShiftGen K n M a b * rightShiftGen K n M k l =
        rightShiftGen K n M k l * leftShiftGen K n M a b ∧
      leftShiftGen K n M a b * rightContraGen K n M k l =
        rightContraGen K n M k l * leftShiftGen K n M a b := by
  have hs : ∀ u v : Fin M, leftShiftGen K n M a b * rightShiftGen K n M u v =
      rightShiftGen K n M u v * leftShiftGen K n M a b := fun u v =>
    add_alg_comm (leftGen_comm_rightGen K n M a b u v) _ _
  refine ⟨hs k l, ?_⟩
  rw [rightContra_eq_neg_shift]
  have h1 : leftShiftGen K n M a b * (-(rightShiftGen K n M l k)) =
      -(leftShiftGen K n M a b * rightShiftGen K n M l k) :=
    LinearMap.ext fun _ => by simp [mul_apply_eq_comp]
  have h2 : (-(rightShiftGen K n M l k)) * leftShiftGen K n M a b =
      -(rightShiftGen K n M l k * leftShiftGen K n M a b) :=
    LinearMap.ext fun _ => by simp [mul_apply_eq_comp]
  rw [h1, h2, hs l k]
end OscillatorOperators
section CentralOperatorsAndCapelli
private theorem sum4_swap {α β M₀ : Type*} [Fintype α] [Fintype β] [AddCommMonoid M₀]
    (F : α → α → β → β → M₀) : (∑ a : α, ∑ b : α, ∑ k : β, ∑ l : β, F a b k l) =
      ∑ k : β, ∑ l : β, ∑ a : α, ∑ b : α, F a b k l :=
  ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).trans
    ((Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))
/-- Total matrix Euler operator `E = ∑_{(a,k)} x_{a,k} ∂_{a,k}`. -/
noncomputable def eulerOp (K : Type*) [CommRing K] (n M : ℕ) :
    Module.End K (MvPolynomial (Fin n × Fin M) K) :=
  ∑ p : Fin n × Fin M, coordMul K n M p.1 p.2 * coordDeriv K n M p.1 p.2
/-- Left `gl_n` central trace `∑_a E^{(L)}_{a,a}`. -/
noncomputable def leftEuler (K : Type*) [CommRing K] (n M : ℕ) :
    Module.End K (MvPolynomial (Fin n × Fin M) K) := ∑ a : Fin n, leftGen K n M a a
/-- Right `gl_M` central trace `∑_k E^{(R)}_{k,k}`. -/
noncomputable def rightEuler (K : Type*) [CommRing K] (n M : ℕ) :
    Module.End K (MvPolynomial (Fin n × Fin M) K) := ∑ k : Fin M, rightGen K n M k k
/-- Degree-one oscillator center match: `leftEuler` and `rightEuler` both equal `eulerOp`. -/
theorem eulerOp_eq_traces (K : Type*) [CommRing K] (n M : ℕ) :
    leftEuler K n M = eulerOp K n M ∧
      rightEuler K n M = eulerOp K n M ∧
      leftEuler K n M = rightEuler K n M := by
  have hL : leftEuler K n M = eulerOp K n M := LinearMap.ext fun P => by
    simp only [leftEuler, eulerOp, coordMul, coordDeriv, LinearMap.sum_apply, mul_apply_eq_comp,
      leftGen_apply]
    exact (Fintype.sum_prod_type fun p : Fin n × Fin M =>
      MvPolynomial.X p * MvPolynomial.pderiv p P).symm
  have hR : rightEuler K n M = eulerOp K n M := LinearMap.ext fun P => by
    simp only [rightEuler, eulerOp, coordMul, coordDeriv, LinearMap.sum_apply, mul_apply_eq_comp,
      rightGen_apply]
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type fun p : Fin n × Fin M =>
      MvPolynomial.X p * MvPolynomial.pderiv p P).symm
  exact ⟨hL, hR, hL.trans hR.symm⟩
/-- On any homogeneous polynomial of total degree `d`, `eulerOp` acts by scalar `d`. -/
theorem eulerOp_isHomogeneous (K : Type*) [CommRing K] {n M d : ℕ}
    {P : MvPolynomial (Fin n × Fin M) K} (hP : P.IsHomogeneous d) : eulerOp K n M P = d • P := by
  simp only [eulerOp, coordMul, coordDeriv, LinearMap.sum_apply, mul_apply_eq_comp]
  exact hP.sum_X_mul_pderiv
/-- Metaplectic trace match: `∑_a L_{a,a} = ∑_k R_{k,k}` and `∑_a L_{a,a} = -∑_k R̃_{k,k}`. -/
theorem leftShiftTrace_eq_right (K : Type*) [Field K] [CharZero K] (n M : ℕ) :
    (∑ a : Fin n, leftShiftGen K n M a a) = (∑ k : Fin M, rightShiftGen K n M k k) ∧
      (∑ a : Fin n, leftShiftGen K n M a a) = -(∑ k : Fin M, rightContraGen K n M k k) := by
  have hns : ∀ (r : ℕ) (c : K),
      r • algebraMap K (Module.End K (MvPolynomial (Fin n × Fin M) K)) c =
        algebraMap K _ ((r : K) * c) := fun r c => by
    rw [nsmul_eq_mul, ← map_natCast (algebraMap K _), ← RingHom.map_mul]
  have hL : (∑ a : Fin n, leftShiftGen K n M a a) =
      leftEuler K n M + algebraMap K _ ((n : K) * ((M : K) * (2 : K)⁻¹)) := by
    simp only [leftShiftGen, invOf_eq_inv, ↓reduceIte, Finset.sum_add_distrib, leftEuler,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns]
  have hR : (∑ k : Fin M, rightShiftGen K n M k k) =
      rightEuler K n M + algebraMap K _ ((M : K) * ((n : K) * (2 : K)⁻¹)) := by
    simp only [rightShiftGen, invOf_eq_inv, ↓reduceIte, Finset.sum_add_distrib, rightEuler,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns]
  have hC : -(∑ k : Fin M, rightContraGen K n M k k) = ∑ k : Fin M, rightShiftGen K n M k k := by
    simp only [rightContra_eq_neg_shift, Finset.sum_neg_distrib, neg_neg]
  have hcomm : (n : K) * ((M : K) * (2 : K)⁻¹) = (M : K) * ((n : K) * (2 : K)⁻¹) := by ring
  rw [hC, hL, hR, (eulerOp_eq_traces K n M).2.2, hcomm]
  exact ⟨rfl, rfl⟩
/-- Unshifted left quadratic Casimir `C_2^{(L)} = ∑_{a,b} E^{(L)}_{a,b} E^{(L)}_{b,a}`. -/
noncomputable def leftCasimir (K : Type*) [CommRing K] (n M : ℕ) :
    Module.End K (MvPolynomial (Fin n × Fin M) K) :=
  ∑ a : Fin n, ∑ b : Fin n, leftGen K n M a b * leftGen K n M b a
/-- Unshifted right quadratic Casimir `C_2^{(R)} = ∑_{k,l} E^{(R)}_{k,l} E^{(R)}_{l,k}`. -/
noncomputable def rightCasimir (K : Type*) [CommRing K] (n M : ℕ) :
    Module.End K (MvPolynomial (Fin n × Fin M) K) :=
  ∑ k : Fin M, ∑ l : Fin M, rightGen K n M k l * rightGen K n M l k
/-- Centrality of `leftCasimir` with respect to both `leftGen` and `rightGen`. -/
theorem leftCasimir_central (K : Type*) [CommRing K] (n M : ℕ) (c d : Fin n) (k l : Fin M) :
    leftCasimir K n M * leftGen K n M c d = leftGen K n M c d * leftCasimir K n M ∧
      leftCasimir K n M * rightGen K n M k l = rightGen K n M k l * leftCasimir K n M := by
  refine ⟨?_, ?_⟩
  · have hstep : ∀ A B C : Module.End K (MvPolynomial (Fin n × Fin M) K),
        A * B * C - C * (A * B) = A * (B * C - C * B) + (A * C - C * A) * B := fun A B C => by
      rw [mul_sub, sub_mul, mul_assoc, mul_assoc]
      abel
    suffices h0 : leftCasimir K n M * leftGen K n M c d -
        leftGen K n M c d * leftCasimir K n M = 0 from sub_eq_zero.mp h0
    rw [leftCasimir, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, hstep, leftGen_comm,
      mul_sub, sub_mul, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have hs₁ : (∑ x : Fin n, ∑ y : Fin n, if x = c then leftGen K n M x y * leftGen K n M y d
        else 0) = ∑ y : Fin n, leftGen K n M c y * leftGen K n M y d := by simp [Finset.sum_ite_eq']
    have hs₂ : (∑ x : Fin n, ∑ y : Fin n, if d = y then leftGen K n M x y * leftGen K n M c x
        else 0) = ∑ x : Fin n, leftGen K n M x d * leftGen K n M c x :=
      Finset.sum_congr rfl fun _ _ => by simp [Finset.sum_ite_eq]
    have hs₃ : (∑ x : Fin n, ∑ y : Fin n, if y = c then leftGen K n M x d * leftGen K n M y x
        else 0) = ∑ x : Fin n, leftGen K n M x d * leftGen K n M c x :=
      Finset.sum_congr rfl fun _ _ => by simp [Finset.sum_ite_eq']
    have hs₄ : (∑ x : Fin n, ∑ y : Fin n, if d = x then leftGen K n M c y * leftGen K n M y x
        else 0) = ∑ y : Fin n, leftGen K n M c y * leftGen K n M y d := by simp [Finset.sum_ite_eq]
    rw [hs₁, hs₂, hs₃, hs₄]
    abel
  · simp only [leftCasimir, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc, leftGen_comm_rightGen, ← mul_assoc, leftGen_comm_rightGen, mul_assoc]
/-- **Quantum Capelli Casimir Match**: `C_2^{(R)} = C_2^{(L)} + (M - n) E`. -/
theorem rightCasimir_eq_leftCasimir (K : Type*) [CommRing K] (n M : ℕ) :
    rightCasimir K n M = leftCasimir K n M + ((M : K) - (n : K)) • leftEuler K n M := by
  refine LinearMap.ext fun P => ?_
  have hL : leftCasimir K n M P = (n : K) • leftEuler K n M P +
      ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin M, ∑ l : Fin M,
        MvPolynomial.X (a, k) * MvPolynomial.X (b, l) *
          MvPolynomial.pderiv (b, k) (MvPolynomial.pderiv (a, l) P) := by
    simp only [leftCasimir, LinearMap.sum_apply, leftGen_comp_apply, ↓reduceIte,
      Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul K, leftEuler, LinearMap.sum_apply]
  have hR : rightCasimir K n M P = (M : K) • leftEuler K n M P +
      ∑ k : Fin M, ∑ l : Fin M, ∑ a : Fin n, ∑ b : Fin n,
        MvPolynomial.X (a, k) * MvPolynomial.X (b, l) *
          MvPolynomial.pderiv (a, l) (MvPolynomial.pderiv (b, k) P) := by
    simp only [rightCasimir, LinearMap.sum_apply, rightGen_comp_apply, ↓reduceIte,
      Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul K, ← LinearMap.sum_apply, ← rightEuler,
      ← (eulerOp_eq_traces K n M).2.2]
  have hquad : (∑ k : Fin M, ∑ l : Fin M, ∑ a : Fin n, ∑ b : Fin n,
        MvPolynomial.X (a, k) * MvPolynomial.X (b, l) *
          MvPolynomial.pderiv (a, l) (MvPolynomial.pderiv (b, k) P)) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin M, ∑ l : Fin M,
        MvPolynomial.X (a, k) * MvPolynomial.X (b, l) *
          MvPolynomial.pderiv (b, k) (MvPolynomial.pderiv (a, l) P) := by
    rw [← sum4_swap]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [MvPolynomial.pderiv_comm (a, l) (b, k) P]
  rw [LinearMap.add_apply, LinearMap.smul_apply, hR, hL, hquad, sub_smul]
  abel
/-- Metaplectic-shifted left quadratic Casimir `∑_{a,b} L_{a,b} L_{b,a}`. -/
noncomputable def leftShiftCasimir (K : Type*) [Field K] [CharZero K] (n M : ℕ) :
    Module.End K (MvPolynomial (Fin n × Fin M) K) :=
  ∑ a : Fin n, ∑ b : Fin n, leftShiftGen K n M a b * leftShiftGen K n M b a
/-- Metaplectic-shifted right quadratic Casimir `∑_{k,l} R_{k,l} R_{l,k}`. -/
noncomputable def rightShiftCasimir (K : Type*) [Field K] [CharZero K] (n M : ℕ) :
    Module.End K (MvPolynomial (Fin n × Fin M) K) :=
  ∑ k : Fin M, ∑ l : Fin M, rightShiftGen K n M k l * rightShiftGen K n M l k
/-- Contragredient unitary right quadratic Casimir `∑_{k,l} R̃_{k,l} R̃_{l,k}`. -/
noncomputable def rightContraCasimir (K : Type*) [Field K] [CharZero K] (n M : ℕ) :
    Module.End K (MvPolynomial (Fin n × Fin M) K) :=
  ∑ k : Fin M, ∑ l : Fin M, rightContraGen K n M k l * rightContraGen K n M l k
private theorem add_alg_sq {K E : Type*} [CommRing K] [Ring E] [Algebra K E] (X : E) (α : K) :
    (X + algebraMap K E α) * (X + algebraMap K E α) =
      X * X + (2 * α) • X + algebraMap K E (α ^ 2) := by
  have h2 : (2 * α) • X = algebraMap K E α * X + X * algebraMap K E α := by
    rw [two_mul, add_smul, Algebra.smul_def, Algebra.commutes α X]
  rw [add_mul, mul_add, mul_add, ← RingHom.map_mul, sq α, h2]
  abel
private theorem shift_casimir_expand {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    (r : ℕ) (E : Fin r → Fin r → A) (c : K) :
    (∑ x : Fin r, ∑ y : Fin r,
      (E x y + algebraMap K A (if x = y then c * (2 : K)⁻¹ else 0)) *
        (E y x + algebraMap K A (if y = x then c * (2 : K)⁻¹ else 0))) =
      (∑ x : Fin r, ∑ y : Fin r, E x y * E y x) + c • (∑ x : Fin r, E x x) +
        algebraMap K A ((r : K) * (c * (2 : K)⁻¹) ^ 2) := by
  have hns : ∀ (m : ℕ) (u : K), m • algebraMap K A u = algebraMap K A ((m : K) * u) := fun m u => by
    rw [nsmul_eq_mul, ← map_natCast (algebraMap K A), ← RingHom.map_mul]
  have ht : ∀ x y : Fin r,
      (E x y + algebraMap K A (if x = y then c * (2 : K)⁻¹ else 0)) *
        (E y x + algebraMap K A (if y = x then c * (2 : K)⁻¹ else 0)) =
      E x y * E y x + if x = y then c • E x x + algebraMap K A ((c * (2 : K)⁻¹) ^ 2) else 0 :=
    fun x y => by
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, add_alg_sq]
        have h2 : (2 : K) * (c * (2 : K)⁻¹) = c := by field_simp
        rw [h2, add_assoc]
      · simp [hxy, Ne.symm hxy]
  simp only [ht, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.smul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hns, add_assoc]
/-- **Metaplectic-Shifted Casimir Match**: `rightContraCasimir = rightShiftCasimir` and
`rightShiftCasimir = leftShiftCasimir - n * M * (M - n) / 4`. -/
theorem shiftCasimir_capelli_match (K : Type*) [Field K] [CharZero K] (n M : ℕ) :
    rightContraCasimir K n M = rightShiftCasimir K n M ∧
      rightShiftCasimir K n M = leftShiftCasimir K n M -
        algebraMap K (Module.End K (MvPolynomial (Fin n × Fin M) K))
          ((n : K) * (M : K) * ((M : K) - (n : K)) * (4 : K)⁻¹) := by
  have hC : rightContraCasimir K n M = rightShiftCasimir K n M := by
    rw [rightContraCasimir, rightShiftCasimir, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [rightContra_eq_neg_shift, rightContra_eq_neg_shift, end_neg_mul_neg]
  refine ⟨hC, ?_⟩
  have hL : leftShiftCasimir K n M = leftCasimir K n M + (M : K) • leftEuler K n M +
      algebraMap K _ ((n : K) * ((M : K) * (2 : K)⁻¹) ^ 2) :=
    shift_casimir_expand n (leftGen K n M) (M : K)
  have hR : rightShiftCasimir K n M = rightCasimir K n M + (n : K) • rightEuler K n M +
      algebraMap K _ ((M : K) * ((n : K) * (2 : K)⁻¹) ^ 2) :=
    shift_casimir_expand M (rightGen K n M) (n : K)
  have hE : ((M : K) - (n : K)) • leftEuler K n M + (n : K) • leftEuler K n M =
      (M : K) • leftEuler K n M := by rw [← add_smul, sub_add_cancel]
  have hsc : (M : K) * ((n : K) * (2 : K)⁻¹) ^ 2 = (n : K) * ((M : K) * (2 : K)⁻¹) ^ 2 -
      (n : K) * (M : K) * ((M : K) - (n : K)) * (4 : K)⁻¹ := by
    field_simp
    ring
  rw [hR, rightCasimir_eq_leftCasimir, ← (eulerOp_eq_traces K n M).2.2, hL, hsc, map_sub]
  have hassoc : leftCasimir K n M + ((M : K) - (n : K)) • leftEuler K n M +
      (n : K) • leftEuler K n M = leftCasimir K n M + (M : K) • leftEuler K n M := by
    rw [add_assoc, hE]
  rw [hassoc]
  abel
/-- Degree-two elementary-symmetric left Capelli central operator. -/
noncomputable def leftCapelliTwo (K : Type*) [CommRing K] (n M : ℕ) :
    Module.End K (MvPolynomial (Fin n × Fin M) K) :=
  ∑ a : Fin n, ∑ b : Fin n, if a < b then
    (leftGen K n M a a + 1) * leftGen K n M b b - leftGen K n M b a * leftGen K n M a b else 0
/-- Degree-two elementary-symmetric right Capelli central operator. -/
noncomputable def rightCapelliTwo (K : Type*) [CommRing K] (n M : ℕ) :
    Module.End K (MvPolynomial (Fin n × Fin M) K) :=
  ∑ k : Fin M, ∑ l : Fin M, if k < l then
    (rightGen K n M k k + 1) * rightGen K n M l l - rightGen K n M l k * rightGen K n M k l else 0
private theorem sum_lt_pair_symm {α M₀ : Type*} [LinearOrder α] [Fintype α] [AddCommGroup M₀]
    (f : α → α → M₀) (hdiag : ∀ x, f x x = 0) :
    (∑ x : α, ∑ y : α, f x y) = ∑ x : α, ∑ y : α, if x < y then f x y + f y x else 0 := by
  have hsplit : ∀ x y : α, f x y = (if x < y then f x y else 0) + (if y < x then f x y else 0) :=
    fun x y => by
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · simp [hlt, lt_asymm hlt]
      · simp [hdiag x]
      · simp [hgt, lt_asymm hgt]
  have h1 : (∑ x : α, ∑ y : α, f x y) = (∑ x : α, ∑ y : α, if x < y then f x y else 0) +
      ∑ x : α, ∑ y : α, if y < x then f x y else 0 := by
    simp_rw [← Finset.sum_add_distrib, ← hsplit]
  rw [h1, Finset.sum_comm (f := fun x y => if y < x then f x y else 0), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x < y
  · simp [hxy]
  · simp [hxy]
private theorem frame_capelliMinor {K α β σ : Type*} [CommRing K] [DecidableEq α]
    [LinearOrder β] [Fintype β] (idx : α → β → σ)
    (E : α → α → Module.End K (MvPolynomial σ K))
    (hcomp : ∀ a b c d P, (E a b * E c d) P = (if b = c then E a d P else 0) +
      ∑ x : β, ∑ y : β, MvPolynomial.X (idx a x) * MvPolynomial.X (idx c y) *
        MvPolynomial.pderiv (idx b x) (MvPolynomial.pderiv (idx d y) P))
    {a b : α} (hne : a ≠ b) (P : MvPolynomial σ K) :
    (((E a a + 1) * E b b - E b a * E a b) P) = ∑ x : β, ∑ y : β, if x < y then
      (MvPolynomial.X (idx a x) * MvPolynomial.X (idx b y) -
        MvPolynomial.X (idx a y) * MvPolynomial.X (idx b x)) *
        (MvPolynomial.pderiv (idx a x) (MvPolynomial.pderiv (idx b y) P) -
          MvPolynomial.pderiv (idx a y) (MvPolynomial.pderiv (idx b x) P)) else 0 := by
  simp only [LinearMap.sub_apply, add_mul, one_mul, LinearMap.add_apply, hcomp, hne, ↓reduceIte,
    zero_add]
  have hsub : (∑ x : β, ∑ y : β, MvPolynomial.X (idx a x) * MvPolynomial.X (idx b y) *
        MvPolynomial.pderiv (idx a x) (MvPolynomial.pderiv (idx b y) P) + E b b P -
      (E b b P + ∑ x : β, ∑ y : β, MvPolynomial.X (idx b x) * MvPolynomial.X (idx a y) *
        MvPolynomial.pderiv (idx a x) (MvPolynomial.pderiv (idx b y) P))) =
      ∑ x : β, ∑ y : β, (MvPolynomial.X (idx a x) * MvPolynomial.X (idx b y) -
        MvPolynomial.X (idx b x) * MvPolynomial.X (idx a y)) *
          MvPolynomial.pderiv (idx a x) (MvPolynomial.pderiv (idx b y) P) := by
    have hc : ∀ u v w : MvPolynomial σ K, (u + w) - (w + v) = u - v := fun _ _ _ => by abel
    rw [hc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsub, sum_lt_pair_symm]
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x < y
    · simp only [hxy, ↓reduceIte]
      ring
    · simp [hxy]
  · exact fun _ => by ring
/-- **Degree-Two Elementary-Symmetric Capelli Center Match**: `leftCapelliTwo = rightCapelliTwo`. -/
theorem capelliTwo_match (K : Type*) [CommRing K] (n M : ℕ) :
    leftCapelliTwo K n M = rightCapelliTwo K n M := by
  refine LinearMap.ext fun P => ?_
  let φ : Fin n → Fin n → Fin M → Fin M → MvPolynomial (Fin n × Fin M) K := fun a b k l =>
    (MvPolynomial.X (a, k) * MvPolynomial.X (b, l) -
      MvPolynomial.X (a, l) * MvPolynomial.X (b, k)) *
      (MvPolynomial.pderiv (a, k) (MvPolynomial.pderiv (b, l) P) -
        MvPolynomial.pderiv (a, l) (MvPolynomial.pderiv (b, k) P))
  have hL : leftCapelliTwo K n M P = ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin M, ∑ l : Fin M,
      if a < b ∧ k < l then φ a b k l else 0 := by
    simp only [leftCapelliTwo, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte, frame_capelliMinor Prod.mk (leftGen K n M) (leftGen_comp_apply K)
        (ne_of_lt hab) P, true_and, φ]
    · simp [hab]
  have hR : rightCapelliTwo K n M P = ∑ k : Fin M, ∑ l : Fin M, ∑ a : Fin n, ∑ b : Fin n,
      if a < b ∧ k < l then φ a b k l else 0 := by
    simp only [rightCapelliTwo, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases hkl : k < l
    · simp only [hkl, ↓reduceIte, frame_capelliMinor (fun x a => (a, x)) (rightGen K n M)
        (rightGen_comp_apply K) (ne_of_lt hkl) P, and_true]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a < b
      · simp only [hab, ↓reduceIte, φ]
        rw [MvPolynomial.pderiv_comm (b, k) (a, l) P]
        ring
      · simp [hab]
    · simp [hkl]
  rw [hL, hR]
  exact sum4_swap fun a b k l => if a < b ∧ k < l then φ a b k l else 0
/-- Column-shifted `2 × 2` left Capelli determinant on `MvPolynomial (Fin 2 × Fin M) K`. -/
noncomputable def capelliDetTwo (K : Type*) [CommRing K] (M : ℕ) :
    Module.End K (MvPolynomial (Fin 2 × Fin M) K) :=
  (leftGen K 2 M 0 0 + 1) * leftGen K 2 M 1 1 - leftGen K 2 M 1 0 * leftGen K 2 M 0 1
/-- Coordinate `2 × 2` minor `x_{0,k} x_{1,l} - x_{0,l} x_{1,k}`. -/
noncomputable def minorTwo (K : Type*) [CommRing K] (M : ℕ) (k l : Fin M) :
    MvPolynomial (Fin 2 × Fin M) K :=
  MvPolynomial.X (0, k) * MvPolynomial.X (1, l) - MvPolynomial.X (0, l) * MvPolynomial.X (1, k)
/-- Differential `2 × 2` minor `∂_{0,k} ∂_{1,l} - ∂_{0,l} ∂_{1,k}`. -/
noncomputable def derivMinorTwo (K : Type*) [CommRing K] (M : ℕ) (k l : Fin M) :
    Module.End K (MvPolynomial (Fin 2 × Fin M) K) :=
  coordDeriv K 2 M 0 k * coordDeriv K 2 M 1 l - coordDeriv K 2 M 0 l * coordDeriv K 2 M 1 k
/-- Classical `2 × M` Cauchy-Binet Capelli identity and match with `leftCapelliTwo` and
`rightCapelliTwo`. -/
theorem capelliDetTwo_cauchyBinet (K : Type*) [CommRing K] (M : ℕ) :
    capelliDetTwo K M = leftCapelliTwo K 2 M ∧
      capelliDetTwo K M = rightCapelliTwo K 2 M ∧
      capelliDetTwo K M = ∑ k : Fin M, ∑ l : Fin M,
        if k < l then LinearMap.mulLeft K (minorTwo K M k l) * derivMinorTwo K M k l else 0 := by
  have h1 : capelliDetTwo K M = leftCapelliTwo K 2 M := by
    rw [leftCapelliTwo, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two]
    have h01 : (0 : Fin 2) < 1 := Fin.zero_lt_one
    have h10 : ¬ ((1 : Fin 2) < 0) := by decide
    simp [h01, h10, capelliDetTwo]
  refine ⟨h1, h1.trans (capelliTwo_match K 2 M), LinearMap.ext fun P => ?_⟩
  rw [capelliDetTwo, frame_capelliMinor Prod.mk (leftGen K 2 M) (leftGen_comp_apply K)
    (by decide : (0 : Fin 2) ≠ 1) P, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hkl : k < l
  · simp [hkl, minorTwo, derivMinorTwo, coordDeriv, mul_apply_eq_comp]
  · simp [hkl]
/-- Coordinate `3 × 3` minor `det_{a, j ∈ Fin 3} x_{a, cols(j)}`. -/
noncomputable def minorThree (K : Type*) [CommRing K] (M : ℕ) (cols : Fin 3 → Fin M) :
    MvPolynomial (Fin 3 × Fin M) K :=
  (Matrix.of fun a j : Fin 3 => MvPolynomial.X (a, cols j)).det

end CentralOperatorsAndCapelli

section PrzebindaAndHarishChandra

/-- Przebinda's half-integer string `ρ_d = ((d - 1)/2, (d - 3)/2, ..., -(d - 1)/2)`. -/
noncomputable def przebindaString (K : Type*) [Field K] [CharZero K] (d : ℕ) (j : Fin d) : K :=
  ((d : K) - 1 - 2 * (j : K)) * ⅟(2 : K)
/-- Rank-`(n, m)` complementary half-integer string `ρ_{m - n}` for `n ≤ m`. -/
noncomputable def przebindaComp (K : Type*) [Field K] [CharZero K] (n m : ℕ) (hn : n ≤ m)
    (j : Fin (m - n)) : K :=
  przebindaString K (m - n) ⟨j.1, Nat.lt_sub_of_add_lt
    (lt_of_lt_of_eq (Nat.add_lt_add_right j.2 n) (Nat.sub_add_cancel hn))⟩
/-- Reversal antisymmetry `ρ_d(rev j) = -ρ_d(j)` and zero sum `∑_j ρ_d(j) = 0`. -/
theorem przebindaString_rev_sum (K : Type*) [Field K] [CharZero K] (d : ℕ) :
    (∀ j : Fin d, przebindaString K d (Fin.rev j) = -przebindaString K d j) ∧
      (∑ j : Fin d, przebindaString K d j) = 0 := by
  have hrev : ∀ j : Fin d, przebindaString K d (Fin.rev j) = -przebindaString K d j := fun j => by
    have hjnat : (Fin.rev j : ℕ) + (j : ℕ) + 1 = d := by
      have hlt := j.isLt
      rw [Fin.val_rev]
      omega
    have hjK : ((Fin.rev j : ℕ) : K) + (j : K) + 1 = (d : K) := by exact_mod_cast hjnat
    simp only [przebindaString]
    have hsub : (d : K) - 1 - 2 * ((Fin.rev j : ℕ) : K) = -((d : K) - 1 - 2 * (j : K)) := by
      linear_combination -2 * hjK
    rw [hsub]
    ring
  refine ⟨hrev, ?_⟩
  let S := ∑ j : Fin d, przebindaString K d j
  have hneg : S = -S := by
    calc S = ∑ j : Fin d, przebindaString K d (Fin.revPerm j) :=
          (Equiv.sum_comp Fin.revPerm (przebindaString K d)).symm
      _ = ∑ j : Fin d, -przebindaString K d j := Finset.sum_congr rfl fun j _ => hrev j
      _ = -S := Finset.sum_neg_distrib _
  have h2 : (2 : K) * S = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : K))
/-- Exact norm-squared formula `∑_j ρ_d(j)^2 = d * (d^2 - 1) / 12`. -/
theorem przebindaString_sum_sq (K : Type*) [Field K] [CharZero K] (d : ℕ) :
    (∑ j : Fin d, (przebindaString K d j) ^ 2) = (d : K) * ((d : K) ^ 2 - 1) * (12 : K)⁻¹ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    have hsq : ∀ i : Fin d, (przebindaString K (d + 1) (Fin.castSucc i)) ^ 2 =
        (przebindaString K d i) ^ 2 + przebindaString K d i + (4 : K)⁻¹ := fun i => by
      simp only [przebindaString, invOf_eq_inv, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    have hlast : przebindaString K (d + 1) (Fin.last d) = -(d : K) * (2 : K)⁻¹ := by
      simp only [przebindaString, invOf_eq_inv, Fin.val_last, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    simp_rw [hsq, Finset.sum_add_distrib, ih, (przebindaString_rev_sum K d).2, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hlast]
    push_cast
    field_simp
    ring
/-- Spectral norm-squared discrepancy matching `-n * M * (M - n) / 4`. -/
theorem przebindaString_casimir_diff (K : Type*) [Field K] [CharZero K] {n M : ℕ} (hnM : n ≤ M) :
    (∑ j : Fin (M - n), (przebindaComp K n M hnM j) ^ 2) +
        (∑ a : Fin n, (przebindaString K n a) ^ 2) - (∑ k : Fin M, (przebindaString K M k) ^ 2) =
      -((n : K) * (M : K) * ((M : K) - (n : K)) * (4 : K)⁻¹) := by
  change (∑ j : Fin (M - n), (przebindaString K (M - n) j) ^ 2) + _ - _ = _
  rw [przebindaString_sum_sq, przebindaString_sum_sq, przebindaString_sum_sq, Nat.cast_sub hnM]
  field_simp
  ring
/-- Parabolic Levi splitting of `przebindaString K (d₁ + d₂)`. -/
theorem przebindaString_split (K : Type*) [Field K] [CharZero K] (d₁ d₂ : ℕ) :
    (∀ i : Fin d₁, przebindaString K (d₁ + d₂) (Fin.castAdd d₂ i) =
      przebindaString K d₁ i + (d₂ : K) * (2 : K)⁻¹) ∧
    (∀ k : Fin d₂, przebindaString K (d₁ + d₂) (Fin.natAdd d₁ k) =
      przebindaString K d₂ k - (d₁ : K) * (2 : K)⁻¹) := by
  refine ⟨fun i => ?_, fun k => ?_⟩
  · simp only [przebindaString, invOf_eq_inv, Fin.val_castAdd, Nat.cast_add]
    field_simp
    ring
  · simp only [przebindaString, invOf_eq_inv, Fin.val_natAdd, Nat.cast_add]
    field_simp
    ring
/-- Przebinda's spectral parameter lift `Φ_{n, M}(λ) = (λ_0, ..., λ_{n-1}, ρ_{M - n})`. -/
noncomputable def przebindaLift (K : Type*) [Field K] [CharZero K] (n M : ℕ) (hnM : n ≤ M)
    (lam : Fin n → K) (k : Fin M) : K :=
  if hk : (k : ℕ) < n then lam ⟨(k : ℕ), hk⟩ else przebindaComp K n M hnM ⟨(k : ℕ) - n, by omega⟩
/-- Monic spectral characteristic polynomial `∏_{i : Fin r} (X - C (μ i))`. -/
noncomputable def spectralPoly (K : Type*) [CommRing K] {r : ℕ} (μ : Fin r → K) : Polynomial K :=
  ∏ i : Fin r, (Polynomial.X - Polynomial.C (μ i))
/-- Weyl-group (`S_r`) invariance of `spectralPoly`. -/
theorem spectralPoly_perm (K : Type*) [CommRing K] {r : ℕ} (μ : Fin r → K)
    (σ : Equiv.Perm (Fin r)) : spectralPoly K (μ ∘ σ) = spectralPoly K μ :=
  Equiv.prod_comp σ fun i => Polynomial.X - Polynomial.C (μ i)
private noncomputable def splitFinEquiv {n M : ℕ} (hnM : n ≤ M) : Fin n ⊕ Fin (M - n) ≃ Fin M :=
  finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hnM)).toEquiv
private theorem multiset_map_univ_split {α : Type*} {n M : ℕ} (hnM : n ≤ M) (f : Fin M → α) :
    (Finset.univ : Finset (Fin M)).val.map f =
      (Finset.univ : Finset (Fin n)).val.map (fun a : Fin n => f ⟨a.1, a.2.trans_le hnM⟩) +
        (Finset.univ : Finset (Fin (M - n))).val.map
          (fun j : Fin (M - n) => f ⟨n + j.1, by omega⟩) := by
  classical
  have heq : (Finset.univ : Finset (Fin M)).val =
      (Finset.univ : Finset (Fin n ⊕ Fin (M - n))).val.map (splitFinEquiv hnM) :=
    Multiset.ext.mpr fun y => by
      rw [Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ y),
        ← (splitFinEquiv hnM).apply_symm_apply y,
        Multiset.count_map_eq_count' _ _ (splitFinEquiv hnM).injective,
        Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ _)]
  have hsum : (Finset.univ : Finset (Fin n ⊕ Fin (M - n))).val =
      (Finset.univ : Finset (Fin n)).val.map Sum.inl +
        (Finset.univ : Finset (Fin (M - n))).val.map Sum.inr := Multiset.ext.mpr fun x => by
    rw [Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ x), Multiset.count_add]
    cases x with
    | inl a => rw [Multiset.count_map_eq_count' _ _ Sum.inl_injective,
        Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ a),
        Multiset.count_eq_zero.mpr (by simp)]
    | inr b => rw [Multiset.count_eq_zero.mpr (by simp),
        Multiset.count_map_eq_count' _ _ Sum.inr_injective,
        Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ b)]
  simp only [heq, hsum, Multiset.map_add, Multiset.map_map, Function.comp_apply]
  exact congrArg₂ (· + ·)
    (Multiset.map_congr rfl fun a _ => congrArg f (Fin.ext (by simp [splitFinEquiv])))
    (Multiset.map_congr rfl fun j _ => congrArg f (Fin.ext (by simp [splitFinEquiv])))
/-- Multiplicative factorization of `spectralPoly` under `przebindaLift`. -/
theorem spectralPoly_lift (K : Type*) [Field K] [CharZero K] {n M : ℕ} (hnM : n ≤ M)
    (lam : Fin n → K) :
    spectralPoly K (przebindaLift K n M hnM lam) =
      spectralPoly K lam * spectralPoly K (przebindaComp K n M hnM) := by
  simp only [spectralPoly]
  rw [← Equiv.prod_comp (splitFinEquiv hnM), Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    have ha : ((splitFinEquiv hnM (Sum.inl a) : Fin M) : ℕ) = (a : ℕ) := by simp [splitFinEquiv]
    simp [przebindaLift, ha, a.isLt]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hj : ((splitFinEquiv hnM (Sum.inr j) : Fin M) : ℕ) = n + (j : ℕ) := by simp [splitFinEquiv]
    have hnot : ¬ (n + (j : ℕ) < n) := by omega
    simp [przebindaLift, hj, hnot]
/-- Harish-Chandra infinitesimal character `χ_μ : K[t_0, ..., t_{r-1}]^{S_r} →ₐ[K] K`. -/
noncomputable def infChar (K : Type*) [CommRing K] {r : ℕ} (μ : Fin r → K) :
    MvPolynomial.symmetricSubalgebra (Fin r) K →ₐ[K] K :=
  (MvPolynomial.aeval μ).comp (MvPolynomial.symmetricSubalgebra (Fin r) K).val
/-- Weyl-group (`S_r`) invariance `χ_{μ ∘ σ} = χ_μ` of `infChar`. -/
theorem infChar_perm (K : Type*) [CommRing K] {r : ℕ} (μ : Fin r → K)
    (σ : Equiv.Perm (Fin r)) : infChar K (μ ∘ σ) = infChar K μ := by
  refine AlgHom.ext fun z => ?_
  change MvPolynomial.aeval (μ ∘ σ) z.1 = MvPolynomial.aeval μ z.1
  rw [← MvPolynomial.aeval_rename σ μ z.1, z.2 σ]
/-- The `k`-th elementary symmetric polynomial in `MvPolynomial.symmetricSubalgebra (Fin r) K`. -/
noncomputable def esymmCenter (K : Type*) [CommRing K] (r k : ℕ) :
    MvPolynomial.symmetricSubalgebra (Fin r) K :=
  ⟨MvPolynomial.esymm (Fin r) K k, MvPolynomial.esymm_isSymmetric (Fin r) K k⟩
/-- Vieta's formula linking `spectralPoly` coefficients to `infChar` on `esymmCenter`. -/
theorem spectralPoly_coeff (K : Type*) [CommRing K] {r k : ℕ} (hk : k ≤ r) (μ : Fin r → K) :
    (spectralPoly K μ).coeff (r - k) = (-1) ^ k * infChar K μ (esymmCenter K r k) := by
  let s : Multiset K := (Finset.univ : Finset (Fin r)).val.map μ
  have hcard : Multiset.card s = r := by simp [s]
  have hprod : spectralPoly K μ = (s.map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [spectralPoly, Finset.prod_eq_multiset_prod]
    simp only [s, Multiset.map_map, Function.comp_apply]
  rw [hprod, Multiset.prod_X_sub_C_coeff s (by omega : r - k ≤ Multiset.card s)]
  have hrk : Multiset.card s - (r - k) = k := by omega
  change _ = (-1) ^ k * MvPolynomial.aeval μ (MvPolynomial.esymm (Fin r) K k)
  rw [hrk, MvPolynomial.aeval_esymm_eq_multiset_esymm]
/-- Affine-shifted tail substitution sending `k < n` to `X k + C α` and `n ≤ k` to `C c`. -/
noncomputable def shiftTailSubst (K : Type*) [CommRing K] (n M : ℕ) (hnM : n ≤ M)
    (α : K) (c : Fin (M - n) → K) (k : Fin M) : MvPolynomial (Fin n) K :=
  if hk : (k : ℕ) < n then MvPolynomial.X ⟨(k : ℕ), hk⟩ + MvPolynomial.C α
  else MvPolynomial.C (c ⟨(k : ℕ) - n, by omega⟩)
private def extendPerm {n M : ℕ} (hnM : n ≤ M) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin M) where
  toFun k := if hk : (k : ℕ) < n then ⟨(σ ⟨(k : ℕ), hk⟩ : ℕ), (σ ⟨(k : ℕ), hk⟩).2.trans_le hnM⟩
    else k
  invFun k := if hk : (k : ℕ) < n then
    ⟨(σ.symm ⟨(k : ℕ), hk⟩ : ℕ), (σ.symm ⟨(k : ℕ), hk⟩).2.trans_le hnM⟩ else k
  left_inv k := by
    ext
    by_cases hk : (k : ℕ) < n
    · simp [hk, (σ ⟨(k : ℕ), hk⟩).2]
    · simp [hk]
  right_inv k := by
    ext
    by_cases hk : (k : ℕ) < n
    · simp [hk, (σ.symm ⟨(k : ℕ), hk⟩).2]
    · simp [hk]
private theorem aeval_shiftTailSubst_isSymmetric (K : Type*) [CommRing K] {n M : ℕ} (hnM : n ≤ M)
    (α : K) (c : Fin (M - n) → K) {P : MvPolynomial (Fin M) K} (hP : P.IsSymmetric) :
    (MvPolynomial.aeval (shiftTailSubst K n M hnM α c) P).IsSymmetric := fun σ => by
  have hcomp : (MvPolynomial.rename σ).comp (MvPolynomial.aeval (shiftTailSubst K n M hnM α c)) =
      (MvPolynomial.aeval (shiftTailSubst K n M hnM α c)).comp
        (MvPolynomial.rename (extendPerm hnM σ)) := MvPolynomial.algHom_ext fun k => by
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.rename_X]
    by_cases hk : (k : ℕ) < n
    · simp [shiftTailSubst, extendPerm, hk, (σ ⟨(k : ℕ), hk⟩).2]
    · simp [shiftTailSubst, extendPerm, hk]
  have hfun := AlgHom.congr_fun hcomp P
  simp only [AlgHom.comp_apply] at hfun
  rw [hfun, hP (extendPerm hnM σ)]
/-- General affine-shifted tail central algebra homomorphism `Z_M(K) →ₐ[K] Z_n(K)` for `n ≤ M`. -/
noncomputable def shiftTailHom (K : Type*) [CommRing K] (n M : ℕ) (hnM : n ≤ M)
    (α : K) (c : Fin (M - n) → K) :
    MvPolynomial.symmetricSubalgebra (Fin M) K →ₐ[K] MvPolynomial.symmetricSubalgebra (Fin n) K :=
  ((MvPolynomial.aeval (shiftTailSubst K n M hnM α c)).comp
    (MvPolynomial.symmetricSubalgebra (Fin M) K).val).codRestrict
    (MvPolynomial.symmetricSubalgebra (Fin n) K) fun z => by
      rw [MvPolynomial.mem_symmetricSubalgebra]
      exact aeval_shiftTailSubst_isSymmetric K hnM α c z.2
/-- Underlying polynomial value of `shiftTailHom`. -/
@[scoped simp]
theorem shiftTailHom_coe (K : Type*) [CommRing K] (n M : ℕ) (hnM : n ≤ M)
    (α : K) (c : Fin (M - n) → K) (z : MvPolynomial.symmetricSubalgebra (Fin M) K) :
    (shiftTailHom K n M hnM α c z).1 = MvPolynomial.aeval (shiftTailSubst K n M hnM α c) z.1 := rfl
private theorem shiftTailHom_comp_eq (K : Type*) [CommRing K] {n₁ n₂ n₃ : ℕ}
    (h₁₂ : n₁ ≤ n₂) (h₂₃ : n₂ ≤ n₃) (α₁ α₂ : K) (c₁ : Fin (n₂ - n₁) → K)
    (c₂ : Fin (n₃ - n₂) → K) (α₃ : K) (c₃ : Fin (n₃ - n₁) → K) (hα : α₁ + α₂ = α₃)
    (hc₁ : ∀ (k : ℕ) (hk₁ : ¬ k < n₁) (hk₂ : k < n₂),
      c₁ ⟨k - n₁, by omega⟩ + α₂ = c₃ ⟨k - n₁, by omega⟩)
    (hc₂ : ∀ (k : ℕ) (hk₂ : ¬ k < n₂) (hk₃ : k < n₃),
      c₂ ⟨k - n₂, by omega⟩ = c₃ ⟨k - n₁, by omega⟩) :
    (shiftTailHom K n₁ n₂ h₁₂ α₁ c₁).comp (shiftTailHom K n₂ n₃ h₂₃ α₂ c₂) =
      shiftTailHom K n₁ n₃ (le_trans h₁₂ h₂₃) α₃ c₃ := by
  refine AlgHom.ext fun z => Subtype.ext ?_
  simp only [AlgHom.comp_apply, shiftTailHom_coe]
  have hcomp : (MvPolynomial.aeval (shiftTailSubst K n₁ n₂ h₁₂ α₁ c₁)).comp
      (MvPolynomial.aeval (shiftTailSubst K n₂ n₃ h₂₃ α₂ c₂)) =
      MvPolynomial.aeval (shiftTailSubst K n₁ n₃ (le_trans h₁₂ h₂₃) α₃ c₃) :=
    MvPolynomial.algHom_ext fun k => by
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      by_cases hk₁ : (k : ℕ) < n₁
      · have hk₂ : (k : ℕ) < n₂ := lt_of_lt_of_le hk₁ h₁₂
        have h23 : shiftTailSubst K n₂ n₃ h₂₃ α₂ c₂ k =
            MvPolynomial.X ⟨k, hk₂⟩ + MvPolynomial.C α₂ := by simp [shiftTailSubst, hk₂]
        have h12 : shiftTailSubst K n₁ n₂ h₁₂ α₁ c₁ ⟨k, hk₂⟩ =
            MvPolynomial.X ⟨k, hk₁⟩ + MvPolynomial.C α₁ := by simp [shiftTailSubst, hk₁]
        have h13 : shiftTailSubst K n₁ n₃ (le_trans h₁₂ h₂₃) α₃ c₃ k =
            MvPolynomial.X ⟨k, hk₁⟩ + MvPolynomial.C α₃ := by simp [shiftTailSubst, hk₁]
        rw [h23, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C, h12, h13,
          ← MvPolynomial.C_eq_algebraMap, add_assoc, ← map_add, hα]
      · by_cases hk₂ : (k : ℕ) < n₂
        · have h23 : shiftTailSubst K n₂ n₃ h₂₃ α₂ c₂ k =
              MvPolynomial.X ⟨k, hk₂⟩ + MvPolynomial.C α₂ := by simp [shiftTailSubst, hk₂]
          have h12 : shiftTailSubst K n₁ n₂ h₁₂ α₁ c₁ ⟨k, hk₂⟩ =
              MvPolynomial.C (c₁ ⟨(k : ℕ) - n₁, by omega⟩) := by simp [shiftTailSubst, hk₁]
          have h13 : shiftTailSubst K n₁ n₃ (le_trans h₁₂ h₂₃) α₃ c₃ k =
              MvPolynomial.C (c₃ ⟨(k : ℕ) - n₁, by omega⟩) := by simp [shiftTailSubst, hk₁]
          rw [h23, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C, h12, h13,
            ← MvPolynomial.C_eq_algebraMap, ← map_add, hc₁ k hk₁ hk₂]
        · have h23 : shiftTailSubst K n₂ n₃ h₂₃ α₂ c₂ k =
              MvPolynomial.C (c₂ ⟨(k : ℕ) - n₂, by omega⟩) := by simp [shiftTailSubst, hk₂]
          have h13 : shiftTailSubst K n₁ n₃ (le_trans h₁₂ h₂₃) α₃ c₃ k =
              MvPolynomial.C (c₃ ⟨(k : ℕ) - n₁, by omega⟩) := by simp [shiftTailSubst, hk₁]
          rw [h23, MvPolynomial.aeval_C, h13, ← MvPolynomial.C_eq_algebraMap, hc₂ k hk₂ k.isLt]
  exact AlgHom.congr_fun hcomp z.1
private theorem esymm_peel_subalgebra {K : Type*} [CommRing K] {n : ℕ}
    (s : Multiset (MvPolynomial (Fin n) K)) (A : Subalgebra K (MvPolynomial (Fin n) K))
    (t : Multiset K) (ht : ∀ k : ℕ, (s + t.map MvPolynomial.C).esymm k ∈ A) :
    ∀ k : ℕ, s.esymm k ∈ A := by
  induction t using Multiset.induction_on with
  | empty => simpa using ht
  | cons a t ih =>
    refine ih fun k => ?_
    induction k with
    | zero =>
      rw [Multiset.esymm_zero]
      exact A.one_mem
    | succ k ihk =>
      have hcons : (MvPolynomial.C a ::ₘ (s + t.map MvPolynomial.C)).esymm (k + 1) ∈ A := by
        have hm : s + (a ::ₘ t).map MvPolynomial.C =
            MvPolynomial.C a ::ₘ (s + t.map MvPolynomial.C) := by
          rw [Multiset.map_cons, Multiset.add_cons]
        rw [← hm]
        exact ht (k + 1)
      rw [Multiset.esymm_cons] at hcons
      have hsub := A.sub_mem hcons (A.mul_mem (A.algebraMap_mem a) ihk)
      rwa [← MvPolynomial.C_eq_algebraMap, add_sub_cancel_right] at hsub
private theorem shiftTailHom_zero_surj (K : Type*) [CommRing K] {n M : ℕ} (hnM : n ≤ M)
    (c : Fin (M - n) → K) : Function.Surjective (shiftTailHom K n M hnM 0 c) := by
  let A : Subalgebra K (MvPolynomial (Fin n) K) :=
    ((MvPolynomial.symmetricSubalgebra (Fin n) K).val.comp (shiftTailHom K n M hnM 0 c)).range
  let s : Multiset (MvPolynomial (Fin n) K) := (Finset.univ : Finset (Fin n)).val.map MvPolynomial.X
  let t : Multiset K := (Finset.univ : Finset (Fin (M - n))).val.map c
  have hmult : (Finset.univ : Finset (Fin M)).val.map (shiftTailSubst K n M hnM 0 c) =
      s + t.map MvPolynomial.C := by
    rw [multiset_map_univ_split hnM, Multiset.map_map]
    congr 1
    · exact Multiset.map_congr rfl fun (a : Fin n) _ => by simp [shiftTailSubst, a.2]
    · refine Multiset.map_congr rfl fun (j : Fin (M - n)) _ => ?_
      have hnot : ¬ (n + (j : ℕ) < n) := by omega
      simp [shiftTailSubst, hnot]
  have hmem_st : ∀ k : ℕ, (s + t.map MvPolynomial.C).esymm k ∈ A := fun k =>
    ⟨esymmCenter K M k, by
      change MvPolynomial.aeval (shiftTailSubst K n M hnM 0 c) (MvPolynomial.esymm (Fin M) K k) = _
      rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hmult]⟩
  have hmem_s : ∀ k : ℕ, MvPolynomial.esymm (Fin n) K k ∈ A := fun k => by
    have hs := esymm_peel_subalgebra s A t hmem_st k
    rwa [MvPolynomial.esymm_eq_multiset_esymm]
  intro Q
  let e := MvPolynomial.esymmAlgEquiv (Fin n) K (Fintype.card_fin n)
  let P₀ := e.symm Q
  have hQ_val : Q.1 =
      MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) K (i + 1)) P₀ := by
    rw [← e.apply_symm_apply Q]
    exact MvPolynomial.esymmAlgHom_apply P₀
  have haev : ∀ R₀ : MvPolynomial (Fin n) K,
      MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) K (i + 1)) R₀ ∈ A := by
    intro R₀
    induction R₀ using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.aeval_C]
      exact A.algebraMap_mem r
    | add p q hp hq =>
      rw [map_add]
      exact A.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact A.mul_mem hp (hmem_s ((i : ℕ) + 1))
  rcases (hQ_val ▸ haev P₀ : Q.1 ∈ A) with ⟨z, hz⟩
  exact ⟨z, Subtype.ext hz⟩
/-- **Howe-Przebinda Central Algebra Homomorphism** `φ_{n, M} : Z_M(K) →ₐ[K] Z_n(K)` for `n ≤ M`. -/
noncomputable def przebindaCenterHom (K : Type*) [Field K] [CharZero K] (n M : ℕ) (hnM : n ≤ M) :
    MvPolynomial.symmetricSubalgebra (Fin M) K →ₐ[K] MvPolynomial.symmetricSubalgebra (Fin n) K :=
  shiftTailHom K n M hnM 0 (przebindaComp K n M hnM)
/-- Surjectivity of `przebindaCenterHom` whenever `n ≤ M`. -/
theorem przebindaCenterHom_surj (K : Type*) [Field K] [CharZero K] {n M : ℕ} (hnM : n ≤ M) :
    Function.Surjective (przebindaCenterHom K n M hnM) :=
  shiftTailHom_zero_surj K hnM (przebindaComp K n M hnM)
/-- **Przebinda's Infinitesimal Character Matching Theorem**: `χ_{Φ(λ)}(z) = χ_λ(φ_{n,M}(z))`. -/
theorem infChar_przebinda_match (K : Type*) [Field K] [CharZero K] {n M : ℕ} (hnM : n ≤ M)
    (lam : Fin n → K) (z : MvPolynomial.symmetricSubalgebra (Fin M) K) :
    infChar K (przebindaLift K n M hnM lam) z =
      infChar K lam (przebindaCenterHom K n M hnM z) := by
  change MvPolynomial.aeval (przebindaLift K n M hnM lam) z.1 =
    MvPolynomial.aeval lam (MvPolynomial.aeval (shiftTailSubst K n M hnM 0
      (przebindaComp K n M hnM)) z.1)
  have hcomp : (MvPolynomial.aeval lam).comp
      (MvPolynomial.aeval (shiftTailSubst K n M hnM 0 (przebindaComp K n M hnM))) =
      MvPolynomial.aeval (przebindaLift K n M hnM lam) := MvPolynomial.algHom_ext fun k => by
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    by_cases hk : (k : ℕ) < n
    · simp [shiftTailSubst, przebindaLift, hk]
    · simp [shiftTailSubst, przebindaLift, hk]
  exact (AlgHom.congr_fun hcomp z.1).symm
/-- Unshifted Capelli zero-extension central homomorphism evaluating trailing variables at `0`. -/
noncomputable def zeroCenterHom (K : Type*) [CommRing K] (n M : ℕ) (hnM : n ≤ M) :
    MvPolynomial.symmetricSubalgebra (Fin M) K →ₐ[K] MvPolynomial.symmetricSubalgebra (Fin n) K :=
  shiftTailHom K n M hnM 0 0
/-- Surjectivity and functorial tower transitivity of `zeroCenterHom`. -/
theorem zeroCenterHom_tower (K : Type*) [CommRing K] {n₁ n₂ n₃ : ℕ}
    (h₁₂ : n₁ ≤ n₂) (h₂₃ : n₂ ≤ n₃) :
    Function.Surjective (zeroCenterHom K n₁ n₂ h₁₂) ∧
      (zeroCenterHom K n₁ n₂ h₁₂).comp (zeroCenterHom K n₂ n₃ h₂₃) =
        zeroCenterHom K n₁ n₃ (le_trans h₁₂ h₂₃) :=
  ⟨shiftTailHom_zero_surj K h₁₂ 0,
    shiftTailHom_comp_eq K h₁₂ h₂₃ 0 0 0 0 0 0 (add_zero 0)
      (fun _ _ _ => add_zero 0) (fun _ _ _ => rfl)⟩
/-- Diagonal spectral shift automorphism `X_i ↦ X_i + C δ` of `Z_r(K)`. -/
noncomputable def shiftCenterEquiv (K : Type*) [CommRing K] (r : ℕ) (δ : K) :
    MvPolynomial.symmetricSubalgebra (Fin r) K ≃ₐ[K] MvPolynomial.symmetricSubalgebra (Fin r) K :=
  AlgEquiv.ofAlgHom (shiftTailHom K r r le_rfl δ fun _ => 0)
    (shiftTailHom K r r le_rfl (-δ) fun _ => 0)
    (AlgHom.ext fun z => Subtype.ext <| by
      simp only [AlgHom.comp_apply, shiftTailHom_coe, AlgHom.id_apply]
      have hid : (MvPolynomial.aeval (shiftTailSubst K r r le_rfl δ fun _ => 0)).comp
          (MvPolynomial.aeval (shiftTailSubst K r r le_rfl (-δ) fun _ => 0)) = AlgHom.id K _ :=
        MvPolynomial.algHom_ext fun i => by simp [shiftTailSubst, i.2]
      exact AlgHom.congr_fun hid z.1)
    (AlgHom.ext fun z => Subtype.ext <| by
      simp only [AlgHom.comp_apply, shiftTailHom_coe, AlgHom.id_apply]
      have hid : (MvPolynomial.aeval (shiftTailSubst K r r le_rfl (-δ) fun _ => 0)).comp
          (MvPolynomial.aeval (shiftTailSubst K r r le_rfl δ fun _ => 0)) = AlgHom.id K _ :=
        MvPolynomial.algHom_ext fun i => by simp [shiftTailSubst, i.2]
      exact AlgHom.congr_fun hid z.1)
/-- Parabolic metaplectic-normalized central surjection `φ̂_{n, M} : Z_M(K) →ₐ[K] Z_n(K)`. -/
noncomputable def towerCenterHom (K : Type*) [Field K] [CharZero K] (n M : ℕ) (hnM : n ≤ M) :
    MvPolynomial.symmetricSubalgebra (Fin M) K →ₐ[K] MvPolynomial.symmetricSubalgebra (Fin n) K :=
  shiftTailHom K n M hnM (((M : K) - (n : K)) * (2 : K)⁻¹)
    fun j => przebindaComp K n M hnM j - (n : K) * (2 : K)⁻¹
/-- Conjugation bridge `φ_{n, M} = τ_{n, -M/2} ∘ φ̂_{n, M} ∘ τ_{M, n/2}` and surjectivity of
`towerCenterHom`. -/
theorem przebinda_eq_conj_tower (K : Type*) [Field K] [CharZero K] {n M : ℕ} (hnM : n ≤ M) :
    przebindaCenterHom K n M hnM =
      (shiftCenterEquiv K n (-((M : K) * (2 : K)⁻¹))).toAlgHom.comp
        ((towerCenterHom K n M hnM).comp
          (shiftCenterEquiv K M ((n : K) * (2 : K)⁻¹)).toAlgHom) ∧
      Function.Surjective (towerCenterHom K n M hnM) := by
  have h23 : (towerCenterHom K n M hnM).comp
      (shiftCenterEquiv K M ((n : K) * (2 : K)⁻¹)).toAlgHom =
      shiftTailHom K n M hnM ((M : K) * (2 : K)⁻¹) (przebindaComp K n M hnM) :=
    shiftTailHom_comp_eq K hnM le_rfl _ _ _ _ _ _ (by ring)
      (fun _ _ _ => sub_add_cancel _ _) (fun _ hk₂ hk₃ => absurd hk₃ hk₂)
  have hconj : przebindaCenterHom K n M hnM =
      (shiftCenterEquiv K n (-((M : K) * (2 : K)⁻¹))).toAlgHom.comp
        ((towerCenterHom K n M hnM).comp
          (shiftCenterEquiv K M ((n : K) * (2 : K)⁻¹)).toAlgHom) := by
    rw [h23]
    exact (shiftTailHom_comp_eq K le_rfl hnM (-((M : K) * (2 : K)⁻¹)) ((M : K) * (2 : K)⁻¹)
      (fun _ => 0) (przebindaComp K n M hnM) 0 (przebindaComp K n M hnM) (neg_add_cancel _)
      (fun _ hk₁ hk₂ => absurd hk₂ hk₁) (fun _ _ _ => rfl)).symm
  refine ⟨hconj, fun y => ?_⟩
  rcases przebindaCenterHom_surj K hnM
    (shiftCenterEquiv K n (-((M : K) * (2 : K)⁻¹)) y) with ⟨z, hz⟩
  rw [hconj, AlgHom.comp_apply, AlgHom.comp_apply] at hz
  exact ⟨shiftCenterEquiv K M ((n : K) * (2 : K)⁻¹) z,
    (shiftCenterEquiv K n (-((M : K) * (2 : K)⁻¹))).injective hz⟩
/-- **Functorial Parabolic Tower Transitivity**: `φ̂_{n₁, n₂} ∘ φ̂_{n₂, n₃} = φ̂_{n₁, n₃}`. -/
theorem towerCenterHom_comp (K : Type*) [Field K] [CharZero K] {n₁ n₂ n₃ : ℕ}
    (h₁₂ : n₁ ≤ n₂) (h₂₃ : n₂ ≤ n₃) :
    (towerCenterHom K n₁ n₂ h₁₂).comp (towerCenterHom K n₂ n₃ h₂₃) =
      towerCenterHom K n₁ n₃ (le_trans h₁₂ h₂₃) := by
  have h₁₃ : n₁ ≤ n₃ := le_trans h₁₂ h₂₃
  refine shiftTailHom_comp_eq K h₁₂ h₂₃ _ _ _ _ _ _ (by ring)
    (fun k hk₁ _ => ?_) (fun k hk₂ _ => ?_)
  · simp only [przebindaComp, przebindaString, invOf_eq_inv, Nat.cast_sub h₁₂, Nat.cast_sub h₁₃,
      Nat.cast_sub (not_lt.mp hk₁)]
    field_simp
    ring
  · simp only [przebindaComp, przebindaString, invOf_eq_inv, Nat.cast_sub h₂₃, Nat.cast_sub h₁₃,
      Nat.cast_sub (not_lt.mp hk₂), Nat.cast_sub (le_trans h₁₂ (not_lt.mp hk₂))]
    field_simp
    ring

end PrzebindaAndHarishChandra

section UnitaryDualPairsAndSharpness

/-- Parameter record for `(U(p, q), U(m, m))` carrying Harish-Chandra spectral parameters. -/
structure UnitaryDualPair (K : Type*) where
  /-- Positive Hermitian signature `p` of `V`. -/
  posRank : ℕ
  /-- Negative Hermitian signature `q` of `V`. -/
  negRank : ℕ
  /-- Half-rank `m` of the split skew-Hermitian space `W` of dimension `2m`. -/
  halfSplit : ℕ
  /-- Left Harish-Chandra parameter on `u(p, q)_ℂ ≃ gl_{p + q}(K)`. -/
  leftSpec : Fin (posRank + negRank) → K
  /-- Right Harish-Chandra parameter on `u(m, m)_ℂ ≃ gl_{2m}(K)`. -/
  rightSpec : Fin (2 * halfSplit) → K
/-- Extensionality for `UnitaryDualPair`. -/
@[scoped ext]
theorem UnitaryDualPair_ext {K : Type*} {U V : UnitaryDualPair K}
    (hp : U.posRank = V.posRank) (hq : U.negRank = V.negRank) (hm : U.halfSplit = V.halfSplit)
    (hL : HEq U.leftSpec V.leftSpec) (hR : HEq U.rightSpec V.rightSpec) : U = V := by
  cases U
  cases V
  subst hp
  subst hq
  subst hm
  exact congrArg₂ _ (eq_of_heq hL) (eq_of_heq hR)
/-- Unitary dual-pair central surjection `φ_{V, W} : Z_{2m}(K) →ₐ[K] Z_{p + q}(K)`. -/
noncomputable def unitaryCenterHom (K : Type*) [Field K] [CharZero K] (p q m : ℕ)
    (h : p + q ≤ 2 * m) :
    MvPolynomial.symmetricSubalgebra (Fin (2 * m)) K →ₐ[K]
      MvPolynomial.symmetricSubalgebra (Fin (p + q)) K := przebindaCenterHom K (p + q) (2 * m) h
/-- Surjectivity of `unitaryCenterHom` in the stable range `p + q ≤ 2m`. -/
theorem unitaryCenterHom_surj (K : Type*) [Field K] [CharZero K] {p q m : ℕ} (h : p + q ≤ 2 * m) :
    Function.Surjective (unitaryCenterHom K p q m h) := przebindaCenterHom_surj K h
/-- Predicate asserting `p + q ≤ 2m` and character matching under `unitaryCenterHom`. -/
def IsCapelliMatched {K : Type*} [Field K] [CharZero K] (U : UnitaryDualPair K) : Prop :=
  ∃ h : U.posRank + U.negRank ≤ 2 * U.halfSplit,
    ∀ z : MvPolynomial.symmetricSubalgebra (Fin (2 * U.halfSplit)) K,
      infChar K U.rightSpec z =
        infChar K U.leftSpec (unitaryCenterHom K U.posRank U.negRank U.halfSplit h z)
/-- Closed `ℂ` ground producer for `(U(1, 1), U(2, 2))` (`n = 2, M = 4`). -/
noncomputable def splitDualPair : UnitaryDualPair ℂ :=
  ⟨1, 1, 2, ![3, -1], ![3, -1, (2 : ℂ)⁻¹, -(2 : ℂ)⁻¹]⟩
/-- Ground verification theorem for `splitDualPair` (`(p, q, m) = (1, 1, 2)`). -/
theorem splitDualPair_matched :
    splitDualPair.posRank + splitDualPair.negRank = 2 ∧
      2 * splitDualPair.halfSplit = 4 ∧
      splitDualPair.leftSpec ⟨0, by decide⟩ ≠ splitDualPair.rightSpec ⟨2, by decide⟩ ∧
      IsCapelliMatched splitDualPair := by
  refine ⟨rfl, rfl, ?_, ⟨by decide, fun z => ?_⟩⟩
  · change (3 : ℂ) ≠ (2 : ℂ)⁻¹
    norm_num
  · have hlift : splitDualPair.rightSpec =
        przebindaLift ℂ 2 4 (by decide) splitDualPair.leftSpec := by
      ext k
      fin_cases k
      · simp [splitDualPair, przebindaLift]
      · simp [splitDualPair, przebindaLift]
      · simp only [splitDualPair, przebindaLift, przebindaComp, przebindaString, invOf_eq_inv]
        norm_num
      · simp only [splitDualPair, przebindaLift, przebindaComp, przebindaString, invOf_eq_inv]
        norm_num
    rw [hlift]
    exact infChar_przebinda_match ℂ (by decide) splitDualPair.leftSpec z
/-- Closed `ℂ` ground producer for `(U(2, 1), U(2, 2))` (`n = 3, M = 4`). -/
noncomputable def quasiDualPair : UnitaryDualPair ℂ := ⟨2, 1, 2, ![4, 1, -2], ![4, 1, -2, 0]⟩
/-- Ground verification theorem for `quasiDualPair` (`(p, q, m) = (2, 1, 2)`). -/
theorem quasiDualPair_matched :
    quasiDualPair.posRank + quasiDualPair.negRank = 3 ∧
      2 * quasiDualPair.halfSplit = 4 ∧
      quasiDualPair.leftSpec ⟨1, by decide⟩ ≠ quasiDualPair.rightSpec ⟨3, by decide⟩ ∧
      IsCapelliMatched quasiDualPair := by
  refine ⟨rfl, rfl, ?_, ⟨by decide, fun z => ?_⟩⟩
  · change (1 : ℂ) ≠ 0
    norm_num
  · have hlift : quasiDualPair.rightSpec =
        przebindaLift ℂ 3 4 (by decide) quasiDualPair.leftSpec := by
      ext k
      fin_cases k
      · simp [quasiDualPair, przebindaLift]
      · simp [quasiDualPair, przebindaLift]
      · simp [quasiDualPair, przebindaLift]
      · simp only [quasiDualPair, przebindaLift, przebindaComp, przebindaString, invOf_eq_inv]
        norm_num
    rw [hlift]
    exact infChar_przebinda_match ℂ (by decide) quasiDualPair.leftSpec z
private theorem leftGen_minorTwo (K : Type*) [CommRing K] {M : ℕ} (k l : Fin M) (a b : Fin 2) :
    leftGen K 2 M a b (minorTwo K M k l) = if a = b then minorTwo K M k l else 0 := by
  rw [leftGen_apply]
  fin_cases b
  · simp only [Fin.zero_eta]
    have hp : ∀ x : Fin M, MvPolynomial.pderiv (0, x) (minorTwo K M k l) =
        (if x = k then MvPolynomial.X (1, l) else 0) -
          (if x = l then MvPolynomial.X (1, k) else 0) := fun x => by
      rw [minorTwo, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, pderiv_X_pair,
        pderiv_X_pair, pderiv_X_pair, pderiv_X_pair]
      simp
    simp_rw [hp, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    fin_cases a
    · rfl
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
      ring
  · simp only [Fin.mk_one]
    have hp : ∀ x : Fin M, MvPolynomial.pderiv (1, x) (minorTwo K M k l) =
        (if x = l then MvPolynomial.X (0, k) else 0) -
          (if x = k then MvPolynomial.X (0, l) else 0) := fun x => by
      rw [minorTwo, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, pderiv_X_pair,
        pderiv_X_pair, pderiv_X_pair, pderiv_X_pair]
      simp
    simp_rw [hp, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    fin_cases a
    · simp only [Fin.zero_eta, zero_ne_one, ↓reduceIte]
      ring
    · simp only [Fin.mk_one, ↓reduceIte, minorTwo]
      ring
private theorem minorTwo_eval_aux (M : ℕ) (k l : Fin M) :
    eulerOp ℚ 2 M (minorTwo ℚ M k l) = 2 • minorTwo ℚ M k l ∧
      leftCasimir ℚ 2 M (minorTwo ℚ M k l) = 2 • minorTwo ℚ M k l ∧
      capelliDetTwo ℚ M (minorTwo ℚ M k l) = 2 • minorTwo ℚ M k l := by
  have hE : leftEuler ℚ 2 M (minorTwo ℚ M k l) = 2 • minorTwo ℚ M k l := by
    rw [leftEuler, LinearMap.sum_apply, Fin.sum_univ_two, leftGen_minorTwo ℚ k l,
      leftGen_minorTwo ℚ k l]
    simp [two_smul]
  have hLC : leftCasimir ℚ 2 M (minorTwo ℚ M k l) = 2 • minorTwo ℚ M k l := by
    rw [leftCasimir, LinearMap.sum_apply, Fin.sum_univ_two, LinearMap.sum_apply, Fin.sum_univ_two,
      LinearMap.sum_apply, Fin.sum_univ_two]
    simp [mul_apply_eq_comp, leftGen_minorTwo ℚ k l, two_smul]
  have hCap : capelliDetTwo ℚ M (minorTwo ℚ M k l) = 2 • minorTwo ℚ M k l := by
    rw [capelliDetTwo, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      LinearMap.add_apply, one_apply_eq_self]
    simp [leftGen_minorTwo ℚ k l, two_smul]
  exact ⟨by rwa [← (eulerOp_eq_traces ℚ 2 M).1], hLC, hCap⟩
/-- Closed `2 × 2` generic determinant polynomial `x_{0,0} x_{1,1} - x_{0,1} x_{1,0}` over `ℚ`. -/
noncomputable def detTwoTwo : MvPolynomial (Fin 2 × Fin 2) ℚ := minorTwo ℚ 2 0 1
/-- Explicit `2 × 2` oscillator evaluations on `detTwoTwo`. -/
theorem detTwoTwo_eval :
    eulerOp ℚ 2 2 detTwoTwo = 2 • detTwoTwo ∧
      leftCasimir ℚ 2 2 detTwoTwo = 2 • detTwoTwo ∧
      rightCasimir ℚ 2 2 detTwoTwo = 2 • detTwoTwo ∧
      capelliDetTwo ℚ 2 detTwoTwo = 2 • detTwoTwo := by
  rcases minorTwo_eval_aux 2 0 1 with ⟨hE, hLC, hCap⟩
  have hRC : rightCasimir ℚ 2 2 detTwoTwo = 2 • detTwoTwo := by
    rw [rightCasimir_eq_leftCasimir]
    simp [detTwoTwo, hLC]
  exact ⟨hE, hLC, hRC, hCap⟩
/-- Closed `2 × 3` outer minor polynomial `x_{0,0} x_{1,2} - x_{0,2} x_{1,0}` over `ℚ`. -/
noncomputable def minorTwoThree : MvPolynomial (Fin 2 × Fin 3) ℚ := minorTwo ℚ 3 0 2
/-- Explicit `2 × 3` oscillator evaluations on `minorTwoThree`. -/
theorem minorTwoThree_eval :
    leftCasimir ℚ 2 3 minorTwoThree = 2 • minorTwoThree ∧
      rightCasimir ℚ 2 3 minorTwoThree = 4 • minorTwoThree ∧
      capelliDetTwo ℚ 3 minorTwoThree = 2 • minorTwoThree ∧
      rightCapelliTwo ℚ 2 3 minorTwoThree = 2 • minorTwoThree := by
  rcases minorTwo_eval_aux 3 0 2 with ⟨hE, hLC, hCap⟩
  have hRC : rightCasimir ℚ 2 3 minorTwoThree = 4 • minorTwoThree := by
    rw [rightCasimir_eq_leftCasimir, LinearMap.add_apply, LinearMap.smul_apply,
      (eulerOp_eq_traces ℚ 2 3).1]
    dsimp only [minorTwoThree] at hLC hE ⊢
    rw [hLC, hE]
    change (2 : ℚ) • minorTwo ℚ 3 0 2 + ((3 : ℚ) - (2 : ℚ)) • (2 : ℚ) • minorTwo ℚ 3 0 2 =
      (4 : ℚ) • minorTwo ℚ 3 0 2
    rw [smul_smul, ← add_smul]
    norm_num
  have hRCap : rightCapelliTwo ℚ 2 3 minorTwoThree = 2 • minorTwoThree :=
    (congrArg (fun T => T minorTwoThree) (capelliDetTwo_cauchyBinet ℚ 3).2.1).symm.trans hCap
  exact ⟨hLC, hRC, hCap, hRCap⟩
/-- **Sharpness (a1)**: when `M < n`, no surjective `K`-algebra hom `Z_M(K) →ₐ[K] Z_n(K)` exists. -/
theorem not_surj_centerAlgHom_of_lt (K : Type*) [Field K] {n M : ℕ} (hMn : M < n)
    (Φ : MvPolynomial.symmetricSubalgebra (Fin M) K →ₐ[K]
      MvPolynomial.symmetricSubalgebra (Fin n) K) : ¬ Function.Surjective Φ := by
  intro hΦ
  let eM := MvPolynomial.esymmAlgEquiv (Fin M) K (Fintype.card_fin M)
  let en := MvPolynomial.esymmAlgEquiv (Fin n) K (Fintype.card_fin n)
  let ψ : MvPolynomial (Fin M) K →ₐ[K] MvPolynomial (Fin n) K :=
    en.symm.toAlgHom.comp (Φ.comp eM.toAlgHom)
  have hψ : Function.Surjective ψ := en.symm.surjective.comp (hΦ.comp eM.surjective)
  let g : Fin M → MvPolynomial (Fin n) K := fun k => ψ (MvPolynomial.X k)
  have hψ_eq : ψ = MvPolynomial.aeval g := MvPolynomial.algHom_ext fun k => by simp [g]
  let J : (Fin M → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun v i =>
        ∑ k : Fin M, v k * MvPolynomial.constantCoeff (MvPolynomial.pderiv i (g k))
      map_add' := fun u v => funext fun i => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => funext fun i => by simp [Finset.mul_sum, mul_assoc] }
  have hJ_surj : Function.Surjective J := fun w => by
    let P : MvPolynomial (Fin n) K := ∑ j : Fin n, MvPolynomial.C (w j) * MvPolynomial.X j
    rcases hψ P with ⟨f, hf⟩
    refine ⟨fun k => MvPolynomial.constantCoeff (MvPolynomial.aeval g (MvPolynomial.pderiv k f)),
      funext fun i => ?_⟩
    have hchain : MvPolynomial.constantCoeff (MvPolynomial.pderiv i (ψ f)) =
        J (fun k => MvPolynomial.constantCoeff
          (MvPolynomial.aeval g (MvPolynomial.pderiv k f))) i := by
      rw [hψ_eq, MvPolynomial.pderiv_aeval, map_sum]
      exact Finset.sum_congr rfl fun _ _ => map_mul _ _ _
    have hP : MvPolynomial.constantCoeff (MvPolynomial.pderiv i P) = w i := by
      simp only [P, map_sum, MvPolynomial.pderiv_C_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · exact fun j _ hji => by simp [MvPolynomial.pderiv_X_of_ne hji]
      · exact fun hi => absurd (Finset.mem_univ i) hi
    exact hchain.symm.trans (by rw [hf, hP])
  have hle : Module.finrank K (LinearMap.range J) ≤ Module.finrank K (Fin M → K) :=
    LinearMap.finrank_range_le J
  rw [LinearMap.range_eq_top.mpr hJ_surj, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at hle
  omega
/-- **Sharpness (a2)**: for `(n, M) = (3, 2)`, every `3 × 3` minor `minorThree K 2 cols` and rank-2
product determinant `(A * B).det` vanishes, whereas `minorThree K 3 ![0, 1, 2] ≠ 0`. -/
theorem minorThree_rank_dichotomy (K : Type*) [Field K] :
    (∀ cols : Fin 3 → Fin 2, minorThree K 2 cols = 0) ∧
      (∀ (A : Matrix (Fin 3) (Fin 2) K) (B : Matrix (Fin 2) (Fin 3) K), (A * B).det = 0) ∧
      minorThree K 3 ![0, 1, 2] ≠ 0 := by
  refine ⟨fun cols => ?_, fun A B => ?_, fun h0 => ?_⟩
  · rw [minorThree, Matrix.det_fin_three]
    dsimp only [Matrix.of_apply]
    by_cases h01 : cols 0 = cols 1
    · rw [h01]
      ring
    · by_cases h02 : cols 0 = cols 2
      · rw [h02]
        ring
      · have h12 : cols 1 = cols 2 := Fin.ext (by
          have := (cols 0).isLt
          have := (cols 1).isLt
          have := (cols 2).isLt
          omega)
        rw [h12]
        ring
  · simp only [Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · have hev : MvPolynomial.eval (fun p : Fin 3 × Fin 3 => if p.1 = p.2 then (1 : K) else 0)
        (minorThree K 3 ![0, 1, 2]) = 1 := by
      simp only [minorThree, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, map_sub, map_add, map_mul, MvPolynomial.eval_X]
      norm_num
    rw [h0, map_zero] at hev
    exact zero_ne_one hev
/-- **Sharpness (b)**: when `0 < n`, `0 < M`, and `M ≠ n`, `rightCasimir ≠ leftCasimir`. -/
theorem rightCasimir_ne_leftCasimir (K : Type*) [Field K] [CharZero K] {n M : ℕ}
    (hn : 0 < n) (hM : 0 < M) (hne : M ≠ n) : rightCasimir K n M ≠ leftCasimir K n M := by
  intro heq
  let x₀ : MvPolynomial (Fin n × Fin M) K := MvPolynomial.X (⟨0, hn⟩, ⟨0, hM⟩)
  have hdiff : (rightCasimir K n M - leftCasimir K n M) x₀ = ((M : K) - (n : K)) • x₀ := by
    rw [rightCasimir_eq_leftCasimir, add_sub_cancel_left, LinearMap.smul_apply,
      (eulerOp_eq_traces K n M).1, eulerOp_isHomogeneous K (MvPolynomial.isHomogeneous_X K _),
      one_smul]
  rw [heq, sub_self, LinearMap.zero_apply] at hdiff
  have hsub_ne : (M : K) - (n : K) ≠ 0 := fun h0 =>
    hne (Nat.cast_injective (R := K) (sub_eq_zero.mp h0))
  exact (smul_eq_zero.mp hdiff.symm).elim hsub_ne (MvPolynomial.X_ne_zero _)
private theorem multiset_sum_sq_add_two_esymm {K : Type*} [CommRing K] (s : Multiset K) :
    s.sum ^ 2 = (s.map fun x => x ^ 2).sum + 2 * s.esymm 2 := by
  induction s using Multiset.induction_on with
  | empty =>
    have hc : (0 : Multiset K).card < 2 := by simp
    simp [Multiset.esymm_of_card_lt hc]
  | cons a s ih =>
    have hcons2 : (a ::ₘ s).esymm 2 = s.esymm 2 + a * s.esymm 1 := Multiset.esymm_cons a s 1
    rw [Multiset.esymm_one] at hcons2
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, hcons2]
    linear_combination ih
/-- **Sharpness (c)**: for `n ≤ m` with `2 ≤ m - n`, replacing `ρ_{m - n}` by `0` creates a
nonzero constant discrepancy `-(m - n)((m - n)^2 - 1)/24` on `esymmCenter K m 2`. -/
theorem przebinda_ne_zero_esymm (K : Type*) [Field K] [CharZero K] {n m : ℕ}
    (hn : n ≤ m) (hd : 2 ≤ m - n) :
    infChar K (0 : Fin n → K) (przebindaCenterHom K n m hn (esymmCenter K m 2)) -
        infChar K (0 : Fin n → K) (zeroCenterHom K n m hn (esymmCenter K m 2)) =
      -(((m - n : ℕ) : K) * (((m - n : ℕ) : K) ^ 2 - 1) * (24 : K)⁻¹) ∧
      przebindaCenterHom K n m hn (esymmCenter K m 2) ≠
        zeroCenterHom K n m hn (esymmCenter K m 2) := by
  have hrep_zero : ∀ (t : Multiset K) (k : ℕ),
      (Multiset.replicate k (0 : K) + t).esymm 2 = t.esymm 2 := fun t k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Multiset.replicate_succ, Multiset.cons_add, Multiset.esymm_cons_zero, ih]
  have hzero_val : infChar K (0 : Fin n → K) (zeroCenterHom K n m hn (esymmCenter K m 2)) = 0 := by
    have hcomp : (MvPolynomial.aeval (0 : Fin n → K)).comp
        (MvPolynomial.aeval (shiftTailSubst K n m hn 0 0)) = MvPolynomial.aeval (0 : Fin m → K) :=
      MvPolynomial.algHom_ext fun k => by
        by_cases hk : (k : ℕ) < n
        · simp [shiftTailSubst, hk]
        · simp [shiftTailSubst, hk]
    change ((MvPolynomial.aeval (0 : Fin n → K)).comp
      (MvPolynomial.aeval (shiftTailSubst K n m hn 0 0))) (MvPolynomial.esymm (Fin m) K 2) = 0
    rw [hcomp, MvPolynomial.aeval_esymm_eq_multiset_esymm]
    have hm0 : (Finset.univ : Finset (Fin m)).val.map (0 : Fin m → K) =
        Multiset.replicate m (0 : K) + 0 := by simp
    have hc : (0 : Multiset K).card < 2 := by simp
    rw [hm0, hrep_zero 0 m, Multiset.esymm_of_card_lt hc]
  have hprz_val : infChar K (0 : Fin n → K) (przebindaCenterHom K n m hn (esymmCenter K m 2)) =
      -(((m - n : ℕ) : K) * (((m - n : ℕ) : K) ^ 2 - 1) * (24 : K)⁻¹) := by
    rw [← infChar_przebinda_match K hn 0 (esymmCenter K m 2)]
    change MvPolynomial.aeval (przebindaLift K n m hn 0) (MvPolynomial.esymm (Fin m) K 2) = _
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
    let s_tail : Multiset K := (Finset.univ : Finset (Fin (m - n))).val.map (przebindaComp K n m hn)
    have hmap_split : (Finset.univ : Finset (Fin m)).val.map (przebindaLift K n m hn 0) =
        Multiset.replicate n (0 : K) + s_tail := by
      rw [multiset_map_univ_split hn]
      congr 1
      · have h0 : (fun a : Fin n =>
            przebindaLift K n m hn 0 ⟨a.1, a.2.trans_le hn⟩) = fun _ => 0 := by
          ext a
          simp [przebindaLift, a.2]
        rw [h0]
        simp
      · refine Multiset.map_congr rfl fun j _ => ?_
        have hnot : ¬ (n + (j : ℕ) < n) := by omega
        simp [przebindaLift, hnot]
    rw [hmap_split, hrep_zero s_tail n]
    have hsum0 : s_tail.sum = 0 := by
      dsimp only [s_tail]
      rw [Finset.sum_map_val]
      exact (przebindaString_rev_sum K (m - n)).2
    have hsum_sq : (s_tail.map fun x => x ^ 2).sum =
        ((m - n : ℕ) : K) * (((m - n : ℕ) : K) ^ 2 - 1) * (12 : K)⁻¹ := by
      simp only [s_tail, Multiset.map_map, Function.comp_apply]
      rw [Finset.sum_map_val]
      exact przebindaString_sum_sq K (m - n)
    have hrel := multiset_sum_sq_add_two_esymm s_tail
    rw [hsum0, hsum_sq] at hrel
    have hinv : (12 : K)⁻¹ - 2 * (24 : K)⁻¹ = 0 := by
      field_simp
      ring
    apply mul_left_cancel₀ (NeZero.ne (2 : K))
    linear_combination -hrel + (((m - n : ℕ) : K) * (((m - n : ℕ) : K) ^ 2 - 1)) * hinv
  have hdiff : infChar K (0 : Fin n → K) (przebindaCenterHom K n m hn (esymmCenter K m 2)) -
      infChar K (0 : Fin n → K) (zeroCenterHom K n m hn (esymmCenter K m 2)) =
      -(((m - n : ℕ) : K) * (((m - n : ℕ) : K) ^ 2 - 1) * (24 : K)⁻¹) := by
    rw [hprz_val, hzero_val, sub_zero]
  refine ⟨hdiff, fun heq => ?_⟩
  rw [heq, sub_self] at hdiff
  have hd0 : ((m - n : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : m - n ≠ 0)
  have hd1 : ((m - n : ℕ) : K) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : m - n ≠ 1))
  have hd2 : ((m - n : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast (by omega : m - n + 1 ≠ 0)
  have h24 : ((24 : K)⁻¹ : K) ≠ 0 := inv_ne_zero (by exact_mod_cast (by decide : 24 ≠ 0))
  have hfac : ((m - n : ℕ) : K) * (((m - n : ℕ) : K) ^ 2 - 1) * (24 : K)⁻¹ =
      ((m - n : ℕ) : K) * (((m - n : ℕ) : K) - 1) * (((m - n : ℕ) : K) + 1) * (24 : K)⁻¹ := by ring
  rw [hfac] at hdiff
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd0 hd1) hd2) h24 (neg_eq_zero.mp hdiff.symm)

end UnitaryDualPairsAndSharpness

end RepresentationTheory.WeilRepresentation.CapelliCenterMatch
