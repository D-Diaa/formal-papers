module

public import PaperLib.Algebra.Lie.Conformal.NijenhuisRichardson
public import PaperLib.GroupTheory.Perm.UnshuffleBlock

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Associator Symmetry and Graded Jacobi Identity for the Nijenhuis--Richardson Bracket

This module proves graded right pre-Lie associator symmetry (`LieConformal.nrComp_assoc_symm`),
characteristic-free `2`-arity self-associativity (`LieConformal.nrComp_comp_two_eq`), and the
graded Jacobi identity (`LieConformal.nrBracket_jacobi`) for the Nijenhuis--Richardson composition
and bracket on conformal cochains `C^*(A, A)` over an arbitrary commutative ring `R`, under
standard Lean axioms.

## Main declarations

* `LieConformal.nrComp_assoc_symm`: graded right pre-Lie associator symmetry
  `(f ⋄ g) ⋄ h - f ⋄ (g ⋄ h) = (-1)^((n - 1)(p - 1)) ((f ⋄ h) ⋄ g - f ⋄ (h ⋄ g))`.
* `LieConformal.nrComp_comp_two_eq`: characteristic-free `2`-arity self-associativity
  `(f ⋄ f) ⋄ f = f ⋄ (f ⋄ f)` for `f ∈ C^2(A, A)`.
* `LieConformal.nrBracket_jacobi`: graded Jacobi identity for `[f, g]_NR` with shifted degrees
  `m - 1`, `n - 1`, `p - 1`.
-/

public section

open scoped Polynomial TensorProduct BigOperators
open Equiv.Perm PaperLib

namespace LieConformal

private lemma lm_units_smul {R V W : Type*} [Semiring R] [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] (L : V →ₗ[R] W) (u : ℤˣ) (v : V) : L (u • v) = u • L v := by
  rw [Units.smul_def, map_zsmul, Units.smul_def]

/-! ### 1. Case A and Case B associator decompositions -/

section AssocProof
variable {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A] [Module R A]
  [Module R[X] A] [IsScalarTower R R[X] A]

private lemma negOnePow_nat (k : ℕ) : (k : ℤ).negOnePow = (-1 : ℤˣ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, Int.negOnePow_add, ih, pow_succ, Int.negOnePow_one, mul_comm]

private lemma applySubstMulti_assoc {σ₁ σ₂ σ₃ σ₄ σ₅ τ M₁ M₃ N : Type*}
    [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₃] [Module R M₃] [Module R[X] M₃] [IsScalarTower R R[X] M₃]
    [AddCommGroup N] [Module R N] [Module R[X] N] [IsScalarTower R R[X] N]
    (ψ₁ : MvPolynomial σ₁ R →ₐ[R] MvPolynomial (Option τ) R)
    (ψ₂ : MvPolynomial σ₃ R →ₐ[R] MvPolynomial (Option τ) R)
    (φ₁ : MvPolynomial σ₂ R →ₐ[R] MvPolynomial (Option σ₃) R)
    (φ₂ : MvPolynomial σ₄ R →ₐ[R] MvPolynomial (Option σ₃) R)
    (η₁ : MvPolynomial σ₅ R →ₐ[R] MvPolynomial (Option τ) R)
    (η₂ : MvPolynomial σ₄ R →ₐ[R] MvPolynomial (Option τ) R)
    (α₁ : MvPolynomial σ₁ R →ₐ[R] MvPolynomial (Option σ₅) R)
    (α₂ : MvPolynomial σ₂ R →ₐ[R] MvPolynomial (Option σ₅) R)
    (F : M₃ →ₗ[R] (MvPolynomial σ₄ R ⊗[R] N)) (G : M₁ →ₗ[R] (MvPolynomial σ₂ R ⊗[R] M₃))
    (v : MvPolynomial (Option τ) R)
    (hv : ∀ u : M₃, evalSubst R N η₂ (F (partialOp R M₃ u)) =
      actPoly R τ N v (evalSubst R N η₂ (F u)))
    (h1 : (MvPolynomial.aeval (fun o : Option σ₅ ↦ o.elim v (η₁ ∘ MvPolynomial.X))).comp α₁ = ψ₁)
    (h2 : (MvPolynomial.aeval (fun o : Option σ₅ ↦ o.elim v (η₁ ∘ MvPolynomial.X))).comp α₂ =
      (substLift R ψ₂).comp φ₁)
    (h3 : (substLift R ψ₂).comp φ₂ = η₂) (z : MvPolynomial σ₁ R ⊗[R] M₁) :
    applySubstMulti R ψ₁ ψ₂ ((applySubstMulti R φ₁ φ₂ F).comp G) z =
      applySubstMulti R η₁ η₂ F (applySubstMulti R α₁ α₂ G z) := by
  induction z using TensorProduct.inductionOn with
  | tmul q a =>
    rw [applySubstMulti_tmul, applySubstMulti_tmul, LinearMap.comp_apply,
      evalSubst_applySubstMulti, applySubstMulti_actPoly R η₁ η₂ F v hv,
      applySubstMulti_evalSubst R η₁ η₂ α₂ F v hv, ← AlgHom.comp_apply _ α₁ q, h1, h2, h3]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma cast_apply_eq {k₁ k₂ : ℕ} (hk : k₁ = k₂) (f : Cochain R A A k₁) (x : Fin k₂ → A) :
    Cochain.cast hk f x = evalSubst R A
      (MvPolynomial.rename (some ∘ finCongr (congrArg (· - 1) hk))) (f (x ∘ finCongr hk)) := by
  subst hk; simp

private lemma substLift_rename_some_id (σ : Type*) :
    substLift R (MvPolynomial.rename (R := R) (some : σ → Option σ)) =
      AlgHom.id R (MvPolynomial (Option σ) R) :=
  MvPolynomial.algHom_ext fun o ↦ by cases o <;> simp

private lemma substLift_comp {σ₁ σ₂ σ₃ : Type*}
    (A : MvPolynomial σ₂ R →ₐ[R] MvPolynomial (Option σ₃) R)
    (B : MvPolynomial σ₁ R →ₐ[R] MvPolynomial (Option σ₂) R) :
    substLift R ((substLift R A).comp B) = (substLift R A).comp (substLift R B) :=
  MvPolynomial.algHom_ext fun o ↦ by cases o <;> simp

private lemma substLift_rename_lambdaTuple {k₁ k₂ : ℕ} (hk : k₁ = k₂) (a : Fin k₁) :
    substLift R (MvPolynomial.rename (R := R) (some ∘ finCongr (congrArg (· - 1) hk)))
      (lambdaTuple R k₁ a) = lambdaTuple R k₂ (finCongr hk a) := by
  subst hk; rw [show (some ∘ ⇑(finCongr (congrArg (· - 1) rfl))) = (some : Fin (k₁ - 1) → _)
    from rfl, substLift_rename_some_id]; rfl

private lemma sum_unshuffle_split {M : Type*} [AddCommGroup M] {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (Φ : Equiv.Perm (Fin (m + n - 1)) → M) :
    ∑ τ ∈ Equiv.Perm.unshuffleFinset n (m + n - 1), Equiv.Perm.sign τ • Φ τ =
      (∑ δ ∈ Equiv.Perm.unshuffleFinset (n - 1) (m + n - 1 - 1),
        Equiv.Perm.sign δ • Φ (padZero (by omega) δ)) +
      (if hm2 : 2 ≤ m then (-1 : ℤˣ) ^ n •
        ∑ δ ∈ Equiv.Perm.unshuffleFinset n (m + n - 1 - 1),
          Equiv.Perm.sign δ • Φ (twistZero hm2 hn δ) else 0) := by
  classical
  let S := Equiv.Perm.unshuffleFinset n (m + n - 1)
  let S₁ := S.filter (fun τ ↦ τ ⟨0, by omega⟩ = ⟨0, by omega⟩)
  have h1 : ∑ τ ∈ S₁, Equiv.Perm.sign τ • Φ τ =
      ∑ δ ∈ Equiv.Perm.unshuffleFinset (n - 1) (m + n - 1 - 1),
        Equiv.Perm.sign δ • Φ (padZero (by omega) δ) := by
    refine (Finset.sum_bij (fun δ _ ↦ padZero (by omega) δ)
      (fun δ hδ ↦ Finset.mem_filter.mpr ⟨(mem_unshuffleFinset_padZero hm hn δ).mpr hδ,
        Fin.ext (by simp [padZero_val])⟩) (fun _ _ _ _ h ↦ padZero_inj (by omega) h)
      (fun τ hτ ↦ by
        obtain ⟨δ, hδ⟩ := padZero_surj (by omega) (Finset.mem_filter.mp hτ).2
        exact ⟨δ, (mem_unshuffleFinset_padZero hm hn δ).mp (hδ.symm ▸ (Finset.mem_filter.mp hτ).1),
          hδ⟩) (fun δ _ ↦ by rw [padZero_sign])).symm
  by_cases hm2 : 2 ≤ m
  · let S₂ := S.filter (fun τ ↦ τ ⟨n, by omega⟩ = ⟨0, by omega⟩)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun τ _ h0 hn0 ↦ by
      have := congrArg Fin.val (τ.injective (h0.trans hn0.symm)); dsimp at this; omega
    have hunion : S = S₁ ∪ S₂ := Finset.Subset.antisymm (fun τ hτ ↦ by
      rcases unshuffle_zero_or_n hm hn hτ with h0 | ⟨_, hn0⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hτ, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hτ, hn0⟩))
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have h2 : ∑ τ ∈ S₂, Equiv.Perm.sign τ • Φ τ = (-1 : ℤˣ) ^ n •
        ∑ δ ∈ Equiv.Perm.unshuffleFinset n (m + n - 1 - 1),
          Equiv.Perm.sign δ • Φ (twistZero hm2 hn δ) := by
      rw [Finset.smul_sum]
      refine (Finset.sum_bij (fun δ _ ↦ twistZero hm2 hn δ)
        (fun δ hδ ↦ Finset.mem_filter.mpr ⟨(mem_unshuffleFinset_twistZero hm2 hn δ).mpr hδ,
          Fin.ext (by simp [twistZero_val])⟩) (fun _ _ _ _ h ↦ twistZero_inj hm2 hn h)
        (fun τ hτ ↦ by
          obtain ⟨δ, hδ⟩ := twistZero_surj hm2 hn (Finset.mem_filter.mp hτ).2
          exact ⟨δ, (mem_unshuffleFinset_twistZero hm2 hn δ).mp
            (hδ.symm ▸ (Finset.mem_filter.mp hτ).1), hδ⟩)
        (fun δ _ ↦ by rw [smul_smul, twistZero_sign, mul_comm])).symm
    rw [show Equiv.Perm.unshuffleFinset n (m + n - 1) = S from rfl, hunion,
      Finset.sum_union hdisj, h1, h2]; simp only [hm2, ↓reduceDIte]
  · have hS : S = S₁ := Finset.Subset.antisymm (fun τ hτ ↦ by
      rcases unshuffle_zero_or_n hm hn hτ with h0 | ⟨hm2', _⟩
      · exact Finset.mem_filter.mpr ⟨hτ, h0⟩
      · exact absurd hm2' hm2) (Finset.filter_subset _ _)
    rw [show Equiv.Perm.unshuffleFinset n (m + n - 1) = S from rfl, hS, h1]
    simp only [hm2, ↓reduceDIte, add_zero]

private noncomputable def slotZeroLinear {k : ℕ} (hk : 1 ≤ k) (f : Cochain R A A k)
    (y : Fin (k - 1) → A) : A →ₗ[R] (MvPolynomial (Fin (k - 1)) R ⊗[R] A) where
  toFun u := f (fun a ↦ if ha : a.1 = 0 then u else y ⟨a.1 - 1, by omega⟩)
  map_add' u₁ u₂ := by
    have hu (w : A) : Function.update (fun a : Fin k ↦ if ha : a.1 = 0 then 0 else
        y ⟨a.1 - 1, by omega⟩) ⟨0, hk⟩ w =
        (fun a : Fin k ↦ if ha : a.1 = 0 then w else y ⟨a.1 - 1, by omega⟩) :=
      funext fun a ↦ by by_cases ha : a.1 = 0 <;> simp [ha, Function.update_apply, Fin.ext_iff]
    change f _ = f _ + f _; rw [← hu (u₁ + u₂), ← hu u₁, ← hu u₂, f.map_update_add]
  map_smul' r u := by
    have hu (w : A) : Function.update (fun a : Fin k ↦ if ha : a.1 = 0 then 0 else
        y ⟨a.1 - 1, by omega⟩) ⟨0, hk⟩ w =
        (fun a : Fin k ↦ if ha : a.1 = 0 then w else y ⟨a.1 - 1, by omega⟩) :=
      funext fun a ↦ by by_cases ha : a.1 = 0 <;> simp [ha, Function.update_apply, Fin.ext_iff]
    change f _ = r • f _; rw [← hu (r • u), ← hu u, f.map_update_smul]

private lemma slotZeroLinear_partial {k : ℕ} {τ : Type*} (hk : 1 ≤ k) (f : Cochain R A A k)
    (y : Fin (k - 1) → A)
    (α : MvPolynomial (Fin (k - 1)) R →ₐ[R] MvPolynomial (Option τ) R) (u : A) :
    evalSubst R A α (slotZeroLinear hk f y (partialOp R A u)) =
      actPoly R τ A (-substLift R α (lambdaTuple R k ⟨0, hk⟩))
        (evalSubst R A α (slotZeroLinear hk f y u)) := by
  have hu : Function.update (fun a : Fin k ↦ if ha : a.1 = 0 then u else
      y ⟨a.1 - 1, by omega⟩) ⟨0, hk⟩ (partialOp R A u) =
      (fun a : Fin k ↦ if ha : a.1 = 0 then partialOp R A u else y ⟨a.1 - 1, by omega⟩) :=
    funext fun a ↦ by by_cases ha : a.1 = 0 <;> simp [ha, Function.update_apply, Fin.ext_iff]
  change evalSubst R A α (f _) = _
  rw [← hu, show partialOp R A u = partialOp R A ((fun a : Fin k ↦
      if ha : a.1 = 0 then u else y ⟨a.1 - 1, by omega⟩) ⟨0, hk⟩) from by simp,
    f.map_partial, evalSubst_actPoly, map_neg]; rfl

private noncomputable def nrSummandOuterLinear {m n p : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : Cochain R A A m) (g : Cochain R A A n)
    (σ : Equiv.Perm (Fin ((m + n - 1) + p - 1))) (x : Fin ((m + n - 1) + p - 1) → A)
    (τ : Equiv.Perm (Fin (m + n - 1))) :
    A →ₗ[R] (MvPolynomial (Fin (m + n - 1 - 1)) R ⊗[R] A) where
  toFun u := nrSummand hm f g τ (nrOuterTuple σ x u)
  map_add' u₁ u₂ := by
    have h := nrSummand_update_add hm hn f g τ (nrOuterTuple σ x 0) ⟨0, by omega⟩ u₁ u₂
    rwa [nrOuterTuple_update_zero, nrOuterTuple_update_zero, nrOuterTuple_update_zero] at h
  map_smul' r u := by
    have h := nrSummand_update_smul hm hn f g τ (nrOuterTuple σ x 0) ⟨0, by omega⟩ r u
    rwa [nrOuterTuple_update_zero, nrOuterTuple_update_zero] at h

private lemma nrOuterLinear_nrComp {m n p : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : Cochain R A A m) (g : Cochain R A A n)
    (σ : Equiv.Perm (Fin ((m + n - 1) + p - 1))) (x : Fin ((m + n - 1) + p - 1) → A) :
    nrOuterLinear (by omega : 1 ≤ m + n - 1) (nrComp f g) σ x =
      ∑ τ ∈ Equiv.Perm.unshuffleFinset n (m + n - 1),
        Equiv.Perm.sign τ • nrSummandOuterLinear hm hn f g σ x τ := by
  ext u; simp [nrOuterLinear_apply, nrComp_def hm hn, nrSummandOuterLinear]

section CaseADefs
variable {m n p : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p)

private noncomputable def nrCaseASubstH (π : Equiv.Perm (Fin ((m + n - 1) + p - 1))) :
    MvPolynomial (Fin (p - 1)) R →ₐ[R]
      MvPolynomial (Option (Fin ((m + n - 1) + p - 1 - 1))) R :=
  MvPolynomial.aeval (fun k : Fin (p - 1) ↦
    lambdaTuple R ((m + n - 1) + p - 1) (π ⟨k.1, by omega⟩))

private noncomputable def nrCaseASubstG (π : Equiv.Perm (Fin ((m + n - 1) + p - 1))) :
    MvPolynomial (Fin (n - 1)) R →ₐ[R]
      MvPolynomial (Option (Fin ((m + n - 1) + p - 1 - 1))) R :=
  MvPolynomial.aeval (fun j : Fin (n - 1) ↦
    if j.1 = 0 then ∑ k : Fin p, lambdaTuple R ((m + n - 1) + p - 1) (π ⟨k.1, by omega⟩)
    else lambdaTuple R ((m + n - 1) + p - 1) (π ⟨p + j.1 - 1, by omega⟩))

private noncomputable def nrCaseASubstF (π : Equiv.Perm (Fin ((m + n - 1) + p - 1))) :
    MvPolynomial (Fin (m - 1)) R →ₐ[R]
      MvPolynomial (Option (Fin ((m + n - 1) + p - 1 - 1))) R :=
  MvPolynomial.aeval (fun r : Fin (m - 1) ↦
    if r.1 = 0 then
      ∑ i : Fin (p + (n - 1)), lambdaTuple R ((m + n - 1) + p - 1) (π ⟨i.1, by omega⟩)
    else lambdaTuple R ((m + n - 1) + p - 1) (π ⟨p + (n - 1) + r.1 - 1, by omega⟩))

private noncomputable def nrCaseASummand (f : Cochain R A A m) (g : Cochain R A A n)
    (h : Cochain R A A p) (π : Equiv.Perm (Fin ((m + n - 1) + p - 1)))
    (x : Fin ((m + n - 1) + p - 1) → A) :
    MvPolynomial (Fin ((m + n - 1) + p - 1 - 1)) R ⊗[R] A :=
  let G_lin := slotZeroLinear hn g (fun j ↦ x (π ⟨p + j.1, by omega⟩))
  let F_lin := slotZeroLinear hm f (fun r ↦ x (π ⟨p + (n - 1) + r.1, by omega⟩))
  applySubstMulti R (nrCaseASubstH hm hn hp π) (MvPolynomial.rename some)
    ((applySubstMulti R (nrCaseASubstG hm hn hp π) (nrCaseASubstF hm hn hp π) F_lin).comp G_lin)
    (h (fun k : Fin p ↦ x (π ⟨k.1, by omega⟩)))

private lemma nrCaseA_left_term
    (f : Cochain R A A m) (g : Cochain R A A n) (h : Cochain R A A p)
    (σ : Equiv.Perm (Fin ((m + n - 1) + p - 1)))
    (δ : Equiv.Perm (Fin (m + n - 1 - 1))) (x : Fin ((m + n - 1) + p - 1) → A) :
    let δ' : Equiv.Perm (Fin ((m + n - 1) + p - 1 - p)) := (finCongr (by omega)).permCongr δ
    let π := σ * blockDiagPerm p ((m + n - 1) + p - 1) (by omega) 1 δ'
    applySubstMulti R (nrInnerSubst R (m + n - 1) p σ) (nrOuterSubst R (m + n - 1) p σ)
        (nrSummandOuterLinear hm hn f g σ x (padZero (by omega) δ))
        (h (fun k : Fin p ↦ x (σ ⟨k.1, by omega⟩))) =
      nrCaseASummand hm hn hp f g h π x := by
  intro δ' π
  let τ := padZero (by omega : 1 ≤ m + n - 1) δ
  let N := (m + n - 1) + p - 1
  have hπ_l (k : ℕ) (hk : k < p) : π ⟨k, by omega⟩ = σ ⟨k, by omega⟩ := by
    rw [Equiv.Perm.mul_apply, blockDiagPerm_apply_left_val _ _ _ _ _ hk]; simp
  have hπ_r (t : ℕ) (ht : t < m + n - 1 - 1) :
      π ⟨p + t, by omega⟩ = σ ⟨p + (δ ⟨t, ht⟩).1, by omega⟩ := by
    rw [Equiv.Perm.mul_apply, blockDiagPerm_apply_right_val _ _ _ _ _ (by simp : p ≤ p + t)]
    exact congrArg σ (Fin.ext (by simp [δ', Equiv.permCongr_apply]))
  have hh : (fun k : Fin p ↦ x (σ ⟨k.1, by omega⟩)) = (fun k : Fin p ↦ x (π ⟨k.1, by omega⟩)) :=
    funext fun k ↦ congrArg x (hπ_l k.1 k.2).symm
  have hG (u : A) : (fun j : Fin n ↦ nrOuterTuple σ x u (τ ⟨j.1, by omega⟩)) =
      (fun j : Fin n ↦ if hj : j.1 = 0 then u else x (π ⟨p + (j.1 - 1), by omega⟩)) :=
    funext fun j ↦ by
      by_cases hj : j.1 = 0
      · simp [τ, padZero_val, hj, nrOuterTuple_def]
      · have hτj : τ ⟨j.1, by omega⟩ = ⟨(δ ⟨j.1 - 1, by omega⟩).1 + 1, by omega⟩ :=
          Fin.ext (by simp [τ, padZero_val, hj])
        rw [hτj, nrOuterTuple_def]; simp [hj, hπ_r (j.1 - 1) (by omega)]
  have hF (u v : A) : nrOuterTuple τ (nrOuterTuple σ x u) v =
      (fun a : Fin m ↦
        if ha : a.1 = 0 then v else x (π ⟨p + (n - 1) + (a.1 - 1), by omega⟩)) := by
    ext a; by_cases ha : a.1 = 0
    · simp [nrOuterTuple_def, ha]
    · have hτa : τ ⟨n + (a.1 - 1), by omega⟩ =
          ⟨(δ ⟨n - 1 + (a.1 - 1), by omega⟩).1 + 1, by omega⟩ := Fin.ext <| by
        simp only [τ, padZero_val, show n + (a.1 - 1) ≠ 0 by omega, ↓reduceDIte]
        exact congrArg (fun j ↦ (δ j).1 + 1) (Fin.ext (by dsimp; omega))
      simp only [nrOuterTuple_def, ha, ↓reduceDIte, hτa, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel]
      exact congrArg x <| (hπ_r (n - 1 + (a.1 - 1)) (by omega)).symm.trans <|
        congrArg π (Fin.ext (by dsimp; omega))
  have halg_H : nrInnerSubst R (m + n - 1) p σ = nrCaseASubstH hm hn hp π :=
    MvPolynomial.algHom_ext fun k ↦ by
      rw [nrInnerSubst_X R (by omega) hp, nrCaseASubstH, MvPolynomial.aeval_X, hπ_l k.1 (by omega)]
  have halg_G : (substLift R (nrOuterSubst R (m + n - 1) p σ)).comp (nrInnerSubst R m n τ) =
      nrCaseASubstG hm hn hp π := MvPolynomial.algHom_ext fun j ↦ by
    rw [AlgHom.comp_apply, nrInnerSubst_X R hm hn,
      substLift_nrOuterSubst_lambdaTuple R (by omega) hp, nrCaseASubstG, MvPolynomial.aeval_X]
    by_cases hj : j.1 = 0
    · have h0 : (τ ⟨j.1, by omega⟩).1 = 0 := by simp [τ, padZero_val, hj]
      simp only [hj, ↓reduceIte]
      split_ifs with h1
      · exact Finset.sum_congr rfl fun (k : Fin p) _ ↦
          congrArg (lambdaTuple R N) (hπ_l k.1 k.2).symm
      · exact absurd (by simpa [hj] using h0) h1
    · have hne : (τ ⟨j.1, by omega⟩).1 ≠ 0 := by simp [τ, padZero_val, hj]
      simp only [hj, ↓reduceIte]
      split_ifs with h1
      · exact absurd h1 hne
      · simp only [τ, padZero_val, hj, ↓reduceDIte]
        exact congrArg (lambdaTuple R N) <| (hπ_r (j.1 - 1) (by omega)).symm.trans <|
          congrArg π (Fin.ext (by dsimp; omega))
  have halg_F : (substLift R (nrOuterSubst R (m + n - 1) p σ)).comp (nrOuterSubst R m n τ) =
      nrCaseASubstF hm hn hp π := MvPolynomial.algHom_ext fun r ↦ by
    rw [AlgHom.comp_apply, nrOuterSubst_X R hm hn, nrCaseASubstF, MvPolynomial.aeval_X]
    by_cases hr : r.1 = 0
    · simp only [hr, ↓reduceIte, map_sum]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Fin.sum_univ_succ, substLift_nrOuterSubst_lambdaTuple R (by omega) hp]
      have h0 : (τ ⟨(0 : Fin (d + 1)).1, by omega⟩).1 = 0 := by simp [τ, padZero_val]
      simp only [h0, ↓reduceDIte]
      have hrhs := Fin.sum_univ_add (fun i : Fin (p + d) ↦
        lambdaTuple R N (π ⟨i.1, by omega⟩))
      have hcongr : (∑ i : Fin (p + (d + 1 - 1)), lambdaTuple R N (π ⟨i.1, by omega⟩)) =
          (∑ k : Fin p, lambdaTuple R N (π ⟨k.1, by omega⟩)) +
            ∑ t : Fin d, lambdaTuple R N (π ⟨p + t.1, by omega⟩) :=
        (Fintype.sum_equiv (finCongr (by omega : p + (d + 1 - 1) = p + d)) _
          (fun i : Fin (p + d) ↦ lambdaTuple R N (π ⟨i.1, by omega⟩))
          (fun i ↦ congrArg (lambdaTuple R N ∘ π) (Fin.ext rfl))).trans hrhs
      rw [hcongr]; congr 1
      · exact Finset.sum_congr rfl fun (k : Fin p) _ ↦
          congrArg (lambdaTuple R N) (hπ_l k.1 k.2).symm
      · refine Finset.sum_congr rfl fun (t : Fin d) _ ↦ ?_
        have hne : (τ ⟨t.succ.1, by omega⟩).1 ≠ 0 := by simp [τ, padZero_val]
        rw [substLift_nrOuterSubst_lambdaTuple R (by omega) hp]
        split_ifs with h1
        · exact absurd h1 hne
        · simp only [τ, padZero_val, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceDIte, Nat.add_sub_cancel]
          exact congrArg (lambdaTuple R N) (hπ_r t.1 (by omega)).symm
    · have hne : (τ ⟨n + r.1 - 1, by omega⟩).1 ≠ 0 := by
        simp [τ, padZero_val, show n + r.1 - 1 ≠ 0 by omega]
      simp only [hr, ↓reduceIte]
      rw [substLift_nrOuterSubst_lambdaTuple R (by omega) hp]
      split_ifs with h1
      · exact absurd h1 hne
      · simp only [τ, padZero_val, show n + r.1 - 1 ≠ 0 by omega, ↓reduceDIte]
        exact congrArg (lambdaTuple R N) <| (hπ_r (n + r.1 - 2) (by omega)).symm.trans <|
          congrArg π (Fin.ext (by dsimp; omega))
  have hinner (u : A) : evalSubst R A (nrOuterSubst R (m + n - 1) p σ)
      (nrSummandOuterLinear hm hn f g σ x τ u) =
      (applySubstMulti R (nrCaseASubstG hm hn hp π) (nrCaseASubstF hm hn hp π)
          (slotZeroLinear hm f (fun r ↦ x (π ⟨p + (n - 1) + r.1, by omega⟩))))
        (slotZeroLinear hn g (fun j ↦ x (π ⟨p + j.1, by omega⟩)) u) := by
    rw [show nrSummandOuterLinear hm hn f g σ x τ u =
        nrSummand hm f g τ (nrOuterTuple σ x u) from rfl, nrSummand_def,
      evalSubst_applySubstMulti, halg_G, halg_F]
    have hF' : nrOuterLinear hm f τ (nrOuterTuple σ x u) =
        slotZeroLinear hm f (fun r ↦ x (π ⟨p + (n - 1) + r.1, by omega⟩)) :=
      LinearMap.ext fun v ↦ by rw [nrOuterLinear_apply]; exact congrArg f (hF u v)
    rw [hF']; congr 1; exact congrArg g (hG u)
  rw [hh, halg_H]; dsimp only [nrCaseASummand]
  induction (h (fun k : Fin p ↦ x (π ⟨k.1, by omega⟩))) using TensorProduct.inductionOn with
  | tmul q a => rw [applySubstMulti_tmul, hinner a, applySubstMulti_tmul, evalSubst_id]; rfl
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

private lemma nrCaseA_right_term
    (f : Cochain R A A m) (g : Cochain R A A n) (h : Cochain R A A p)
    (ρ : Equiv.Perm (Fin (m + (n + p - 1) - 1)))
    (τ' : Equiv.Perm (Fin (n + p - 1))) (x : Fin ((m + n - 1) + p - 1) → A) :
    let N₁ := (m + n - 1) + p - 1
    let N₂ := m + (n + p - 1) - 1
    let c₂₁ : Fin N₂ ≃ Fin N₁ := finCongr (by omega)
    let e₂₁ : Fin (N₂ - 1) ≃ Fin (N₁ - 1) := finCongr (by omega)
    let ρ' : Equiv.Perm (Fin N₁) := c₂₁.permCongr ρ
    let τ'' : Equiv.Perm (Fin (p + (n - 1))) := (finCongr (by omega)).permCongr τ'
    let π := ρ' * blockDiagPerm (p + (n - 1)) N₁ (by omega) τ'' 1
    evalSubst R A (MvPolynomial.rename (some ∘ e₂₁))
        (applySubstMulti R (nrInnerSubst R m (n + p - 1) ρ) (nrOuterSubst R m (n + p - 1) ρ)
          (nrOuterLinear hm f ρ (x ∘ c₂₁))
          (nrSummand hn g h τ' (fun i : Fin (n + p - 1) ↦ x (c₂₁ (ρ ⟨i.1, by omega⟩))))) =
      nrCaseASummand hm hn hp f g h π x := by
  intro N₁ N₂ c₂₁ e₂₁ ρ' τ'' π
  let ren := MvPolynomial.rename (R := R) (some ∘ ⇑e₂₁)
  have hren_lt (a : Fin N₂) :
      substLift R ren (lambdaTuple R N₂ a) = lambdaTuple R N₁ (c₂₁ a) :=
    substLift_rename_lambdaTuple (by omega) a
  have hρ' (k : ℕ) (hk : k < N₂) : ρ' ⟨k, by omega⟩ = c₂₁ (ρ ⟨k, hk⟩) :=
    congrArg c₂₁ (congrArg ρ (Fin.ext rfl))
  have hπ_l (i : ℕ) (hi : i < p + (n - 1)) :
      π ⟨i, by omega⟩ = c₂₁ (ρ ⟨(τ' ⟨i, by omega⟩).1, by omega⟩) := by
    rw [Equiv.Perm.mul_apply,
      blockDiagPerm_apply_left_val (p + (n - 1)) N₁ (by omega) τ'' 1 (i := ⟨i, by omega⟩) hi]
    exact (hρ' _ (by omega)).trans (congrArg c₂₁ (congrArg ρ (Fin.ext rfl)))
  have hπ_r (r : ℕ) (hr : r < m - 1) :
      π ⟨p + (n - 1) + r, by omega⟩ = c₂₁ (ρ ⟨(n + p - 1) + r, by omega⟩) := by
    rw [Equiv.Perm.mul_apply, blockDiagPerm_apply_right_one (p + (n - 1)) N₁ (by omega) τ''
      (i := ⟨p + (n - 1) + r, by omega⟩) (by dsimp; omega)]
    exact (hρ' _ (by omega)).trans (congrArg c₂₁ (congrArg ρ (Fin.ext (by dsimp; omega))))
  have hsum_eq : ∑ i : Fin (p + (n - 1)), lambdaTuple R N₁ (π ⟨i.1, by omega⟩) =
      ∑ i : Fin (n + p - 1), lambdaTuple R N₁ (ρ' ⟨i.1, by omega⟩) := by
    calc ∑ i : Fin (p + (n - 1)), lambdaTuple R N₁ (π ⟨i.1, by omega⟩)
        = ∑ i : Fin (p + (n - 1)), lambdaTuple R N₁ (ρ' ⟨(τ'' i).1, by omega⟩) :=
          Finset.sum_congr rfl fun i _ ↦ congrArg (lambdaTuple R N₁) <| by
            rw [Equiv.Perm.mul_apply,
              blockDiagPerm_apply_left_val (p + (n - 1)) N₁ (by omega) τ'' 1 i.2]
      _ = ∑ i : Fin (p + (n - 1)), lambdaTuple R N₁ (ρ' ⟨i.1, by omega⟩) :=
          Equiv.sum_comp τ'' (fun j : Fin (p + (n - 1)) ↦ lambdaTuple R N₁ (ρ' ⟨j.1, by omega⟩))
      _ = ∑ i : Fin (n + p - 1), lambdaTuple R N₁ (ρ' ⟨i.1, by omega⟩) :=
          Fintype.sum_equiv (finCongr (by omega : p + (n - 1) = n + p - 1)) _ _ fun i ↦
            congrArg (lambdaTuple R N₁ ∘ ρ') (Fin.ext rfl)
  have hη₂ : (substLift R ren).comp (nrOuterSubst R m (n + p - 1) ρ) =
      nrCaseASubstF hm hn hp π := MvPolynomial.algHom_ext fun r ↦ by
    rw [AlgHom.comp_apply, nrOuterSubst_X R hm (by omega), nrCaseASubstF, MvPolynomial.aeval_X]
    by_cases hr : r.1 = 0
    · simp only [hr, ↓reduceIte, map_sum]; rw [hsum_eq]
      exact Finset.sum_congr rfl fun i _ ↦ (hren_lt (ρ ⟨i.1, by omega⟩)).trans
        (congrArg (lambdaTuple R N₁) (hρ' i.1 (by omega)).symm)
    · simp only [hr, ↓reduceIte]
      refine (hren_lt (ρ ⟨n + p - 1 + r.1 - 1, by omega⟩)).trans (congrArg (lambdaTuple R N₁) ?_)
      have hr0 : 1 ≤ r.1 := Nat.pos_of_ne_zero hr
      have h1 := (hπ_r (r.1 - 1) (by omega)).symm
      have ha : (⟨p + (n - 1) + (r.1 - 1), by omega⟩ : Fin N₁) =
          ⟨p + (n - 1) + r.1 - 1, by omega⟩ := Fin.ext (show p + (n - 1) + (r.1 - 1) =
        p + (n - 1) + r.1 - 1 by omega)
      have hb : (⟨n + p - 1 + (r.1 - 1), by omega⟩ : Fin N₂) =
          ⟨n + p - 1 + r.1 - 1, by omega⟩ := Fin.ext (show (n + p - 1) + (r.1 - 1) =
        n + p - 1 + r.1 - 1 by omega)
      rw [ha, hb] at h1; exact h1
  have hF_eq : nrOuterLinear hm f ρ (x ∘ c₂₁) =
      slotZeroLinear hm f (fun r ↦ x (π ⟨p + (n - 1) + r.1, by omega⟩)) := by
    ext u; rw [nrOuterLinear_apply]; refine congrArg f (funext fun a ↦ ?_)
    by_cases ha : a.1 = 0
    · simp [nrOuterTuple_def, ha]
    · simp only [nrOuterTuple_def, ha, ↓reduceDIte, Function.comp_apply]
      exact congrArg x (hπ_r (a.1 - 1) (by omega)).symm
  have hG_eq : nrOuterLinear hn g τ' (fun i ↦ x (c₂₁ (ρ ⟨i.1, by omega⟩))) =
      slotZeroLinear hn g (fun j ↦ x (π ⟨p + j.1, by omega⟩)) := by
    ext u; rw [nrOuterLinear_apply]; refine congrArg g (funext fun j ↦ ?_)
    by_cases hj : j.1 = 0
    · simp [nrOuterTuple_def, hj]
    · simp only [nrOuterTuple_def, hj, ↓reduceDIte]
      exact congrArg x (hπ_l (p + (j.1 - 1)) (by omega)).symm
  have hh_eq : (fun k : Fin p ↦ x (c₂₁ (ρ ⟨(τ' ⟨k.1, by omega⟩).1, by omega⟩))) =
      (fun k : Fin p ↦ x (π ⟨k.1, by omega⟩)) :=
    funext fun k ↦ congrArg x (hπ_l k.1 (by omega)).symm
  let η₁ := (substLift R ren).comp (nrInnerSubst R m (n + p - 1) ρ)
  let v := -(∑ i : Fin (n + p - 1), lambdaTuple R N₁ (ρ' ⟨i.1, by omega⟩))
  let F_lin := slotZeroLinear hm f (fun r ↦ x (π ⟨p + (n - 1) + r.1, by omega⟩))
  have hv (u : A) : evalSubst R A (nrCaseASubstF hm hn hp π) (F_lin (partialOp R A u)) =
      actPoly R (Fin (N₁ - 1)) A v (evalSubst R A (nrCaseASubstF hm hn hp π) (F_lin u)) := by
    rw [slotZeroLinear_partial, ← hη₂, substLift_comp, AlgHom.comp_apply,
      substLift_nrOuterSubst_lambdaTuple R hm (by omega)]
    simp only [↓reduceDIte, map_sum]
    have hsum' : ∑ j : Fin (n + p - 1), substLift R ren
        (lambdaTuple R N₂ (ρ ⟨j.1, by omega⟩)) = -v := by
      simp only [v, neg_neg]
      exact Finset.sum_congr rfl fun j _ ↦ (hren_lt (ρ ⟨j.1, by omega⟩)).trans
        (congrArg (lambdaTuple R N₁) (hρ' j.1 (by omega)).symm)
    rw [hsum', neg_neg]
  have hγ (b : Fin (n + p - 1)) :
      MvPolynomial.aeval (fun o : Option (Fin (n + p - 1 - 1)) ↦
          o.elim v (η₁ ∘ MvPolynomial.X)) (lambdaTuple R (n + p - 1) b) =
        lambdaTuple R N₁ (ρ' ⟨b.1, by omega⟩) := by
    have hfun : (fun o : Option (Fin (n + p - 1 - 1)) ↦ o.elim v (η₁ ∘ MvPolynomial.X)) =
        (fun o : Option (Fin (n + p - 1 - 1)) ↦
          o.elim (-(∑ j : Fin (n + p - 1), lambdaTuple R N₁ (ρ' ⟨j.1, by omega⟩)))
            (fun r ↦ lambdaTuple R N₁ (ρ' ⟨r.1, by omega⟩))) := by
      funext o; cases o with
      | none => rfl
      | some r =>
        simp only [Option.elim_some, Function.comp_apply, η₁, AlgHom.comp_apply]
        rw [nrInnerSubst_X R hm (by omega), hren_lt]
        exact congrArg (lambdaTuple R N₁) (hρ' r.1 (by omega)).symm
    rw [hfun]
    exact aeval_lambdaTuple R (by omega : 1 ≤ n + p - 1)
      (fun j : Fin (n + p - 1) ↦ lambdaTuple R N₁ (ρ' ⟨j.1, by omega⟩)) b
  have h1 : (MvPolynomial.aeval (fun o : Option (Fin (n + p - 1 - 1)) ↦
        o.elim v (η₁ ∘ MvPolynomial.X))).comp (nrInnerSubst R n p τ') =
      nrCaseASubstH hm hn hp π := MvPolynomial.algHom_ext fun k ↦ by
    rw [AlgHom.comp_apply, nrInnerSubst_X R hn hp, hγ, nrCaseASubstH, MvPolynomial.aeval_X]
    exact congrArg (lambdaTuple R N₁) ((hρ' _ (by omega)).trans (hπ_l k.1 (by omega)).symm)
  have h2 : (MvPolynomial.aeval (fun o : Option (Fin (n + p - 1 - 1)) ↦
        o.elim v (η₁ ∘ MvPolynomial.X))).comp (nrOuterSubst R n p τ') =
      (substLift R (MvPolynomial.rename some)).comp (nrCaseASubstG hm hn hp π) := by
    rw [substLift_rename_some_id, AlgHom.id_comp]
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, nrOuterSubst_X R hn hp, nrCaseASubstG, MvPolynomial.aeval_X]
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceIte, map_sum, hγ]
      exact Finset.sum_congr rfl fun (k : Fin p) _ ↦ congrArg (lambdaTuple R N₁)
        ((hρ' _ (by omega)).trans (hπ_l k.1 (by omega)).symm)
    · simp only [hj, ↓reduceIte, hγ]
      have h1 := (hπ_l (p + j.1 - 1) (by omega)).symm
      exact congrArg (lambdaTuple R N₁) ((hρ' (τ' ⟨p + j.1 - 1, by omega⟩).1 (by omega)).trans h1)
  have h3 : (substLift R (MvPolynomial.rename some)).comp (nrCaseASubstF hm hn hp π) =
      nrCaseASubstF hm hn hp π := by rw [substLift_rename_some_id, AlgHom.id_comp]
  rw [evalSubst_applySubstMulti, hη₂, hF_eq]
  have hsub : nrSummand hn g h τ' (fun i : Fin (n + p - 1) ↦ x (c₂₁ (ρ ⟨i.1, by omega⟩))) =
      applySubstMulti R (nrInnerSubst R n p τ') (nrOuterSubst R n p τ')
        (nrOuterLinear hn g τ' (fun i ↦ x (c₂₁ (ρ ⟨i.1, by omega⟩))))
        (h (fun k : Fin p ↦ x (c₂₁ (ρ ⟨(τ' ⟨k.1, by omega⟩).1, by omega⟩)))) := by
    rw [nrSummand_def]
  rw [hsub, hG_eq, hh_eq]
  exact (applySubstMulti_assoc (nrCaseASubstH hm hn hp π) (MvPolynomial.rename some)
    (nrCaseASubstG hm hn hp π) (nrCaseASubstF hm hn hp π) η₁ (nrCaseASubstF hm hn hp π)
    (nrInnerSubst R n p τ') (nrOuterSubst R n p τ') F_lin _ v hv h1 h2 h3 _).symm

end CaseADefs

section CaseBDefs
variable {m n p : ℕ} (hm2 : 2 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p)

private noncomputable def nrCaseBSubstH (π : Equiv.Perm (Fin ((m + n - 1) + p - 1))) :
    MvPolynomial (Fin (p - 1)) R →ₐ[R]
      MvPolynomial (Option (Fin ((m + n - 1) + p - 1 - 1))) R :=
  MvPolynomial.aeval (fun k : Fin (p - 1) ↦
    lambdaTuple R ((m + n - 1) + p - 1) (π ⟨k.1, by omega⟩))

private noncomputable def nrCaseBSubstG (π : Equiv.Perm (Fin ((m + n - 1) + p - 1))) :
    MvPolynomial (Fin (n - 1)) R →ₐ[R]
      MvPolynomial (Option (Fin ((m + n - 1) + p - 1 - 1))) R :=
  MvPolynomial.aeval (fun j : Fin (n - 1) ↦
    lambdaTuple R ((m + n - 1) + p - 1) (π ⟨p + j.1, by omega⟩))

private noncomputable def nrCaseBSubstF (π : Equiv.Perm (Fin ((m + n - 1) + p - 1))) :
    MvPolynomial (Fin (m - 1)) R →ₐ[R]
      MvPolynomial (Option (Fin ((m + n - 1) + p - 1 - 1))) R :=
  MvPolynomial.aeval (fun r : Fin (m - 1) ↦
    if hr0 : r.1 = 0 then ∑ j : Fin n, lambdaTuple R ((m + n - 1) + p - 1) (π ⟨p + j.1, by omega⟩)
    else if hr1 : r.1 = 1 then
      ∑ k : Fin p, lambdaTuple R ((m + n - 1) + p - 1) (π ⟨k.1, by omega⟩)
    else lambdaTuple R ((m + n - 1) + p - 1) (π ⟨p + n + (r.1 - 2), by
      have := r.2; omega⟩))

private def nrCaseBTuple {m n p : ℕ} (π : Equiv.Perm (Fin ((m + n - 1) + p - 1)))
    (x : Fin ((m + n - 1) + p - 1) → A) (v u : A) (a : Fin m) : A :=
  if ha0 : a.1 = 0 then v else if ha1 : a.1 = 1 then u else
    x (π ⟨p + n + (a.1 - 2), by have := a.2; omega⟩)

omit [AddCommGroup A] in
private lemma nrCaseBTuple_update_one {m n p : ℕ} (hm2 : 2 ≤ m)
    (π : Equiv.Perm (Fin ((m + n - 1) + p - 1)))
    (x : Fin ((m + n - 1) + p - 1) → A) (v u₁ u₂ : A) :
    Function.update (nrCaseBTuple (m := m) (n := n) (p := p) π x v u₁) ⟨1, by omega⟩ u₂ =
      nrCaseBTuple (m := m) (n := n) (p := p) π x v u₂ := funext fun a ↦ by
  by_cases ha0 : a.1 = 0
  · rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
    simp [nrCaseBTuple, ha0]
  · by_cases ha1 : a.1 = 1
    · rw [show a = ⟨1, by omega⟩ from Fin.ext ha1, Function.update_self]; simp [nrCaseBTuple]
    · rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
      simp [nrCaseBTuple, ha0, ha1]

omit [AddCommGroup A] in
private lemma nrCaseBTuple_update_zero {m n p : ℕ} (hm2 : 2 ≤ m)
    (π : Equiv.Perm (Fin ((m + n - 1) + p - 1)))
    (x : Fin ((m + n - 1) + p - 1) → A) (v₁ v₂ u : A) :
    Function.update (nrCaseBTuple (m := m) (n := n) (p := p) π x v₁ u) ⟨0, by omega⟩ v₂ =
      nrCaseBTuple (m := m) (n := n) (p := p) π x v₂ u := funext fun a ↦ by
  by_cases ha0 : a.1 = 0
  · rw [show a = ⟨0, by omega⟩ from Fin.ext ha0, Function.update_self]; simp [nrCaseBTuple]
  · rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
    simp [nrCaseBTuple, ha0]

private noncomputable def nrCaseBMul (f : Cochain R A A m)
    (π : Equiv.Perm (Fin ((m + n - 1) + p - 1))) (x : Fin ((m + n - 1) + p - 1) → A) :
    (MvPolynomial (Fin (n - 1)) R ⊗[R] A) →ₗ[R]
      (MvPolynomial (Fin (p - 1)) R ⊗[R] A) →ₗ[R]
        (MvPolynomial (Fin ((m + n - 1) + p - 1 - 1)) R ⊗[R] A) :=
  TensorProduct.lift
    { toFun := fun q_g ↦
        { toFun := fun v ↦
            TensorProduct.lift
              { toFun := fun q_h ↦
                  { toFun := fun u ↦
                      actPoly R (Fin ((m + n - 1) + p - 1 - 1)) A
                        (nrCaseBSubstG hm2 hn hp π q_g * nrCaseBSubstH hm2 hn hp π q_h)
                        (evalSubst R A (nrCaseBSubstF hm2 hn hp π)
                          (f (nrCaseBTuple (m := m) (n := n) (p := p) π x v u)))
                    map_add' := fun u₁ u₂ ↦ by
                      rw [← nrCaseBTuple_update_one (m := m) (n := n) (p := p) hm2 π x v
                          0 (u₁ + u₂),
                        ← nrCaseBTuple_update_one (m := m) (n := n) (p := p) hm2 π x v 0 u₁,
                        ← nrCaseBTuple_update_one (m := m) (n := n) (p := p) hm2 π x v 0 u₂,
                        f.map_update_add, map_add, map_add]
                    map_smul' := fun r u ↦ by
                      rw [← nrCaseBTuple_update_one (m := m) (n := n) (p := p) hm2 π x v 0 (r • u),
                        ← nrCaseBTuple_update_one (m := m) (n := n) (p := p) hm2 π x v 0 u,
                        f.map_update_smul, map_smul, map_smul, RingHom.id_apply] }
                map_add' := fun q₁ q₂ ↦ LinearMap.ext fun u ↦ by simp [mul_add, map_add]
                map_smul' := fun r q ↦ LinearMap.ext fun u ↦ by simp [map_smul] }
          map_add' := fun v₁ v₂ ↦ TensorProduct.ext' fun q_h u ↦ by
            simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.add_apply]
            rw [← nrCaseBTuple_update_zero (m := m) (n := n) (p := p) hm2 π x 0 (v₁ + v₂) u,
              ← nrCaseBTuple_update_zero (m := m) (n := n) (p := p) hm2 π x 0 v₁ u,
              ← nrCaseBTuple_update_zero (m := m) (n := n) (p := p) hm2 π x 0 v₂ u,
              f.map_update_add, map_add, map_add]
          map_smul' := fun r v ↦ TensorProduct.ext' fun q_h u ↦ by
            simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.smul_apply, RingHom.id_apply]
            rw [← nrCaseBTuple_update_zero (m := m) (n := n) (p := p) hm2 π x 0 (r • v) u,
              ← nrCaseBTuple_update_zero (m := m) (n := n) (p := p) hm2 π x 0 v u,
              f.map_update_smul, map_smul, map_smul] }
      map_add' := fun q₁ q₂ ↦ LinearMap.ext fun v ↦ TensorProduct.ext' fun q_h u ↦ by
        simp [add_mul, map_add]
      map_smul' := fun r q ↦ LinearMap.ext fun v ↦ TensorProduct.ext' fun q_h u ↦ by
        simp [map_smul] }

private lemma nrCaseBMul_tmul (f : Cochain R A A m)
    (π : Equiv.Perm (Fin ((m + n - 1) + p - 1))) (x : Fin ((m + n - 1) + p - 1) → A)
    (q_g : MvPolynomial (Fin (n - 1)) R) (v : A)
    (q_h : MvPolynomial (Fin (p - 1)) R) (u : A) :
    nrCaseBMul hm2 hn hp f π x (q_g ⊗ₜ[R] v) (q_h ⊗ₜ[R] u) =
      actPoly R (Fin ((m + n - 1) + p - 1 - 1)) A
        (nrCaseBSubstG hm2 hn hp π q_g * nrCaseBSubstH hm2 hn hp π q_h)
        (evalSubst R A (nrCaseBSubstF hm2 hn hp π)
          (f (nrCaseBTuple (m := m) (n := n) (p := p) π x v u))) := by
  rfl

private noncomputable def nrCaseBSummand (f : Cochain R A A m) (g : Cochain R A A n)
    (h : Cochain R A A p) (π : Equiv.Perm (Fin ((m + n - 1) + p - 1)))
    (x : Fin ((m + n - 1) + p - 1) → A) :
    MvPolynomial (Fin ((m + n - 1) + p - 1 - 1)) R ⊗[R] A :=
  nrCaseBMul hm2 hn hp f π x
    (g (fun j : Fin n ↦ x (π ⟨p + j.1, by omega⟩)))
    (h (fun k : Fin p ↦ x (π ⟨k.1, by omega⟩)))

private lemma nrCaseB_left_term
    (f : Cochain R A A m) (g : Cochain R A A n) (h : Cochain R A A p)
    (σ : Equiv.Perm (Fin ((m + n - 1) + p - 1)))
    (δ : Equiv.Perm (Fin (m + n - 1 - 1))) (x : Fin ((m + n - 1) + p - 1) → A) :
    let δ' : Equiv.Perm (Fin ((m + n - 1) + p - 1 - p)) := (finCongr (by omega)).permCongr δ
    let π := σ * blockDiagPerm p ((m + n - 1) + p - 1) (by omega) 1 δ'
    applySubstMulti R (nrInnerSubst R (m + n - 1) p σ) (nrOuterSubst R (m + n - 1) p σ)
        (nrSummandOuterLinear (by omega) hn f g σ x (twistZero hm2 hn δ))
        (h (fun k : Fin p ↦ x (σ ⟨k.1, by omega⟩))) =
      nrCaseBSummand hm2 hn hp f g h π x := by
  intro δ' π
  let τ := twistZero hm2 hn δ
  let N := (m + n - 1) + p - 1
  have hm : 1 ≤ m := by omega
  have hπ_l (k : ℕ) (hk : k < p) : π ⟨k, by omega⟩ = σ ⟨k, by omega⟩ := by
    rw [Equiv.Perm.mul_apply, blockDiagPerm_apply_left_val _ _ _ _ _ hk]; simp
  have hπ_r (t : ℕ) (ht : t < m + n - 1 - 1) :
      π ⟨p + t, by omega⟩ = σ ⟨p + (δ ⟨t, ht⟩).1, by omega⟩ := by
    rw [Equiv.Perm.mul_apply, blockDiagPerm_apply_right_val _ _ _ _ _ (by simp : p ≤ p + t)]
    exact congrArg σ (Fin.ext (by simp [δ', Equiv.permCongr_apply]))
  have hh : (fun k : Fin p ↦ x (σ ⟨k.1, by omega⟩)) = (fun k : Fin p ↦ x (π ⟨k.1, by omega⟩)) :=
    funext fun k ↦ congrArg x (hπ_l k.1 k.2).symm
  have hG (u : A) : (fun j : Fin n ↦ nrOuterTuple σ x u (τ ⟨j.1, by omega⟩)) =
      (fun j : Fin n ↦ x (π ⟨p + j.1, by omega⟩)) := funext fun j ↦ by
    have hτj : τ ⟨j.1, by omega⟩ = ⟨(δ ⟨j.1, by omega⟩).1 + 1, by omega⟩ :=
      Fin.ext (by simp [τ, twistZero_val, j.2])
    rw [hτj, nrOuterTuple_def]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    exact congrArg x (hπ_r j.1 (by omega)).symm
  have hF (u v : A) : nrOuterTuple τ (nrOuterTuple σ x u) v =
      nrCaseBTuple (m := m) (n := n) (p := p) π x v u := by
    ext a; by_cases ha0 : a.1 = 0
    · simp [nrOuterTuple_def, nrCaseBTuple, ha0]
    · by_cases ha1 : a.1 = 1
      · have hτa : (τ ⟨n + (1 - 1), by omega⟩).1 = 0 := by simp [τ, twistZero_val]
        simp only [nrOuterTuple_def, nrCaseBTuple, ha1, ↓reduceDIte, hτa]
      · have hτa : τ ⟨n + (a.1 - 1), by omega⟩ =
            ⟨(δ ⟨n + (a.1 - 1) - 1, by omega⟩).1 + 1, by omega⟩ := Fin.ext <| by
          simp [τ, twistZero_val, show ¬ (n + (a.1 - 1) < n) by omega, show a.1 - 1 ≠ 0 by omega]
        simp only [nrOuterTuple_def, nrCaseBTuple, ha0, ha1, ↓reduceDIte, hτa,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        exact congrArg x <| (hπ_r (n + (a.1 - 1) - 1) (by omega)).symm.trans <|
          congrArg π (Fin.ext (by dsimp; omega))
  have halg_H : nrInnerSubst R (m + n - 1) p σ = nrCaseBSubstH hm2 hn hp π :=
    MvPolynomial.algHom_ext fun k ↦ by
      rw [nrInnerSubst_X R (by omega) hp, nrCaseBSubstH, MvPolynomial.aeval_X, hπ_l k.1 (by omega)]
  have halg_G : (substLift R (nrOuterSubst R (m + n - 1) p σ)).comp (nrInnerSubst R m n τ) =
      nrCaseBSubstG hm2 hn hp π := MvPolynomial.algHom_ext fun j ↦ by
    rw [AlgHom.comp_apply, nrInnerSubst_X R hm hn,
      substLift_nrOuterSubst_lambdaTuple R (by omega) hp, nrCaseBSubstG, MvPolynomial.aeval_X]
    have hne : (τ ⟨j.1, by omega⟩).1 ≠ 0 := by simp [τ, twistZero_val, show j.1 < n by omega]
    split_ifs with h1
    · exact absurd h1 hne
    · simp only [τ, twistZero_val, show j.1 < n by omega, ↓reduceDIte]
      exact congrArg (lambdaTuple R N) (hπ_r j.1 (by omega)).symm
  have halg_F : (substLift R (nrOuterSubst R (m + n - 1) p σ)).comp (nrOuterSubst R m n τ) =
      nrCaseBSubstF hm2 hn hp π := MvPolynomial.algHom_ext fun r ↦ by
    rw [AlgHom.comp_apply, nrOuterSubst_X R hm hn, nrCaseBSubstF, MvPolynomial.aeval_X]
    by_cases hr0 : r.1 = 0
    · simp only [hr0, ↓reduceIte, ↓reduceDIte, map_sum]
      refine Finset.sum_congr rfl fun (j : Fin n) _ ↦ ?_
      have hne : (τ ⟨j.1, by omega⟩).1 ≠ 0 := by simp [τ, twistZero_val, j.2]
      rw [substLift_nrOuterSubst_lambdaTuple R (by omega) hp]
      split_ifs with h1
      · exact absurd h1 hne
      · simp only [τ, twistZero_val, j.2, ↓reduceDIte]
        exact congrArg (lambdaTuple R N) (hπ_r j.1 (by omega)).symm
    · by_cases hr1 : r.1 = 1
      · simp only [hr1, one_ne_zero, ↓reduceIte, ↓reduceDIte]
        rw [substLift_nrOuterSubst_lambdaTuple R (by omega) hp]
        have h0 : (τ ⟨n + 1 - 1, by omega⟩).1 = 0 := by
          simp [τ, twistZero_val, show n + 1 - 1 = n by omega]
        split_ifs with h1
        · exact Finset.sum_congr rfl fun (k : Fin p) _ ↦
            congrArg (lambdaTuple R N) (hπ_l k.1 k.2).symm
        · exact absurd h0 h1
      · simp only [hr0, hr1, ↓reduceIte, ↓reduceDIte]
        rw [substLift_nrOuterSubst_lambdaTuple R (by omega) hp]
        have hne : (τ ⟨n + r.1 - 1, by omega⟩).1 ≠ 0 := by
          simp [τ, twistZero_val, show ¬ (n + r.1 - 1 < n) by omega,
            show n + r.1 - 1 ≠ n by omega]
        split_ifs with h1
        · exact absurd h1 hne
        · simp only [τ, twistZero_val, show ¬ (n + r.1 - 1 < n) by omega,
            show n + r.1 - 1 ≠ n by omega, ↓reduceDIte]
          exact congrArg (lambdaTuple R N) <| (hπ_r (n + r.1 - 1 - 1) (by omega)).symm.trans <|
            congrArg π (Fin.ext (by dsimp; omega))
  rw [hh, halg_H]; dsimp only [nrCaseBSummand]
  have hG' (u : A) : g (fun j : Fin n ↦ nrOuterTuple σ x u (τ ⟨j.1, by omega⟩)) =
      g (fun j : Fin n ↦ x (π ⟨p + j.1, by omega⟩)) := congrArg g (hG u)
  induction (h (fun k : Fin p ↦ x (π ⟨k.1, by omega⟩))) using TensorProduct.inductionOn with
  | tmul q_h u =>
    rw [applySubstMulti_tmul]
    have hnr : nrSummandOuterLinear (by omega) hn f g σ x τ u =
        applySubstMulti R (nrInnerSubst R m n τ) (nrOuterSubst R m n τ)
          (nrOuterLinear (by omega) f τ (nrOuterTuple σ x u))
          (g (fun j : Fin n ↦ nrOuterTuple σ x u (τ ⟨j.1, by omega⟩))) := by
      rw [show nrSummandOuterLinear (by omega) hn f g σ x τ u =
        nrSummand (by omega : 1 ≤ m) f g τ (nrOuterTuple σ x u) from rfl, nrSummand_def]
    rw [hnr, hG' u]
    induction (g (fun j : Fin n ↦ x (π ⟨p + j.1, by omega⟩))) using TensorProduct.inductionOn with
    | tmul q_g v =>
      rw [applySubstMulti_tmul, evalSubst_actPoly,
        ← LinearMap.comp_apply (evalSubst R A (nrOuterSubst R (m + n - 1) p σ)),
        evalSubst_comp]
      change actPoly R (Fin (N - 1)) A ((nrCaseBSubstH hm2 hn hp π) q_h)
          (actPoly R (Fin (N - 1)) A
            (((substLift R (nrOuterSubst R (m + n - 1) p σ)).comp (nrInnerSubst R m n τ)) q_g)
            (evalSubst R A ((substLift R (nrOuterSubst R (m + n - 1) p σ)).comp
              (nrOuterSubst R m n τ)) (nrOuterLinear hm f τ (nrOuterTuple σ x u) v))) = _
      rw [halg_G, halg_F, nrOuterLinear_apply, hF u v, nrCaseBMul_tmul]
      change (actPoly R (Fin (N - 1)) A (nrCaseBSubstH hm2 hn hp π q_h) *
          actPoly R (Fin (N - 1)) A (nrCaseBSubstG hm2 hn hp π q_g)) _ = _
      rw [← map_mul, mul_comm]
    | add _ _ h₁ h₂ =>
      simp only [map_add, h₁, h₂]
      change ((nrCaseBMul hm2 hn hp f π x) _ + (nrCaseBMul hm2 hn hp f π x) _) (q_h ⊗ₜ[R] u) = _
      rw [LinearMap.add_apply]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma nrCaseBSummand_blockSwap
    (f : Cochain R A A m) (g : Cochain R A A n) (h : Cochain R A A p)
    (π : Equiv.Perm (Fin ((m + n - 1) + p - 1))) (x : Fin ((m + n - 1) + p - 1) → A) :
    let N := (m + n - 1) + p - 1
    let c : Fin N ≃ Fin ((m + p - 1) + n - 1) := finCongr (by omega)
    let e : Fin (N - 1) ≃ Fin ((m + p - 1) + n - 1 - 1) := finCongr (by omega)
    let π' : Equiv.Perm (Fin ((m + p - 1) + n - 1)) := c.permCongr (π * blockSwap n p N (by omega))
    evalSubst R A (MvPolynomial.rename (some ∘ e.symm))
        (nrCaseBSummand hm2 hp hn f h g π' (x ∘ c.symm)) =
      -nrCaseBSummand hm2 hn hp f g h π x := by
  intro N c e π'
  let N' := (m + p - 1) + n - 1
  let ren := MvPolynomial.rename (R := R) (some ∘ ⇑e.symm)
  have hren (a : Fin N') : substLift R ren (lambdaTuple R N' a) = lambdaTuple R N (c.symm a) :=
    substLift_rename_lambdaTuple (by omega : N' = N) a
  have hπ'_0 (j : ℕ) (hj : j < n) : c.symm (π' ⟨j, by omega⟩) = π ⟨p + j, by omega⟩ := by
    have h1 : c.symm (π' ⟨j, by omega⟩) = (π * blockSwap n p N (by omega)) ⟨j, by omega⟩ := by
      simp [π', Equiv.permCongr_apply]; rfl
    rw [h1, Equiv.Perm.mul_apply]
    exact congrArg π (Fin.ext (by simp [blockSwap_val, hj]))
  have hπ'_1 (k : ℕ) (hk : k < p) : c.symm (π' ⟨n + k, by omega⟩) = π ⟨k, by omega⟩ := by
    have h1 : c.symm (π' ⟨n + k, by omega⟩) =
        (π * blockSwap n p N (by omega)) ⟨n + k, by omega⟩ := by
      simp [π', Equiv.permCongr_apply]; rfl
    rw [h1, Equiv.Perm.mul_apply]
    exact congrArg π (Fin.ext (by simp [blockSwap_val, show ¬ n + k < n by omega,
      show n + k < n + p by omega]))
  have hπ'_2 (t : ℕ) (ht : t < m - 2) :
      c.symm (π' ⟨n + p + t, by omega⟩) = π ⟨p + n + t, by omega⟩ := by
    have h1 : c.symm (π' ⟨n + p + t, by omega⟩) =
        (π * blockSwap n p N (by omega)) ⟨n + p + t, by omega⟩ := by
      simp [π', Equiv.permCongr_apply]; rfl
    rw [h1, Equiv.Perm.mul_apply]
    refine congrArg π (Fin.ext ?_)
    change ((blockSwap n p N (by omega)) ⟨n + p + t, by omega⟩).1 = p + n + t
    rw [blockSwap_val]
    dsimp only; split_ifs <;> omega
  have hh_eq : (fun k : Fin p ↦ (x ∘ c.symm) (π' ⟨n + k.1, by omega⟩)) =
      (fun k : Fin p ↦ x (π ⟨k.1, by omega⟩)) := funext fun k ↦ congrArg x (hπ'_1 k.1 k.2)
  have hg_eq : (fun j : Fin n ↦ (x ∘ c.symm) (π' ⟨j.1, by omega⟩)) =
      (fun j : Fin n ↦ x (π ⟨p + j.1, by omega⟩)) := funext fun j ↦ congrArg x (hπ'_0 j.1 j.2)
  have halg_G : (substLift R ren).comp (nrCaseBSubstG hm2 hp hn π') = nrCaseBSubstH hm2 hn hp π :=
    MvPolynomial.algHom_ext fun k ↦ by
      rw [AlgHom.comp_apply, nrCaseBSubstG, MvPolynomial.aeval_X, hren, hπ'_1 k.1 (by omega),
        nrCaseBSubstH, MvPolynomial.aeval_X]
  have halg_H : (substLift R ren).comp (nrCaseBSubstH hm2 hp hn π') = nrCaseBSubstG hm2 hn hp π :=
    MvPolynomial.algHom_ext fun j ↦ by
      rw [AlgHom.comp_apply, nrCaseBSubstH, MvPolynomial.aeval_X, hren, hπ'_0 j.1 (by omega),
        nrCaseBSubstG, MvPolynomial.aeval_X]
  let sw : Equiv.Perm (Fin m) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hsw_sign : Equiv.Perm.sign sw = -1 :=
    Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by dsimp; omega))
  have halg_F : (substLift R ((substLift R ren).comp (nrCaseBSubstF hm2 hp hn π'))).comp
      (permSubstAlgHom R m sw) = nrCaseBSubstF hm2 hn hp π := MvPolynomial.algHom_ext fun r ↦ by
    rw [AlgHom.comp_apply, permSubstAlgHom_X, substLift_comp, AlgHom.comp_apply]
    by_cases hr0 : r.1 = 0
    · have hswr : sw ⟨r.1, by omega⟩ = ⟨1, by omega⟩ := by
        rw [show (⟨r.1, by omega⟩ : Fin m) = ⟨0, by omega⟩ from Fin.ext hr0, Equiv.swap_apply_left]
      rw [hswr]
      by_cases hm3 : 3 ≤ m
      · rw [lambdaTuple_of_lt R (by omega : (1 : ℕ) < m - 1), substLift_X_some]
        simp only [nrCaseBSubstF, MvPolynomial.aeval_X, one_ne_zero, ↓reduceDIte, hr0, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦
          (hren _).trans (congrArg (lambdaTuple R N) (hπ'_0 j.1 j.2))
      · have hm_eq : m = 2 := by omega
        subst hm_eq
        rw [lambdaTuple_of_eq R (rfl : (1 : ℕ) = 2 - 1), map_sub, map_neg, map_sum,
          map_sub, map_neg, map_sum, substLift_X_none, substLift_X_none]
        have hN_eq : N = p + n := by dsimp [N]; omega
        have hsum_k : (∑ s : Fin (2 - 1), (substLift R ren)
              ((substLift R (nrCaseBSubstF hm2 hp hn π')) (MvPolynomial.X (some s)))) =
            ∑ k : Fin p, lambdaTuple R N (π ⟨k.1, by omega⟩) := by
          rw [Fin.sum_univ_one, substLift_X_some,
            show nrCaseBSubstF hm2 hp hn π' (MvPolynomial.X (0 : Fin (2 - 1))) =
              ∑ k : Fin p, lambdaTuple R N' (π' ⟨n + k.1, by omega⟩) from by
                dsimp [N']; simp [nrCaseBSubstF],
            map_sum]
          exact Finset.sum_congr rfl fun k _ ↦
            (hren _).trans (congrArg (lambdaTuple R N) (hπ'_1 k.1 k.2))
        have htot : (∑ k : Fin p, lambdaTuple R N (π ⟨k.1, by omega⟩)) +
              (∑ j : Fin n, lambdaTuple R N (π ⟨p + j.1, by omega⟩)) = -MvPolynomial.X none := by
          calc _ = ∑ i : Fin (p + n), lambdaTuple R N (π ⟨i.1, by omega⟩) :=
                (Fin.sum_univ_add (fun i : Fin (p + n) ↦
                  lambdaTuple R N (π ⟨i.1, by omega⟩))).symm
            _ = ∑ i : Fin N, lambdaTuple R N (π i) :=
                Fintype.sum_equiv (finCongr hN_eq.symm) _ _ fun i ↦
                  congrArg (lambdaTuple R N ∘ π) (Fin.ext rfl)
            _ = -MvPolynomial.X none := sum_lambdaTuple_perm R (by omega) π
        rw [hsum_k, eq_sub_of_add_eq htot]
        simp only [nrCaseBSubstF, MvPolynomial.aeval_X, hr0, ↓reduceDIte]
        abel
    · by_cases hr1 : r.1 = 1
      · have hswr : sw ⟨r.1, by omega⟩ = ⟨0, by omega⟩ := by
          rw [show (⟨r.1, by omega⟩ : Fin m) = ⟨1, by omega⟩ from Fin.ext hr1,
            Equiv.swap_apply_right]
        rw [hswr, lambdaTuple_of_lt R (by have := r.2; omega : (0 : ℕ) < m - 1), substLift_X_some]
        simp only [nrCaseBSubstF, MvPolynomial.aeval_X, ↓reduceDIte, hr1, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦
          (hren _).trans (congrArg (lambdaTuple R N) (hπ'_1 k.1 k.2))
      · have hswr : sw ⟨r.1, by omega⟩ = ⟨r.1, by omega⟩ := Equiv.swap_apply_of_ne_of_ne
          (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
        rw [hswr, lambdaTuple_of_lt R r.2, substLift_X_some]
        simp only [nrCaseBSubstF, MvPolynomial.aeval_X, hr0, hr1, ↓reduceDIte]
        exact (hren _).trans (congrArg (lambdaTuple R N) (hπ'_2 (r.1 - 2) (by have := r.2; omega)))
  dsimp only [nrCaseBSummand]; rw [hh_eq, hg_eq]
  have hmul_eq : ∀ (a : MvPolynomial (Fin (n - 1)) R ⊗[R] A)
      (b : MvPolynomial (Fin (p - 1)) R ⊗[R] A),
      evalSubst R A ren (nrCaseBMul hm2 hp hn f π' (x ∘ c.symm) b a) =
        -(nrCaseBMul hm2 hn hp f π x a b) := by
    intro a b
    induction a using TensorProduct.inductionOn generalizing b with
    | tmul q_g v =>
      induction b using TensorProduct.inductionOn with
      | tmul q_h u =>
        rw [nrCaseBMul_tmul, nrCaseBMul_tmul, evalSubst_actPoly,
          ← LinearMap.comp_apply (evalSubst R A ren), evalSubst_comp, map_mul,
          show (substLift R (MvPolynomial.rename (some ∘ ⇑e.symm))) = substLift R ren from rfl,
          ← AlgHom.comp_apply _ (nrCaseBSubstG hm2 hp hn π'),
          ← AlgHom.comp_apply _ (nrCaseBSubstH hm2 hp hn π'),
          halg_G, halg_H, mul_comm]
        have htuple : nrCaseBTuple (m := m) (n := p) (p := n) π' (x ∘ c.symm) u v ∘ ⇑sw =
            nrCaseBTuple (m := m) (n := n) (p := p) π x v u := funext fun r ↦ by
          by_cases hr0 : r.1 = 0
          · have hswa : sw r = ⟨1, by omega⟩ := by
              rw [show r = ⟨0, by omega⟩ from Fin.ext hr0, Equiv.swap_apply_left]
            simp [Function.comp_apply, hswa, nrCaseBTuple, hr0]
          · by_cases hr1 : r.1 = 1
            · have hswa : sw r = ⟨0, by omega⟩ := by
                rw [show r = ⟨1, by omega⟩ from Fin.ext hr1, Equiv.swap_apply_right]
              simp only [Function.comp_apply, hswa]
              simp [nrCaseBTuple, hr1]
            · have hswa : sw r = r := Equiv.swap_apply_of_ne_of_ne
                (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
              simp only [Function.comp_apply, hswa, nrCaseBTuple, hr0, hr1, ↓reduceDIte]
              exact congrArg x (hπ'_2 (r.1 - 2) (by omega))
        rw [f.map_perm sw (nrCaseBTuple (m := m) (n := p) (p := n) π' (x ∘ c.symm) u v), htuple,
          hsw_sign, lm_units_smul, ← LinearMap.comp_apply (evalSubst R A _), evalSubst_comp, halg_F,
          Units.neg_smul, one_smul, map_neg]
      | add u₁ u₂ h₁ h₂ =>
        rw [LinearMap.map_add, LinearMap.add_apply, map_add, h₁, h₂, map_add, neg_add]
    | add w₁ w₂ h₁ h₂ =>
      rw [map_add, map_add, LinearMap.map_add, LinearMap.add_apply, h₁ b, h₂ b, neg_add]
  exact hmul_eq _ _

end CaseBDefs

private noncomputable def nrAssociatorCaseB {m n p : ℕ} (hm2 : 2 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (f : Cochain R A A m) (g : Cochain R A A n) (h : Cochain R A A p)
    (x : Fin ((m + n - 1) + p - 1) → A) :
    MvPolynomial (Fin ((m + n - 1) + p - 1 - 1)) R ⊗[R] A :=
  (-1 : ℤˣ) ^ n • ∑ π ∈ unshuffle3Finset p n ((m + n - 1) + p - 1),
    Equiv.Perm.sign π • nrCaseBSummand hm2 hn hp f g h π x

private lemma nrComp_assoc_eq_caseB {m n p : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (f : Cochain R A A m) (g : Cochain R A A n) (h : Cochain R A A p)
    (x : Fin ((m + n - 1) + p - 1) → A) :
    nrComp (nrComp f g) h x -
        Cochain.cast (by omega : m + (n + p - 1) - 1 = (m + n - 1) + p - 1)
          (nrComp f (nrComp g h)) x =
      if hm2 : 2 ≤ m then nrAssociatorCaseB hm2 hn hp f g h x else 0 := by
  let N := (m + n - 1) + p - 1
  let N₂ := m + (n + p - 1) - 1
  let c₂₁ : Fin N₂ ≃ Fin N := finCongr (by omega)
  let e₂₁ : Fin (N₂ - 1) ≃ Fin (N - 1) := finCongr (by omega)
  let ΦL (σ : Equiv.Perm (Fin N)) (τ : Equiv.Perm (Fin (m + n - 1))) :
      MvPolynomial (Fin (N - 1)) R ⊗[R] A :=
    applySubstMulti R (nrInnerSubst R (m + n - 1) p σ) (nrOuterSubst R (m + n - 1) p σ)
      (nrSummandOuterLinear hm hn f g σ x τ) (h (fun k : Fin p ↦ x (σ ⟨k.1, by omega⟩)))
  have hLHS : nrComp (nrComp f g) h x =
      (∑ π ∈ unshuffle3Finset p (n - 1) N, Equiv.Perm.sign π • nrCaseASummand hm hn hp f g h π x) +
      (if hm2 : 2 ≤ m then nrAssociatorCaseB hm2 hn hp f g h x else 0) := by
    rw [nrComp_def (by omega) hp]
    have hterm (σ : Equiv.Perm (Fin N)) : nrSummand (by omega : 1 ≤ m + n - 1) (nrComp f g) h σ x =
        ∑ τ ∈ Equiv.Perm.unshuffleFinset n (m + n - 1), Equiv.Perm.sign τ • ΦL σ τ := by
      rw [nrSummand_def, nrOuterLinear_nrComp hm hn f g σ x,
        applySubstMulti_sum_fun R (Equiv.Perm.unshuffleFinset n (m + n - 1))]
      exact Finset.sum_congr rfl fun τ _ ↦ applySubstMulti_zsmul_fun R _ _ _ _ _
    have hsum1 : (∑ σ ∈ Equiv.Perm.unshuffleFinset p N,
          Equiv.Perm.sign σ • nrSummand (by omega : 1 ≤ m + n - 1) (nrComp f g) h σ x) =
        ∑ σ ∈ Equiv.Perm.unshuffleFinset p N, Equiv.Perm.sign σ •
          ((∑ δ ∈ Equiv.Perm.unshuffleFinset (n - 1) (m + n - 1 - 1),
              Equiv.Perm.sign δ • ΦL σ (padZero (by omega) δ)) +
           (if hm2 : 2 ≤ m then (-1 : ℤˣ) ^ n •
              ∑ δ ∈ Equiv.Perm.unshuffleFinset n (m + n - 1 - 1),
                Equiv.Perm.sign δ • ΦL σ (twistZero hm2 hn δ) else 0)) :=
      Finset.sum_congr rfl fun σ _ ↦ by rw [hterm σ, sum_unshuffle_split hm hn (ΦL σ)]
    rw [hsum1]; simp_rw [smul_add, Finset.sum_add_distrib]
    congr 1
    · have hcaseA : ∑ σ ∈ Equiv.Perm.unshuffleFinset p N,
          ∑ δ ∈ Equiv.Perm.unshuffleFinset (n - 1) (m + n - 1 - 1),
            (Equiv.Perm.sign σ * Equiv.Perm.sign δ) • ΦL σ (padZero (by omega) δ) =
          ∑ σ ∈ Equiv.Perm.unshuffleFinset p N,
            ∑ δ' ∈ Equiv.Perm.unshuffleFinset (n - 1) (N - p),
              (Equiv.Perm.sign σ * Equiv.Perm.sign δ') •
                nrCaseASummand hm hn hp f g h (σ * blockDiagPerm p N (by omega) 1 δ') x := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hs1 := congrArg (fun z : MvPolynomial (Fin (N - 1)) R ⊗[R] A ↦
            Equiv.Perm.sign σ • z) <|
          sum_unshuffle_permCongr (q := n - 1) (by omega : m + n - 1 - 1 = N - p)
            (fun δ' : Equiv.Perm (Fin (N - p)) ↦
              nrCaseASummand hm hn hp f g h (σ * blockDiagPerm p N (by omega) 1 δ') x)
        simp only [Finset.smul_sum, smul_smul] at hs1
        rw [← hs1]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
        dsimp only [ΦL]; rw [nrCaseA_left_term hm hn hp f g h σ δ x]
      have hpullA : ∑ σ ∈ Equiv.Perm.unshuffleFinset p N,
            Equiv.Perm.sign σ • ∑ δ ∈ Equiv.Perm.unshuffleFinset (n - 1) (m + n - 1 - 1),
              Equiv.Perm.sign δ • ΦL σ (padZero (by omega) δ) =
          ∑ σ ∈ Equiv.Perm.unshuffleFinset p N,
            ∑ δ ∈ Equiv.Perm.unshuffleFinset (n - 1) (m + n - 1 - 1),
              (Equiv.Perm.sign σ * Equiv.Perm.sign δ) • ΦL σ (padZero (by omega) δ) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun δ _ ↦ smul_smul _ _ _
      rw [hpullA, hcaseA, sum_unshuffle_left (by omega : p + (n - 1) ≤ N)
          (fun π ↦ nrCaseASummand hm hn hp f g h π x)]
    · by_cases hm2 : 2 ≤ m
      · simp only [hm2, ↓reduceDIte]
        have hcaseB : ∑ σ ∈ Equiv.Perm.unshuffleFinset p N, (-1 : ℤˣ) ^ n •
            ∑ δ ∈ Equiv.Perm.unshuffleFinset n (m + n - 1 - 1),
              (Equiv.Perm.sign σ * Equiv.Perm.sign δ) • ΦL σ (twistZero hm2 hn δ) =
            (-1 : ℤˣ) ^ n • ∑ σ ∈ Equiv.Perm.unshuffleFinset p N,
              ∑ δ' ∈ Equiv.Perm.unshuffleFinset n (N - p),
                (Equiv.Perm.sign σ * Equiv.Perm.sign δ') •
                  nrCaseBSummand hm2 hn hp f g h (σ * blockDiagPerm p N (by omega) 1 δ') x := by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
          have hs1 := congrArg (fun z : MvPolynomial (Fin (N - 1)) R ⊗[R] A ↦
              Equiv.Perm.sign σ • z) <|
            sum_unshuffle_permCongr (q := n) (by omega : m + n - 1 - 1 = N - p)
              (fun δ' : Equiv.Perm (Fin (N - p)) ↦
                nrCaseBSummand hm2 hn hp f g h (σ * blockDiagPerm p N (by omega) 1 δ') x)
          simp only [Finset.smul_sum, smul_smul] at hs1
          rw [← hs1]; congr 1; refine Finset.sum_congr rfl fun δ _ ↦ ?_
          dsimp only [ΦL]; rw [nrCaseB_left_term hm2 hn hp f g h σ δ x]
        have hstep : (∑ σ ∈ Equiv.Perm.unshuffleFinset p N,
            Equiv.Perm.sign σ • ((-1 : ℤˣ) ^ n •
              ∑ δ ∈ Equiv.Perm.unshuffleFinset n (m + n - 1 - 1),
                Equiv.Perm.sign δ • ΦL σ (twistZero hm2 hn δ))) =
            (-1 : ℤˣ) ^ n • ∑ σ ∈ Equiv.Perm.unshuffleFinset p N,
              ∑ δ ∈ Equiv.Perm.unshuffleFinset n (m + n - 1 - 1),
                (Equiv.Perm.sign σ * Equiv.Perm.sign δ) • ΦL σ (twistZero hm2 hn δ) := by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [smul_comm (Equiv.Perm.sign σ) ((-1 : ℤˣ) ^ n)]; congr 1
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun δ _ ↦ smul_smul _ _ _
        have hstep' : (∑ σ ∈ Equiv.Perm.unshuffleFinset p N,
            Equiv.Perm.sign σ • ((-1 : ℤˣ) ^ n •
              ∑ δ ∈ Equiv.Perm.unshuffleFinset n (m + n - 1 - 1),
                Equiv.Perm.sign δ • ΦL σ (twistZero hm2 hn δ))) =
            ∑ σ ∈ Equiv.Perm.unshuffleFinset p N, (-1 : ℤˣ) ^ n •
              ∑ δ ∈ Equiv.Perm.unshuffleFinset n (m + n - 1 - 1),
                (Equiv.Perm.sign σ * Equiv.Perm.sign δ) • ΦL σ (twistZero hm2 hn δ) := by
          rw [hstep, Finset.smul_sum]
        rw [hstep', hcaseB, sum_unshuffle_left (by omega : p + n ≤ N)
          (fun π ↦ nrCaseBSummand hm2 hn hp f g h π x)]; rfl
      · simp [hm2]
  have hRHS : Cochain.cast (by omega : N₂ = N) (nrComp f (nrComp g h)) x =
      ∑ π ∈ unshuffle3Finset p (n - 1) N,
        Equiv.Perm.sign π • nrCaseASummand hm hn hp f g h π x := by
    rw [cast_apply_eq (by omega : N₂ = N), nrComp_def hm (by omega : 1 ≤ n + p - 1), map_sum]
    have hinner (ρ : Equiv.Perm (Fin N₂)) : evalSubst R A (MvPolynomial.rename (some ∘ e₂₁))
        (Equiv.Perm.sign ρ • nrSummand hm f (nrComp g h) ρ (x ∘ c₂₁)) =
        Equiv.Perm.sign (c₂₁.permCongr ρ) • ∑ τ' ∈ Equiv.Perm.unshuffleFinset p (n + p - 1),
          Equiv.Perm.sign τ' • nrCaseASummand hm hn hp f g h
            (c₂₁.permCongr ρ * blockDiagPerm (p + (n - 1)) N (by omega)
              ((finCongr (by omega : n + p - 1 = p + (n - 1))).permCongr τ') 1) x := by
      rw [lm_units_smul, Equiv.Perm.sign_permCongr]; congr 1
      rw [nrSummand_def, nrComp_def hn hp, map_sum, map_sum,
        Finset.sum_congr rfl fun τ' _ ↦ by rw [lm_units_smul, lm_units_smul]]
      exact Finset.sum_congr rfl fun τ' _ ↦ by
        congr 1; exact nrCaseA_right_term hm hn hp f g h ρ τ' x
    rw [Finset.sum_congr rfl fun ρ _ ↦ hinner ρ]
    have hsub1 : (∑ ρ ∈ Equiv.Perm.unshuffleFinset (n + p - 1) N₂,
          Equiv.Perm.sign (c₂₁.permCongr ρ) • ∑ τ' ∈ Equiv.Perm.unshuffleFinset p (n + p - 1),
            Equiv.Perm.sign τ' • nrCaseASummand hm hn hp f g h
              (c₂₁.permCongr ρ * blockDiagPerm (p + (n - 1)) N (by omega)
                ((finCongr (by omega : n + p - 1 = p + (n - 1))).permCongr τ') 1) x) =
        ∑ ρ' ∈ Equiv.Perm.unshuffleFinset (n + p - 1) N,
          Equiv.Perm.sign ρ' • ∑ τ' ∈ Equiv.Perm.unshuffleFinset p (n + p - 1),
            Equiv.Perm.sign τ' • nrCaseASummand hm hn hp f g h
              (ρ' * blockDiagPerm (p + (n - 1)) N (by omega)
                ((finCongr (by omega : n + p - 1 = p + (n - 1))).permCongr τ') 1) x := by
      simpa only [Equiv.Perm.sign_permCongr] using
        sum_unshuffle_permCongr (by omega : N₂ = N) (fun ρ' ↦
          ∑ τ' ∈ Equiv.Perm.unshuffleFinset p (n + p - 1), Equiv.Perm.sign τ' •
            nrCaseASummand hm hn hp f g h (ρ' * blockDiagPerm (p + (n - 1)) N (by omega)
              ((finCongr (by omega : n + p - 1 = p + (n - 1))).permCongr τ') 1) x)
    have hinner2 (ρ' : Equiv.Perm (Fin N)) :
        (∑ τ' ∈ Equiv.Perm.unshuffleFinset p (n + p - 1), Equiv.Perm.sign τ' •
          nrCaseASummand hm hn hp f g h (ρ' * blockDiagPerm (p + (n - 1)) N (by omega)
            ((finCongr (by omega : n + p - 1 = p + (n - 1))).permCongr τ') 1) x) =
        ∑ τ'' ∈ Equiv.Perm.unshuffleFinset p (p + (n - 1)), Equiv.Perm.sign τ'' •
          nrCaseASummand hm hn hp f g h (ρ' * blockDiagPerm (p + (n - 1)) N (by omega) τ'' 1) x :=
      sum_unshuffle_permCongr (by omega : n + p - 1 = p + (n - 1))
        (fun τ'' ↦
          nrCaseASummand hm hn hp f g h (ρ' * blockDiagPerm (p + (n - 1)) N (by omega) τ'' 1) x)
    have houter : ∑ ρ' ∈ Equiv.Perm.unshuffleFinset (n + p - 1) N,
          Equiv.Perm.sign ρ' • ∑ τ' ∈ Equiv.Perm.unshuffleFinset p (n + p - 1),
            Equiv.Perm.sign τ' • nrCaseASummand hm hn hp f g h
              (ρ' * blockDiagPerm (p + (n - 1)) N (by omega)
                ((finCongr (by omega : n + p - 1 = p + (n - 1))).permCongr τ') 1) x =
        ∑ π ∈ unshuffle3Finset p (n - 1) N,
          Equiv.Perm.sign π • nrCaseASummand hm hn hp f g h π x := by
      have hp_eq : n + p - 1 = p + (n - 1) := by omega
      have hre : Equiv.Perm.unshuffleFinset (n + p - 1) N =
          Equiv.Perm.unshuffleFinset (p + (n - 1)) N := by rw [hp_eq]
      calc _ = ∑ ρ' ∈ Equiv.Perm.unshuffleFinset (p + (n - 1)) N,
            Equiv.Perm.sign ρ' • ∑ τ'' ∈ Equiv.Perm.unshuffleFinset p (p + (n - 1)),
              Equiv.Perm.sign τ'' • nrCaseASummand hm hn hp f g h
                (ρ' * blockDiagPerm (p + (n - 1)) N (by omega) τ'' 1) x := by
            simp_rw [hinner2]; rw [hre]
        _ = _ := by
            simp_rw [Finset.smul_sum, smul_smul]
            exact sum_unshuffle_right (by omega : p + (n - 1) ≤ N)
              (fun π ↦ nrCaseASummand hm hn hp f g h π x)
    rw [hsub1, houter]
  rw [hLHS, hRHS, add_sub_cancel_left]

/-- **Graded right pre-Lie associator symmetry** for `LieConformal.nrComp` at positive arities:
`(f ⋄ g) ⋄ h - f ⋄ (g ⋄ h) = (-1)^((n - 1)(p - 1)) ((f ⋄ h) ⋄ g - f ⋄ (h ⋄ g))`. -/
theorem nrComp_assoc_symm {m n p : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (f : Cochain R A A m) (g : Cochain R A A n) (h : Cochain R A A p) :
    nrComp (nrComp f g) h - Cochain.cast (by omega : m + (n + p - 1) - 1 = (m + n - 1) + p - 1)
        (nrComp f (nrComp g h)) =
      (((n : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow •
        Cochain.cast (by omega : (m + p - 1) + n - 1 = (m + n - 1) + p - 1)
          (nrComp (nrComp f h) g -
            Cochain.cast (by omega : m + (p + n - 1) - 1 = (m + p - 1) + n - 1)
              (nrComp f (nrComp h g))) := by
  ext x
  let assocR := nrComp (nrComp f h) g -
    Cochain.cast (by omega : m + (p + n - 1) - 1 = (m + p - 1) + n - 1) (nrComp f (nrComp h g))
  have hcast : Cochain.cast (by omega : (m + p - 1) + n - 1 = (m + n - 1) + p - 1) assocR x =
      evalSubst R A (MvPolynomial.rename (some ∘ finCongr (by omega :
          ((m + p - 1) + n - 1) - 1 = ((m + n - 1) + p - 1) - 1)))
        (assocR (x ∘ finCongr (by omega))) :=
    cast_apply_eq (by omega : (m + p - 1) + n - 1 = (m + n - 1) + p - 1) assocR x
  simp only [Cochain.sub_apply]
  change (nrComp (nrComp f g) h x -
      Cochain.cast (by omega : m + (n + p - 1) - 1 = (m + n - 1) + p - 1)
        (nrComp f (nrComp g h)) x) =
    (((n : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow •
      Cochain.cast (by omega : (m + p - 1) + n - 1 = (m + n - 1) + p - 1) assocR x
  rw [nrComp_assoc_eq_caseB hm hn hp f g h x, hcast]
  change _ = _ • evalSubst R A _ (nrComp (nrComp f h) g (x ∘ _) -
    Cochain.cast (by omega : m + (p + n - 1) - 1 = (m + p - 1) + n - 1)
      (nrComp f (nrComp h g)) (x ∘ _))
  rw [nrComp_assoc_eq_caseB hm hp hn f h g _]
  by_cases hm2 : 2 ≤ m
  · simp only [hm2, ↓reduceDIte]; dsimp only [nrAssociatorCaseB]
    let N := (m + n - 1) + p - 1
    let N' := (m + p - 1) + n - 1
    let c : Fin N ≃ Fin N' := finCongr (by omega)
    let e : Fin (N - 1) ≃ Fin (N' - 1) := finCongr (by omega)
    have hx : x ∘ finCongr (by omega : N' = N) = x ∘ c.symm := rfl
    have he : MvPolynomial.rename (R := R) (some ∘ ⇑(finCongr (by omega : N' - 1 = N - 1))) =
        MvPolynomial.rename (some ∘ ⇑e.symm) := rfl
    rw [hx, he, lm_units_smul, map_sum,
      Finset.sum_congr rfl fun π' _ ↦ lm_units_smul _ _ _]
    have hreidx : ∑ π' ∈ unshuffle3Finset n p N', Equiv.Perm.sign π' •
          evalSubst R A (MvPolynomial.rename (some ∘ ⇑e.symm))
            (nrCaseBSummand hm2 hp hn f h g π' (x ∘ c.symm)) =
        ∑ π ∈ unshuffle3Finset n p N, Equiv.Perm.sign π •
          evalSubst R A (MvPolynomial.rename (some ∘ ⇑e.symm))
            (nrCaseBSummand hm2 hp hn f h g (c.permCongr π) (x ∘ c.symm)) :=
      (sum_unshuffle3_permCongr (by omega : N = N') (fun π' ↦
        evalSubst R A (MvPolynomial.rename (some ∘ ⇑e.symm))
          (nrCaseBSummand hm2 hp hn f h g π' (x ∘ c.symm)))).symm
    have hreidx_swap : ∑ π ∈ unshuffle3Finset n p N, Equiv.Perm.sign π •
          evalSubst R A (MvPolynomial.rename (some ∘ ⇑e.symm))
            (nrCaseBSummand hm2 hp hn f h g (c.permCongr π) (x ∘ c.symm)) =
        (-1 : ℤˣ) ^ (n * p) • ∑ π ∈ unshuffle3Finset p n N, Equiv.Perm.sign π •
          evalSubst R A (MvPolynomial.rename (some ∘ ⇑e.symm))
            (nrCaseBSummand hm2 hp hn f h g
              (c.permCongr (π * blockSwap n p N (by omega))) (x ∘ c.symm)) :=
      sum_unshuffle3_blockSwap (by omega : n + p ≤ N) (fun π ↦
        evalSubst R A (MvPolynomial.rename (some ∘ ⇑e.symm))
          (nrCaseBSummand hm2 hp hn f h g (c.permCongr π) (x ∘ c.symm)))
    have hneg_sum : ∑ π ∈ unshuffle3Finset p n N, Equiv.Perm.sign π •
          evalSubst R A (MvPolynomial.rename (some ∘ ⇑e.symm))
            (nrCaseBSummand hm2 hp hn f h g (c.permCongr (π * blockSwap n p N (by omega)))
              (x ∘ c.symm)) =
        -(∑ π ∈ unshuffle3Finset p n N, Equiv.Perm.sign π •
            nrCaseBSummand hm2 hn hp f g h π x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun π _ ↦ by
        rw [nrCaseBSummand_blockSwap hm2 hn hp f g h π x, smul_neg]
    have hsign_eq : (((n : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow *
          ((-1 : ℤˣ) ^ p * (-1 : ℤˣ) ^ (n * p)) = -(-1 : ℤˣ) ^ n := by
      rw [← negOnePow_nat p, ← negOnePow_nat n, ← negOnePow_nat (n * p),
        show -((n : ℤ).negOnePow) = (1 : ℤ).negOnePow * (n : ℤ).negOnePow from by
          rw [Int.negOnePow_one, neg_mul, one_mul]]
      simp only [← Int.negOnePow_add, Int.negOnePow_eq_iff]
      refine ⟨(n : ℤ) * (p : ℤ) - (n : ℤ), ?_⟩
      push_cast; ring
    have hsign_eq' : (((n : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow *
          (-(-1 : ℤˣ) ^ p) * (-1 : ℤˣ) ^ (n * p) = (-1 : ℤˣ) ^ n := by
      calc _ = -((((n : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow *
              ((-1 : ℤˣ) ^ p * (-1 : ℤˣ) ^ (n * p))) := by
            rw [mul_neg, neg_mul, mul_assoc]
        _ = -(-(-1 : ℤˣ) ^ n) := by rw [hsign_eq]
        _ = (-1 : ℤˣ) ^ n := neg_neg _
    rw [hreidx, hreidx_swap, hneg_sum, smul_neg, smul_neg,
      ← Units.neg_smul, smul_smul, smul_smul, hsign_eq']
  · simp [hm2]

private lemma nrCaseB_two_swap (f : Cochain R A A 2) (x : Fin 4 → A) (π : Equiv.Perm (Fin 4)) :
    nrCaseBSummand (m := 2) (n := 2) (p := 2) le_rfl (by decide) (by decide) f f f
        (π * blockSwap 2 2 4 (by decide)) x =
      -nrCaseBSummand (m := 2) (n := 2) (p := 2) le_rfl (by decide) (by decide) f f f π x := by
  have hB := nrCaseBSummand_blockSwap (R := R) (A := A) (m := 2) (n := 2) (p := 2)
    le_rfl (by decide) (by decide) f f f π x
  have hc : (finCongr (rfl : 4 = 4)).permCongr (π * blockSwap 2 2 4 (by decide)) =
      π * blockSwap 2 2 4 (by decide) := Equiv.ext fun _ ↦ rfl
  have hx : x ∘ ⇑(finCongr (rfl : 4 = 4)).symm = x := rfl
  have hr : evalSubst R A (MvPolynomial.rename (R := R)
      (some ∘ ⇑(finCongr (rfl : 2 + 2 - 1 + 2 - 1 - 1 = 2 + 2 - 1 + 2 - 1 - 1)).symm)) =
      LinearMap.id := by
    rw [show (some ∘ ⇑(finCongr (rfl : 3 = 3)).symm) = (some : Fin 3 → Option (Fin 3)) from rfl]
    exact evalSubst_id R A
  change evalSubst R A _ (nrCaseBSummand le_rfl (by decide) (by decide) f f f
      ((finCongr (rfl : 4 = 4)).permCongr (π * blockSwap 2 2 4 (by decide)))
      (x ∘ ⇑(finCongr (rfl : 4 = 4)).symm)) = _ at hB
  rw [hr, LinearMap.id_apply, hc, hx] at hB
  exact hB

/-- Characteristic-free `2`-arity self-associativity `(f ⋄ f) ⋄ f = f ⋄ (f ⋄ f)` for
`f : Cochain R A A 2`, holding over an arbitrary commutative ring `R` without `2`-invertibility. -/
theorem nrComp_comp_two_eq (f : Cochain R A A 2) :
    nrComp (nrComp f f) f =
      Cochain.cast (rfl : 2 + (2 + 2 - 1) - 1 = (2 + 2 - 1) + 2 - 1) (nrComp f (nrComp f f)) := by
  classical
  rw [Cochain.cast_rfl]
  ext x
  apply sub_eq_zero.mp
  have hdiff := nrComp_assoc_eq_caseB (R := R) (A := A) (m := 2) (n := 2) (p := 2)
    (by decide) (by decide) (by decide) f f f x
  rw [Cochain.cast_rfl] at hdiff
  change nrComp (nrComp f f) f x - nrComp f (nrComp f f) x = 0
  rw [hdiff]
  simp only [show (2 : ℕ) ≤ 2 from le_rfl, ↓reduceDIte, nrAssociatorCaseB]
  let S := unshuffle3Finset 2 2 4
  let S₁ := S.filter (fun π ↦ (π 0).1 < (π 2).1)
  let S₂ := S.filter (fun π ↦ (π 2).1 < (π 0).1)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun π _ h1 h2 ↦ by omega
  have hunion : S = S₁ ∪ S₂ := Finset.Subset.antisymm (fun π hπ ↦ by
    rcases lt_trichotomy (π 0).1 (π 2).1 with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hπ, h⟩)
    · have h02 : (0 : Fin 4) = 2 := π.injective (Fin.ext h)
      exact absurd h02 (by decide)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hπ, h⟩))
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hbs0 : blockSwap 2 2 4 (by decide) 0 = 2 := Fin.ext (by simp [blockSwap_val])
  have hbs2 : blockSwap 2 2 4 (by decide) 2 = 0 := Fin.ext (by simp [blockSwap_val])
  have hpair : ∑ π ∈ S₂, Equiv.Perm.sign π •
        nrCaseBSummand (m := 2) (n := 2) (p := 2) le_rfl (by decide) (by decide) f f f π x =
      -(∑ π ∈ S₁, Equiv.Perm.sign π •
          nrCaseBSummand (m := 2) (n := 2) (p := 2) le_rfl (by decide) (by decide) f f f π x) := by
    rw [← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bij (fun π _ ↦ π * blockSwap 2 2 4 (by decide))
      (fun π hπ ↦ by
        rw [Finset.mem_filter] at hπ ⊢
        refine ⟨blockSwap_mul_mem_of_mem (p := 2) (q := 2) (N := 4) (by decide) hπ.1, ?_⟩
        simp only [Equiv.Perm.mul_apply, hbs0, hbs2]; exact hπ.2)
      (fun _ _ _ _ h ↦ mul_right_cancel h)
      (fun π' hπ' ↦ by
        rw [Finset.mem_filter] at hπ'
        refine ⟨π' * blockSwap 2 2 4 (by decide), Finset.mem_filter.mpr
            ⟨blockSwap_mul_mem_of_mem (p := 2) (q := 2) (N := 4) (by decide) hπ'.1, ?_⟩, ?_⟩
        · simp only [Equiv.Perm.mul_apply, hbs0, hbs2]; exact hπ'.2
        · rw [mul_assoc, blockSwap_mul_inv (p := 2) (q := 2) (N := 4) (by decide) (by decide),
            mul_one])
      (fun π _ ↦ by
        rw [Equiv.Perm.sign_mul, blockSwap_sign, show (-1 : ℤˣ) ^ (2 * 2) = 1 from rfl, mul_one,
          nrCaseB_two_swap f x π, smul_neg])
  change (-1 : ℤˣ) ^ 2 • ∑ π ∈ S, Equiv.Perm.sign π •
      nrCaseBSummand le_rfl (by decide) (by decide) f f f π x = 0
  rw [hunion, Finset.sum_union hdisj, hpair, add_neg_cancel, smul_zero]

private lemma nrBracket_jacobi_signs {m n p : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    let s_mn : ℤˣ := (((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow
    let s_np : ℤˣ := (((n : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow
    let s_mp : ℤˣ := (((m : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow
    (((m : ℤ) - 1) * (((n + p - 1 : ℕ) : ℤ) - 1)).negOnePow = s_mn * s_mp ∧
    (((n : ℤ) - 1) * (((m + p - 1 : ℕ) : ℤ) - 1)).negOnePow = s_mn * s_np ∧
    ((((m + n - 1 : ℕ) : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow = s_mp * s_np := by
  have hm' : (m : ℤ) ≥ 1 := Int.ofNat_le.mpr hm
  have hn' : (n : ℤ) ≥ 1 := Int.ofNat_le.mpr hn
  have hp' : (p : ℤ) ≥ 1 := Int.ofNat_le.mpr hp
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [← Int.negOnePow_add, Int.negOnePow_eq_iff] <;> refine ⟨0, ?_⟩
  · rw [Nat.cast_sub (by omega : 1 ≤ n + p), Nat.cast_add]; ring
  · rw [Nat.cast_sub (by omega : 1 ≤ m + p), Nat.cast_add]; ring
  · rw [Nat.cast_sub (by omega : 1 ≤ m + n), Nat.cast_add]; ring

private lemma cast_units_smul {k₁ k₂ : ℕ} (hk : k₁ = k₂) (u : ℤˣ) (z : Cochain R A A k₁) :
    Cochain.cast hk (u • z) = u • Cochain.cast hk z := by
  rw [Units.smul_def, map_zsmul, ← Units.smul_def]

private lemma nrComp_units_left {a b : ℕ} (u : ℤˣ) (x : Cochain R A A a) (y : Cochain R A A b) :
    nrComp (u • x) y = u • nrComp x y := by
  rw [Units.smul_def, map_zsmul, Units.smul_def]; rfl

private lemma nrComp_units_right {a b : ℕ} (u : ℤˣ) (x : Cochain R A A a) (y : Cochain R A A b) :
    nrComp x (u • y) = u • nrComp x y := by
  rw [Units.smul_def, map_zsmul, ← Units.smul_def]

private lemma nrComp_sub_left {a b : ℕ} (x₁ x₂ : Cochain R A A a) (y : Cochain R A A b) :
    nrComp (x₁ - x₂) y = nrComp x₁ y - nrComp x₂ y := by
  rw [map_sub, LinearMap.sub_apply]

private lemma nrBracket_jacobi_L {m n p : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (f : Cochain R A A m) (g : Cochain R A A n) (h : Cochain R A A p) :
    nrBracket f (nrBracket g h) =
      nrComp f (nrComp g h) -
      (((n : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow •
        Cochain.cast (by omega : m + (p + n - 1) - 1 = m + (n + p - 1) - 1)
          (nrComp f (nrComp h g)) -
      ((((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow * (((m : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow) •
        Cochain.cast (by omega : (n + p - 1) + m - 1 = m + (n + p - 1) - 1)
          (nrComp (nrComp g h) f) +
      ((((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow * (((m : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow *
          (((n : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow) •
        Cochain.cast (by omega : (p + n - 1) + m - 1 = m + (n + p - 1) - 1)
          (nrComp (nrComp h g) f) := by
  obtain ⟨hs_mnp, _, _⟩ := nrBracket_jacobi_signs hm hn hp
  simp only [nrBracket_def, map_sub, nrComp_units_left, nrComp_units_right,
    nrComp_cast_left, nrComp_cast_right, cast_units_smul, Cochain.cast_trans, smul_smul, hs_mnp]
  abel

private lemma nrBracket_jacobi_R1 {m n p : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (f : Cochain R A A m) (g : Cochain R A A n) (h : Cochain R A A p) :
    Cochain.cast (by omega : (m + n - 1) + p - 1 = m + (n + p - 1) - 1)
        (nrBracket (nrBracket f g) h) =
      Cochain.cast (by omega : (m + n - 1) + p - 1 = m + (n + p - 1) - 1)
        (nrComp (nrComp f g) h) -
      (((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow •
        Cochain.cast (by omega : (n + m - 1) + p - 1 = m + (n + p - 1) - 1)
          (nrComp (nrComp g f) h) -
      ((((m : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow * (((n : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow) •
        Cochain.cast (by omega : p + (m + n - 1) - 1 = m + (n + p - 1) - 1)
          (nrComp h (nrComp f g)) +
      ((((m : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow * (((n : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow *
          (((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow) •
        Cochain.cast (by omega : p + (n + m - 1) - 1 = m + (n + p - 1) - 1)
          (nrComp h (nrComp g f)) := by
  obtain ⟨_, _, hs_mnp'⟩ := nrBracket_jacobi_signs hm hn hp
  rw [nrBracket_def (nrBracket f g) h, nrBracket_def f g]
  rw [nrComp_sub_left, nrComp_units_left, nrComp_cast_left]
  simp only [map_sub, nrComp_units_right, nrComp_cast_right, cast_units_smul,
    Cochain.cast_trans, smul_sub, smul_smul, hs_mnp']
  abel

private lemma nrBracket_jacobi_R2 {m n p : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (f : Cochain R A A m) (g : Cochain R A A n) (h : Cochain R A A p) :
    (((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow •
        Cochain.cast (by omega : n + (m + p - 1) - 1 = m + (n + p - 1) - 1)
          (nrBracket g (nrBracket f h)) =
      (((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow •
        Cochain.cast (by omega : n + (m + p - 1) - 1 = m + (n + p - 1) - 1)
          (nrComp g (nrComp f h)) -
      ((((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow * (((m : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow) •
        Cochain.cast (by omega : n + (p + m - 1) - 1 = m + (n + p - 1) - 1)
          (nrComp g (nrComp h f)) -
      (((n : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow •
        Cochain.cast (by omega : (m + p - 1) + n - 1 = m + (n + p - 1) - 1)
          (nrComp (nrComp f h) g) +
      ((((n : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow * (((m : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow) •
        Cochain.cast (by omega : (p + m - 1) + n - 1 = m + (n + p - 1) - 1)
          (nrComp (nrComp h f) g) := by
  obtain ⟨_, hs_nmp, _⟩ := nrBracket_jacobi_signs hm hn hp
  simp only [nrBracket_def, map_sub, nrComp_units_left, nrComp_units_right,
    nrComp_cast_left, nrComp_cast_right, cast_units_smul, Cochain.cast_trans, smul_sub, smul_smul,
    hs_nmp]
  have h1 : (((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow *
      ((((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow * (((n : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow) =
      (((n : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow := by
    rw [← mul_assoc, Int.units_mul_self, one_mul]
  have h2 : (((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow *
      ((((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow * (((n : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow *
        (((m : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow) =
      (((n : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow * (((m : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow := by
    rw [← mul_assoc, ← mul_assoc, Int.units_mul_self, one_mul]
  rw [h1, h2]; abel

private lemma jacobi_combine {V : Type*} [AddCommGroup V] (s₁₂ s₂₃ s₁₃ : ℤˣ)
    (a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ : V)
    (hAf : a₁ - b₁ = s₂₃ • (a₂ - b₂)) (hAg : a₃ - b₃ = s₁₃ • (a₄ - b₄))
    (hAh : a₅ - b₅ = s₁₂ • (a₆ - b₆)) :
    b₁ - s₂₃ • b₂ - (s₁₂ * s₁₃) • a₄ + (s₁₂ * s₁₃ * s₂₃) • a₆ =
      (a₁ - s₁₂ • a₃ - (s₁₃ * s₂₃) • b₅ + (s₁₃ * s₂₃ * s₁₂) • b₆) +
      (s₁₂ • b₃ - (s₁₂ * s₁₃) • b₄ - s₂₃ • a₂ + (s₂₃ * s₁₃) • a₅) := by
  have h1 : a₁ = s₂₃ • (a₂ - b₂) + b₁ := eq_add_of_sub_eq hAf
  have h2 : a₃ = s₁₃ • (a₄ - b₄) + b₃ := eq_add_of_sub_eq hAg
  have h3 : a₅ = s₁₂ • (a₆ - b₆) + b₅ := eq_add_of_sub_eq hAh
  rw [h1, h2, h3]
  rcases Int.units_eq_one_or s₁₂ with rfl | rfl <;>
    rcases Int.units_eq_one_or s₂₃ with rfl | rfl <;>
    rcases Int.units_eq_one_or s₁₃ with rfl | rfl <;>
    simp <;> abel

/-- **Graded Jacobi identity** for the Nijenhuis--Richardson bracket `[f, g]_NR` on positive-arity
conformal cochains over an arbitrary commutative ring `R`. -/
theorem nrBracket_jacobi {m n p : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (f : Cochain R A A m) (g : Cochain R A A n) (h : Cochain R A A p) :
    nrBracket f (nrBracket g h) =
      Cochain.cast (by omega : (m + n - 1) + p - 1 = m + (n + p - 1) - 1)
          (nrBracket (nrBracket f g) h) +
        (((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow •
          Cochain.cast (by omega : n + (m + p - 1) - 1 = m + (n + p - 1) - 1)
            (nrBracket g (nrBracket f h)) := by
  have hAf := congrArg (Cochain.cast (by omega : (m + n - 1) + p - 1 = m + (n + p - 1) - 1))
    (nrComp_assoc_symm hm hn hp f g h)
  simp only [map_sub, cast_units_smul, Cochain.cast_trans, Cochain.cast_rfl] at hAf
  have hAg := congrArg (Cochain.cast (by omega : (n + m - 1) + p - 1 = m + (n + p - 1) - 1))
    (nrComp_assoc_symm hn hm hp g f h)
  simp only [map_sub, cast_units_smul, Cochain.cast_trans] at hAg
  have hAh := congrArg (Cochain.cast (by omega : (p + m - 1) + n - 1 = m + (n + p - 1) - 1))
    (nrComp_assoc_symm hp hm hn h f g)
  simp only [map_sub, cast_units_smul, Cochain.cast_trans] at hAh
  rw [nrBracket_jacobi_L hm hn hp, nrBracket_jacobi_R1 hm hn hp, nrBracket_jacobi_R2 hm hn hp]
  exact jacobi_combine (((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow
    (((n : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow (((m : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow
    _ _ _ _ _ _ _ _ _ _ _ _ hAf hAg hAh

end AssocProof

end LieConformal

