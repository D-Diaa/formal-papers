module

public import PaperLib.Algebra.Lie.Conformal.NijenhuisRichardsonJacobi
public import PaperLib.GroupTheory.Perm.UnshuffleBlock

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Characteristic-Free Square-Zero Identity for Conformal `2`-Cochains

This module proves that over an arbitrary commutative ring `R` (without assuming
`Invertible (2 : R)`), any conformal `2`-cochain `π : Cochain R B B 2` satisfying `nrComp π π = 0`
obeys the right associativity law `(F ⋄ π) ⋄ π = F ⋄ (π ⋄ π)` for every `F : Cochain R B B m`
(`1 ≤ m`) and the characteristic-free square-zero identity `nrBracket π (nrBracket π F) = 0` for
all `k : ℕ` and `F : Cochain R B B k`.

## Main declarations

* `LieConformal.nrComp_two_two_right_assoc`: `(F ⋄ π) ⋄ π = Cochain.cast _ (F ⋄ (π ⋄ π))` for
  `1 ≤ m` and `π : Cochain R B B 2`.
* `LieConformal.nrBracket_two_self_comp_eq_zero`: `nrBracket π (nrBracket π F) = 0` whenever
  `nrComp π π = 0`.
-/

public section

open scoped Polynomial TensorProduct BigOperators

namespace LieConformal

private lemma lm_units_smul {R V W : Type*} [Semiring R] [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] (L : V →ₗ[R] W) (u : ℤˣ) (v : V) : L (u • v) = u • L v := by
  rw [Units.smul_def, map_zsmul, Units.smul_def]

private lemma cast_units_smul {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [Module R[X] B] [IsScalarTower R R[X] B] {k₁ k₂ : ℕ} (hk : k₁ = k₂) (u : ℤˣ)
    (z : Cochain R B B k₁) :
    Cochain.cast hk (u • z) = u • Cochain.cast hk z := by
  rw [Units.smul_def, map_zsmul, ← Units.smul_def]

private lemma nrComp_units_left {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [Module R[X] B] [IsScalarTower R R[X] B] {a b : ℕ} (u : ℤˣ) (x : Cochain R B B a)
    (y : Cochain R B B b) :
    nrComp (u • x) y = u • nrComp x y := by
  rw [Units.smul_def, map_zsmul, Units.smul_def]; rfl

private lemma nrComp_units_right {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [Module R[X] B] [IsScalarTower R R[X] B] {a b : ℕ} (u : ℤˣ) (x : Cochain R B B a)
    (y : Cochain R B B b) :
    nrComp x (u • y) = u • nrComp x y := by
  rw [Units.smul_def, map_zsmul, ← Units.smul_def]

private lemma nrComp_sub_left {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [Module R[X] B] [IsScalarTower R R[X] B] {a b : ℕ} (x₁ x₂ : Cochain R B B a)
    (y : Cochain R B B b) :
    nrComp (x₁ - x₂) y = nrComp x₁ y - nrComp x₂ y := by
  rw [map_sub, LinearMap.sub_apply]

section TwoTwoAssoc

open Equiv.Perm PaperLib.Equiv.Perm

private lemma applySubstMulti_assoc {R : Type*} [CommRing R]
    {σ₁ σ₂ σ₃ σ₄ σ₅ τ M₁ M₃ N : Type*}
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

private lemma substLift_rename_some_id (R σ : Type*) [CommRing R] :
    substLift R (MvPolynomial.rename (R := R) (some : σ → Option σ)) =
      AlgHom.id R (MvPolynomial (Option σ) R) :=
  MvPolynomial.algHom_ext fun o ↦ by cases o <;> simp

private lemma sum_unshuffle_split_two {W : Type*} [AddCommGroup W] {m : ℕ} (hm : 1 ≤ m)
    (Φ : Equiv.Perm (Fin (m + 1)) → W) :
    ∑ τ ∈ unshuffleFinset 2 (m + 1), sign τ • Φ τ =
      (∑ δ ∈ unshuffleFinset 1 m, sign δ • Φ (padZero (by omega) δ)) +
      (if hm2 : 2 ≤ m then
        ∑ δ ∈ unshuffleFinset 2 m, sign δ •
          Φ (twistZero (m := m) (n := 2) hm2 (by omega) δ) else 0) := by
  classical
  let S := unshuffleFinset 2 (m + 1)
  let S₁ := S.filter (fun τ ↦ τ ⟨0, by omega⟩ = ⟨0, by omega⟩)
  have h1 : ∑ τ ∈ S₁, sign τ • Φ τ =
      ∑ δ ∈ unshuffleFinset 1 m, sign δ • Φ (padZero (by omega) δ) := by
    refine (Finset.sum_bij (fun δ _ ↦ padZero (by omega) δ)
      (fun δ hδ ↦ Finset.mem_filter.mpr ⟨(mem_unshuffleFinset_padZero hm (by omega : 1 ≤ 2) δ).mpr
        hδ, Fin.ext (by simp [padZero_val])⟩) (fun _ _ _ _ h ↦ padZero_inj (by omega) h)
      (fun τ hτ ↦ by
        obtain ⟨δ, hδ⟩ := padZero_surj (by omega) (Finset.mem_filter.mp hτ).2
        exact ⟨δ, (mem_unshuffleFinset_padZero hm (by omega : 1 ≤ 2) δ).mp
          (hδ.symm ▸ (Finset.mem_filter.mp hτ).1), hδ⟩)
      (fun δ _ ↦ by rw [padZero_sign])).symm
  by_cases hm2 : 2 ≤ m
  · let S₂ := S.filter (fun τ ↦ τ ⟨2, by omega⟩ = ⟨0, by omega⟩)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun τ _ h0 hn0 ↦ by
      have := congrArg Fin.val (τ.injective (h0.trans hn0.symm)); dsimp at this; omega
    have hunion : S = S₁ ∪ S₂ := Finset.Subset.antisymm (fun τ hτ ↦ by
      rcases unshuffle_zero_or_n hm (by omega : 1 ≤ 2) hτ with h0 | ⟨_, hn0⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hτ, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hτ, hn0⟩))
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have h2 : ∑ τ ∈ S₂, sign τ • Φ τ =
        ∑ δ ∈ unshuffleFinset 2 m, sign δ •
          Φ (twistZero (m := m) (n := 2) hm2 (by omega) δ) := by
      refine (Finset.sum_bij (fun δ _ ↦ twistZero (m := m) (n := 2) hm2 (by omega) δ)
        (fun δ hδ ↦ Finset.mem_filter.mpr ⟨(mem_unshuffleFinset_twistZero hm2 (by omega : 1 ≤ 2)
          δ).mpr hδ, Fin.ext (by rw [twistZero_val]; simp)⟩)
        (fun _ _ _ _ h ↦ twistZero_inj hm2 (by omega) h)
        (fun τ hτ ↦ by
          obtain ⟨δ, hδ⟩ := twistZero_surj (m := m) (n := 2) hm2 (by omega : 1 ≤ 2)
            (Finset.mem_filter.mp hτ).2
          exact ⟨δ, (mem_unshuffleFinset_twistZero hm2 (by omega : 1 ≤ 2) δ).mp
            (hδ.symm ▸ (Finset.mem_filter.mp hτ).1), hδ⟩)
        (fun δ _ ↦ by
          rw [twistZero_sign (m := m) (n := 2) hm2 (by omega) δ]
          simp)).symm
    change ∑ τ ∈ S, sign τ • Φ τ = _
    rw [hunion, Finset.sum_union hdisj, h1, h2]; simp only [hm2, ↓reduceDIte]
  · have hS : S = S₁ := Finset.Subset.antisymm (fun τ hτ ↦ by
      rcases unshuffle_zero_or_n hm (by omega : 1 ≤ 2) hτ with h0 | ⟨hm2', _⟩
      · exact Finset.mem_filter.mpr ⟨hτ, h0⟩
      · exact absurd hm2' hm2) (Finset.filter_subset _ _)
    change ∑ τ ∈ S, sign τ • Φ τ = _
    rw [hS, h1]; simp only [hm2, ↓reduceDIte, add_zero]

private noncomputable def slotZeroLinear {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [Module R[X] B] [IsScalarTower R R[X] B] {k : ℕ} (hk : 1 ≤ k) (f : Cochain R B B k)
    (y : Fin (k - 1) → B) : B →ₗ[R] (MvPolynomial (Fin (k - 1)) R ⊗[R] B) where
  toFun u := f (fun a ↦ if ha : a.1 = 0 then u else y ⟨a.1 - 1, by omega⟩)
  map_add' u₁ u₂ := by
    have hu (w : B) : Function.update (fun a : Fin k ↦ if ha : a.1 = 0 then 0 else
        y ⟨a.1 - 1, by omega⟩) ⟨0, hk⟩ w =
        (fun a : Fin k ↦ if ha : a.1 = 0 then w else y ⟨a.1 - 1, by omega⟩) :=
      funext fun a ↦ by by_cases ha : a.1 = 0 <;> simp [ha, Function.update_apply, Fin.ext_iff]
    change f _ = f _ + f _; rw [← hu (u₁ + u₂), ← hu u₁, ← hu u₂, f.map_update_add]
  map_smul' r u := by
    have hu (w : B) : Function.update (fun a : Fin k ↦ if ha : a.1 = 0 then 0 else
        y ⟨a.1 - 1, by omega⟩) ⟨0, hk⟩ w =
        (fun a : Fin k ↦ if ha : a.1 = 0 then w else y ⟨a.1 - 1, by omega⟩) :=
      funext fun a ↦ by by_cases ha : a.1 = 0 <;> simp [ha, Function.update_apply, Fin.ext_iff]
    change f _ = r • f _; rw [← hu (r • u), ← hu u, f.map_update_smul]

private lemma slotZeroLinear_partial {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [Module R[X] B] [IsScalarTower R R[X] B] {k : ℕ} {τ : Type*} (hk : 1 ≤ k)
    (f : Cochain R B B k) (y : Fin (k - 1) → B)
    (α : MvPolynomial (Fin (k - 1)) R →ₐ[R] MvPolynomial (Option τ) R) (u : B) :
    evalSubst R B α (slotZeroLinear hk f y (partialOp R B u)) =
      actPoly R τ B (-substLift R α (lambdaTuple R k ⟨0, hk⟩))
        (evalSubst R B α (slotZeroLinear hk f y u)) := by
  have hu : Function.update (fun a : Fin k ↦ if ha : a.1 = 0 then u else
      y ⟨a.1 - 1, by omega⟩) ⟨0, hk⟩ (partialOp R B u) =
      (fun a : Fin k ↦ if ha : a.1 = 0 then partialOp R B u else y ⟨a.1 - 1, by omega⟩) :=
    funext fun a ↦ by by_cases ha : a.1 = 0 <;> simp [ha, Function.update_apply, Fin.ext_iff]
  change evalSubst R B α (f _) = _
  rw [← hu, show partialOp R B u = partialOp R B ((fun a : Fin k ↦
      if ha : a.1 = 0 then u else y ⟨a.1 - 1, by omega⟩) ⟨0, hk⟩) from by simp,
    f.map_partial, evalSubst_actPoly, map_neg]; rfl

private noncomputable def twoTwoOuterLinear {R B : Type*} [CommRing R] [AddCommGroup B]
    [Module R B] [Module R[X] B] [IsScalarTower R R[X] B] {m : ℕ} (hm : 1 ≤ m)
    (F : Cochain R B B m) (π : Cochain R B B 2)
    (σ : Equiv.Perm (Fin (m + 2))) (x : Fin (m + 2) → B)
    (τ : Equiv.Perm (Fin (m + 1))) :
    B →ₗ[R] (MvPolynomial (Fin m) R ⊗[R] B) where
  toFun u := nrSummand hm F π τ (nrOuterTuple (m := m + 1) (n := 2) σ x u)
  map_add' u₁ u₂ := by
    have h := nrSummand_update_add hm (by omega : 1 ≤ 2) F π τ
      (nrOuterTuple (m := m + 1) (n := 2) σ x 0) ⟨0, by omega⟩ u₁ u₂
    rwa [nrOuterTuple_update_zero, nrOuterTuple_update_zero, nrOuterTuple_update_zero] at h
  map_smul' r u := by
    have h := nrSummand_update_smul hm (by omega : 1 ≤ 2) F π τ
      (nrOuterTuple (m := m + 1) (n := 2) σ x 0) ⟨0, by omega⟩ r u
    rwa [nrOuterTuple_update_zero, nrOuterTuple_update_zero] at h

private lemma twoTwoOuterLinear_nrComp {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [Module R[X] B] [IsScalarTower R R[X] B] {m : ℕ} (hm : 1 ≤ m)
    (F : Cochain R B B m) (π : Cochain R B B 2)
    (σ : Equiv.Perm (Fin (m + 2))) (x : Fin (m + 2) → B) :
    nrOuterLinear (m := m + 1) (n := 2) (by omega : 1 ≤ m + 1) (nrComp F π) σ x =
      ∑ τ ∈ unshuffleFinset 2 (m + 1), sign τ • twoTwoOuterLinear hm F π σ x τ := by
  ext u
  rw [nrOuterLinear_apply, nrComp_def hm (by omega : 1 ≤ 2), LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun τ _ ↦ rfl

section TwoTwoCaseA

private noncomputable def twoCaseASubstH (R : Type*) [CommRing R] {m : ℕ}
    (π' : Equiv.Perm (Fin (m + 2))) :
    MvPolynomial (Fin 1) R →ₐ[R] MvPolynomial (Option (Fin (m + 1))) R :=
  MvPolynomial.aeval (fun k : Fin 1 ↦ lambdaTuple R (m + 2) (π' ⟨k.1, by omega⟩))

private noncomputable def twoCaseASubstG (R : Type*) [CommRing R] {m : ℕ}
    (π' : Equiv.Perm (Fin (m + 2))) :
    MvPolynomial (Fin 1) R →ₐ[R] MvPolynomial (Option (Fin (m + 1))) R :=
  MvPolynomial.aeval (fun _ : Fin 1 ↦ ∑ k : Fin 2, lambdaTuple R (m + 2) (π' ⟨k.1, by omega⟩))

private noncomputable def twoCaseASubstF (R : Type*) [CommRing R] {m : ℕ}
    (π' : Equiv.Perm (Fin (m + 2))) :
    MvPolynomial (Fin (m - 1)) R →ₐ[R] MvPolynomial (Option (Fin (m + 1))) R :=
  MvPolynomial.aeval (fun r : Fin (m - 1) ↦
    if r.1 = 0 then ∑ i : Fin 3, lambdaTuple R (m + 2) (π' ⟨i.1, by have := r.2; omega⟩)
    else lambdaTuple R (m + 2) (π' ⟨2 + r.1, by have := r.2; omega⟩))

private noncomputable def twoCaseASummand {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [Module R[X] B] [IsScalarTower R R[X] B] {m : ℕ} (hm : 1 ≤ m)
    (F : Cochain R B B m) (π : Cochain R B B 2)
    (π' : Equiv.Perm (Fin (m + 2))) (x : Fin (m + 2) → B) :
    MvPolynomial (Fin (m + 1)) R ⊗[R] B :=
  let G_lin := slotZeroLinear (by omega : 1 ≤ 2) π (fun j ↦ x (π' ⟨2 + j.1, by omega⟩))
  let F_lin := slotZeroLinear hm F (fun r ↦ x (π' ⟨3 + r.1, by omega⟩))
  applySubstMulti R (twoCaseASubstH R π') (MvPolynomial.rename some)
    ((applySubstMulti R (twoCaseASubstG R π') (twoCaseASubstF R π') F_lin).comp G_lin)
    (π (fun k : Fin 2 ↦ x (π' ⟨k.1, by omega⟩)))

private lemma twoCaseA_left_term {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [Module R[X] B] [IsScalarTower R R[X] B] {m : ℕ} (hm : 1 ≤ m)
    (F : Cochain R B B m) (π : Cochain R B B 2)
    (σ : Equiv.Perm (Fin (m + 2))) (δ : Equiv.Perm (Fin m)) (x : Fin (m + 2) → B) :
    let π' := σ * blockDiagPerm 2 (m + 2) (by omega) 1 δ
    applySubstMulti R (nrInnerSubst R (m + 1) 2 σ) (nrOuterSubst R (m + 1) 2 σ)
        (twoTwoOuterLinear hm F π σ x (padZero (by omega) δ))
        (π (fun k : Fin 2 ↦ x (σ ⟨k.1, by omega⟩))) =
      twoCaseASummand hm F π π' x := by
  intro π'
  let τ : Equiv.Perm (Fin (m + 1)) := padZero (by omega : 1 ≤ m + 1) δ
  have hπ_l (k : ℕ) (hk : k < 2) : π' ⟨k, by omega⟩ = σ ⟨k, by omega⟩ := by
    rw [Equiv.Perm.mul_apply, blockDiagPerm_apply_left_val _ _ _ _ _ hk]; simp
  have hπ_r (t : ℕ) (ht : t < m) : π' ⟨2 + t, by omega⟩ = σ ⟨2 + (δ ⟨t, ht⟩).1, by omega⟩ := by
    rw [Equiv.Perm.mul_apply, blockDiagPerm_apply_right_val _ _ _ _ _ (by simp : 2 ≤ 2 + t)]
    exact congrArg (fun a ↦ σ ⟨2 + (δ a).1, by omega⟩) (Fin.ext (by dsimp; omega))
  have hh : (fun k : Fin 2 ↦ x (σ ⟨k.1, by omega⟩)) = (fun k : Fin 2 ↦ x (π' ⟨k.1, by omega⟩)) :=
    funext fun k ↦ congrArg x (hπ_l k.1 k.2).symm
  have hG (u : B) : (fun j : Fin 2 ↦ nrOuterTuple (m := m + 1) (n := 2) σ x u (τ ⟨j.1, by omega⟩)) =
      (fun j : Fin 2 ↦ if hj : j.1 = 0 then u else x (π' ⟨2 + (j.1 - 1), by omega⟩)) :=
    funext fun j ↦ by
      by_cases hj : j.1 = 0
      · simp [τ, padZero_val, hj, nrOuterTuple_def]
      · have hτj : τ ⟨j.1, by omega⟩ = ⟨(δ ⟨j.1 - 1, by omega⟩).1 + 1, by omega⟩ :=
          Fin.ext (by simp [τ, padZero_val, hj])
        rw [hτj, nrOuterTuple_def]; simp [hj, hπ_r (j.1 - 1) (by omega)]
  have hF (u v : B) : nrOuterTuple (m := m) (n := 2) τ
      (nrOuterTuple (m := m + 1) (n := 2) σ x u) v =
      (fun a : Fin m ↦ if ha : a.1 = 0 then v else x (π' ⟨3 + (a.1 - 1), by omega⟩)) := by
    ext a; by_cases ha : a.1 = 0
    · simp [nrOuterTuple_def, ha]
    · have hτa : τ ⟨2 + (a.1 - 1), by omega⟩ =
          ⟨(δ ⟨1 + (a.1 - 1), by omega⟩).1 + 1, by omega⟩ := Fin.ext <| by
        simp only [τ, padZero_val, show 2 + (a.1 - 1) ≠ 0 by omega, ↓reduceDIte]
        exact congrArg (fun j ↦ (δ j).1 + 1) (Fin.ext (by dsimp; omega))
      simp only [nrOuterTuple_def, ha, ↓reduceDIte, hτa, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel]
      exact congrArg x <| (hπ_r (1 + (a.1 - 1)) (by omega)).symm.trans <|
        congrArg π' (Fin.ext (by dsimp; omega))
  have halg_H : nrInnerSubst R (m + 1) 2 σ = twoCaseASubstH R π' :=
    MvPolynomial.algHom_ext fun k ↦ by
      rw [nrInnerSubst_X R (by omega) (by omega), twoCaseASubstH, MvPolynomial.aeval_X]
      exact congrArg (lambdaTuple R (m + 2)) (hπ_l k.1 (by omega)).symm
  have halg_G : (substLift R (nrOuterSubst R (m + 1) 2 σ)).comp (nrInnerSubst R m 2 τ) =
      twoCaseASubstG R π' := MvPolynomial.algHom_ext fun j ↦ by
    have hj0 : j.1 = 0 := by omega
    rw [AlgHom.comp_apply, nrInnerSubst_X R hm (by omega), twoCaseASubstG, MvPolynomial.aeval_X]
    have hsub := substLift_nrOuterSubst_lambdaTuple R (m := m + 1) (n := 2) (by omega) (by omega) σ
      (τ ⟨j.1, by omega⟩)
    have h0 : (τ ⟨j.1, by omega⟩).1 = 0 := by simp [τ, padZero_val]
    simp only [h0, ↓reduceDIte] at hsub
    change substLift R (nrOuterSubst R (m + 1) 2 σ)
        (lambdaTuple R (m + 1) (τ ⟨j.1, by omega⟩)) = _
    rw [hsub]
    exact Finset.sum_congr rfl fun k _ ↦
      congrArg (lambdaTuple R (m + 2)) (hπ_l k.1 k.2).symm
  have halg_F : (substLift R (nrOuterSubst R (m + 1) 2 σ)).comp (nrOuterSubst R m 2 τ) =
      twoCaseASubstF R π' := MvPolynomial.algHom_ext fun r ↦ by
    rw [AlgHom.comp_apply, nrOuterSubst_X R hm (by omega), twoCaseASubstF, MvPolynomial.aeval_X]
    by_cases hr : r.1 = 0
    · simp only [hr, ↓reduceIte]
      have hsub := substLift_nrOuterSubst_lambdaTuple R (m := m + 1) (n := 2) (by omega) (by omega)
        σ
      simp only [Fin.sum_univ_two, map_add]
      have hsub0 := hsub (τ ⟨0, by omega⟩)
      have hsub1 := hsub (τ ⟨1, by omega⟩)
      have h0 : (τ ⟨0, by omega⟩).1 = 0 := by simp [τ, padZero_val]
      have h1 : (τ ⟨1, by omega⟩).1 ≠ 0 := by simp [τ, padZero_val]
      have hτ1 : (τ ⟨1, by omega⟩).1 = (δ ⟨0, by omega⟩).1 + 1 := by simp [τ, padZero_val]
      simp only [h0, h1, ↓reduceDIte] at hsub0 hsub1
      have hsub0'' : (substLift R (nrOuterSubst R (m + 1) 2 σ))
          (lambdaTuple R (m + 2 - 1) (τ ⟨0, by omega⟩)) =
          ∑ j : Fin 2, lambdaTuple R (m + 2) (σ ⟨j.1, by omega⟩) := hsub0
      have hsub1'' : (substLift R (nrOuterSubst R (m + 1) 2 σ))
          (lambdaTuple R (m + 2 - 1) (τ ⟨1, by omega⟩)) =
          lambdaTuple R (m + 2) (σ ⟨2 + (τ ⟨1, by omega⟩).1 - 1, by omega⟩) := hsub1
      have h0l : (⟨(0 : Fin 2).1, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ := rfl
      have h1l : (⟨(1 : Fin 2).1, by omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ := rfl
      have hτ0l : (τ ⟨(0 : Fin 2).1, by omega⟩) = τ ⟨0, by omega⟩ := by rw [h0l]
      have hτ1l : (τ ⟨(1 : Fin 2).1, by omega⟩) = τ ⟨1, by omega⟩ := by rw [h1l]
      rw [hτ0l, hτ1l, hsub0'', hsub1'', Fin.sum_univ_two, Fin.sum_univ_three]
      congr 1
      · congr 1
        · exact congrArg (lambdaTuple R (m + 2)) (hπ_l 0 (by omega)).symm
        · exact congrArg (lambdaTuple R (m + 2)) (hπ_l 1 (by omega)).symm
      · refine congrArg (lambdaTuple R (m + 2)) ?_
        exact (congrArg σ (Fin.ext (by dsimp; rw [hτ1]; omega))).trans (hπ_r 0 (by omega)).symm
    · have hne : (τ ⟨2 + r.1 - 1, by omega⟩).1 ≠ 0 := by simp [τ, padZero_val]
      simp only [hr, ↓reduceIte]
      have hsub := substLift_nrOuterSubst_lambdaTuple R (m := m + 1) (n := 2)
        (by omega) (by omega) σ (τ ⟨2 + r.1 - 1, by omega⟩)
      simp only [hne, ↓reduceDIte] at hsub
      change substLift R (nrOuterSubst R (m + 1) 2 σ)
          (lambdaTuple R (m + 1) (τ ⟨2 + r.1 - 1, by omega⟩)) = _
      rw [hsub]
      simp only [τ, padZero_val, show 2 + r.1 - 1 ≠ 0 by omega, ↓reduceDIte]
      exact congrArg (lambdaTuple R (m + 2)) <|
        (hπ_r (2 + r.1 - 2) (by have := r.2; omega)).symm.trans <|
          congrArg π' (Fin.ext (by dsimp; omega))
  have hinner (u : B) : evalSubst R B (nrOuterSubst R (m + 1) 2 σ)
      (twoTwoOuterLinear hm F π σ x τ u) =
      (applySubstMulti R (twoCaseASubstG R π') (twoCaseASubstF R π')
          (slotZeroLinear hm F (fun r ↦ x (π' ⟨3 + r.1, by omega⟩))))
        (slotZeroLinear (by omega : 1 ≤ 2) π (fun j ↦ x (π' ⟨2 + j.1, by omega⟩)) u) := by
    rw [show twoTwoOuterLinear hm F π σ x τ u =
        nrSummand hm F π τ (nrOuterTuple (m := m + 1) (n := 2) σ x u) from rfl, nrSummand_def,
      evalSubst_applySubstMulti, halg_G, halg_F]
    have hF' : nrOuterLinear (m := m) (n := 2) hm F τ
          (nrOuterTuple (m := m + 1) (n := 2) σ x u) =
        slotZeroLinear hm F (fun r ↦ x (π' ⟨3 + r.1, by omega⟩)) :=
      LinearMap.ext fun v ↦ by
        rw [nrOuterLinear_apply]
        change F (nrOuterTuple (m := m) (n := 2) τ
            (nrOuterTuple (m := m + 1) (n := 2) σ x u) v) =
          F (fun a ↦ if ha : a.1 = 0 then v else x (π' ⟨3 + (a.1 - 1), by omega⟩))
        exact congrArg F (hF u v)
    rw [hF']; congr 1; exact congrArg π (hG u)
  rw [hh, halg_H]; dsimp only [twoCaseASummand]
  induction (π (fun k : Fin 2 ↦ x (π' ⟨k.1, by omega⟩))) using TensorProduct.inductionOn with
  | tmul q a => rw [applySubstMulti_tmul, hinner a, applySubstMulti_tmul, evalSubst_id]; rfl
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

private lemma twoCaseA_right_term {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [Module R[X] B] [IsScalarTower R R[X] B] {m : ℕ} (hm : 1 ≤ m)
    (F : Cochain R B B m) (π : Cochain R B B 2)
    (ρ : Equiv.Perm (Fin (m + 2))) (τ' : Equiv.Perm (Fin 3)) (x : Fin (m + 2) → B) :
    let π' := ρ * blockDiagPerm 3 (m + 2) (by omega) τ' 1
    applySubstMulti R (nrInnerSubst R m 3 ρ) (nrOuterSubst R m 3 ρ)
        (nrOuterLinear (m := m) (n := 3) hm F ρ x)
        (nrSummand (by omega : 1 ≤ 2) π π τ' (fun i : Fin 3 ↦ x (ρ ⟨i.1, by omega⟩))) =
      twoCaseASummand hm F π π' x := by
  intro π'
  have hπ_l (i : ℕ) (hi : i < 3) : π' ⟨i, by omega⟩ = ρ ⟨(τ' ⟨i, hi⟩).1, by omega⟩ := by
    rw [Equiv.Perm.mul_apply, blockDiagPerm_apply_left_val 3 (m + 2) (by omega) τ' 1
      (i := ⟨i, by omega⟩) hi]
  have hπ_r (r : ℕ) (hr : r < m - 1) : π' ⟨3 + r, by omega⟩ = ρ ⟨3 + r, by omega⟩ := by
    rw [Equiv.Perm.mul_apply, blockDiagPerm_apply_right_one 3 (m + 2) (by omega) τ'
      (i := ⟨3 + r, by omega⟩) (by dsimp; omega)]
  have hsum_eq : ∑ i : Fin 3, lambdaTuple R (m + 2) (π' ⟨i.1, by omega⟩) =
      ∑ i : Fin 3, lambdaTuple R (m + 2) (ρ ⟨i.1, by omega⟩) := by
    calc ∑ i : Fin 3, lambdaTuple R (m + 2) (π' ⟨i.1, by omega⟩)
        = ∑ i : Fin 3, lambdaTuple R (m + 2) (ρ ⟨(τ' i).1, by omega⟩) :=
          Finset.sum_congr rfl fun i _ ↦ congrArg (lambdaTuple R (m + 2)) (hπ_l i.1 i.2)
      _ = ∑ i : Fin 3, lambdaTuple R (m + 2) (ρ ⟨i.1, by omega⟩) :=
          Equiv.sum_comp τ' (fun j : Fin 3 ↦ lambdaTuple R (m + 2) (ρ ⟨j.1, by omega⟩))
  have hη₂ : nrOuterSubst R m 3 ρ = twoCaseASubstF R π' := MvPolynomial.algHom_ext fun r ↦ by
    rw [nrOuterSubst_X R hm (by omega), twoCaseASubstF, MvPolynomial.aeval_X]
    by_cases hr : r.1 = 0
    · simp only [hr, ↓reduceIte]
      exact (Finset.sum_congr rfl fun i _ ↦
        congrArg (lambdaTuple R (m + 2)) (Fin.ext rfl)).trans hsum_eq.symm
    · simp only [hr, ↓reduceIte]
      have hr2 : r.1 - 1 < m - 1 := by have := r.2; omega
      have h1 := (hπ_r (r.1 - 1) hr2).symm
      refine congrArg (lambdaTuple R (m + 2)) ?_
      exact (congrArg ρ (Fin.ext (by dsimp; have := r.2; omega))).trans
        (h1.trans (congrArg π' (Fin.ext (by dsimp; have := r.2; omega))))
  have hF_eq : nrOuterLinear (m := m) (n := 3) hm F ρ x =
      slotZeroLinear hm F (fun r ↦ x (π' ⟨3 + r.1, by omega⟩)) := by
    ext u; rw [nrOuterLinear_apply]; refine congrArg F (funext fun a ↦ ?_)
    by_cases ha : a.1 = 0
    · simp [nrOuterTuple_def, ha]
    · simp only [nrOuterTuple_def, ha, ↓reduceDIte]
      have ha1 : a.1 - 1 < m - 1 := by have := a.2; omega
      exact congrArg x (hπ_r (a.1 - 1) ha1).symm
  have hG_eq : nrOuterLinear (m := 2) (n := 2) (by omega : 1 ≤ 2) π τ'
        (fun i : Fin 3 ↦ x (ρ ⟨i.1, by omega⟩)) =
      slotZeroLinear (by omega : 1 ≤ 2) π
        (fun j ↦ x (π' ⟨2 + j.1, by have := j.2; omega⟩)) := by
    ext u; rw [nrOuterLinear_apply]; refine congrArg π (funext fun j ↦ ?_)
    by_cases hj : j.1 = 0
    · simp [nrOuterTuple_def, hj]
    · simp only [nrOuterTuple_def, hj, ↓reduceDIte]
      have hj1 : j.1 = 1 := by have := j.2; omega
      have hj_eq : (⟨2 + (j.1 - 1), by omega⟩ : Fin 3) = ⟨2, by omega⟩ := Fin.ext (by simp [hj1])
      have hidx : (⟨(τ' ⟨2 + (j.1 - 1), by omega⟩).1, by omega⟩ : Fin (m + 2)) =
          ⟨(τ' ⟨2, by omega⟩).1, by omega⟩ :=
        Fin.ext (congrArg (fun a : Fin 3 ↦ (τ' a).1) hj_eq)
      exact congrArg x ((congrArg ρ hidx).trans
        ((hπ_l 2 (by omega)).symm.trans (congrArg π' (Fin.ext (by dsimp; omega)))))
  have hh_eq : (fun k : Fin 2 ↦ x (ρ ⟨(τ' ⟨k.1, by omega⟩).1, by omega⟩)) =
      (fun k : Fin 2 ↦ x (π' ⟨k.1, by omega⟩)) :=
    funext fun k ↦ congrArg x (hπ_l k.1 (by omega)).symm
  let η₁ := nrInnerSubst R m 3 ρ
  let v := -(∑ i : Fin 3, lambdaTuple R (m + 2) (ρ ⟨i.1, by omega⟩))
  let F_lin := slotZeroLinear hm F (fun r ↦ x (π' ⟨3 + r.1, by omega⟩))
  have hv (u : B) : evalSubst R B (twoCaseASubstF R π') (F_lin (partialOp R B u)) =
      actPoly R (Fin (m + 1)) B v (evalSubst R B (twoCaseASubstF R π') (F_lin u)) := by
    rw [slotZeroLinear_partial, ← hη₂, substLift_nrOuterSubst_lambdaTuple R hm (by omega)]
    simp only [↓reduceDIte]
    rfl
  have hγ (b : Fin 3) :
      MvPolynomial.aeval (fun o : Option (Fin 2) ↦ o.elim v (η₁ ∘ MvPolynomial.X))
          (lambdaTuple R 3 b) =
        lambdaTuple R (m + 2) (ρ ⟨b.1, by omega⟩) := by
    have hfun : (fun o : Option (Fin 2) ↦ o.elim v (η₁ ∘ MvPolynomial.X)) =
        (fun o : Option (Fin 2) ↦
          o.elim (-(∑ j : Fin 3, lambdaTuple R (m + 2) (ρ ⟨j.1, by omega⟩)))
            (fun r ↦ lambdaTuple R (m + 2) (ρ ⟨r.1, by omega⟩))) := by
      funext o; cases o with
      | none => rfl
      | some r =>
        change nrInnerSubst R m 3 ρ (MvPolynomial.X r) = lambdaTuple R (m + 2) (ρ ⟨r.1, by omega⟩)
        rw [nrInnerSubst_X R hm (by omega)]
        exact congrArg (lambdaTuple R (m + 2) ∘ ρ) (Fin.ext rfl)
    rw [hfun]
    exact aeval_lambdaTuple R (by omega : 1 ≤ 3)
      (fun j : Fin 3 ↦ lambdaTuple R (m + 2) (ρ ⟨j.1, by omega⟩)) b
  have h1 : (MvPolynomial.aeval (fun o : Option (Fin 2) ↦
        o.elim v (η₁ ∘ MvPolynomial.X))).comp (nrInnerSubst R 2 2 τ') =
      twoCaseASubstH R π' := MvPolynomial.algHom_ext fun k ↦ by
    rw [AlgHom.comp_apply, nrInnerSubst_X R (by omega) (by omega), hγ, twoCaseASubstH,
      MvPolynomial.aeval_X]
    exact congrArg (lambdaTuple R (m + 2)) (hπ_l k.1 (by omega)).symm
  have h2 : (MvPolynomial.aeval (fun o : Option (Fin 2) ↦
        o.elim v (η₁ ∘ MvPolynomial.X))).comp (nrOuterSubst R 2 2 τ') =
      (substLift R (MvPolynomial.rename some)).comp (twoCaseASubstG R π') := by
    rw [substLift_rename_some_id, AlgHom.id_comp]
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    have hj : j.1 = 0 := by omega
    rw [AlgHom.comp_apply, nrOuterSubst_X R (by omega) (by omega), twoCaseASubstG,
      MvPolynomial.aeval_X]
    simp only [hj, ↓reduceIte, map_sum, hγ]
    exact Finset.sum_congr rfl fun (k : Fin 2) _ ↦
      congrArg (lambdaTuple R (m + 2)) (hπ_l k.1 (by omega)).symm
  have h3 : (substLift R (MvPolynomial.rename some)).comp (twoCaseASubstF R π') =
      twoCaseASubstF R π' := by rw [substLift_rename_some_id, AlgHom.id_comp]
  rw [hη₂, hF_eq]
  have hsub : nrSummand (by omega : 1 ≤ 2) π π τ' (fun i : Fin 3 ↦ x (ρ ⟨i.1, by omega⟩)) =
      applySubstMulti R (nrInnerSubst R 2 2 τ') (nrOuterSubst R 2 2 τ')
        (nrOuterLinear (m := 2) (n := 2) (by omega : 1 ≤ 2) π τ'
          (fun i : Fin 3 ↦ x (ρ ⟨i.1, by omega⟩)))
        (π (fun k : Fin 2 ↦ x (ρ ⟨(τ' ⟨k.1, by omega⟩).1, by omega⟩))) := by
    rw [nrSummand_def]
  rw [hsub, hG_eq, hh_eq]
  exact (applySubstMulti_assoc (twoCaseASubstH R π') (MvPolynomial.rename some)
    (twoCaseASubstG R π') (twoCaseASubstF R π') η₁ (twoCaseASubstF R π')
    (nrInnerSubst R 2 2 τ') (nrOuterSubst R 2 2 τ') F_lin _ v hv h1 h2 h3 _).symm

end TwoTwoCaseA

section TwoTwoCaseB

private noncomputable def twoCaseBSubstH (R : Type*) [CommRing R] {m : ℕ}
    (π' : Equiv.Perm (Fin (m + 2))) :
    MvPolynomial (Fin 1) R →ₐ[R] MvPolynomial (Option (Fin (m + 1))) R :=
  MvPolynomial.aeval (fun k : Fin 1 ↦ lambdaTuple R (m + 2) (π' ⟨k.1, by omega⟩))

private noncomputable def twoCaseBSubstG (R : Type*) [CommRing R] {m : ℕ}
    (π' : Equiv.Perm (Fin (m + 2))) :
    MvPolynomial (Fin 1) R →ₐ[R] MvPolynomial (Option (Fin (m + 1))) R :=
  MvPolynomial.aeval (fun j : Fin 1 ↦
    if h : 2 + j.1 < m + 2 then lambdaTuple R (m + 2) (π' ⟨2 + j.1, h⟩) else 0)

private noncomputable def twoCaseBSubstF (R : Type*) [CommRing R] {m : ℕ}
    (π' : Equiv.Perm (Fin (m + 2))) :
    MvPolynomial (Fin (m - 1)) R →ₐ[R] MvPolynomial (Option (Fin (m + 1))) R :=
  MvPolynomial.aeval (fun r : Fin (m - 1) ↦
    if _hr0 : r.1 = 0 then
      ∑ j : Fin 2, lambdaTuple R (m + 2) (π' ⟨2 + j.1, by have := r.2; have := j.2; omega⟩)
    else if _hr1 : r.1 = 1 then ∑ k : Fin 2, lambdaTuple R (m + 2) (π' ⟨k.1, by omega⟩)
    else lambdaTuple R (m + 2) (π' ⟨4 + (r.1 - 2), by have := r.2; omega⟩))

private lemma twoCaseBSubstH_X (R : Type*) [CommRing R] {m : ℕ}
    (π' : Equiv.Perm (Fin (m + 2))) (k : Fin 1) :
    twoCaseBSubstH R π' (MvPolynomial.X k) = lambdaTuple R (m + 2) (π' ⟨k.1, by omega⟩) := by
  dsimp only [twoCaseBSubstH]; rw [MvPolynomial.aeval_X]

private lemma twoCaseBSubstG_X (R : Type*) [CommRing R] {m : ℕ} (hm2 : 2 ≤ m)
    (π' : Equiv.Perm (Fin (m + 2))) (j : Fin 1) :
    twoCaseBSubstG R π' (MvPolynomial.X j) =
      lambdaTuple R (m + 2) (π' ⟨2 + j.1, by omega⟩) := by
  dsimp only [twoCaseBSubstG]; rw [MvPolynomial.aeval_X]
  simp only [show 2 + j.1 < m + 2 by omega, ↓reduceDIte]

private lemma twoCaseBSubstF_X_zero (R : Type*) [CommRing R] {m : ℕ} (hm2 : 2 ≤ m)
    (π' : Equiv.Perm (Fin (m + 2))) (r : Fin (m - 1)) (hr0 : r.1 = 0) :
    twoCaseBSubstF R π' (MvPolynomial.X r) =
      ∑ j : Fin 2, lambdaTuple R (m + 2) (π' ⟨2 + j.1, by omega⟩) := by
  dsimp only [twoCaseBSubstF]; rw [MvPolynomial.aeval_X]; simp only [hr0, ↓reduceDIte]

private lemma twoCaseBSubstF_X_one (R : Type*) [CommRing R] {m : ℕ} (hm3 : 3 ≤ m)
    (π' : Equiv.Perm (Fin (m + 2))) (r : Fin (m - 1)) (hr1 : r.1 = 1) :
    twoCaseBSubstF R π' (MvPolynomial.X r) =
      ∑ k : Fin 2, lambdaTuple R (m + 2) (π' ⟨k.1, by omega⟩) := by
  dsimp only [twoCaseBSubstF]; rw [MvPolynomial.aeval_X]
  simp only [hr1, one_ne_zero, ↓reduceDIte]

private lemma twoCaseBSubstF_X_ge (R : Type*) [CommRing R] {m : ℕ}
    (π' : Equiv.Perm (Fin (m + 2))) (r : Fin (m - 1)) (hr0 : r.1 ≠ 0) (hr1 : r.1 ≠ 1) :
    twoCaseBSubstF R π' (MvPolynomial.X r) =
      lambdaTuple R (m + 2) (π' ⟨4 + (r.1 - 2), by have := r.2; omega⟩) := by
  dsimp only [twoCaseBSubstF]; rw [MvPolynomial.aeval_X]; simp only [hr0, hr1, ↓reduceDIte]

private lemma twoCaseBSubstF_swap_two (R : Type*) [CommRing R]
    (π' π₀ : Equiv.Perm (Fin 4))
    (hπ'_1 : ∀ k : Fin 2, π' ⟨2 + k.1, by omega⟩ = π₀ ⟨k.1, by omega⟩)
    (r : Fin (2 - 1)) :
    (substLift R (twoCaseBSubstF R π')).comp (permSubstAlgHom R 2
        (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)) (MvPolynomial.X r) =
      twoCaseBSubstF R π₀ (MvPolynomial.X r) := by
  have hr0 : r.1 = 0 := by omega
  have hsw : Equiv.swap (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ ⟨r.1, by omega⟩ =
      ⟨1, by omega⟩ := by
    rw [show (⟨r.1, by omega⟩ : Fin 2) = ⟨0, by omega⟩ from Fin.ext hr0, Equiv.swap_apply_left]
  rw [AlgHom.comp_apply, permSubstAlgHom_X, hsw,
    lambdaTuple_of_eq R (rfl : (1 : ℕ) = 2 - 1), map_sub, map_neg, map_sum, substLift_X_none]
  have hsum_k : (∑ s : Fin (2 - 1), substLift R (twoCaseBSubstF R π')
        (MvPolynomial.X (some s))) = ∑ k : Fin 2, lambdaTuple R 4 (π₀ ⟨k.1, by omega⟩) := by
    rw [Fin.sum_univ_one, substLift_X_some,
      twoCaseBSubstF_X_zero R le_rfl π' (0 : Fin (2 - 1)) rfl]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (lambdaTuple R 4) (hπ'_1 k)
  have htot : (∑ k : Fin 2, lambdaTuple R 4 (π₀ ⟨k.1, by omega⟩)) +
        (∑ j : Fin 2, lambdaTuple R 4 (π₀ ⟨2 + j.1, by omega⟩)) = -MvPolynomial.X none := by
    have h4 : (∑ k : Fin 2, lambdaTuple R 4 (π₀ ⟨k.1, by omega⟩)) +
          (∑ j : Fin 2, lambdaTuple R 4 (π₀ ⟨2 + j.1, by omega⟩)) =
        ∑ i : Fin (2 + 2), lambdaTuple R 4 (π₀ i) := by
      rw [Fin.sum_univ_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · exact Finset.sum_congr rfl fun k _ ↦ congrArg (lambdaTuple R 4 ∘ π₀) (Fin.ext rfl)
      · exact Finset.sum_congr rfl fun j _ ↦ congrArg (lambdaTuple R 4 ∘ π₀) (Fin.ext rfl)
    exact h4.trans (sum_lambdaTuple_perm R (by omega : 1 ≤ 2 + 2) π₀)
  rw [hsum_k, eq_sub_of_add_eq htot, twoCaseBSubstF_X_zero R le_rfl π₀ r hr0]
  abel

private def twoCaseBTuple {B : Type*} {m : ℕ}
    (π' : Equiv.Perm (Fin (m + 2))) (x : Fin (m + 2) → B)
    (v u : B) (a : Fin m) : B :=
  if _ha0 : a.1 = 0 then v else if _ha1 : a.1 = 1 then u else
    x (π' ⟨4 + (a.1 - 2), by have := a.2; omega⟩)

private lemma twoCaseBTuple_update_one {B : Type*} {m : ℕ} (hm2 : 2 ≤ m)
    (π' : Equiv.Perm (Fin (m + 2))) (x : Fin (m + 2) → B) (v u₁ u₂ : B) :
    Function.update (twoCaseBTuple π' x v u₁) ⟨1, by omega⟩ u₂ =
      twoCaseBTuple π' x v u₂ := funext fun a ↦ by
  by_cases ha0 : a.1 = 0
  · rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
    simp [twoCaseBTuple, ha0]
  · by_cases ha1 : a.1 = 1
    · rw [show a = ⟨1, by omega⟩ from Fin.ext ha1, Function.update_self]; simp [twoCaseBTuple]
    · rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
      simp [twoCaseBTuple, ha0, ha1]

private lemma twoCaseBTuple_update_zero {B : Type*} {m : ℕ} (hm2 : 2 ≤ m)
    (π' : Equiv.Perm (Fin (m + 2))) (x : Fin (m + 2) → B) (v₁ v₂ u : B) :
    Function.update (twoCaseBTuple π' x v₁ u) ⟨0, by omega⟩ v₂ =
      twoCaseBTuple π' x v₂ u := funext fun a ↦ by
  by_cases ha0 : a.1 = 0
  · rw [show a = ⟨0, by omega⟩ from Fin.ext ha0, Function.update_self]; simp [twoCaseBTuple]
  · rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
    simp [twoCaseBTuple, ha0]

private noncomputable def twoCaseBMul {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [Module R[X] B] [IsScalarTower R R[X] B] {m : ℕ} (hm2 : 2 ≤ m)
    (F : Cochain R B B m) (π' : Equiv.Perm (Fin (m + 2))) (x : Fin (m + 2) → B) :
    (MvPolynomial (Fin 1) R ⊗[R] B) →ₗ[R]
      (MvPolynomial (Fin 1) R ⊗[R] B) →ₗ[R]
        (MvPolynomial (Fin (m + 1)) R ⊗[R] B) :=
  TensorProduct.lift
    { toFun := fun q_g ↦
        { toFun := fun v ↦
            TensorProduct.lift
              { toFun := fun q_h ↦
                  { toFun := fun u ↦
                      actPoly R (Fin (m + 1)) B
                        (twoCaseBSubstG R π' q_g * twoCaseBSubstH R π' q_h)
                        (evalSubst R B (twoCaseBSubstF R π')
                          (F (twoCaseBTuple π' x v u)))
                    map_add' := fun u₁ u₂ ↦ by
                      rw [← twoCaseBTuple_update_one hm2 π' x v 0 (u₁ + u₂),
                        ← twoCaseBTuple_update_one hm2 π' x v 0 u₁,
                        ← twoCaseBTuple_update_one hm2 π' x v 0 u₂,
                        F.map_update_add, map_add, map_add]
                    map_smul' := fun r u ↦ by
                      rw [← twoCaseBTuple_update_one hm2 π' x v 0 (r • u),
                        ← twoCaseBTuple_update_one hm2 π' x v 0 u,
                        F.map_update_smul, map_smul, map_smul, RingHom.id_apply] }
                map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_add, map_add]
                map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul] }
          map_add' := fun v₁ v₂ ↦ TensorProduct.ext' fun q_h u ↦ by
            simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.add_apply]
            rw [← twoCaseBTuple_update_zero hm2 π' x 0 (v₁ + v₂) u,
              ← twoCaseBTuple_update_zero hm2 π' x 0 v₁ u,
              ← twoCaseBTuple_update_zero hm2 π' x 0 v₂ u,
              F.map_update_add, map_add, map_add]
          map_smul' := fun r v ↦ TensorProduct.ext' fun q_h u ↦ by
            simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.smul_apply, RingHom.id_apply]
            rw [← twoCaseBTuple_update_zero hm2 π' x 0 (r • v) u,
              ← twoCaseBTuple_update_zero hm2 π' x 0 v u,
              F.map_update_smul, map_smul, map_smul] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.ext' fun q_h u ↦ by
        simp [add_mul, map_add]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.ext' fun q_h u ↦ by
        simp [map_smul] }

private lemma twoCaseBMul_tmul {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [Module R[X] B] [IsScalarTower R R[X] B] {m : ℕ} (hm2 : 2 ≤ m)
    (F : Cochain R B B m) (π' : Equiv.Perm (Fin (m + 2))) (x : Fin (m + 2) → B)
    (q_g : MvPolynomial (Fin 1) R) (v : B) (q_h : MvPolynomial (Fin 1) R) (u : B) :
    twoCaseBMul hm2 F π' x (q_g ⊗ₜ[R] v) (q_h ⊗ₜ[R] u) =
      actPoly R (Fin (m + 1)) B (twoCaseBSubstG R π' q_g * twoCaseBSubstH R π' q_h)
        (evalSubst R B (twoCaseBSubstF R π') (F (twoCaseBTuple π' x v u))) := rfl

private noncomputable def twoCaseBSummand {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [Module R[X] B] [IsScalarTower R R[X] B] {m : ℕ} (hm2 : 2 ≤ m)
    (F : Cochain R B B m) (π : Cochain R B B 2)
    (π' : Equiv.Perm (Fin (m + 2))) (x : Fin (m + 2) → B) :
    MvPolynomial (Fin (m + 1)) R ⊗[R] B :=
  twoCaseBMul hm2 F π' x
    (π (fun j : Fin 2 ↦ x (π' ⟨2 + j.1, by omega⟩)))
    (π (fun k : Fin 2 ↦ x (π' ⟨k.1, by omega⟩)))

private lemma twoCaseB_left_term {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [Module R[X] B] [IsScalarTower R R[X] B] {m : ℕ} (hm2 : 2 ≤ m)
    (F : Cochain R B B m) (π : Cochain R B B 2)
    (σ : Equiv.Perm (Fin (m + 2))) (δ : Equiv.Perm (Fin m)) (x : Fin (m + 2) → B) :
    let π' := σ * blockDiagPerm 2 (m + 2) (by omega) 1 δ
    applySubstMulti R (nrInnerSubst R (m + 1) 2 σ) (nrOuterSubst R (m + 1) 2 σ)
        (twoTwoOuterLinear (by omega : 1 ≤ m) F π σ x
          (twistZero (m := m) (n := 2) hm2 (by omega) δ))
        (π (fun k : Fin 2 ↦ x (σ ⟨k.1, by omega⟩))) =
      twoCaseBSummand hm2 F π π' x := by
  intro π'
  let τ : Equiv.Perm (Fin (m + 1)) := twistZero (n := 2) (m := m) hm2 (by omega : 1 ≤ 2) δ
  have hm : 1 ≤ m := by omega
  have hπ_l (k : ℕ) (hk : k < 2) : π' ⟨k, by omega⟩ = σ ⟨k, by omega⟩ := by
    rw [Equiv.Perm.mul_apply, blockDiagPerm_apply_left_val _ _ _ _ _ hk]; simp
  have hπ_r (t : ℕ) (ht : t < m) : π' ⟨2 + t, by omega⟩ = σ ⟨2 + (δ ⟨t, ht⟩).1, by omega⟩ := by
    rw [Equiv.Perm.mul_apply, blockDiagPerm_apply_right_val _ _ _ _ _ (by simp : 2 ≤ 2 + t)]
    exact congrArg (fun a ↦ σ ⟨2 + (δ a).1, by omega⟩) (Fin.ext (by dsimp; omega))
  have hh : (fun k : Fin 2 ↦ x (σ ⟨k.1, by omega⟩)) = (fun k : Fin 2 ↦ x (π' ⟨k.1, by omega⟩)) :=
    funext fun k ↦ congrArg x (hπ_l k.1 k.2).symm
  have hG (u : B) :
      (fun j : Fin 2 ↦ nrOuterTuple (m := m + 1) (n := 2) σ x u (τ ⟨j.1, by omega⟩)) =
        (fun j : Fin 2 ↦ x (π' ⟨2 + j.1, by omega⟩)) := funext fun j ↦ by
    have hτj : τ ⟨j.1, by omega⟩ = ⟨(δ ⟨j.1, by omega⟩).1 + 1, by omega⟩ := Fin.ext <| by
      dsimp only [τ]; rw [twistZero_val]; simp [j.2]
    rw [hτj, nrOuterTuple_def]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    exact congrArg x (hπ_r j.1 (by omega)).symm
  have hF (u v : B) : nrOuterTuple (m := m) (n := 2) τ
      (nrOuterTuple (m := m + 1) (n := 2) σ x u) v = twoCaseBTuple π' x v u := by
    ext a; by_cases ha0 : a.1 = 0
    · simp [nrOuterTuple_def, twoCaseBTuple, ha0]
    · by_cases ha1 : a.1 = 1
      · have hτa : (τ ⟨2 + (1 - 1), by omega⟩).1 = 0 := by
          rw [show (⟨2 + (1 - 1), by omega⟩ : Fin (m + 1)) = ⟨2, by omega⟩ from Fin.ext rfl]
          dsimp only [τ]; rw [twistZero_val]; simp
        simp only [nrOuterTuple_def, twoCaseBTuple, ha1, ↓reduceDIte, hτa]
      · have hτa_val : (τ ⟨2 + (a.1 - 1), by omega⟩).1 = (δ a).1 + 1 := by
          have ha2 : 2 + (a.1 - 1) = 1 + a.1 := by omega
          rw [show (⟨2 + (a.1 - 1), by omega⟩ : Fin (m + 1)) = ⟨1 + a.1, by omega⟩ from
            Fin.ext ha2]
          dsimp only [τ]; rw [twistZero_val]
          have hlt : ¬ (1 + a.1 < 2) := by omega
          have heq : ¬ (1 + a.1 = 2) := by omega
          simp only [hlt, heq, ↓reduceDIte]
          exact congrArg (fun k ↦ (δ k).1 + 1) (Fin.ext (by dsimp; omega))
        have hτa_ne : (τ ⟨2 + (a.1 - 1), by omega⟩).1 ≠ 0 := by omega
        simp only [nrOuterTuple_def, twoCaseBTuple, ha0, ha1, hτa_ne, ↓reduceDIte]
        have hidx1 : (⟨2 + ((τ ⟨2 + (a.1 - 1), by omega⟩).1 - 1), by omega⟩ : Fin (m + 2)) =
            ⟨2 + (δ ⟨a.1, a.2⟩).1, by omega⟩ := Fin.ext (by dsimp; rw [hτa_val]; omega)
        have hidx2 : (⟨2 + a.1, by have := a.2; omega⟩ : Fin (m + 2)) =
            ⟨4 + (a.1 - 2), by have := a.2; omega⟩ := Fin.ext (by dsimp; omega)
        exact congrArg x ((congrArg σ hidx1).trans ((hπ_r a.1 a.2).symm.trans (congrArg π' hidx2)))
  have halg_H : nrInnerSubst R (m + 1) 2 σ = twoCaseBSubstH R π' :=
    MvPolynomial.algHom_ext fun k ↦ by
      rw [nrInnerSubst_X R (by omega) (by omega), twoCaseBSubstH_X]
      exact congrArg (lambdaTuple R (m + 2)) (hπ_l k.1 (by omega)).symm
  have halg_G : (substLift R (nrOuterSubst R (m + 1) 2 σ)).comp (nrInnerSubst R m 2 τ) =
      twoCaseBSubstG R π' := MvPolynomial.algHom_ext fun j ↦ by
    rw [AlgHom.comp_apply, nrInnerSubst_X R hm (by omega), twoCaseBSubstG_X R hm2]
    have hsub := substLift_nrOuterSubst_lambdaTuple R (m := m + 1) (n := 2) (by omega) (by omega) σ
      (τ ⟨j.1, by omega⟩)
    have hτj : (τ ⟨j.1, by omega⟩).1 = (δ ⟨j.1, by omega⟩).1 + 1 := by
      dsimp only [τ]; rw [twistZero_val (m := m) (n := 2) hm2 (by omega) δ]; simp
    have hne : (τ ⟨j.1, by omega⟩).1 ≠ 0 := by omega
    simp only [hne, ↓reduceDIte] at hsub
    have hsub' : (substLift R (nrOuterSubst R (m + 1) 2 σ))
        (lambdaTuple R (m + 2 - 1) (τ ⟨j.1, by omega⟩)) =
        lambdaTuple R (m + 2) (σ ⟨2 + (τ ⟨j.1, by omega⟩).1 - 1, by omega⟩) := hsub
    rw [hsub']
    exact congrArg (lambdaTuple R (m + 2)) <|
      (congrArg σ (Fin.ext (by dsimp; rw [hτj]; omega))).trans (hπ_r j.1 (by omega)).symm
  have halg_F : (substLift R (nrOuterSubst R (m + 1) 2 σ)).comp (nrOuterSubst R m 2 τ) =
      twoCaseBSubstF R π' := MvPolynomial.algHom_ext fun r ↦ by
    rw [AlgHom.comp_apply, nrOuterSubst_X R hm (by omega)]
    by_cases hr0 : r.1 = 0
    · simp only [hr0, ↓reduceIte, map_sum, twoCaseBSubstF_X_zero R hm2 π' r hr0]
      refine Finset.sum_congr rfl fun (j : Fin 2) _ ↦ ?_
      have hsub := substLift_nrOuterSubst_lambdaTuple R (m := m + 1) (n := 2) (by omega) (by omega)
        σ (τ ⟨j.1, by omega⟩)
      have hτj : (τ ⟨j.1, by omega⟩).1 = (δ ⟨j.1, by omega⟩).1 + 1 := by
        dsimp only [τ]; rw [twistZero_val (m := m) (n := 2) hm2 (by omega) δ]
        simp [show j.1 < 2 from j.2]
      have hne : (τ ⟨j.1, by omega⟩).1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte] at hsub
      have hsub' : (substLift R (nrOuterSubst R (m + 1) 2 σ))
          (lambdaTuple R (m + 2 - 1) (τ ⟨j.1, by omega⟩)) =
          lambdaTuple R (m + 2) (σ ⟨2 + (τ ⟨j.1, by omega⟩).1 - 1, by omega⟩) := hsub
      rw [hsub']
      exact congrArg (lambdaTuple R (m + 2)) <|
        (congrArg σ (Fin.ext (by dsimp; rw [hτj]; omega))).trans (hπ_r j.1 (by omega)).symm
    · by_cases hr1 : r.1 = 1
      · have hm3 : 3 ≤ m := by have := r.2; omega
        simp only [hr1, one_ne_zero, ↓reduceIte, twoCaseBSubstF_X_one R hm3 π' r hr1]
        have hsub := substLift_nrOuterSubst_lambdaTuple R (m := m + 1) (n := 2)
          (by omega) (by omega) σ (τ ⟨2 + 1 - 1, by omega⟩)
        have h0 : (τ ⟨2 + 1 - 1, by omega⟩).1 = 0 := by
          rw [show (⟨2 + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨2, by omega⟩ from Fin.ext rfl]
          dsimp only [τ]; rw [twistZero_val]; simp
        simp only [h0, ↓reduceDIte] at hsub
        have hsub' : (substLift R (nrOuterSubst R (m + 1) 2 σ))
            (lambdaTuple R (m + 2 - 1) (τ ⟨2 + 1 - 1, by omega⟩)) =
            ∑ k : Fin 2, lambdaTuple R (m + 2) (σ ⟨k.1, by omega⟩) := hsub
        rw [hsub']
        exact Finset.sum_congr rfl fun (k : Fin 2) _ ↦
          congrArg (lambdaTuple R (m + 2)) (hπ_l k.1 k.2).symm
      · simp only [hr0, ↓reduceIte, twoCaseBSubstF_X_ge R π' r hr0 hr1]
        have hsub := substLift_nrOuterSubst_lambdaTuple R (m := m + 1) (n := 2)
          (by omega) (by omega) σ (τ ⟨2 + r.1 - 1, by omega⟩)
        have hτr : (τ ⟨2 + r.1 - 1, by omega⟩).1 =
            (δ ⟨2 + r.1 - 2, by have := r.2; omega⟩).1 + 1 := by
          rw [show (⟨2 + r.1 - 1, by omega⟩ : Fin (m + 1)) = ⟨1 + r.1, by omega⟩ from
            Fin.ext (by dsimp; omega)]
          dsimp only [τ]; rw [twistZero_val (m := m) (n := 2) hm2 (by omega) δ]
          have hlt : ¬ (1 + r.1 < 2) := by omega
          have heq : ¬ (1 + r.1 = 2) := by omega
          simp only [hlt, heq, ↓reduceDIte]
          exact congrArg (fun k ↦ (δ k).1 + 1) (Fin.ext (by dsimp; omega))
        have hne : (τ ⟨2 + r.1 - 1, by omega⟩).1 ≠ 0 := by omega
        simp only [hne, ↓reduceDIte] at hsub
        have hsub' : (substLift R (nrOuterSubst R (m + 1) 2 σ))
            (lambdaTuple R (m + 2 - 1) (τ ⟨2 + r.1 - 1, by omega⟩)) =
            lambdaTuple R (m + 2) (σ ⟨2 + (τ ⟨2 + r.1 - 1, by omega⟩).1 - 1, by omega⟩) := hsub
        rw [hsub']
        exact congrArg (lambdaTuple R (m + 2)) <|
          (congrArg σ (Fin.ext (by dsimp; rw [hτr]; omega))).trans <|
            (hπ_r (2 + r.1 - 2) (by have := r.2; omega)).symm.trans <|
              congrArg π' (Fin.ext (by dsimp; have := r.2; omega))
  rw [hh, halg_H]; dsimp only [twoCaseBSummand]
  have hG' (u : B) : π (fun j : Fin 2 ↦ nrOuterTuple (m := m + 1) (n := 2) σ x u
      (τ ⟨j.1, by omega⟩)) = π (fun j : Fin 2 ↦ x (π' ⟨2 + j.1, by omega⟩)) := congrArg π (hG u)
  induction (π (fun k : Fin 2 ↦ x (π' ⟨k.1, by omega⟩))) using TensorProduct.inductionOn with
  | tmul q_h u =>
    rw [applySubstMulti_tmul]
    have hnr : twoTwoOuterLinear hm F π σ x τ u =
        applySubstMulti R (nrInnerSubst R m 2 τ) (nrOuterSubst R m 2 τ)
          (nrOuterLinear (m := m) (n := 2) hm F τ
            (nrOuterTuple (m := m + 1) (n := 2) σ x u))
          (π (fun j : Fin 2 ↦
            nrOuterTuple (m := m + 1) (n := 2) σ x u (τ ⟨j.1, by omega⟩))) := by
      rw [show twoTwoOuterLinear hm F π σ x τ u =
        nrSummand hm F π τ (nrOuterTuple (m := m + 1) (n := 2) σ x u) from rfl, nrSummand_def]
    rw [hnr, hG' u]
    induction (π (fun j : Fin 2 ↦ x (π' ⟨2 + j.1, by omega⟩))) using TensorProduct.inductionOn with
    | tmul q_g v =>
      rw [applySubstMulti_tmul]
      have hterm : evalSubst R B (nrOuterSubst R (m + 1) 2 σ)
          (actPoly R (Fin (m + 1 - 1)) B (nrInnerSubst R m 2 τ q_g)
            (evalSubst R B (nrOuterSubst R m 2 τ)
              (nrOuterLinear (m := m) (n := 2) hm F τ
                (nrOuterTuple (m := m + 1) (n := 2) σ x u) v))) =
          actPoly R (Fin (m + 1)) B (twoCaseBSubstG R π' q_g)
            (evalSubst R B (twoCaseBSubstF R π') (F (twoCaseBTuple π' x v u))) := by
        rw [evalSubst_actPoly,
          ← LinearMap.comp_apply (evalSubst R B (nrOuterSubst R (m + 1) 2 σ)),
          evalSubst_comp]
        change actPoly R (Fin (m + 1)) B
            (((substLift R (nrOuterSubst R (m + 1) 2 σ)).comp (nrInnerSubst R m 2 τ)) q_g)
            (evalSubst R B ((substLift R (nrOuterSubst R (m + 1) 2 σ)).comp
              (nrOuterSubst R m 2 τ))
              (nrOuterLinear (m := m) (n := 2) hm F τ
                (nrOuterTuple (m := m + 1) (n := 2) σ x u) v)) = _
        rw [halg_G, halg_F, nrOuterLinear_apply, hF u v]
      have hterm' : evalSubst R B (nrOuterSubst R (m + 1) 2 σ)
          (applySubstMulti R (nrInnerSubst R m 2 τ) (nrOuterSubst R m 2 τ)
            (nrOuterLinear (m := m) (n := 2) hm F τ
              (nrOuterTuple (m := m + 1) (n := 2) σ x u))
            (q_g ⊗ₜ[R] v)) =
          actPoly R (Fin (m + 1)) B (twoCaseBSubstG R π' q_g)
            (evalSubst R B (twoCaseBSubstF R π') (F (twoCaseBTuple π' x v u))) := by
        rw [applySubstMulti_tmul]; exact hterm
      change actPoly R (Fin (m + 1)) B (twoCaseBSubstH R π' q_h)
          (evalSubst R B (nrOuterSubst R (m + 1) 2 σ)
            (actPoly R (Fin (m + 1 - 1)) B (nrInnerSubst R m 2 τ q_g)
              (evalSubst R B (nrOuterSubst R m 2 τ)
                (nrOuterLinear (m := m) (n := 2) hm F τ
                  (nrOuterTuple (m := m + 1) (n := 2) σ x u) v)))) = _
      rw [hterm, twoCaseBMul_tmul]
      change (actPoly R (Fin (m + 1)) B (twoCaseBSubstH R π' q_h) *
          actPoly R (Fin (m + 1)) B (twoCaseBSubstG R π' q_g)) _ = _
      rw [← map_mul, mul_comm]
    | add _ _ h₁ h₂ =>
      simp only [map_add, h₁, h₂]
      change ((twoCaseBMul hm2 F π' x) _ + (twoCaseBMul hm2 F π' x) _) (q_h ⊗ₜ[R] u) = _
      rw [LinearMap.add_apply]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma twoCaseBSummand_blockSwap {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [Module R[X] B] [IsScalarTower R R[X] B] {m : ℕ} (hm2 : 2 ≤ m)
    (F : Cochain R B B m) (π : Cochain R B B 2)
    (π₀ : Equiv.Perm (Fin (m + 2))) (x : Fin (m + 2) → B) :
    twoCaseBSummand hm2 F π (π₀ * blockSwap 2 2 (m + 2) (by omega)) x =
      -twoCaseBSummand hm2 F π π₀ x := by
  let π' := π₀ * blockSwap 2 2 (m + 2) (by omega)
  have hπ'_0 (j : ℕ) (hj : j < 2) : π' ⟨j, by omega⟩ = π₀ ⟨2 + j, by omega⟩ := by
    rw [Equiv.Perm.mul_apply]; exact congrArg π₀ (Fin.ext (by simp [blockSwap_val, hj]))
  have hπ'_1 (k : ℕ) (hk : k < 2) : π' ⟨2 + k, by omega⟩ = π₀ ⟨k, by omega⟩ := by
    rw [Equiv.Perm.mul_apply]
    exact congrArg π₀ (Fin.ext (by simp [blockSwap_val, show ¬ 2 + k < 2 by omega,
      show 2 + k < 2 + 2 by omega]))
  have hπ'_2 (t : ℕ) (ht : t < m - 2) : π' ⟨4 + t, by omega⟩ = π₀ ⟨4 + t, by omega⟩ := by
    rw [Equiv.Perm.mul_apply]; refine congrArg π₀ (Fin.ext ?_)
    change ((blockSwap 2 2 (m + 2) (by omega)) ⟨4 + t, by omega⟩).1 = 4 + t
    rw [blockSwap_val]; dsimp only; split_ifs <;> omega
  have hh_eq : (fun k : Fin 2 ↦ x (π' ⟨2 + k.1, by omega⟩)) =
      (fun k : Fin 2 ↦ x (π₀ ⟨k.1, by omega⟩)) := funext fun k ↦ congrArg x (hπ'_1 k.1 k.2)
  have hg_eq : (fun j : Fin 2 ↦ x (π' ⟨j.1, by omega⟩)) =
      (fun j : Fin 2 ↦ x (π₀ ⟨2 + j.1, by omega⟩)) := funext fun j ↦ congrArg x (hπ'_0 j.1 j.2)
  have halg_G : twoCaseBSubstG R π' = twoCaseBSubstH R π₀ :=
    MvPolynomial.algHom_ext fun k ↦ by
      rw [twoCaseBSubstG_X R hm2, twoCaseBSubstH_X]
      exact congrArg (lambdaTuple R (m + 2)) (hπ'_1 k.1 (by omega))
  have halg_H : twoCaseBSubstH R π' = twoCaseBSubstG R π₀ :=
    MvPolynomial.algHom_ext fun j ↦ by
      rw [twoCaseBSubstH_X, twoCaseBSubstG_X R hm2]
      exact congrArg (lambdaTuple R (m + 2)) (hπ'_0 j.1 (by omega))
  let sw : Equiv.Perm (Fin m) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hsw_sign : sign sw = -1 := Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by dsimp; omega))
  have halg_F : (substLift R (twoCaseBSubstF R π')).comp (permSubstAlgHom R m sw) =
      twoCaseBSubstF R π₀ := MvPolynomial.algHom_ext fun r ↦ by
    by_cases hr0 : r.1 = 0
    · by_cases hm3 : 3 ≤ m
      · rw [AlgHom.comp_apply, permSubstAlgHom_X]
        have hswr : sw ⟨r.1, by omega⟩ = ⟨1, by omega⟩ := by
          rw [show (⟨r.1, by omega⟩ : Fin m) = ⟨0, by omega⟩ from Fin.ext hr0,
            Equiv.swap_apply_left]
        rw [hswr, lambdaTuple_of_lt R (by omega : (1 : ℕ) < m - 1), substLift_X_some,
          twoCaseBSubstF_X_one R hm3 π' ⟨1, by omega⟩ rfl,
          twoCaseBSubstF_X_zero R hm2 π₀ r hr0]
        exact Finset.sum_congr rfl fun j _ ↦ congrArg (lambdaTuple R (m + 2)) (hπ'_0 j.1 j.2)
      · have hm_eq : m = 2 := by omega
        subst hm_eq
        exact twoCaseBSubstF_swap_two R π' π₀ (fun k ↦ hπ'_1 k.1 k.2) r
    · rw [AlgHom.comp_apply, permSubstAlgHom_X]
      by_cases hr1 : r.1 = 1
      · have hm3 : 3 ≤ m := by have := r.2; omega
        have hswr : sw ⟨r.1, by omega⟩ = ⟨0, by omega⟩ := by
          rw [show (⟨r.1, by omega⟩ : Fin m) = ⟨1, by omega⟩ from Fin.ext hr1,
            Equiv.swap_apply_right]
        rw [hswr, lambdaTuple_of_lt R (by have := r.2; omega : (0 : ℕ) < m - 1), substLift_X_some,
          twoCaseBSubstF_X_zero R hm2 π' ⟨0, by omega⟩ rfl,
          twoCaseBSubstF_X_one R hm3 π₀ r hr1]
        exact Finset.sum_congr rfl fun k _ ↦ congrArg (lambdaTuple R (m + 2)) (hπ'_1 k.1 k.2)
      · have hswr : sw ⟨r.1, by omega⟩ = ⟨r.1, by omega⟩ := Equiv.swap_apply_of_ne_of_ne
          (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
        rw [hswr, lambdaTuple_of_lt R r.2, substLift_X_some,
          twoCaseBSubstF_X_ge R π' ⟨r.1, r.2⟩ hr0 hr1, twoCaseBSubstF_X_ge R π₀ r hr0 hr1]
        exact congrArg (lambdaTuple R (m + 2)) (hπ'_2 (r.1 - 2) (by have := r.2; omega))
  dsimp only [twoCaseBSummand]; rw [hh_eq, hg_eq]
  have hmul_eq : ∀ (a b : MvPolynomial (Fin 1) R ⊗[R] B),
      twoCaseBMul hm2 F π' x b a = -(twoCaseBMul hm2 F π₀ x a b) := by
    intro a b
    induction a using TensorProduct.inductionOn generalizing b with
    | tmul q_g v =>
      induction b using TensorProduct.inductionOn with
      | tmul q_h u =>
        rw [twoCaseBMul_tmul, twoCaseBMul_tmul, halg_G, halg_H, mul_comm]
        have htuple : twoCaseBTuple π' x u v ∘ ⇑sw = twoCaseBTuple π₀ x v u :=
          funext fun r ↦ by
            by_cases hr0 : r.1 = 0
            · have hswa : sw r = ⟨1, by omega⟩ := by
                rw [show r = ⟨0, by omega⟩ from Fin.ext hr0, Equiv.swap_apply_left]
              simp [Function.comp_apply, hswa, twoCaseBTuple, hr0]
            · by_cases hr1 : r.1 = 1
              · have hswa : sw r = ⟨0, by omega⟩ := by
                  rw [show r = ⟨1, by omega⟩ from Fin.ext hr1, Equiv.swap_apply_right]
                simp [Function.comp_apply, hswa, twoCaseBTuple, hr1]
              · have hswa : sw r = r := Equiv.swap_apply_of_ne_of_ne
                  (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
                simp only [Function.comp_apply, hswa, twoCaseBTuple, hr0, hr1, ↓reduceDIte]
                exact congrArg x (hπ'_2 (r.1 - 2) (by omega))
        rw [F.map_perm sw (twoCaseBTuple π' x u v), htuple, hsw_sign, lm_units_smul,
          ← LinearMap.comp_apply (evalSubst R B _), evalSubst_comp, halg_F, Units.neg_smul,
          one_smul, map_neg]
      | add u₁ u₂ h₁ h₂ =>
        rw [map_add, LinearMap.map_add, LinearMap.add_apply, h₁, h₂, neg_add]
    | add w₁ w₂ h₁ h₂ =>
      rw [LinearMap.map_add, map_add, h₁ b, h₂ b, ← neg_add]
      exact congrArg (fun z ↦ -z) (LinearMap.add_apply _ _ _).symm
  exact hmul_eq _ _

end TwoTwoCaseB

/-- Characteristic-free `2`-arity right-associativity `(F ⋄ π) ⋄ π = F ⋄ (π ⋄ π)` for
`F : Cochain R B B m` (`1 ≤ m`) and `π : Cochain R B B 2`, over any commutative ring `R`. -/
theorem nrComp_two_two_right_assoc {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [Module R[X] B] [IsScalarTower R R[X] B] {m : ℕ} (hm : 1 ≤ m)
    (F : Cochain R B B m) (π : Cochain R B B 2) :
    nrComp (nrComp F π) π =
      Cochain.cast (by omega : (m + 2 - 1) + 2 - 1 = m + (2 + 2 - 1) - 1)
        (nrComp F (nrComp π π)) := by
  classical
  rw [Cochain.cast_rfl]
  ext x
  have hLHS : nrComp (nrComp F π) π x =
      (∑ π' ∈ unshuffle3Finset 2 1 (m + 2), sign π' • twoCaseASummand hm F π π' x) +
      (if hm2 : 2 ≤ m then
        ∑ π' ∈ unshuffle3Finset 2 2 (m + 2), sign π' • twoCaseBSummand hm2 F π π' x else 0) := by
    rw [nrComp_def (by omega : 1 ≤ m + 2 - 1) (by omega : 1 ≤ 2)]
    change ∑ σ ∈ unshuffleFinset 2 (m + 2),
        sign σ • nrSummand (by omega : 1 ≤ m + 1) (nrComp F π) π σ x = _
    have hterm (σ : Equiv.Perm (Fin (m + 2))) :
        nrSummand (by omega : 1 ≤ m + 1) (nrComp F π) π σ x =
          ∑ τ ∈ unshuffleFinset 2 (m + 1), sign τ •
            applySubstMulti R (nrInnerSubst R (m + 1) 2 σ) (nrOuterSubst R (m + 1) 2 σ)
              (twoTwoOuterLinear hm F π σ x τ) (π (fun k : Fin 2 ↦ x (σ ⟨k.1, by omega⟩))) := by
      rw [nrSummand_def, twoTwoOuterLinear_nrComp hm F π σ x,
        applySubstMulti_sum_fun R (unshuffleFinset 2 (m + 1))]
      exact Finset.sum_congr rfl fun τ _ ↦ applySubstMulti_zsmul_fun R _ _ _ _ _
    have hsum1 : (∑ σ ∈ unshuffleFinset 2 (m + 2),
          sign σ • nrSummand (by omega : 1 ≤ m + 1) (nrComp F π) π σ x) =
        ∑ σ ∈ unshuffleFinset 2 (m + 2), sign σ •
          ((∑ δ ∈ unshuffleFinset 1 m, sign δ • twoCaseASummand hm F π
              (σ * blockDiagPerm 2 (m + 2) (by omega) 1 δ) x) +
            (if hm2 : 2 ≤ m then ∑ δ ∈ unshuffleFinset 2 m, sign δ •
              twoCaseBSummand hm2 F π (σ * blockDiagPerm 2 (m + 2) (by omega) 1 δ) x else 0)) :=
      Finset.sum_congr rfl fun σ _ ↦ by
        rw [hterm σ, sum_unshuffle_split_two hm]
        congr 1; congr 1
        · exact Finset.sum_congr rfl fun δ _ ↦ by rw [twoCaseA_left_term hm F π σ δ x]
        · by_cases hm2 : 2 ≤ m
          · simp only [hm2, ↓reduceDIte]
            exact Finset.sum_congr rfl fun δ _ ↦ by rw [twoCaseB_left_term hm2 F π σ δ x]
          · simp [hm2]
    rw [hsum1]; simp_rw [smul_add, Finset.sum_add_distrib]
    congr 1
    · have hpullA : ∑ σ ∈ unshuffleFinset 2 (m + 2), sign σ • ∑ δ ∈ unshuffleFinset 1 m,
            sign δ • twoCaseASummand hm F π (σ * blockDiagPerm 2 (m + 2) (by omega) 1 δ) x =
          ∑ σ ∈ unshuffleFinset 2 (m + 2), ∑ δ' ∈ unshuffleFinset 1 (m + 2 - 2),
            (sign σ * sign δ') •
              twoCaseASummand hm F π (σ * blockDiagPerm 2 (m + 2) (by omega) 1 δ') x :=
        Finset.sum_congr rfl fun σ _ ↦ by
          have hs1 := congrArg (fun z : MvPolynomial (Fin (m + 1)) R ⊗[R] B ↦ sign σ • z) <|
            sum_unshuffle_permCongr (q := 1) (by omega : m = m + 2 - 2)
              (fun δ' : Equiv.Perm (Fin (m + 2 - 2)) ↦
                twoCaseASummand hm F π (σ * blockDiagPerm 2 (m + 2) (by omega) 1 δ') x)
          simp only [Finset.smul_sum, smul_smul] at hs1
          rw [← hs1, Finset.smul_sum]
          refine Finset.sum_congr rfl fun δ _ ↦ ?_
          rw [smul_smul]; congr 2
      rw [hpullA]
      exact sum_unshuffle_left (by omega : 2 + 1 ≤ m + 2) (fun π' ↦ twoCaseASummand hm F π π' x)
    · by_cases hm2 : 2 ≤ m
      · simp only [hm2, ↓reduceDIte]
        have hpullB : ∑ σ ∈ unshuffleFinset 2 (m + 2), sign σ • ∑ δ ∈ unshuffleFinset 2 m,
              sign δ • twoCaseBSummand hm2 F π (σ * blockDiagPerm 2 (m + 2) (by omega) 1 δ) x =
            ∑ σ ∈ unshuffleFinset 2 (m + 2), ∑ δ' ∈ unshuffleFinset 2 (m + 2 - 2),
              (sign σ * sign δ') •
                twoCaseBSummand hm2 F π (σ * blockDiagPerm 2 (m + 2) (by omega) 1 δ') x :=
          Finset.sum_congr rfl fun σ _ ↦ by
            have hs1 := congrArg (fun z : MvPolynomial (Fin (m + 1)) R ⊗[R] B ↦ sign σ • z) <|
              sum_unshuffle_permCongr (q := 2) (by omega : m = m + 2 - 2)
                (fun δ' : Equiv.Perm (Fin (m + 2 - 2)) ↦
                  twoCaseBSummand hm2 F π (σ * blockDiagPerm 2 (m + 2) (by omega) 1 δ') x)
            simp only [Finset.smul_sum, smul_smul] at hs1
            rw [← hs1, Finset.smul_sum]
            refine Finset.sum_congr rfl fun δ _ ↦ ?_
            rw [smul_smul]; congr 2
        rw [hpullB]
        exact sum_unshuffle_left (by omega : 2 + 2 ≤ m + 2)
          (fun π' ↦ twoCaseBSummand hm2 F π π' x)
      · simp [hm2]
  have hRHS : nrComp F (nrComp π π) x =
      ∑ π' ∈ unshuffle3Finset 2 1 (m + 2), sign π' • twoCaseASummand hm F π π' x := by
    rw [nrComp_def hm (by omega : 1 ≤ 2 + 2 - 1)]
    change ∑ ρ ∈ unshuffleFinset 3 (m + 2),
        sign ρ • nrSummand hm F (nrComp π π) ρ x = _
    have hinner (ρ : Equiv.Perm (Fin (m + 2))) :
        nrSummand hm F (nrComp π π) ρ x = ∑ τ' ∈ unshuffleFinset 2 3,
          sign τ' • twoCaseASummand hm F π (ρ * blockDiagPerm 3 (m + 2) (by omega) τ' 1) x := by
      rw [nrSummand_def, nrComp_def (by omega : 1 ≤ 2) (by omega : 1 ≤ 2),
        map_sum, Finset.sum_congr rfl fun τ' _ ↦ lm_units_smul _ _ _]
      exact Finset.sum_congr rfl fun τ' _ ↦ by
        congr 1; exact twoCaseA_right_term hm F π ρ τ' x
    simp_rw [hinner, Finset.smul_sum, smul_smul]
    exact sum_unshuffle_right (by omega : 2 + 1 ≤ m + 2) (fun π' ↦ twoCaseASummand hm F π π' x)
  rw [hLHS, hRHS]
  suffices hB : (if hm2 : 2 ≤ m then
      ∑ π' ∈ unshuffle3Finset 2 2 (m + 2), sign π' • twoCaseBSummand hm2 F π π' x else 0) = 0 by
    rw [hB, add_zero]
  by_cases hm2 : 2 ≤ m
  · simp only [hm2, ↓reduceDIte]
    let S := unshuffle3Finset 2 2 (m + 2)
    let S₁ := S.filter (fun π' ↦ (π' ⟨0, by omega⟩).1 < (π' ⟨2, by omega⟩).1)
    let S₂ := S.filter (fun π' ↦ (π' ⟨2, by omega⟩).1 < (π' ⟨0, by omega⟩).1)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun π' _ h1 h2 ↦ by omega
    have hunion : S = S₁ ∪ S₂ := Finset.Subset.antisymm (fun π' hπ' ↦ by
      rcases lt_trichotomy (π' ⟨0, by omega⟩).1 (π' ⟨2, by omega⟩).1 with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hπ', h⟩)
      · have h02 : (⟨0, by omega⟩ : Fin (m + 2)) = ⟨2, by omega⟩ := π'.injective (Fin.ext h)
        have h02' : (0 : ℕ) = 2 := congrArg Fin.val h02; omega
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hπ', h⟩))
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hbs0 : blockSwap 2 2 (m + 2) (by omega) ⟨0, by omega⟩ = ⟨2, by omega⟩ :=
      Fin.ext (by simp [blockSwap_val])
    have hbs2 : blockSwap 2 2 (m + 2) (by omega) ⟨2, by omega⟩ = ⟨0, by omega⟩ :=
      Fin.ext (by simp [blockSwap_val])
    have hpair : ∑ π' ∈ S₂, sign π' • twoCaseBSummand hm2 F π π' x =
        -(∑ π' ∈ S₁, sign π' • twoCaseBSummand hm2 F π π' x) := by
      rw [← Finset.sum_neg_distrib]; symm
      refine Finset.sum_bij (fun π' _ ↦ π' * blockSwap 2 2 (m + 2) (by omega))
        (fun π' hπ' ↦ by
          rw [Finset.mem_filter] at hπ' ⊢
          refine ⟨blockSwap_mul_mem_of_mem (p := 2) (q := 2) (N := m + 2) (by omega) hπ'.1, ?_⟩
          simp only [Equiv.Perm.mul_apply, hbs0, hbs2]; exact hπ'.2)
        (fun _ _ _ _ h ↦ mul_right_cancel h)
        (fun π' hπ' ↦ by
          rw [Finset.mem_filter] at hπ'
          refine ⟨π' * blockSwap 2 2 (m + 2) (by omega), Finset.mem_filter.mpr
            ⟨blockSwap_mul_mem_of_mem (p := 2) (q := 2) (N := m + 2) (by omega) hπ'.1, ?_⟩, ?_⟩
          · simp only [Equiv.Perm.mul_apply, hbs0, hbs2]; exact hπ'.2
          · rw [mul_assoc, blockSwap_mul_inv (p := 2) (q := 2) (N := m + 2) (by omega) (by omega),
              mul_one])
        (fun π' _ ↦ by
          rw [sign_mul, blockSwap_sign, show (-1 : ℤˣ) ^ (2 * 2) = 1 from rfl, mul_one,
            twoCaseBSummand_blockSwap hm2 F π π' x, smul_neg])
    change ∑ π' ∈ S, sign π' • twoCaseBSummand hm2 F π π' x = 0
    rw [hunion, Finset.sum_union hdisj, hpair, add_neg_cancel]
  · simp [hm2]

end TwoTwoAssoc

private lemma square_zero_combine {V : Type*} [AddCommGroup V] (s : ℤˣ) (X1 X2 X3 : V)
    (hX1 : -X1 = s • (X3 - X2)) : X1 - s • X2 + s • X3 = 0 := by
  have h1 : X1 = s • (X2 - X3) := by
    have h' := congrArg Neg.neg hX1
    rw [neg_neg, smul_sub, neg_sub, ← smul_sub] at h'
    exact h'
  rw [h1, smul_sub]
  abel

/-- Characteristic-free square-zero identity `nrBracket π (nrBracket π F) = 0` whenever
`nrComp π π = 0` for a conformal `2`-cochain `π : Cochain R B B 2`, holding over any commutative
ring `R` without assuming `Invertible (2 : R)`. -/
theorem nrBracket_two_self_comp_eq_zero {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [Module R[X] B] [IsScalarTower R R[X] B] {π : Cochain R B B 2} (hπ : nrComp π π = 0)
    {k : ℕ} (F : Cochain R B B k) :
    nrBracket π (nrBracket π F) = 0 := by
  by_cases hk : 1 ≤ k
  · have hA1 := nrComp_assoc_symm (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) hk π π F
    rw [hπ] at hA1
    have h0 : nrComp (0 : Cochain R B B 3) F = 0 := by rw [map_zero, LinearMap.zero_apply]
    rw [h0] at hA1
    have h0' : (0 : Cochain R B B ((2 + 2 - 1) + k - 1)) -
        Cochain.cast (by omega : 2 + (2 + k - 1) - 1 = (2 + 2 - 1) + k - 1)
          (nrComp π (nrComp π F)) =
        -(Cochain.cast (by omega : 2 + (2 + k - 1) - 1 = (2 + 2 - 1) + k - 1)
          (nrComp π (nrComp π F))) := zero_sub _
    rw [h0'] at hA1
    have hX4 : nrComp (nrComp F π) π = 0 := by
      rw [nrComp_two_two_right_assoc hk F π, hπ, map_zero, map_zero]
    set s : ℤˣ := (((2 : ℤ) - 1) * ((k : ℤ) - 1)).negOnePow
    have hs_sum1 : (((2 : ℤ) - 1) * (((2 + k - 1 : ℕ) : ℤ) - 1)).negOnePow = -s := by
      dsimp only [s]
      have h1 : (((2 + k - 1 : ℕ) : ℤ) - 1) = ((k : ℤ) - 1) + 1 := by omega
      rw [show ((2 : ℤ) - 1) = 1 by norm_num, one_mul, one_mul, h1, Int.negOnePow_add,
        Int.negOnePow_one]
      exact Units.ext (by simp)
    have hc1 := congrArg (Cochain.cast (by omega : (2 + 2 - 1) + k - 1 = 2 + (2 + k - 1) - 1)) hA1
    simp only [map_sub, map_neg, cast_units_smul, Cochain.cast_trans, Cochain.cast_rfl] at hc1
    rw [nrBracket_def, nrBracket_def, map_sub, nrComp_units_right, nrComp_cast_right,
      nrComp_sub_left, nrComp_units_left, nrComp_cast_left, hX4, map_zero, smul_zero,
      sub_zero]
    have hs1 : (((2 : ℤ) - 1) * (((k + 2 - 1 : ℕ) : ℤ) - 1)).negOnePow = -s := by
      rw [show k + 2 - 1 = 2 + k - 1 by omega]; exact hs_sum1
    have hc_rhs : nrComp π (nrComp π F) - (((2 : ℤ) - 1) * ((k : ℤ) - 1)).negOnePow •
          Cochain.cast (by omega : 2 + (k + 2 - 1) - 1 = 2 + (2 + k - 1) - 1)
            (nrComp π (nrComp F π)) -
        (((2 : ℤ) - 1) * (((2 + k - 1 : ℕ) : ℤ) - 1)).negOnePow •
          Cochain.cast (by omega : (2 + k - 1) + 2 - 1 = 2 + (2 + k - 1) - 1)
            (nrComp (nrComp π F) π) = 0 := by
      change nrComp π (nrComp π F) - s • Cochain.cast _ (nrComp π (nrComp F π)) -
        (((2 : ℤ) - 1) * (((2 + k - 1 : ℕ) : ℤ) - 1)).negOnePow •
          Cochain.cast _ (nrComp (nrComp π F) π) = 0
      rw [hs_sum1, Units.neg_smul, sub_neg_eq_add]
      exact square_zero_combine s _ _ _ hc1
    convert hc_rhs using 2
  · have hk0 : k = 0 := by omega
    subst hk0
    rw [nrBracket_of_zero_right π F, map_zero]

end LieConformal
