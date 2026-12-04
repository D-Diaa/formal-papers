module

public import PaperLib.KnotTheory.SeifertMatrix.FittingIdeal
public import Mathlib.Data.ENat.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.KnotTheory.SeifertMatrix.SEquivalence

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.KnotTheory.SeifertMatrix.Alexander

/-!
# Minimal Module Generators, Alexander Modules, and `S`-Equivalence Cokernels

Defines `moduleMinGenCount` over arbitrary semirings, `alexanderMinGenCount` on the canonical
`TauCeti.KnotTheory.SeifertAlexanderModule`, and the evaluated Alexander presentation cokernel
`evalAlexCoker`, proving `S`-equivalence invariance of evaluated cokernels and
`alexanderMinGenCount`, as well as the cyclic-perturbation bound `μ(coker M₂) ≤ μ(coker M₁) + 1`
under standard Lean axioms.

## Main definitions

- `PaperLib.KnotTheory.ConcordanceUnknotLegend.moduleMinGenCount`: minimal generator count `μ_R(M)`
  over an arbitrary semiring `R`.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.alexanderMinGenCount` and
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.evalAlexCoker`: Nakanishi index of
  `SeifertAlexanderModule` and evaluated Alexander presentation cokernel.

## Main results

- `PaperLib.KnotTheory.ConcordanceUnknotLegend.coker_eval₂_alexanderMatrix_equiv_of_sEquivalent`
  and `PaperLib.KnotTheory.ConcordanceUnknotLegend.SEquivalent.alexanderMinGenCount_eq`:
  `S`-equivalence invariance of evaluated cokernels and Nakanishi index.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.moduleMinGenCount_coker_le_add_one_of_sub_mem_span`:
  cyclic-perturbation generator-count inequality.

## References

- Y. Nakanishi, *A note on unknotting number*, Math. Sem. Notes Kobe Univ. **9** (1981), 99–108.
- W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer, 1997, Chapter 6.
-/

public section

namespace PaperLib.KnotTheory.ConcordanceUnknotLegend

open Matrix LaurentPolynomial TauCeti TauCeti.KnotTheory
open IntegralSquareMatrix (SEquivalent)
open Submodule (mkQ_surjective mkQ_apply quotEquivOfEq)

/-! ### 1. Minimal Generator Count and Alexander Module Presentation -/

/-- The minimal number of generators `μ_R(M) : ℕ∞` of an `R`-module `M`. -/
noncomputable def moduleMinGenCount (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    ℕ∞ := sInf { k : ℕ∞ | ∃ (n : ℕ) (φ : (Fin n → R) →ₗ[R] M), k = n ∧ Function.Surjective φ }

/-- Defining formula for `moduleMinGenCount`. -/
theorem moduleMinGenCount_def (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    moduleMinGenCount R M = sInf { k : ℕ∞ | ∃ (n : ℕ) (φ : (Fin n → R) →ₗ[R] M),
      k = n ∧ Function.Surjective φ } := (rfl)

/-- If `(Fin n → R)` surjects `R`-linearly onto `M`, then `moduleMinGenCount R M ≤ n`. -/
theorem moduleMinGenCount_le_of_surjective {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {n : ℕ} (φ : (Fin n → R) →ₗ[R] M) (hφ : Function.Surjective φ) :
    moduleMinGenCount R M ≤ n := sInf_le ⟨n, φ, rfl, hφ⟩

/-- If `moduleMinGenCount R M ≤ n`, then `(Fin n → R)` surjects `R`-linearly onto `M`. -/
theorem exists_surjective_of_moduleMinGenCount_le {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {n : ℕ} (h : moduleMinGenCount R M ≤ n) :
    ∃ φ : (Fin n → R) →ₗ[R] M, Function.Surjective φ := by
  let S : Set ℕ := { m : ℕ | ∃ φ : (Fin m → R) →ₗ[R] M, Function.Surjective φ }
  have hne : S.Nonempty := by_contra fun hemp ↦ by
    have hS : { k : ℕ∞ | ∃ (n : ℕ) (φ : (Fin n → R) →ₗ[R] M), k = n ∧ Function.Surjective φ } =
        ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨m, φ, _, hφ⟩ ↦ hemp ⟨m, φ, hφ⟩
    rw [moduleMinGenCount_def, hS, sInf_empty] at h; simp at h
  obtain ⟨φ₀, hφ₀⟩ := Nat.sInf_mem hne
  have hm : sInf S ≤ n := Nat.cast_le.mp <| (le_sInf fun _ hk ↦ by
    obtain ⟨m, φ, rfl, hφ⟩ := hk; exact Nat.cast_le.mpr (Nat.sInf_le ⟨φ, hφ⟩)).trans h
  let res : (Fin n → R) →ₗ[R] (Fin (sInf S) → R) :=
    ⟨⟨fun v i ↦ v (Fin.castLE hm i), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  exact ⟨φ₀.comp res, hφ₀.comp fun v ↦ ⟨fun i ↦ if hi : (i : ℕ) < sInf S then v ⟨i, hi⟩ else 0,
    funext fun j ↦ by simp [res, j.isLt]⟩⟩

/-- Linearly equivalent modules have the same minimal generator count. -/
theorem moduleMinGenCount_eq_of_linearEquiv {R M M' : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid M'] [Module R M] [Module R M'] (e : M ≃ₗ[R] M') :
    moduleMinGenCount R M = moduleMinGenCount R M' := by
  simp only [moduleMinGenCount_def]; congr 1; ext k
  exact ⟨fun ⟨n, φ, h, s⟩ ↦ ⟨n, e.toLinearMap.comp φ, h, e.surjective.comp s⟩,
    fun ⟨n, φ, h, s⟩ ↦ ⟨n, e.symm.toLinearMap.comp φ, h, e.symm.surjective.comp s⟩⟩

/-- Surjective linear maps cannot increase minimal generator count. -/
theorem moduleMinGenCount_le_of_surjective_map {R M M' : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid M'] [Module R M] [Module R M'] (q : M →ₗ[R] M') (hq : Function.Surjective q) :
    moduleMinGenCount R M' ≤ moduleMinGenCount R M :=
  le_sInf fun _ ⟨_, φ, hkn, hφ⟩ ↦ hkn ▸ moduleMinGenCount_le_of_surjective (q.comp φ) (hq.comp hφ)

/-- A trivial (subsingleton) module has minimal generator count `0`. -/
@[simp] theorem moduleMinGenCount_of_subsingleton {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Subsingleton M] : moduleMinGenCount R M = 0 :=
  le_antisymm (moduleMinGenCount_le_of_surjective (0 : (Fin 0 → R) →ₗ[R] M)
    fun _ ↦ ⟨0, Subsingleton.elim _ _⟩) bot_le

/-- Minimal number of generators of `SeifertAlexanderModule V` over `ℤ[T;T⁻¹]`. -/
noncomputable def alexanderMinGenCount {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) : ℕ∞ :=
  moduleMinGenCount ℤ[T;T⁻¹] (SeifertAlexanderModule V)

/-- Defining formula for `alexanderMinGenCount`. -/
theorem alexanderMinGenCount_def {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) :
    alexanderMinGenCount V = moduleMinGenCount ℤ[T;T⁻¹] (SeifertAlexanderModule V) := (rfl)

/-- The `S`-module cokernel of `(alexanderMatrix X.2).map (eval₂ f t)` at unit `t : Sˣ`. -/
abbrev evalAlexCoker (S : Type*) [CommRing S] (f : ℤ →+* S) (t : Sˣ)
    (X : IntegralSquareMatrix) : Type _ :=
  (Fin X.1 → S) ⧸ LinearMap.range ((alexanderMatrix X.2).map (eval₂ f t)).mulVecLin

private noncomputable def coker_submatrix_equiv {S ι κ : Type*} [CommRing S] [Fintype ι]
    [Fintype κ] (M : Matrix ι ι S) (e : κ ≃ ι) : ((ι → S) ⧸ LinearMap.range M.mulVecLin) ≃ₗ[S]
      ((κ → S) ⧸ LinearMap.range (M.submatrix e e).mulVecLin) := by
  let eqv : (ι → S) ≃ₗ[S] (κ → S) := {
    toFun := (· ∘ e), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    invFun := (· ∘ e.symm), left_inv := fun _ ↦ funext fun _ ↦ by simp,
    right_inv := fun _ ↦ funext fun _ ↦ by simp }
  refine Submodule.Quotient.equiv _ _ eqv (Submodule.ext fun y ↦ ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨eqv x, funext fun k ↦ by
      simpa [mulVec, dotProduct, eqv] using e.sum_comp fun j ↦ M (e k) j * x j⟩
  · rintro ⟨x, rfl⟩; exact ⟨M *ᵥ eqv.symm x, ⟨eqv.symm x, rfl⟩, funext fun k ↦ by
      simpa [mulVec, dotProduct, eqv] using (e.sum_comp fun j ↦ M (e k) j * x (e.symm j)).symm⟩

private def enlargeBlockMat {S : Type*} [CommRing S] {n : ℕ} (M : Matrix (Fin n) (Fin n) S)
    (v : Fin n → S) (c₁ c₂ : Sˣ) : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) S :=
  fromBlocks M (of fun i (j : Fin 2) ↦ if j = 0 then (c₁ : S) * v i else 0)
    (of fun (i : Fin 2) j ↦ if i = 0 then (c₂ : S) * v j else 0) !![0, (c₁ : S); (c₂ : S), 0]

private noncomputable def coker_fromBlocks_enlarge_equiv {S : Type*} [CommRing S] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) S) (v : Fin n → S) (c₁ c₂ : Sˣ) :
    ((Fin n ⊕ Fin 2 → S) ⧸ LinearMap.range (enlargeBlockMat M v c₁ c₂).mulVecLin) ≃ₗ[S]
      ((Fin n → S) ⧸ LinearMap.range M.mulVecLin) := by
  let N := enlargeBlockMat M v c₁ c₂
  have hNl : ∀ x y i, (N *ᵥ Sum.elim x y) (Sum.inl i) = (M *ᵥ x) i + (c₁ : S) * v i * y 0 :=
    fun _ _ _ ↦ by simp [N, enlargeBlockMat, mulVec, dotProduct]
  have hNr0 : ∀ x y, (N *ᵥ Sum.elim x y) (Sum.inr 0) = (c₂ : S) * (∑ j, v j * x j) +
      (c₁ : S) * y 1 := fun _ _ ↦ by
    simp [N, enlargeBlockMat, mulVec, dotProduct, Fin.sum_univ_two, Finset.mul_sum, mul_assoc]
  have hNr1 : ∀ x y, (N *ᵥ Sum.elim x y) (Sum.inr 1) = (c₂ : S) * y 0 := fun _ _ ↦ by
    simp [N, enlargeBlockMat, mulVec, dotProduct, Fin.sum_univ_two]
  let ψ : (Fin n ⊕ Fin 2 → S) →ₗ[S] (Fin n → S) := ⟨⟨fun z i ↦ z (Sum.inl i) - ((c₁ * c₂⁻¹ :
    Sˣ) : S) * v i * z (Sum.inr 1), fun _ _ ↦ by ext; simp; ring⟩, fun _ _ ↦ by ext; simp; ring⟩
  let q := (LinearMap.range M.mulVecLin).mkQ.comp ψ
  suffices hker : LinearMap.ker q = LinearMap.range N.mulVecLin from (quotEquivOfEq _ _ hker
    ).symm.trans (q.quotKerEquivOfSurjective fun y ↦ let ⟨x, hx⟩ := mkQ_surjective _ y
      ⟨Sum.elim x 0, by simp [q, ψ, hx]⟩)
  ext z; simp only [LinearMap.mem_ker, LinearMap.comp_apply, mkQ_apply,
    Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, q]; refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩; let y : Fin 2 → S := ![((c₂⁻¹ : Sˣ) : S) * z (Sum.inr 1), ((c₁⁻¹ : Sˣ) : S) *
      (z (Sum.inr 0) - (c₂ : S) * ∑ j, v j * x j)]
    exact ⟨Sum.elim x y, funext fun a ↦ Sum.casesOn a (fun i ↦ by
      change (N *ᵥ Sum.elim x y) (Sum.inl i) = _
      rw [hNl, show (M *ᵥ x) i = ψ z i from congrFun hx i]; simp [y, ψ, Units.val_mul]; ring)
      fun j ↦ by fin_cases j <;> [exact (hNr0 x y).trans (by simp [y]);
        exact (hNr1 x y).trans (by simp [y])]⟩
  · rintro ⟨w, rfl⟩; refine ⟨w ∘ Sum.inl, funext fun i ↦ ?_⟩
    have hw := congrArg (N *ᵥ ·) (show w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) from funext
      fun a ↦ by rcases a with _ | _ <;> rfl)
    have hc2 : ((c₂⁻¹ : Sˣ) : S) * (c₂ : S) = 1 := by exact_mod_cast c₂.inv_mul
    change (M *ᵥ (w ∘ Sum.inl)) i = (N *ᵥ w) (Sum.inl i) - ((c₁ * c₂⁻¹ : Sˣ) : S) * v i *
      (N *ᵥ w) (Sum.inr 1); rw [hw, hNl, hNr1]
    simp only [Units.val_mul]
    rw [show (c₁ : S) * ((c₂⁻¹ : Sˣ) : S) * v i * ((c₂ : S) * (w ∘ Sum.inr) 0) =
      (c₁ : S) * v i * (w ∘ Sum.inr) 0 * (((c₂⁻¹ : Sˣ) : S) * (c₂ : S)) by ring, hc2, mul_one]
    ring

private lemma coker_enlarge_aux {S : Type*} [CommRing S] (f : ℤ →+* S) (t : Sˣ) {n : ℕ}
    (V : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → S) (c₁ c₂ : Sˣ) (W₁ : Matrix (Fin n ⊕ Fin 2)
      (Fin n ⊕ Fin 2) ℤ) (W₂ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)
    (hfin : W₁.submatrix finSumFinEquiv.symm finSumFinEquiv.symm = W₂) (heq : (alexanderMatrix
      W₁).map (eval₂ f t) = enlargeBlockMat ((alexanderMatrix V).map (eval₂ f t)) v c₁ c₂) :
    Nonempty (evalAlexCoker S f t ⟨n, V⟩ ≃ₗ[S] evalAlexCoker S f t ⟨n + 2, W₂⟩) :=
  ⟨((coker_fromBlocks_enlarge_equiv ((alexanderMatrix V).map (eval₂ f t)) v c₁ c₂).symm.trans
    (quotEquivOfEq _ _ (congrArg (fun M : Matrix _ _ S ↦ LinearMap.range M.mulVecLin)
      heq.symm))).trans ((coker_submatrix_equiv _ finSumFinEquiv.symm).trans (quotEquivOfEq _ _
    (congrArg (fun M : Matrix _ _ S ↦ LinearMap.range M.mulVecLin) (by rw [submatrix_map,
      ← alexanderMatrix_submatrix, hfin]))))⟩

private lemma coker_eval₂_alexanderMatrix_equiv_of_isMove {S : Type*} [CommRing S] (f : ℤ →+* S)
    (t : Sˣ) {X Y : IntegralSquareMatrix} (h : IntegralSquareMatrix.IsMove X Y) :
    Nonempty (evalAlexCoker S f t X ≃ₗ[S] evalAlexCoker S f t Y) := by
  cases h with
  | @congr n V P hP =>
    let M₁ := (alexanderMatrix V).map (eval₂ f t); let P' := P.map f
    let M₂ := (alexanderMatrix (P * V * Pᵀ)).map (eval₂ f t)
    have hM₂ : M₂ = P' * M₁ * P'ᵀ := by simp only [M₂, M₁, map_eval₂_alexanderMatrix,
      Matrix.map_mul, show Pᵀ.map f = P'ᵀ by ext; simp [P'], Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, P']
    obtain ⟨d, hd⟩ := show IsUnit P'.det from (RingHom.map_det f P).symm ▸ hP.map f
    let Q := ((d⁻¹ : Sˣ) : S) • P'.adjugate
    have hPQ : P' * Q = 1 := by rw [Matrix.mul_smul, mul_adjugate, ← hd, smul_smul]; simp
    have hQP : Q * P' = 1 := by rw [Matrix.smul_mul, adjugate_mul, ← hd, smul_smul]; simp
    let e₁ : (Fin n → S) ≃ₗ[S] (Fin n → S) := {
      toFun := (P' *ᵥ ·), map_add' := fun _ _ ↦ mulVec_add _ _ _,
      map_smul' := fun _ _ ↦ mulVec_smul _ _ _, invFun := (Q *ᵥ ·),
      left_inv := fun _ ↦ by simp [mulVec_mulVec, hQP],
      right_inv := fun _ ↦ by simp [mulVec_mulVec, hPQ] }
    refine ⟨Submodule.Quotient.equiv _ _ e₁ (Submodule.ext fun y ↦ ⟨?_, ?_⟩)⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; refine ⟨Qᵀ *ᵥ x, ?_⟩
      change M₂ *ᵥ (Qᵀ *ᵥ x) = P' *ᵥ (M₁ *ᵥ x)
      rw [hM₂, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_mul, hQP]; simp
    · rintro ⟨x, hx⟩; refine ⟨M₁ *ᵥ (P'ᵀ *ᵥ x), ⟨P'ᵀ *ᵥ x, rfl⟩, ?_⟩
      change P' *ᵥ (M₁ *ᵥ (P'ᵀ *ᵥ x)) = y; rw [mulVec_mulVec, mulVec_mulVec, ← hM₂]; exact hx
  | @enlargeColumn n V ξ =>
    refine coker_enlarge_aux f t V (fun i ↦ f (ξ i)) t (-1) _ (enlargeColumnFin V ξ)
      (enlargeColumnFin_def _ _).symm <| by ext (i | i) (j | j) <;>
        [(simp [enlargeBlockMat]; ring); (fin_cases j <;> (simp [enlargeBlockMat]; try ring));
         (fin_cases i <;> simp [enlargeBlockMat]);
         (fin_cases i <;> fin_cases j <;> simp [enlargeBlockMat])]
  | @enlargeRow n V η =>
    refine coker_enlarge_aux f t V (fun i ↦ f (η i)) (-1) t _ (enlargeRowFin V η)
      (enlargeRowFin_def _ _).symm <| by ext (i | i) (j | j) <;>
        [(simp [enlargeBlockMat]; ring); (fin_cases j <;> simp [enlargeBlockMat]);
         (fin_cases i <;> (simp [enlargeBlockMat]; try ring));
         (fin_cases i <;> fin_cases j <;> simp [enlargeBlockMat])]

/-- `S`-equivalence invariance of the evaluated Alexander module cokernel `evalAlexCoker S f t`. -/
theorem coker_eval₂_alexanderMatrix_equiv_of_sEquivalent {S : Type*} [CommRing S]
    (f : ℤ →+* S) (t : Sˣ) {X Y : IntegralSquareMatrix} (h : SEquivalent X Y) :
    Nonempty (evalAlexCoker S f t X ≃ₗ[S] evalAlexCoker S f t Y) :=
  SEquivalent.induction (motive := fun A B ↦ Nonempty (evalAlexCoker S f t A ≃ₗ[S]
      evalAlexCoker S f t B)) (coker_eval₂_alexanderMatrix_equiv_of_isMove f t)
    (fun _ ↦ ⟨.refl _ _⟩) (fun _ ⟨e⟩ ↦ ⟨e.symm⟩) (fun _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩) h

/-- S-equivalent Seifert matrices have equal Alexander minimal generator counts. -/
theorem SEquivalent.alexanderMinGenCount_eq {X Y : IntegralSquareMatrix} (h : SEquivalent X Y) :
    alexanderMinGenCount X.2 = alexanderMinGenCount Y.2 :=
  let ⟨e⟩ := h.nonempty_seifertAlexanderModule_linearEquiv
  moduleMinGenCount_eq_of_linearEquiv e

/-- When `M₂ - M₁` has column vectors in the cyclic span of `w₀`, `μ(coker M₂) ≤ μ(coker M₁) + 1`.
-/
theorem moduleMinGenCount_coker_le_add_one_of_sub_mem_span {R ι : Type*} [CommRing R]
    [Fintype ι] (M₁ M₂ : Matrix ι ι R) (w₀ : ι → R)
    (hdiff : ∀ x, M₂ *ᵥ x - M₁ *ᵥ x ∈ Submodule.span R {w₀}) :
    moduleMinGenCount R ((ι → R) ⧸ LinearMap.range M₂.mulVecLin) ≤
      moduleMinGenCount R ((ι → R) ⧸ LinearMap.range M₁.mulVecLin) + 1 := by
  by_cases htop : moduleMinGenCount R ((ι → R) ⧸ LinearMap.range M₁.mulVecLin) = ⊤; · simp [htop]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  obtain ⟨φ, hφ⟩ := exists_surjective_of_moduleMinGenCount_le (le_of_eq hn.symm)
  let R₁ := LinearMap.range M₁.mulVecLin; let R₂ := LinearMap.range M₂.mulVecLin
  let W := Submodule.span R {w₀}; have hsup : R₁ ⊔ W = R₂ ⊔ W := by
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rintro _ ⟨x, rfl⟩
    · rw [mulVecLin_apply, show M₁ *ᵥ x = M₂ *ᵥ x - (M₂ *ᵥ x - M₁ *ᵥ x) by abel]
      exact (R₂ ⊔ W).sub_mem (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right (hdiff x))
    · rw [mulVecLin_apply, show M₂ *ᵥ x = M₁ *ᵥ x + (M₂ *ᵥ x - M₁ *ᵥ x) by abel]
      exact (R₁ ⊔ W).add_mem (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right (hdiff x))
  choose y hy using fun j : Fin n ↦ mkQ_surjective _ (φ (Pi.single j 1))
  let Φ : (Fin (n + 1) → R) →ₗ[R] ((ι → R) ⧸ R₂) := {
    toFun := fun v ↦ (∑ j : Fin n, v j.castSucc • R₂.mkQ (y j)) + v (Fin.last n) • R₂.mkQ w₀
    map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
    map_smul' := fun _ _ ↦ by simp [smul_eq_mul, mul_smul, Finset.smul_sum, smul_add] }
  refine (moduleMinGenCount_le_of_surjective Φ fun z ↦ ?_).trans_eq (by rw [← hn]; norm_cast)
  obtain ⟨z₀, rfl⟩ := mkQ_surjective _ z; obtain ⟨u, hu⟩ := hφ (R₁.mkQ z₀)
  have hu' : R₁.mkQ (∑ j : Fin n, u j • y j) = R₁.mkQ z₀ := by
    have hφu : R₁.mkQ z₀ = ∑ j : Fin n, u j • φ (Pi.single j 1) := by
      rw [← hu]; conv_lhs => rw [show u = ∑ j : Fin n, u j • Pi.single j (1 : R) by
        ext; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; simp_rw [map_smul]
    rw [map_sum, hφu]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; exact congrArg _ (hy j)
  have hz : z₀ - ∑ j : Fin n, u j • y j ∈ R₂ ⊔ W := hsup ▸ Submodule.mem_sup_left
    ((Submodule.Quotient.mk_eq_zero _).mp <| by rw [← mkQ_apply R₁, map_sub, hu', sub_self])
  rcases Submodule.mem_sup.mp hz with ⟨v₂, hv₂, _, hw, hsum⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw; refine ⟨Fin.snoc u c, ?_⟩
  rw [eq_add_of_sub_eq' hsum.symm]; simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk,
    Fin.snoc_castSucc, Fin.snoc_last, map_add, map_sum, map_smul, mkQ_apply,
    (Submodule.Quotient.mk_eq_zero _).mpr hv₂, zero_add]

/-- The cokernel of any `0 × 0` matrix is subsingleton. -/
theorem coker_fin_zero_subsingleton {R : Type*} [CommRing R] (M : Matrix (Fin 0) (Fin 0) R) :
    Subsingleton ((Fin 0 → R) ⧸ LinearMap.range M.mulVecLin) := ⟨fun a b ↦ by
  obtain ⟨va, rfl⟩ := mkQ_surjective _ a; obtain ⟨vb, rfl⟩ := mkQ_surjective _ b
  rw [show va = vb from funext fun i ↦ Fin.elim0 i]⟩

end PaperLib.KnotTheory.ConcordanceUnknotLegend
