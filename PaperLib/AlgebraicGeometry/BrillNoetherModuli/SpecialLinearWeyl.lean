module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Weyl Complete Reductivity for Products of Special Linear Lie Algebras

This file develops the Lie-algebraic core needed for linear reductivity of products of general
linear groups in characteristic `0`:

* `proj_mem_of_diag_invariant`: Lagrange spectral projection onto eigenspaces of a diagonal matrix.
* `IsIntDiag`: integer-diagonalizable linear endomorphisms, closed under invariant subspaces,
  quotients, and `Hom` spaces, with nonvanishing trace of squares for nonzero operators in
  characteristic `0`.
* `slSub`, `slBracket`, `diagDiffSl`: the traceless matrix Lie algebra `\mathfrak{sl}_n(F)` and
  its simplicity in characteristic `0` for `n ≥ 2`.
* `exists_lie_compl`: Weyl's complete reducibility theorem via the Casimir operator for finite
  products `\prod_{k : \mathrm{Fin}\, m} \mathfrak{sl}_{d_k}(F)` acting on finite-dimensional
  vector spaces with integer-diagonalizable Cartan elements.

## Main declarations

In `TauCeti.AlgebraicGeometry.KempfFlag`:

* `proj_mem_of_diag_invariant`, `IsIntDiag`, `isIntDiag_of_diag`
* `slSub`, `mem_slSub`, `single_mem_slSub`, `diagDiff_mem_slSub`, `bracket_mem_slSub`,
  `slBracket`, `slBracket_val`, `diagDiffSl`, `diagDiffSl_val`, `slSub_eq_span_single`,
  `slSub_eq_bot_of_le_one`
* `exists_lie_compl`
* Non-vacuity and separation witnesses: `isIntDiag_id_rat_two`, `not_isIntDiag_half_id_rat_two`,
  `diagDiffSl_rat_two_ne_zero`, `not_one_mem_slSub_rat_two`
-/

namespace TauCeti.AlgebraicGeometry.KempfFlag

open scoped Matrix

universe u

public section

private lemma lm_comp_sum {F : Type*} [Field F] {A B C : Type*} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] [AddCommGroup C] [Module F C] {ι : Type*} (S : Finset ι)
    (g : B →ₗ[F] C) (f : ι → A →ₗ[F] B) :
    g ∘ₗ (∑ i ∈ S, f i) = ∑ i ∈ S, g ∘ₗ f i := by
  ext x; simp [LinearMap.sum_apply, map_sum]

private lemma lm_sum_comp {F : Type*} [Field F] {A B C : Type*} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] [AddCommGroup C] [Module F C] {ι : Type*} (S : Finset ι)
    (f : ι → B →ₗ[F] C) (g : A →ₗ[F] B) :
    (∑ i ∈ S, f i) ∘ₗ g = ∑ i ∈ S, f i ∘ₗ g := by
  ext x; simp [LinearMap.sum_apply]

/-! ### Diagonal Projections and Integer-Diagonalizable Operators -/

/-- If a subspace `W ≤ (Fin N → F)` is invariant under `Matrix.diagonal f`, then for every
`c : F` the coordinate projection of any `w ∈ W` onto `{i | f i = c}` lies in `W`. -/
lemma proj_mem_of_diag_invariant {F : Type*} [Field F] [DecidableEq F] {N : ℕ} (f : Fin N → F)
    (W : Submodule F (Fin N → F)) (hW : ∀ w ∈ W, Matrix.diagonal f *ᵥ w ∈ W)
    (c : F) {w : Fin N → F} (hw : w ∈ W) :
    (fun i ↦ if f i = c then w i else 0) ∈ W := by
  let S : Finset F := (Finset.univ.image f).erase c
  have hprod_mem : ∀ T : Finset F, (fun i ↦ (∏ b ∈ T, (f i - b)) * w i) ∈ W := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using hw
    | insert b T hb ih =>
      have heq : (fun i ↦ (∏ x ∈ insert b T, (f i - x)) * w i) =
          Matrix.diagonal f *ᵥ (fun i ↦ (∏ x ∈ T, (f i - x)) * w i) -
            b • (fun i ↦ (∏ x ∈ T, (f i - x)) * w i) := by
        ext i; simp only [Finset.prod_insert hb, Pi.sub_apply, Matrix.mulVec_diagonal,
          Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]; exact W.sub_mem (hW _ ih) (W.smul_mem b ih)
  let P : F := ∏ b ∈ S, (c - b)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b hb ↦
    sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm
  have hsmul : P⁻¹ • (fun i ↦ (∏ b ∈ S, (f i - b)) * w i) =
      (fun i ↦ if f i = c then w i else 0) := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hfi : f i = c
    · simp only [hfi, ↓reduceIte]
      change P⁻¹ * (P * w i) = w i
      rw [← mul_assoc, inv_mul_cancel₀ hP, one_mul]
    · simp only [hfi, ↓reduceIte]
      have hmem : f i ∈ S := Finset.mem_erase.mpr
        ⟨hfi, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      rw [Finset.prod_eq_zero hmem (sub_self (f i)), zero_mul, mul_zero]
  rw [← hsmul]; exact W.smul_mem P⁻¹ (hprod_mem S)

private lemma aeval_apply_of_eigenvector {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] (T : Module.End F V) {v : V} {a : F} (hv : T v = a • v) (p : Polynomial F) :
    Polynomial.aeval T p v = Polynomial.eval a p • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq, add_smul]
  | monomial n c =>
    have hpow : ∀ k : ℕ, (T ^ k) v = a ^ k • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_apply_eq_comp, hv, map_smul, ih, smul_smul, pow_succ']
    simp [Polynomial.aeval_monomial, hpow, smul_smul, mul_comm]

private lemma aeval_mem_of_invariant {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] (T : Module.End F V) (U : Submodule F V) (hU : ∀ u ∈ U, T u ∈ U)
    (p : Polynomial F) {u : V} (hu : u ∈ U) : Polynomial.aeval T p u ∈ U := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [map_add] using U.add_mem hp hq
  | monomial n c =>
    have hpow : ∀ k : ℕ, (T ^ k) u ∈ U := fun k ↦ by
      induction k with
      | zero => simpa using hu
      | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hU _ ih
    simpa [Polynomial.aeval_monomial] using U.smul_mem c (hpow n)

private noncomputable def lagPoly (F : Type*) [Field F] (S : Finset ℤ) (z₀ : ℤ) :
    Polynomial F :=
  Polynomial.C (∏ z ∈ S.erase z₀, ((z₀ : F) - (z : F))⁻¹) *
    ∏ z ∈ S.erase z₀, (Polynomial.X - Polynomial.C (z : F))

private lemma eval_lagPoly {F : Type*} [Field F] [CharZero F] {S : Finset ℤ} {z₀ z : ℤ}
    (hz : z ∈ S) : Polynomial.eval (z : F) (lagPoly F S z₀) = if z = z₀ then 1 else 0 := by
  simp only [lagPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X]
  by_cases h : z = z₀
  · subst h; simp only [↓reduceIte, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun w hw ↦ inv_mul_cancel₀ ?_
    exact sub_ne_zero.mpr fun heq ↦ (Finset.ne_of_mem_erase hw).symm (Int.cast_injective heq)
  · simp only [h, ↓reduceIte]
    have h0 : ∏ x ∈ S.erase z₀, ((z : F) - (x : F)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, hz⟩) (sub_self (z : F))
    rw [h0, mul_zero]

/-- A linear endomorphism `T` is integer-diagonalizable if there is a finite set `S : Finset ℤ`
such that every vector decomposes as a sum of `T`-eigenvectors with eigenvalues in `S`. -/
@[expose] def IsIntDiag {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) : Prop :=
  ∃ S : Finset ℤ, ∀ v : V, ∃ c : ℤ → V,
    (∀ z ∈ S, T (c z) = (z : F) • c z) ∧ v = ∑ z ∈ S, c z

/-- A diagonal matrix with integer entries acts as an integer-diagonalizable endomorphism. -/
lemma isIntDiag_of_diag {F : Type*} [Field F] {N : ℕ} (f : Fin N → ℤ) :
    IsIntDiag (Matrix.diagonal (fun i ↦ (f i : F))).mulVecLin := by
  classical
  refine ⟨Finset.univ.image f, fun v ↦ ⟨fun z i ↦ if f i = z then v i else 0, ?_, ?_⟩⟩
  · intro z _; ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Pi.smul_apply,
      smul_eq_mul]; split_ifs with h <;> simp [h]
  · ext i; simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (f i)]
    · simp
    · intro z _ hz; simp [hz.symm]
    · intro h; exact absurd (Finset.mem_image_of_mem f (Finset.mem_univ i)) h

private lemma isIntDiag_aeval_lagPoly {F : Type*} [Field F] [CharZero F] {V : Type*}
    [AddCommGroup V] [Module F V] {T : Module.End F V} {S : Finset ℤ} {v : V} {c : ℤ → V}
    (hc : ∀ z ∈ S, T (c z) = (z : F) • c z) (hv : v = ∑ z ∈ S, c z)
    {z₀ : ℤ} (hz₀ : z₀ ∈ S) :
    Polynomial.aeval T (lagPoly F S z₀) v = c z₀ := by
  rw [hv, map_sum]
  have hterm : ∀ z ∈ S, Polynomial.aeval T (lagPoly F S z₀) (c z) =
      if z = z₀ then c z else 0 := by
    intro z hz
    rw [aeval_apply_of_eigenvector T (hc z hz), eval_lagPoly hz]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S z₀ c]
  simp [hz₀]

private lemma isIntDiag_restrict {F : Type*} [Field F] [CharZero F] {V : Type*} [AddCommGroup V]
    [Module F V] {T : Module.End F V} (hT : IsIntDiag T) {U : Submodule F V}
    (hU : ∀ u ∈ U, T u ∈ U) : IsIntDiag (T.restrict hU) := by
  obtain ⟨S, hS⟩ := hT
  refine ⟨S, fun u ↦ ?_⟩
  obtain ⟨c, hc, hu⟩ := hS u.1
  have hcU : ∀ z ∈ S, c z ∈ U := fun z hz ↦ by
    rw [← isIntDiag_aeval_lagPoly hc hu hz]
    exact aeval_mem_of_invariant T U hU _ u.2
  refine ⟨fun z ↦ if hz : z ∈ S then ⟨c z, hcU z hz⟩ else 0, ?_, ?_⟩
  · intro z hz; simp only [hz, ↓reduceDIte]; apply Subtype.ext; exact hc z hz
  · apply Subtype.ext; rw [Submodule.coe_sum, hu]
    refine Finset.sum_congr rfl fun z hz ↦ by simp [hz]

private lemma isIntDiag_quotient {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] {T : Module.End F V} (hT : IsIntDiag T) {N : Submodule F V}
    (hN : N ≤ N.comap T) : IsIntDiag (N.mapQ N T hN) := by
  obtain ⟨S, hS⟩ := hT
  refine ⟨S, fun x ↦ ?_⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective N x
  obtain ⟨c, hc, hv⟩ := hS v
  refine ⟨fun z ↦ N.mkQ (c z), ?_, ?_⟩
  · intro z hz; change N.mkQ (T (c z)) = _; rw [hc z hz, map_smul]
  · change N.mkQ v = _; rw [hv, map_sum]

private def homEnd {F : Type*} [Field F] {W₁ W₀ : Type*} [AddCommGroup W₁] [Module F W₁]
    [AddCommGroup W₀] [Module F W₀] (T₁ : Module.End F W₁) (T₀ : Module.End F W₀) :
    Module.End F (W₁ →ₗ[F] W₀) where
  toFun φ := T₀ ∘ₗ φ - φ ∘ₗ T₁
  map_add' φ ψ := by ext x; simp; abel
  map_smul' r φ := by ext x; simp [smul_sub]

private lemma isIntDiag_hom {F : Type*} [Field F] [CharZero F] {W₁ W₀ : Type*}
    [AddCommGroup W₁] [Module F W₁] [AddCommGroup W₀] [Module F W₀]
    {T₁ : Module.End F W₁} {T₀ : Module.End F W₀}
    (hT₁ : IsIntDiag T₁) (hT₀ : IsIntDiag T₀) : IsIntDiag (homEnd T₁ T₀) := by
  classical
  obtain ⟨S₁, hS₁⟩ := hT₁
  obtain ⟨S₀, hS₀⟩ := hT₀
  let P : ℤ → Module.End F W₁ := fun b ↦ Polynomial.aeval T₁ (lagPoly F S₁ b)
  let Q : ℤ → Module.End F W₀ := fun a ↦ Polynomial.aeval T₀ (lagPoly F S₀ a)
  have hsumP : ∑ b ∈ S₁, P b = LinearMap.id := by
    ext x; obtain ⟨c, hc, hx⟩ := hS₁ x
    rw [LinearMap.sum_apply, LinearMap.id_apply,
      Finset.sum_congr rfl fun b hb ↦ isIntDiag_aeval_lagPoly hc hx hb, ← hx]
  have hsumQ : ∑ a ∈ S₀, Q a = LinearMap.id := by
    ext x; obtain ⟨c, hc, hx⟩ := hS₀ x
    rw [LinearMap.sum_apply, LinearMap.id_apply,
      Finset.sum_congr rfl fun a ha ↦ isIntDiag_aeval_lagPoly hc hx ha, ← hx]
  have hT₀Q : ∀ a ∈ S₀, T₀ ∘ₗ Q a = (a : F) • Q a := fun a ha ↦ by
    ext x; obtain ⟨c, hc, hx⟩ := hS₀ x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Q]
    rw [isIntDiag_aeval_lagPoly hc hx ha, hc a ha]
  have hPT₁ : ∀ b ∈ S₁, P b ∘ₗ T₁ = (b : F) • P b := fun b hb ↦ by
    ext x; obtain ⟨c, hc, hx⟩ := hS₁ x
    have hcomm : P b (T₁ x) = T₁ (P b x) := by
      have hm1 := map_mul (Polynomial.aeval T₁) (lagPoly F S₁ b) Polynomial.X
      have hm2 := map_mul (Polynomial.aeval T₁) Polynomial.X (lagPoly F S₁ b)
      rw [mul_comm] at hm2
      rw [Polynomial.aeval_X] at hm1 hm2
      exact LinearMap.congr_fun (hm1.symm.trans hm2) x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply]
    rw [hcomm, isIntDiag_aeval_lagPoly hc hx hb, hc b hb]
  refine ⟨(S₀ ×ˢ S₁).image (fun p ↦ p.1 - p.2), fun φ ↦ ?_⟩
  let c : ℤ → (W₁ →ₗ[F] W₀) := fun z ↦
    ∑ p ∈ (S₀ ×ˢ S₁).filter (fun p ↦ p.1 - p.2 = z), Q p.1 ∘ₗ φ ∘ₗ P p.2
  refine ⟨c, ?_, ?_⟩
  · intro z _
    change T₀ ∘ₗ c z - c z ∘ₗ T₁ = (z : F) • c z
    simp only [c, lm_comp_sum, lm_sum_comp, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpS : p ∈ S₀ ×ˢ S₁ := (Finset.mem_filter.mp hp).1
    have hpz : p.1 - p.2 = z := (Finset.mem_filter.mp hp).2
    have h1 : T₀ ∘ₗ (Q p.1 ∘ₗ φ ∘ₗ P p.2) =
        (p.1 : F) • (Q p.1 ∘ₗ φ ∘ₗ P p.2) := by
      rw [← LinearMap.comp_assoc, hT₀Q p.1 (Finset.mem_product.mp hpS).1, LinearMap.smul_comp]
    have h2 : (Q p.1 ∘ₗ φ ∘ₗ P p.2) ∘ₗ T₁ =
        (p.2 : F) • (Q p.1 ∘ₗ φ ∘ₗ P p.2) := by
      rw [LinearMap.comp_assoc, LinearMap.comp_assoc, hPT₁ p.2 (Finset.mem_product.mp hpS).2,
        LinearMap.comp_smul, LinearMap.comp_smul]
    rw [h1, h2, ← sub_smul, ← Int.cast_sub, hpz]
  · have hfib : ∑ z ∈ (S₀ ×ˢ S₁).image (fun p ↦ p.1 - p.2), c z =
        ∑ p ∈ S₀ ×ˢ S₁, Q p.1 ∘ₗ φ ∘ₗ P p.2 :=
      Finset.sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ ↦ p.1 - p.2)
        (fun p hp ↦ Finset.mem_image_of_mem _ hp) (fun p ↦ Q p.1 ∘ₗ φ ∘ₗ P p.2)
    rw [hfib, Finset.sum_product]
    have hfac :
        ∑ a ∈ S₀, ∑ b ∈ S₁, Q a ∘ₗ φ ∘ₗ P b =
          (∑ a ∈ S₀, Q a) ∘ₗ φ ∘ₗ (∑ b ∈ S₁, P b) := by
      simp only [lm_comp_sum, lm_sum_comp]; exact Finset.sum_comm
    rw [hfac, hsumQ, hsumP, LinearMap.id_comp, LinearMap.comp_id]

private lemma trace_idempotent_eq_finrank {F : Type*} [Field F] {M : Type*} [AddCommGroup M]
    [Module F M] [FiniteDimensional F M] (P : Module.End F M) (hP : P ∘ₗ P = P) :
    LinearMap.trace F M P = (Module.finrank F (LinearMap.range P) : F) := by
  let e : (LinearMap.range P × LinearMap.ker P) →ₗ[F] M :=
    (LinearMap.range P).subtype.coprod (LinearMap.ker P).subtype
  have he_bij : Function.Bijective e := by
    constructor
    · intro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ h
      have hsub : (a₁ - a₂) + (b₁ - b₂) = 0 := by
        have h' : a₁ + b₁ = a₂ + b₂ := h
        rw [sub_add_sub_comm, h', sub_self]
      have ha_eq : a₁ - a₂ = -(b₁ - b₂) := eq_neg_of_add_eq_zero_left hsub
      obtain ⟨x₁, rfl⟩ := ha₁; obtain ⟨x₂, rfl⟩ := ha₂
      have hPa : P (P x₁ - P x₂) = P x₁ - P x₂ := by
        rw [map_sub, ← LinearMap.comp_apply, ← LinearMap.comp_apply, hP]
      have hPb : P (-(b₁ - b₂)) = 0 := by
        rw [map_neg, map_sub, LinearMap.mem_ker.mp hb₁, LinearMap.mem_ker.mp hb₂,
          sub_self, neg_zero]
      have h0a : P x₁ - P x₂ = 0 := by rw [← hPa, ha_eq, hPb]
      have h0b : b₁ - b₂ = 0 := by rwa [h0a, zero_add] at hsub
      ext <;> simp [sub_eq_zero.mp h0a, sub_eq_zero.mp h0b]
    · intro x
      have hx_ker : x - P x ∈ LinearMap.ker P := by
        rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hP, sub_self]
      exact ⟨(⟨P x, LinearMap.mem_range_self P x⟩, ⟨x - P x, hx_ker⟩),
        add_sub_cancel _ _⟩
  let eqv : (LinearMap.range P × LinearMap.ker P) ≃ₗ[F] M := LinearEquiv.ofBijective e he_bij
  let b₁ := Module.finBasis F (LinearMap.range P)
  let b₂ := Module.finBasis F (LinearMap.ker P)
  let b := (b₁.prod b₂).map eqv
  rw [LinearMap.trace_eq_matrix_trace F b P, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sum_type]
  have h1 : ∀ i : Fin (Module.finrank F (LinearMap.range P)),
      LinearMap.toMatrix b b P (Sum.inl i) (Sum.inl i) = 1 := by
    intro i; rw [LinearMap.toMatrix_apply]
    have hbi : P (b (Sum.inl i)) = b (Sum.inl i) := by
      have hval : b (Sum.inl i) = (b₁ i).1 := by simp [b, eqv, e]
      rw [hval]; obtain ⟨y, hy⟩ := (b₁ i).2; rw [← hy, ← LinearMap.comp_apply, hP]
    rw [hbi, b.repr_self, Finsupp.single_eq_same]
  have h2 : ∀ j : Fin (Module.finrank F (LinearMap.ker P)),
      LinearMap.toMatrix b b P (Sum.inr j) (Sum.inr j) = 0 := by
    intro j; rw [LinearMap.toMatrix_apply]
    have hbj : P (b (Sum.inr j)) = 0 := by
      have hval : b (Sum.inr j) = (b₂ j).1 := by simp [b, eqv, e]
      rw [hval]; exact LinearMap.mem_ker.mp (b₂ j).2
    rw [hbj, map_zero, Finsupp.zero_apply]
  simp [h1, h2]

private lemma isIntDiag_trace_sq_ne_zero {F : Type*} [Field F] [CharZero F] {M : Type*}
    [AddCommGroup M] [Module F M] [FiniteDimensional F M] {T : Module.End F M}
    (hT : IsIntDiag T) (hTne : T ≠ 0) : LinearMap.trace F M (T ∘ₗ T) ≠ 0 := by
  obtain ⟨S, hS⟩ := hT
  let P : ℤ → Module.End F M := fun z ↦ Polynomial.aeval T (lagPoly F S z)
  have hPP : ∀ z ∈ S, P z ∘ₗ P z = P z := fun z hz ↦ by
    ext x; obtain ⟨c, hc, hx⟩ := hS x
    simp only [LinearMap.comp_apply, P]
    rw [isIntDiag_aeval_lagPoly hc hx hz, aeval_apply_of_eigenvector T (hc z hz), eval_lagPoly hz]
    simp
  have hTP : ∀ z ∈ S, T ∘ₗ P z = (z : F) • P z := fun z hz ↦ by
    ext x; obtain ⟨c, hc, hx⟩ := hS x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, P]
    rw [isIntDiag_aeval_lagPoly hc hx hz, hc z hz]
  have hsumP : ∑ z ∈ S, P z = LinearMap.id := by
    ext x; obtain ⟨c, hc, hx⟩ := hS x
    rw [LinearMap.sum_apply, LinearMap.id_apply,
      Finset.sum_congr rfl fun z hz ↦ isIntDiag_aeval_lagPoly hc hx hz, ← hx]
  have hT_eq : T = ∑ z ∈ S, (z : F) • P z := by
    calc T = T ∘ₗ ∑ z ∈ S, P z := by rw [hsumP, LinearMap.comp_id]
      _ = ∑ z ∈ S, T ∘ₗ P z := lm_comp_sum S T P
      _ = ∑ z ∈ S, (z : F) • P z := Finset.sum_congr rfl hTP
  have hTT_eq : T ∘ₗ T = ∑ z ∈ S, ((z ^ 2 : ℤ) : F) • P z := by
    calc T ∘ₗ T = T ∘ₗ ∑ z ∈ S, (z : F) • P z := by conv_rhs => rw [← hT_eq]
      _ = ∑ z ∈ S, (z : F) • (T ∘ₗ P z) := by
          simp only [lm_comp_sum, LinearMap.comp_smul]
      _ = ∑ z ∈ S, ((z ^ 2 : ℤ) : F) • P z := Finset.sum_congr rfl fun z hz ↦ by
          rw [hTP z hz, smul_smul]; push_cast; ring_nf
  have htr : LinearMap.trace F M (T ∘ₗ T) =
      ((∑ z ∈ S, z ^ 2 * (Module.finrank F (LinearMap.range (P z)) : ℤ) : ℤ) : F) := by
    rw [hTT_eq, map_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [LinearMap.map_smul, trace_idempotent_eq_finrank (P z) (hPP z hz)]
    simp [smul_eq_mul]
  rw [htr]
  have hex : ∃ z₀ ∈ S, z₀ ≠ 0 ∧ P z₀ ≠ 0 := by
    by_contra hnone; push Not at hnone
    apply hTne; rw [hT_eq]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    by_cases hz0 : z = 0
    · simp [hz0]
    · simp [hnone z hz hz0]
  obtain ⟨z₀, hz₀S, hz₀ne, hPz₀⟩ := hex
  have hpos_z₀ : 0 < z₀ ^ 2 * (Module.finrank F (LinearMap.range (P z₀)) : ℤ) := by
    have hfr : 0 < Module.finrank F (LinearMap.range (P z₀)) := by
      have hne_bot : LinearMap.range (P z₀) ≠ ⊥ := by
        intro hbot; apply hPz₀; ext x
        exact (Submodule.mem_bot F).mp (hbot ▸ LinearMap.mem_range_self (P z₀) x)
      exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne_bot)
    exact mul_pos (sq_pos_of_ne_zero hz₀ne) (Int.natCast_pos.mpr hfr)
  have hsum_pos : 0 < ∑ z ∈ S, z ^ 2 * (Module.finrank F (LinearMap.range (P z)) : ℤ) :=
    Finset.sum_pos' (fun z _ ↦ mul_nonneg (sq_nonneg z) (Int.natCast_nonneg _))
      ⟨z₀, hz₀S, hpos_z₀⟩
  exact Int.cast_ne_zero.mpr hsum_pos.ne'

/-! ### Structure and Simplicity of `\mathfrak{sl}_n(F)` -/

/-- The subspace `\mathfrak{sl}_n(F)` of traceless `n × n` matrices over `F`. -/
@[expose] def slSub (F : Type u) [Field F] (n : ℕ) : Submodule F (Matrix (Fin n) (Fin n) F) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) F F)

/-- Membership in `slSub F n` is vanishing trace. -/
@[simp]
lemma mem_slSub {F : Type u} [Field F] {n : ℕ} {X : Matrix (Fin n) (Fin n) F} :
    X ∈ slSub F n ↔ X.trace = 0 := Iff.rfl

/-- Off-diagonal matrix units `E_{pq}` (`p ≠ q`) belong to `\mathfrak{sl}_n(F)`. -/
lemma single_mem_slSub {F : Type u} [Field F] {n : ℕ} {p q : Fin n} (hpq : p ≠ q) :
    Matrix.single p q (1 : F) ∈ slSub F n := by
  rw [mem_slSub, Matrix.trace]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases h1 : p = i
  · subst h1; simp [Matrix.diag_apply, hpq.symm]
  · simp [Matrix.diag_apply, h1]

/-- Diagonal differences `E_{pp} - E_{qq}` belong to `\mathfrak{sl}_n(F)`. -/
lemma diagDiff_mem_slSub {F : Type u} [Field F] {n : ℕ} (p q : Fin n) :
    Matrix.single p p (1 : F) - Matrix.single q q 1 ∈ slSub F n := by
  rw [mem_slSub, Matrix.trace]
  simp [Matrix.diag_apply, Matrix.single_apply]

/-- Matrix commutators belong to `\mathfrak{sl}_n(F)`. -/
lemma bracket_mem_slSub {F : Type u} [Field F] {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) F) : X * Y - Y * X ∈ slSub F n := by
  rw [mem_slSub, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- The Lie bracket `[X, Y] = XY - YX` on `slSub F n`. -/
@[expose] def slBracket {F : Type u} [Field F] {n : ℕ} (X Y : slSub F n) : slSub F n :=
  ⟨X.1 * Y.1 - Y.1 * X.1, bracket_mem_slSub X.1 Y.1⟩

/-- Underlying matrix of `slBracket X Y`. -/
@[simp]
lemma slBracket_val {F : Type u} [Field F] {n : ℕ} (X Y : slSub F n) :
    (slBracket X Y).1 = X.1 * Y.1 - Y.1 * X.1 := rfl

/-- The Cartan element `E_{pp} - E_{qq}` in `slSub F n`. -/
@[expose] def diagDiffSl {F : Type u} [Field F] {n : ℕ} (p q : Fin n) : slSub F n :=
  ⟨Matrix.single p p 1 - Matrix.single q q 1, diagDiff_mem_slSub p q⟩

/-- Underlying matrix of `diagDiffSl p q`. -/
@[simp]
lemma diagDiffSl_val {F : Type u} [Field F] {n : ℕ} (p q : Fin n) :
    (diagDiffSl (F := F) p q).1 = Matrix.single p p 1 - Matrix.single q q 1 := rfl

private lemma single_bracket_single_diag {F : Type u} [Field F] {n : ℕ} (p q : Fin n) :
    Matrix.single p q (1 : F) * Matrix.single q p 1 -
      Matrix.single q p 1 * Matrix.single p q 1 =
      Matrix.single p p 1 - Matrix.single q q 1 := by
  simp [Matrix.single_mul_single_same]

private lemma diagDiff_bracket_single {F : Type u} [Field F] {n : ℕ} {p q : Fin n}
    (hpq : p ≠ q) :
    (Matrix.single p p (1 : F) - Matrix.single q q 1) * Matrix.single p q 1 -
      Matrix.single p q 1 * (Matrix.single p p 1 - Matrix.single q q 1) =
      (2 : F) • Matrix.single p q 1 := by
  have h1 : Matrix.single q q (1 : F) * Matrix.single p q 1 = 0 := by simp [hpq.symm]
  have h2 : Matrix.single p q (1 : F) * Matrix.single p p 1 = 0 := by simp [hpq.symm]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.single_mul_single_same,
    Matrix.single_mul_single_same, h1, h2]
  ext r s; simp only [Matrix.sub_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul,
    mul_one]; ring

/-- Standard Chevalley basis expansion of any traceless matrix when `0 < n`. -/
lemma slSub_eq_span_single {F : Type u} [Field F] {n : ℕ} (X : Matrix (Fin n) (Fin n) F)
    (hX : X ∈ slSub F n) (hn : 0 < n) :
    X = (∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, X p q • Matrix.single p q 1) +
        ∑ p ∈ Finset.univ.erase ⟨0, hn⟩,
          X p p • (Matrix.single p p 1 - Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1) := by
  ext r s
  have htr : ∑ p : Fin n, X p p = 0 := hX
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    Matrix.single_apply]
  by_cases hrs : r = s
  · subst hrs
    have h1 : (∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
        X p q * if p = r ∧ q = r then (1 : F) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q hq ↦ ?_
      have hne : p ≠ q := (Finset.ne_of_mem_erase hq).symm
      have hnot : ¬ (p = r ∧ q = r) := fun ⟨h1, h2⟩ ↦ hne (h1.trans h2.symm)
      simp [hnot]
    rw [h1, zero_add]
    by_cases hr0 : r = ⟨0, hn⟩
    · subst hr0
      have hsum_er : ∑ p ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
          X p p * ((if p = ⟨0, hn⟩ then (1 : F) else 0) - 1) =
          -(∑ p ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), X p p) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp [Finset.ne_of_mem_erase hp]
      simp only [and_self, ↓reduceIte]
      rw [hsum_er]
      rw [← Finset.add_sum_erase Finset.univ (fun p ↦ X p p)
        (Finset.mem_univ ⟨0, hn⟩)] at htr
      exact eq_neg_of_add_eq_zero_left htr
    · rw [Finset.sum_eq_single r]
      · simp [Ne.symm hr0]
      · intro p _ hpr; simp [hpr, Ne.symm hr0]
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hr0, Finset.mem_univ r⟩) h
  · have h2 : (∑ p ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
        X p p * ((if p = r ∧ p = s then (1 : F) else 0) -
          (if (⟨0, hn⟩ : Fin n) = r ∧ (⟨0, hn⟩ : Fin n) = s then 1 else 0))) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hn1 : ¬ (p = r ∧ p = s) := fun ⟨h1, h2⟩ ↦ hrs (h1.symm.trans h2)
      have hn2 : ¬ ((⟨0, hn⟩ : Fin n) = r ∧ (⟨0, hn⟩ : Fin n) = s) :=
        fun ⟨h1, h2⟩ ↦ hrs (h1.symm.trans h2)
      simp [hn1, hn2]
    rw [h2, add_zero, Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp
      · intro q _ hqs; simp [hqs]
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hrs, Finset.mem_univ s⟩) h
    · intro p _ hpr; refine Finset.sum_eq_zero fun q _ ↦ ?_; simp [hpr]
    · intro h; exact absurd (Finset.mem_univ r) h

/-- For `n ≤ 1`, `\mathfrak{sl}_n(F) = 0`. -/
lemma slSub_eq_bot_of_le_one {F : Type u} [Field F] {n : ℕ} (hn : n ≤ 1)
    {X : Matrix (Fin n) (Fin n) F} (hX : X ∈ slSub F n) : X = 0 := by
  ext i j
  have hi : i = j := Fin.ext (by omega)
  subst hi
  have htr : ∑ k : Fin n, X k k = 0 := hX
  rw [Finset.sum_eq_single i] at htr
  · exact htr
  · intro k _ hk; exact absurd (Fin.ext (by omega)) hk
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma slSub_simple {F : Type u} [Field F] [CharZero F] {n : ℕ} (hn : 2 ≤ n)
    (I : Submodule F (Matrix (Fin n) (Fin n) F)) (hI_le : I ≤ slSub F n)
    (hI_ideal : ∀ A ∈ slSub F n, ∀ X ∈ I, A * X - X * A ∈ I) (hI_ne : I ≠ ⊥) :
    I = slSub F n := by
  have h2ne : (2 : F) ≠ 0 := by norm_num
  have hsingle_br : ∀ {a b c : Fin n} (_ : a ≠ b) (_ : b ≠ c) (hac : a ≠ c),
      Matrix.single a b (1 : F) * Matrix.single b c 1 -
        Matrix.single b c 1 * Matrix.single a b 1 = Matrix.single a c 1 := by
    intro a b c _ _ hac
    have h0 : Matrix.single b c (1 : F) * Matrix.single a b 1 = 0 := by simp [hac.symm]
    rw [Matrix.single_mul_single_same, h0, sub_zero, one_mul]
  have hfrom_single :
      ∀ {p q : Fin n}, p ≠ q → Matrix.single p q (1 : F) ∈ I → I = slSub F n := by
    intro p q hpq hpqI
    have hHpq : Matrix.single p p (1 : F) - Matrix.single q q 1 ∈ I := by
      rw [← single_bracket_single_diag p q, ← neg_sub]
      exact I.neg_mem (hI_ideal _ (single_mem_slSub hpq.symm) _ hpqI)
    have hqp : Matrix.single q p (1 : F) ∈ I := by
      have hbr := hI_ideal _ (single_mem_slSub hpq.symm) _ hHpq
      have heq : Matrix.single q p (1 : F) * (Matrix.single p p 1 - Matrix.single q q 1) -
          (Matrix.single p p 1 - Matrix.single q q 1) * Matrix.single q p 1 =
          (2 : F) • Matrix.single q p 1 := by
        calc _ = (Matrix.single q q 1 - Matrix.single p p 1) * Matrix.single q p 1 -
              Matrix.single q p 1 * (Matrix.single q q 1 - Matrix.single p p 1) := by
                ext r s; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply]; ring
          _ = (2 : F) • Matrix.single q p 1 := diagDiff_bracket_single (F := F) hpq.symm
      rw [heq] at hbr
      simpa [smul_smul, inv_mul_cancel₀ h2ne] using I.smul_mem (2 : F)⁻¹ hbr
    have hpr : ∀ r : Fin n, r ≠ p → Matrix.single p r (1 : F) ∈ I := by
      intro r hrp
      by_cases hrq : r = q
      · subst hrq; exact hpqI
      · have hbr := hI_ideal _ (single_mem_slSub (Ne.symm hrq)) _ hpqI
        rw [← neg_sub, hsingle_br hpq (Ne.symm hrq) hrp.symm] at hbr
        exact neg_neg (Matrix.single p r (1 : F)) ▸ I.neg_mem hbr
    have hrq_mem : ∀ r : Fin n, r ≠ q → Matrix.single r q (1 : F) ∈ I := by
      intro r hrq
      by_cases hrp : r = p
      · subst hrp; exact hpqI
      · have hbr := hI_ideal _ (single_mem_slSub hrp) _ hpqI
        rwa [hsingle_br hrp hpq hrq] at hbr
    have hqb : ∀ b : Fin n, b ≠ q → Matrix.single q b (1 : F) ∈ I := by
      intro b hbq
      by_cases hbp : b = p
      · subst hbp; exact hqp
      · have hbr := hI_ideal _ (single_mem_slSub hpq.symm) _ (hpr b hbp)
        rwa [hsingle_br hpq.symm (Ne.symm hbp) hbq.symm] at hbr
    have hall_single : ∀ a b : Fin n, a ≠ b → Matrix.single a b (1 : F) ∈ I := by
      intro a b hab
      by_cases hbq : b = q
      · subst hbq; exact hrq_mem a hab
      · by_cases haq : a = q
        · subst haq; exact hqb b hab.symm
        · have hbr := hI_ideal _ (single_mem_slSub haq) _ (hqb b hbq)
          rwa [hsingle_br haq (Ne.symm hbq) hab] at hbr
    refine le_antisymm hI_le fun X hX ↦ ?_
    rw [slSub_eq_span_single X hX (by omega)]
    refine I.add_mem (I.sum_mem fun a _ ↦ I.sum_mem fun b hb ↦
      I.smul_mem _ (hall_single a b (Finset.ne_of_mem_erase hb).symm))
      (I.sum_mem fun a ha ↦ I.smul_mem _ ?_)
    have ha0 : a ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase ha
    rw [← single_bracket_single_diag a ⟨0, by omega⟩]
    exact hI_ideal _ (single_mem_slSub ha0) _ (hall_single _ _ ha0.symm)
  obtain ⟨X, hXI, hX0⟩ : ∃ X ∈ I, X ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hI_ne (le_antisymm (fun X hX ↦ (Submodule.mem_bot F).mpr (hnone X hX)) bot_le)
  by_cases hoff : ∃ p q : Fin n, p ≠ q ∧ X p q ≠ 0
  · obtain ⟨p, q, hpq, hXpq⟩ := hoff
    have hbr1 : Matrix.single q p (1 : F) * X - X * Matrix.single q p 1 ∈ I :=
      hI_ideal _ (single_mem_slSub hpq.symm) _ hXI
    have hbr2 : Matrix.single q p (1 : F) * (Matrix.single q p 1 * X - X * Matrix.single q p 1) -
        (Matrix.single q p 1 * X - X * Matrix.single q p 1) * Matrix.single q p 1 ∈ I :=
      hI_ideal _ (single_mem_slSub hpq.symm) _ hbr1
    have hsq : Matrix.single q p (1 : F) * Matrix.single q p 1 = 0 := by simp [hpq]
    have hmid : Matrix.single q p (1 : F) * X * Matrix.single q p 1 =
        X p q • Matrix.single q p (1 : F) := by
      rw [Matrix.single_mul_mul_single]; ext r s; simp [Matrix.single_apply]
    have hdbl : Matrix.single q p (1 : F) * (Matrix.single q p 1 * X - X * Matrix.single q p 1) -
        (Matrix.single q p 1 * X - X * Matrix.single q p 1) * Matrix.single q p 1 =
        (-2 * X p q) • Matrix.single q p (1 : F) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc (Matrix.single q p 1), Matrix.mul_assoc X, hsq,
        Matrix.zero_mul, Matrix.mul_zero, hmid]
      ext r s; simp [Matrix.single_apply]; split_ifs <;> ring
    rw [hdbl] at hbr2
    have hcoeff : (-2 * X p q : F) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h2ne) hXpq
    have hunit : (-2 * X p q)⁻¹ • ((-2 * X p q) • Matrix.single q p (1 : F)) =
        Matrix.single q p 1 := by rw [smul_smul, inv_mul_cancel₀ hcoeff, one_smul]
    exact hfrom_single hpq.symm (hunit ▸ I.smul_mem (-2 * X p q)⁻¹ hbr2)
  · push Not at hoff
    have hdiff : ∃ p q : Fin n, p ≠ q ∧ X p p ≠ X q q := by
      by_contra hsame; push Not at hsame
      have htr : ∑ i : Fin n, X i i = 0 := hI_le hXI
      have h0 : X ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
        have hconst : ∀ i : Fin n, X i i = X ⟨0, by omega⟩ ⟨0, by omega⟩ := fun i ↦ by
          by_cases hi : i = ⟨0, by omega⟩
          · rw [hi]
          · exact hsame i ⟨0, by omega⟩ hi
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at htr
        exact (mul_eq_zero.mp htr).resolve_left (Nat.cast_ne_zero.mpr (by omega))
      apply hX0; ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = ⟨0, by omega⟩
        · rw [hi, h0]; rfl
        · rw [hsame i ⟨0, by omega⟩ hi, h0]; rfl
      · exact hoff i j hij
    obtain ⟨p, q, hpq, hXne⟩ := hdiff
    have hbr : Matrix.single p q (1 : F) * X - X * Matrix.single p q 1 ∈ I :=
      hI_ideal _ (single_mem_slSub hpq) _ hXI
    have heq : Matrix.single p q (1 : F) * X - X * Matrix.single p q 1 =
        (X q q - X p p) • Matrix.single p q (1 : F) := by
      ext r s
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply,
        smul_eq_mul]
      have h1 : (∑ k : Fin n, (if p = r ∧ q = k then (1 : F) else 0) * X k s) =
          if p = r then X q s else 0 := by
        by_cases hpr : p = r
        · rw [Finset.sum_eq_single q]
          · simp [hpr]
          · intro b _ hb; simp [hpr, hb.symm]
          · intro h; exact absurd (Finset.mem_univ q) h
        · simp [hpr]
      have h2 : (∑ k : Fin n, X r k * if p = k ∧ q = s then (1 : F) else 0) =
          if q = s then X r p else 0 := by
        by_cases hqs : q = s
        · rw [Finset.sum_eq_single p]
          · simp [hqs]
          · intro b _ hb; simp [hqs, hb.symm]
          · intro h; exact absurd (Finset.mem_univ p) h
        · simp [hqs]
      rw [h1, h2]
      by_cases hpr : p = r <;> by_cases hqs : q = s
      · subst hpr hqs; simp
      · subst hpr; simp [hqs, hoff q s hqs]
      · subst hqs; simp [hpr, hoff r p (Ne.symm hpr)]
      · simp [hpr, hqs]
    rw [heq] at hbr
    have hne : X q q - X p p ≠ 0 := sub_ne_zero.mpr hXne.symm
    exact hfrom_single hpq
      (by simpa [smul_smul, inv_mul_cancel₀ hne] using I.smul_mem (X q q - X p p)⁻¹ hbr)

/-! ### Weyl Complete Reductivity via the Casimir Operator -/

private lemma exists_lie_compl_codim_one {F : Type u} [Field F] [CharZero F] {m : ℕ}
    {d : Fin m → ℕ} :
    ∀ (r : ℕ) (V : Type u) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (act : ∀ k : Fin m, slSub F (d k) →ₗ[F] Module.End F V),
      (∀ k (X Y : slSub F (d k)),
        act k (slBracket X Y) = act k X ∘ₗ act k Y - act k Y ∘ₗ act k X) →
      (∀ k₁ k₂, k₁ ≠ k₂ → ∀ (X : slSub F (d k₁)) (Y : slSub F (d k₂)),
        act k₁ X ∘ₗ act k₂ Y = act k₂ Y ∘ₗ act k₁ X) →
      (∀ k (p q : Fin (d k)), IsIntDiag (act k (diagDiffSl p q))) →
      ∀ (M₀ : Submodule F V), Module.finrank F M₀ ≤ r →
        Module.finrank F (V ⧸ M₀) = 1 →
        (∀ k (X : slSub F (d k)) (x : V), act k X x ∈ M₀) →
        ∃ U : Submodule F V,
          (∀ k (X : slSub F (d k)), ∀ u ∈ U, act k X u ∈ U) ∧
          M₀ ⊔ U = ⊤ ∧ M₀ ⊓ U = ⊥ := by
  intro r
  induction r with
  | zero =>
    intro V _ _ _ act _ _ _ M₀ hM₀ _ _
    have hbot : M₀ = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hM₀)
    exact ⟨⊤, fun _ _ _ _ ↦ Submodule.mem_top, by simp [hbot], by simp [hbot]⟩
  | succ r ih =>
    intro V _ _ _ act hbr hcomm hdiag M₀ hM₀_le hcodim htriv
    have hM₀_inv : ∀ k (X : slSub F (d k)), ∀ x ∈ M₀, act k X x ∈ M₀ :=
      fun k X x _ ↦ htriv k X x
    by_cases hred : ∃ N : Submodule F V, N < M₀ ∧ N ≠ ⊥ ∧
        (∀ k (X : slSub F (d k)), ∀ x ∈ N, act k X x ∈ N)
    · obtain ⟨N, hN_lt, hN_ne, hN_inv⟩ := hred
      have hN_le : N ≤ M₀ := hN_lt.le
      have hN_fr_lt : Module.finrank F N < Module.finrank F M₀ :=
        Submodule.finrank_lt_finrank_of_lt hN_lt
      have hN_fr_pos : 0 < Module.finrank F N :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hN_ne)
      let actQ : ∀ k : Fin m, slSub F (d k) →ₗ[F] Module.End F (V ⧸ N) := fun k ↦
        { toFun := fun X ↦ N.mapQ N (act k X) (fun x hx ↦ hN_inv k X x hx)
          map_add' := fun X Y ↦ by
            ext v; change N.mkQ (act k (X + Y) v) = N.mkQ (act k X v) + N.mkQ (act k Y v)
            simp [map_add]
          map_smul' := fun c X ↦ by
            ext v; change N.mkQ (act k (c • X) v) = c • N.mkQ (act k X v)
            simp [map_smul] }
      let M₀Q : Submodule F (V ⧸ N) := M₀.map N.mkQ
      have hM₀Q_fr : Module.finrank F M₀Q ≤ r := by
        have hker : LinearMap.ker (N.mkQ.domRestrict M₀) = N.comap M₀.subtype := by
          ext ⟨x, hx⟩; simp [Submodule.Quotient.mk_eq_zero]
        have hrg : LinearMap.range (N.mkQ.domRestrict M₀) = M₀Q := by
          ext y; simp [M₀Q, Submodule.mem_map]
        have hadd := LinearMap.finrank_range_add_finrank_ker (N.mkQ.domRestrict M₀)
        rw [hrg, hker, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hN_le)] at hadd
        omega
      have hcodimQ : Module.finrank F ((V ⧸ N) ⧸ M₀Q) = 1 := by
        rw [LinearEquiv.finrank_eq (Submodule.quotientQuotientEquivQuotient N M₀ hN_le), hcodim]
      obtain ⟨KQ, hKQ_inv, hKQ_sup, hKQ_inf⟩ := ih (V ⧸ N) actQ
        (fun k X Y ↦ by
          ext v; change N.mkQ (act k (slBracket X Y) v) =
            N.mkQ (act k X (act k Y v)) - N.mkQ (act k Y (act k X v))
          rw [hbr k X Y]; simp [map_sub])
        (fun k₁ k₂ hk X Y ↦ by
          ext v; change N.mkQ (act k₁ X (act k₂ Y v)) = N.mkQ (act k₂ Y (act k₁ X v))
          exact congrArg N.mkQ (congrArg (· v) (hcomm k₁ k₂ hk X Y)))
        (fun k p q ↦ isIntDiag_quotient (hdiag k p q) (fun x hx ↦ hN_inv k _ x hx))
        M₀Q hM₀Q_fr hcodimQ
        (fun k X x ↦ by
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective N x
          exact ⟨act k X v, htriv k X v, rfl⟩)
      let V' : Submodule F V := KQ.comap N.mkQ
      have hV'_inv : ∀ k (X : slSub F (d k)), ∀ x ∈ V', act k X x ∈ V' := fun k X x hx ↦
        hKQ_inv k X (N.mkQ x) hx
      have hN_le_V' : N ≤ V' := fun x hx ↦ by
        change N.mkQ x ∈ KQ
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hx]; exact KQ.zero_mem
      let act' : ∀ k : Fin m, slSub F (d k) →ₗ[F] Module.End F V' := fun k ↦
        { toFun := fun X ↦ (act k X).restrict (hV'_inv k X)
          map_add' := fun X Y ↦ by ext ⟨v, hv⟩; simp
          map_smul' := fun c X ↦ by ext ⟨v, hv⟩; simp }
      let N' : Submodule F V' := N.comap V'.subtype
      have hN'_fr : Module.finrank F N' ≤ r := by
        rw [LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hN_le_V')]; omega
      have hcodim' : Module.finrank F (V' ⧸ N') = 1 := by
        let qmap : V' →ₗ[F] KQ :=
          { toFun := fun x ↦ ⟨N.mkQ x.1, x.2⟩
            map_add' := fun x y ↦ Subtype.ext (map_add N.mkQ x.1 y.1)
            map_smul' := fun c x ↦ Subtype.ext (map_smul N.mkQ c x.1) }
        have hqsurj : Function.Surjective qmap := by
          rintro ⟨y, hy⟩
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective N y
          exact ⟨⟨v, hy⟩, rfl⟩
        have hqker : LinearMap.ker qmap = N' := by
          ext ⟨x, hx⟩; simp [qmap, N', Submodule.Quotient.mk_eq_zero]
        have hfr_eq : Module.finrank F (V' ⧸ N') = Module.finrank F KQ := by
          rw [← hqker]
          exact LinearEquiv.finrank_eq (LinearMap.quotKerEquivOfSurjective qmap hqsurj)
        have hKQ_fr : Module.finrank F KQ = 1 := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq M₀Q KQ
          rw [hKQ_sup, hKQ_inf, finrank_top, finrank_bot, add_zero] at h1
          have h2 := Submodule.finrank_quotient_add_finrank M₀Q
          omega
        rw [hfr_eq, hKQ_fr]
      have htriv' : ∀ k (X : slSub F (d k)) (x : V'), act' k X x ∈ N' := fun k X x ↦ by
        change act k X x.1 ∈ N
        have hmem1 : N.mkQ (act k X x.1) ∈ M₀Q := ⟨act k X x.1, htriv k X x.1, rfl⟩
        have hmem2 : N.mkQ (act k X x.1) ∈ KQ := hV'_inv k X x.1 x.2
        have h0 : N.mkQ (act k X x.1) = 0 :=
          (Submodule.mem_bot F).mp (hKQ_inf ▸ Submodule.mem_inf.mpr ⟨hmem1, hmem2⟩)
        exact (Submodule.Quotient.mk_eq_zero N).mp h0
      obtain ⟨U', hU'_inv, hU'_sup, hU'_inf⟩ := ih V' act'
        (fun k X Y ↦ by ext ⟨v, hv⟩; exact congrArg (· v) (hbr k X Y))
        (fun k₁ k₂ hk X Y ↦ by
          ext ⟨v, hv⟩; exact congrArg (· v) (hcomm k₁ k₂ hk X Y))
        (fun k p q ↦ isIntDiag_restrict (hdiag k p q) (hV'_inv k _))
        N' hN'_fr hcodim' htriv'
      refine ⟨U'.map V'.subtype, fun k X u hu ↦ ?_, ?_, ?_⟩
      · obtain ⟨⟨v, hv⟩, hvU', rfl⟩ := hu
        exact ⟨act' k X ⟨v, hv⟩, hU'_inv k X ⟨v, hv⟩ hvU', rfl⟩
      · rw [eq_top_iff]; intro v _
        have hvQ : N.mkQ v ∈ M₀Q ⊔ KQ := hKQ_sup ▸ Submodule.mem_top
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hvQ
        obtain ⟨m, hm, rfl⟩ := ha
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective N b
        have hsubN : v - (m + w) ∈ N := by
          rw [← Submodule.Quotient.mk_eq_zero N, ← Submodule.mkQ_apply, map_sub, map_add]
          rw [← Submodule.mkQ_apply N w] at hab
          rw [hab, sub_self]
        have hwV' : w ∈ V' := hb
        have hw_split : (⟨w, hwV'⟩ : V') ∈ N' ⊔ U' := hU'_sup ▸ Submodule.mem_top
        obtain ⟨⟨n₁, hn₁V'⟩, hn₁, ⟨u₁, hu₁V'⟩, hu₁, hwu⟩ :=
          Submodule.mem_sup.mp hw_split
        have hw_eq : n₁ + u₁ = w := congrArg Subtype.val hwu
        have hv_eq : (m + (v - (m + w)) + n₁) + u₁ = v := by rw [← hw_eq]; abel
        rw [← hv_eq]
        exact Submodule.add_mem_sup
          (M₀.add_mem (M₀.add_mem hm (hN_le hsubN)) (hN_le hn₁))
          ⟨⟨u₁, hu₁V'⟩, hu₁, rfl⟩
      · rw [eq_bot_iff]; intro u hu
        obtain ⟨huM₀, ⟨⟨v, hvV'⟩, hvU', rfl⟩⟩ := Submodule.mem_inf.mp hu
        have hq0 : N.mkQ v = 0 := (Submodule.mem_bot F).mp
          (hKQ_inf ▸ Submodule.mem_inf.mpr ⟨⟨v, huM₀, rfl⟩, hvV'⟩)
        have hvN : v ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hq0
        have h0 : (⟨v, hvV'⟩ : V') = 0 :=
          (Submodule.mem_bot F).mp (hU'_inf ▸ Submodule.mem_inf.mpr ⟨hvN, hvU'⟩)
        exact (Submodule.mem_bot F).mpr (congrArg Subtype.val h0)
    · -- `M₀` is irreducible.
      by_cases hall_zero : ∀ k (X : slSub F (d k)), ∀ x ∈ M₀, act k X x = 0
      · obtain ⟨U, hU⟩ := Submodule.exists_isCompl M₀
        refine ⟨U, fun k X u _ ↦ ?_, hU.sup_eq_top, hU.inf_eq_bot⟩
        have hzero : act k X u = 0 := by
          by_cases hdk : 2 ≤ d k
          · have h2ne : (2 : F) ≠ 0 := by norm_num
            have hbr0 : ∀ (A B : slSub F (d k)), act k (slBracket A B) u = 0 := fun A B ↦ by
              rw [hbr k A B, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
                hall_zero k A _ (htriv k B u), hall_zero k B _ (htriv k A u), sub_self]
            let eSl : Fin (d k) → Fin (d k) → slSub F (d k) := fun p q ↦
              if h : p = q then 0 else ⟨Matrix.single p q 1, single_mem_slSub h⟩
            have hXeq : X = (∑ p : Fin (d k), ∑ q : Fin (d k), X.1 p q • eSl p q) +
                ∑ p ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (d k)),
                  X.1 p p • diagDiffSl p ⟨0, by omega⟩ := by
              apply Subtype.ext
              rw [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_sum]
              have h1 : ∀ p : Fin (d k), (∑ q : Fin (d k), X.1 p q • eSl p q).1 =
                  ∑ q ∈ Finset.univ.erase p, X.1 p q • Matrix.single p q (1 : F) := by
                intro p
                rw [Submodule.coe_sum,
                  ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
                have hp0 : (X.1 p p • eSl p p).1 = 0 := by simp [eSl]
                rw [hp0, zero_add]
                refine Finset.sum_congr rfl fun q hq ↦ ?_
                have hpq : p ≠ q := (Finset.ne_of_mem_erase hq).symm
                simp [eSl, hpq]
              simpa only [h1, SetLike.val_smul, diagDiffSl_val] using
                slSub_eq_span_single X.1 X.2 (by omega)
            rw [hXeq, map_add, LinearMap.add_apply, map_sum, map_sum,
              LinearMap.sum_apply, LinearMap.sum_apply]
            have hsum1 : ∀ p : Fin (d k),
                act k (∑ q : Fin (d k), X.1 p q • eSl p q) u = 0 := fun p ↦ by
              rw [map_sum, LinearMap.sum_apply]
              refine Finset.sum_eq_zero fun q _ ↦ ?_
              by_cases hpq : p = q
              · subst hpq; simp [eSl]
              · have h0 := hbr0 (diagDiffSl p q) (eSl p q)
                have hbr_eq : slBracket (diagDiffSl p q) (eSl p q) = (2 : F) • eSl p q :=
                  Subtype.ext (by simp [eSl, hpq, diagDiff_bracket_single hpq])
                rw [hbr_eq, map_smul, LinearMap.smul_apply] at h0
                have hs0 := (smul_eq_zero.mp h0).resolve_left h2ne
                rw [map_smul, LinearMap.smul_apply, hs0, smul_zero]
            have hsum2 : ∀ p ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (d k)),
                act k (X.1 p p • diagDiffSl p ⟨0, by omega⟩) u = 0 := fun p hp ↦ by
              have hp0 : p ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hp
              have hbr_eq : slBracket (eSl p ⟨0, by omega⟩) (eSl ⟨0, by omega⟩ p) =
                  diagDiffSl p ⟨0, by omega⟩ :=
                Subtype.ext (by simp [eSl, hp0, hp0.symm])
              rw [map_smul, LinearMap.smul_apply, ← hbr_eq, hbr0, smul_zero]
            rw [Finset.sum_eq_zero (fun p _ ↦ hsum1 p), Finset.sum_eq_zero hsum2, add_zero]
          · have hX0 : X = 0 := Subtype.ext (slSub_eq_bot_of_le_one (by omega) X.2)
            rw [hX0, map_zero, LinearMap.zero_apply]
        rw [hzero]; exact U.zero_mem
      · -- Some `k` acts nontrivially on irreducible `M₀`: Casimir operator.
        push Not at hall_zero
        obtain ⟨k, X₀, x₀, hx₀, hne₀⟩ := hall_zero
        have hdk : 2 ≤ d k := by
          by_contra hlt; push Not at hlt
          have hX0 : X₀ = 0 := Subtype.ext (slSub_eq_bot_of_le_one (by omega) X₀.2)
          rw [hX0, map_zero, LinearMap.zero_apply] at hne₀; exact hne₀ rfl
        let actM₀ : slSub F (d k) →ₗ[F] Module.End F M₀ :=
          { toFun := fun X ↦ (act k X).restrict (hM₀_inv k X)
            map_add' := fun X Y ↦ by ext ⟨x, hx⟩; simp
            map_smul' := fun c X ↦ by ext ⟨x, hx⟩; simp }
        have hactM₀_br : ∀ X Y : slSub F (d k),
            actM₀ (slBracket X Y) = actM₀ X ∘ₗ actM₀ Y - actM₀ Y ∘ₗ actM₀ X := by
          intro X Y; ext ⟨x, hx⟩; exact congrArg (· x) (hbr k X Y)
        let β : slSub F (d k) →ₗ[F] slSub F (d k) →ₗ[F] F :=
          { toFun := fun X ↦
              { toFun := fun Y ↦ LinearMap.trace F M₀ (actM₀ X ∘ₗ actM₀ Y)
                map_add' := fun Y₁ Y₂ ↦ by simp [LinearMap.comp_add]
                map_smul' := fun c Y ↦ by simp [LinearMap.comp_smul] }
            map_add' := fun X₁ X₂ ↦ by ext Y; simp [LinearMap.add_comp]
            map_smul' := fun c X ↦ by ext Y; simp [LinearMap.smul_comp] }
        have hβ_symm : ∀ X Y, β X Y = β Y X := fun X Y ↦
          LinearMap.trace_mul_comm F (actM₀ X) (actM₀ Y)
        have hβ_ad : ∀ X Y Z, β (slBracket X Y) Z = β X (slBracket Y Z) := fun X Y Z ↦ by
          change LinearMap.trace F M₀ (actM₀ (slBracket X Y) ∘ₗ actM₀ Z) =
            LinearMap.trace F M₀ (actM₀ X ∘ₗ actM₀ (slBracket Y Z))
          rw [hactM₀_br X Y, hactM₀_br Y Z]
          simp only [LinearMap.sub_comp, LinearMap.comp_sub, map_sub, LinearMap.comp_assoc]
          congr 1
          have h1 : LinearMap.trace F M₀ (actM₀ Y ∘ₗ (actM₀ X ∘ₗ actM₀ Z)) =
              LinearMap.trace F M₀ ((actM₀ X ∘ₗ actM₀ Z) ∘ₗ actM₀ Y) :=
            LinearMap.trace_mul_comm F _ _
          simpa [LinearMap.comp_assoc] using h1
        have hker_actM₀ : LinearMap.ker actM₀ = ⊥ := by
          let I : Submodule F (Matrix (Fin (d k)) (Fin (d k)) F) :=
            (LinearMap.ker actM₀).map (slSub F (d k)).subtype
          by_cases hI : I = ⊥
          · rw [eq_bot_iff]; intro X hX
            have hX' : X.1 ∈ I := ⟨X, hX, rfl⟩
            rw [hI, Submodule.mem_bot] at hX'
            exact (Submodule.mem_bot F).mpr (Subtype.ext hX')
          · exfalso
            have hI_eq : I = slSub F (d k) := slSub_simple hdk I
              (fun A hA ↦ by obtain ⟨X, _, rfl⟩ := hA; exact X.2)
              (fun A hA B hB ↦ by
                obtain ⟨Y, hY, rfl⟩ := hB
                refine ⟨slBracket ⟨A, hA⟩ Y, ?_, rfl⟩
                rw [SetLike.mem_coe, LinearMap.mem_ker, hactM₀_br,
                  LinearMap.mem_ker.mp hY]; simp) hI
            have hX₀I : X₀.1 ∈ I := by rw [hI_eq]; exact X₀.2
            obtain ⟨Y, hYker, hYX⟩ := hX₀I
            have hYeq : Y = X₀ := Subtype.ext hYX
            rw [hYeq] at hYker
            exact hne₀ (congrArg Subtype.val
              (LinearMap.congr_fun (LinearMap.mem_ker.mp hYker) ⟨x₀, hx₀⟩))
        let H01 : slSub F (d k) := diagDiffSl ⟨0, by omega⟩ ⟨1, by omega⟩
        have hH01_ne : H01 ≠ 0 := fun h0 ↦ by
          have h00 := congrArg
            (fun M : slSub F (d k) ↦ M.1 ⟨0, by omega⟩ ⟨0, by omega⟩) h0
          simp [H01, diagDiffSl] at h00
        have hβH01 : β H01 H01 ≠ 0 := by
          have hactH_ne : actM₀ H01 ≠ 0 := fun h0 ↦
            hH01_ne ((Submodule.mem_bot F).mp (hker_actM₀ ▸ LinearMap.mem_ker.mpr h0))
          exact isIntDiag_trace_sq_ne_zero
            (isIntDiag_restrict (hdiag k ⟨0, by omega⟩ ⟨1, by omega⟩) (hM₀_inv k H01))
            hactH_ne
        have hrad_bot : ∀ X : slSub F (d k), (∀ Y : slSub F (d k), β X Y = 0) → X = 0 := by
          let Rad : Submodule F (Matrix (Fin (d k)) (Fin (d k)) F) :=
            (LinearMap.ker β).map (slSub F (d k)).subtype
          have hRad_bot : Rad = ⊥ := by
            by_contra hRad_ne
            have hRad_eq : Rad = slSub F (d k) := slSub_simple hdk Rad
              (fun A hA ↦ by obtain ⟨X, _, rfl⟩ := hA; exact X.2)
              (fun A hA B hB ↦ by
                obtain ⟨Y, hY, rfl⟩ := hB
                refine ⟨slBracket ⟨A, hA⟩ Y, ?_, rfl⟩
                rw [SetLike.mem_coe, LinearMap.mem_ker]; ext Z
                have hneg : slBracket ⟨A, hA⟩ Y = -slBracket Y ⟨A, hA⟩ :=
                  Subtype.ext (by simp [slBracket])
                rw [hneg, map_neg, LinearMap.neg_apply, hβ_ad, LinearMap.mem_ker.mp hY]; simp)
              hRad_ne
            have hH01Rad : H01.1 ∈ Rad := by rw [hRad_eq]; exact H01.2
            obtain ⟨Y, hYker, hYH⟩ := hH01Rad
            have hYeq : Y = H01 := Subtype.ext hYH
            have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hYker) H01
            rw [hYeq] at h0
            exact hβH01 h0
          intro X hX
          have hXker : X ∈ LinearMap.ker β := LinearMap.mem_ker.mpr (LinearMap.ext hX)
          exact Subtype.ext ((Submodule.mem_bot F).mp (hRad_bot ▸ ⟨X, hXker, rfl⟩))
        let rsl := Module.finrank F (slSub F (d k))
        have hrsl_pos : 0 < rsl := Module.finrank_pos_iff.mpr ⟨⟨H01, 0, hH01_ne⟩⟩
        let b : Module.Basis (Fin rsl) F (slSub F (d k)) := Module.finBasis F (slSub F (d k))
        let G : Matrix (Fin rsl) (Fin rsl) F := Matrix.of fun i j ↦ β (b i) (b j)
        have hG_inj : Function.Injective G.mulVecLin := by
          rw [injective_iff_map_eq_zero]
          intro v hv
          let X : slSub F (d k) := ∑ j : Fin rsl, v j • b j
          have hX0 : X = 0 := hrad_bot X fun Y ↦ by
            rw [← b.sum_repr Y, map_sum]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rw [map_smul, smul_eq_mul, hβ_symm]
            have hi : β (b i) X = 0 := by
              have hvi : (G.mulVecLin v) i = 0 := congrFun hv i
              simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, G,
                Matrix.of_apply] at hvi
              simp only [X, map_sum, map_smul, smul_eq_mul]
              rw [← hvi]
              exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
            rw [hi, mul_zero]
          ext j
          have hrepr := congrArg (fun Z ↦ b.repr Z j) hX0
          simpa [X, map_sum, map_smul, Finsupp.single_apply] using hrepr
        have hG_surj : Function.Surjective G.mulVecLin :=
          LinearMap.injective_iff_surjective.mp hG_inj
        let bDual : Fin rsl → slSub F (d k) := fun j ↦
          ∑ l : Fin rsl, (Classical.choose (hG_surj (Pi.single j 1)) l) • b l
        have hβ_dual :
            ∀ i j : Fin rsl, β (b i) (bDual j) = if i = j then 1 else 0 := by
          intro i j
          have hcol := congrFun (Classical.choose_spec (hG_surj (Pi.single j 1))) i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, G, Matrix.of_apply,
            Pi.single_apply] at hcol
          simp only [bDual, map_sum, map_smul, smul_eq_mul]
          rw [← hcol]
          exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
        let C : Module.End F V := ∑ i : Fin rsl, act k (b i) ∘ₗ act k (bDual i)
        have hC_maps : ∀ v : V, C v ∈ M₀ := fun v ↦ by
          rw [LinearMap.sum_apply]
          exact M₀.sum_mem fun i _ ↦ htriv k (b i) _
        have hC_comm_k : ∀ X : slSub F (d k), act k X ∘ₗ C = C ∘ₗ act k X := by
          intro X
          have hdiff : act k X ∘ₗ C - C ∘ₗ act k X = 0 := by
            simp only [C, lm_comp_sum, lm_sum_comp, ← Finset.sum_sub_distrib]
            have hleib : ∀ i : Fin rsl,
                act k X ∘ₗ (act k (b i) ∘ₗ act k (bDual i)) -
                  (act k (b i) ∘ₗ act k (bDual i)) ∘ₗ act k X =
                act k (slBracket X (b i)) ∘ₗ act k (bDual i) +
                  act k (b i) ∘ₗ act k (slBracket X (bDual i)) := fun i ↦ by
              rw [hbr k X (b i), hbr k X (bDual i), LinearMap.sub_comp, LinearMap.comp_sub]
              simp only [LinearMap.comp_assoc]; abel
            simp_rw [hleib, Finset.sum_add_distrib]
            let c : Fin rsl → Fin rsl → F := fun i j ↦ β (slBracket X (b i)) (bDual j)
            let e : Fin rsl → Fin rsl → F := fun i j ↦ β (b j) (slBracket X (bDual i))
            have hce : ∀ i j, e i j = -c j i := fun i j ↦ by
              have hneg : slBracket (b j) X = -slBracket X (b j) :=
                Subtype.ext (by simp [slBracket])
              simp only [e, c, ← hβ_ad, hneg, map_neg, LinearMap.neg_apply]
            have hexp_b :
                ∀ Z : slSub F (d k), Z = ∑ j : Fin rsl, β Z (bDual j) • b j := by
              intro Z
              conv_lhs => rw [← b.sum_repr Z]
              refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • b j) ?_
              conv_rhs => rw [← b.sum_repr Z]
              simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
                hβ_dual, smul_eq_mul]
              rw [Finset.sum_eq_single j]
              · simp
              · intro l _ hl; simp [hl]
              · intro h; exact absurd (Finset.mem_univ j) h
            have hexp_dual :
                ∀ Z : slSub F (d k), Z = ∑ j : Fin rsl, β (b j) Z • bDual j := by
              intro Z
              apply sub_eq_zero.mp; apply hrad_bot
              intro Y; rw [← b.sum_repr Y, map_sum]
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              rw [map_smul, smul_eq_mul, hβ_symm]
              have hi : β (b i) (Z - ∑ j : Fin rsl, β (b j) Z • bDual j) = 0 := by
                simp only [map_sub, map_sum, map_smul, smul_eq_mul, hβ_dual]
                rw [Finset.sum_eq_single i]
                · simp
                · intro l _ hl; simp [hl.symm]
                · intro h; exact absurd (Finset.mem_univ i) h
              rw [hi, mul_zero]
            have h1 : ∀ i, slBracket X (b i) = ∑ j : Fin rsl, c i j • b j :=
              fun i ↦ hexp_b _
            have h2 : ∀ i, slBracket X (bDual i) = ∑ j : Fin rsl, (-c j i) • bDual j := by
              intro i
              rw [hexp_dual (slBracket X (bDual i))]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [← hce i j]
            simp_rw [h1, h2, map_sum, map_smul, lm_sum_comp, lm_comp_sum, LinearMap.smul_comp,
              LinearMap.comp_smul, neg_smul, Finset.sum_neg_distrib]
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun i j ↦ c i j • (act k (b j) ∘ₗ act k (bDual i)))]
            exact add_neg_cancel _
          exact sub_eq_zero.mp hdiff
        have hC_comm_all : ∀ k' (Y : slSub F (d k')), act k' Y ∘ₗ C = C ∘ₗ act k' Y := by
          intro k' Y
          by_cases hk' : k' = k
          · subst hk'; exact hC_comm_k Y
          · simp only [C, lm_comp_sum, lm_sum_comp]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← LinearMap.comp_assoc, hcomm k' k hk' Y (b i), LinearMap.comp_assoc,
              hcomm k' k hk' Y (bDual i), ← LinearMap.comp_assoc]
        let CM₀ : Module.End F M₀ := C.restrict (fun x _ ↦ hC_maps x)
        have htr_CM₀ : LinearMap.trace F M₀ CM₀ = (rsl : F) := by
          have hCM₀_eq : CM₀ = ∑ i : Fin rsl, actM₀ (b i) ∘ₗ actM₀ (bDual i) := by
            ext ⟨x, hx⟩; simp [CM₀, C, actM₀, LinearMap.sum_apply]
          rw [hCM₀_eq, map_sum]
          have hterm : ∀ i : Fin rsl,
              LinearMap.trace F M₀ (actM₀ (b i) ∘ₗ actM₀ (bDual i)) = 1 :=
            fun i ↦ by simpa [β] using hβ_dual i i
          simp [hterm]
        have hker_CM₀ : LinearMap.ker CM₀ = ⊥ := by
          let K : Submodule F V := (LinearMap.ker CM₀).map M₀.subtype
          have hK_le : K ≤ M₀ := by
            intro x hx; obtain ⟨⟨m, hm⟩, _, rfl⟩ := hx; exact hm
          have hK_inv : ∀ k' (Y : slSub F (d k')), ∀ x ∈ K, act k' Y x ∈ K := by
            intro k' Y x hx
            obtain ⟨⟨m, hm⟩, hmker, rfl⟩ := hx
            refine ⟨⟨act k' Y m, htriv k' Y m⟩, ?_, rfl⟩
            rw [SetLike.mem_coe, LinearMap.mem_ker]; apply Subtype.ext
            change C (act k' Y m) = 0
            rw [← LinearMap.comp_apply, ← hC_comm_all k' Y, LinearMap.comp_apply]
            have hCm : C m = 0 := congrArg Subtype.val
              (LinearMap.mem_ker.mp (SetLike.mem_coe.mp hmker))
            rw [hCm, map_zero]
          have hK_not_lt : ¬ (K < M₀ ∧ K ≠ ⊥) :=
            fun ⟨hlt, hne⟩ ↦ hred ⟨K, hlt, hne, hK_inv⟩
          by_cases hKbot : K = ⊥
          · rw [eq_bot_iff]; intro m hm
            have hm' : m.1 ∈ K := ⟨m, hm, rfl⟩
            rw [hKbot, Submodule.mem_bot] at hm'
            exact (Submodule.mem_bot F).mpr (Subtype.ext hm')
          · exfalso
            have hKeq : K = M₀ := eq_of_le_of_not_lt hK_le fun hlt ↦ hK_not_lt ⟨hlt, hKbot⟩
            have hCM₀_zero : CM₀ = 0 := by
              ext m
              have hmK : m.1 ∈ K := by rw [hKeq]; exact m.2
              obtain ⟨m', hm'ker, hm'eq⟩ := hmK
              have heq : m' = m := Subtype.ext hm'eq
              rw [← heq]
              exact congrArg Subtype.val (LinearMap.mem_ker.mp (SetLike.mem_coe.mp hm'ker))
            rw [hCM₀_zero, map_zero] at htr_CM₀
            exact Nat.cast_ne_zero.mpr hrsl_pos.ne' htr_CM₀.symm
        have hCM₀_surj : Function.Surjective CM₀ :=
          LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker_CM₀)
        refine ⟨LinearMap.ker C, fun k' Y u hu ↦ ?_, ?_, ?_⟩
        · rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← hC_comm_all k' Y,
            LinearMap.comp_apply, LinearMap.mem_ker.mp hu, map_zero]
        · rw [eq_top_iff]; intro v _
          obtain ⟨⟨m, hm⟩, hCm⟩ := hCM₀_surj ⟨C v, hC_maps v⟩
          have hCm' : C m = C v := congrArg Subtype.val hCm
          have hsub : v - m ∈ LinearMap.ker C := by
            rw [LinearMap.mem_ker, map_sub, hCm', sub_self]
          rw [← add_sub_cancel m v]
          exact Submodule.add_mem_sup hm hsub
        · rw [eq_bot_iff]; intro u hu
          obtain ⟨huM₀, huC⟩ := Submodule.mem_inf.mp hu
          have h0 : (⟨u, huM₀⟩ : M₀) ∈ LinearMap.ker CM₀ := by
            rw [LinearMap.mem_ker]; apply Subtype.ext; exact LinearMap.mem_ker.mp huC
          rw [hker_CM₀, Submodule.mem_bot] at h0
          exact (Submodule.mem_bot F).mpr (congrArg Subtype.val h0)

private lemma isIntDiag_conj {F : Type*} [Field F] {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) {T : Module.End F V} (hT : IsIntDiag T) :
    IsIntDiag (e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap) := by
  obtain ⟨S, hS⟩ := hT
  refine ⟨S, fun w ↦ ?_⟩
  obtain ⟨c, hc, hw⟩ := hS (e.symm w)
  refine ⟨fun z ↦ e (c z), fun z hz ↦ ?_, ?_⟩
  · simp [hc z hz]
  · rw [← map_sum, ← hw, e.apply_symm_apply]

/-- Weyl's complete reducibility theorem for a product `\prod_{k : \mathrm{Fin}\, m}
\mathfrak{sl}_{d_k}(F)` acting on a finite-dimensional vector space `V` in characteristic `0`
with integer-diagonalizable Cartan elements. -/
theorem exists_lie_compl {F : Type u} [Field F] [CharZero F] {m : ℕ} {d : Fin m → ℕ}
    {V : Type u} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (act : ∀ k : Fin m, slSub F (d k) →ₗ[F] Module.End F V)
    (hbr : ∀ k (X Y : slSub F (d k)),
      act k (slBracket X Y) = act k X ∘ₗ act k Y - act k Y ∘ₗ act k X)
    (hcomm : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ (X : slSub F (d k₁)) (Y : slSub F (d k₂)),
      act k₁ X ∘ₗ act k₂ Y = act k₂ Y ∘ₗ act k₁ X)
    (hdiag : ∀ k (p q : Fin (d k)), IsIntDiag (act k (diagDiffSl p q)))
    (W₀ W₁ : Submodule F V) (hle : W₀ ≤ W₁)
    (hW₀ : ∀ k (X : slSub F (d k)), ∀ x ∈ W₀, act k X x ∈ W₀)
    (hW₁ : ∀ k (X : slSub F (d k)), ∀ x ∈ W₁, act k X x ∈ W₁) :
    ∃ U : Submodule F V, U ≤ W₁ ∧
      (∀ k (X : slSub F (d k)), ∀ u ∈ U, act k X u ∈ U) ∧
      W₀ ⊔ U = W₁ ∧ W₀ ⊓ U = ⊥ := by
  by_cases hbot : W₀ = ⊥
  · exact ⟨W₁, le_rfl, hW₁, by simp [hbot], by simp [hbot]⟩
  obtain ⟨w₀, hw₀W₀, hw₀ne⟩ : ∃ w₀ ∈ W₀, w₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hbot (le_antisymm (fun x hx ↦ (Submodule.mem_bot F).mpr (h x hx)) bot_le)
  let inc : W₀ →ₗ[F] W₁ := Submodule.inclusion hle
  let act₀ : ∀ k, slSub F (d k) →ₗ[F] Module.End F W₀ := fun k ↦
    { toFun := fun X ↦ (act k X).restrict (hW₀ k X)
      map_add' := fun X Y ↦ by ext ⟨x, hx⟩; simp
      map_smul' := fun c X ↦ by ext ⟨x, hx⟩; simp }
  let act₁ : ∀ k, slSub F (d k) →ₗ[F] Module.End F W₁ := fun k ↦
    { toFun := fun X ↦ (act k X).restrict (hW₁ k X)
      map_add' := fun X Y ↦ by ext ⟨x, hx⟩; simp
      map_smul' := fun c X ↦ by ext ⟨x, hx⟩; simp }
  let actHom : ∀ k, slSub F (d k) →ₗ[F] Module.End F (W₁ →ₗ[F] W₀) := fun k ↦
    { toFun := fun X ↦ homEnd (act₁ k X) (act₀ k X)
      map_add' := fun X Y ↦ by ext φ x; simp [homEnd]; abel
      map_smul' := fun c X ↦ by ext φ x; simp [homEnd, smul_sub] }
  let L₁ : Submodule F (W₁ →ₗ[F] W₀) :=
    { carrier := {φ | ∃ c : F, ∀ w : W₀, φ (inc w) = c • w}
      add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦
        ⟨c₁ + c₂, fun w ↦ by simp [h₁ w, h₂ w, add_smul]⟩
      zero_mem' := ⟨0, fun w ↦ by simp⟩
      smul_mem' := fun r _ ⟨c, hc⟩ ↦ ⟨r * c, fun w ↦ by simp [hc w, mul_smul]⟩ }
  have hL₁_inv : ∀ k (X : slSub F (d k)), ∀ φ ∈ L₁, actHom k X φ ∈ L₁ := by
    rintro k X φ ⟨c, hc⟩
    refine ⟨0, fun w ↦ ?_⟩
    simp only [zero_smul]
    change act₀ k X (φ (inc w)) - φ (act₁ k X (inc w)) = 0
    have hinc : act₁ k X (inc w) = inc (act₀ k X w) := rfl
    rw [hc w, hinc, hc (act₀ k X w), map_smul, sub_self]
  -- Transport `L₁` through `LinearMap.toMatrix` into a submodule of matrices, avoiding
  -- nested `Submodule` of `LinearMap` typeclass diamonds.
  let b₁ := Module.finBasis F W₁
  let b₀ := Module.finBasis F W₀
  let eM : (W₁ →ₗ[F] W₀) ≃ₗ[F]
      Matrix (Fin (Module.finrank F W₀)) (Fin (Module.finrank F W₁)) F :=
    LinearMap.toMatrix b₁ b₀
  let LM : Submodule F (Matrix (Fin (Module.finrank F W₀)) (Fin (Module.finrank F W₁)) F) :=
    L₁.map eM.toLinearMap
  have hmem_LM : ∀ M, M ∈ LM ↔ eM.symm M ∈ L₁ := fun M ↦
    ⟨fun ⟨φ, hφ, hM⟩ ↦ by
      rw [← hM, LinearEquiv.coe_coe, eM.symm_apply_apply]; exact hφ,
     fun h ↦ ⟨eM.symm M, h, eM.apply_symm_apply M⟩⟩
  let actLM : ∀ k, slSub F (d k) →ₗ[F] Module.End F LM := fun k ↦
    { toFun := fun X ↦
        (eM.toLinearMap ∘ₗ actHom k X ∘ₗ eM.symm.toLinearMap).restrict (fun M hM ↦
          (hmem_LM _).mpr (by simpa using hL₁_inv k X (eM.symm M) ((hmem_LM M).mp hM)))
      map_add' := fun X Y ↦ by ext ⟨M, hM⟩ i j; simp
      map_smul' := fun c X ↦ by ext ⟨M, hM⟩ i j; simp }
  let scalarOf : LM →ₗ[F] F :=
    { toFun := fun M ↦ Classical.choose ((hmem_LM M.1).mp M.2)
      map_add' := fun M N ↦ by
        have h1 := Classical.choose_spec ((hmem_LM (M + N).1).mp (M + N).2) ⟨w₀, hw₀W₀⟩
        have h2 := Classical.choose_spec ((hmem_LM M.1).mp M.2) ⟨w₀, hw₀W₀⟩
        have h3 := Classical.choose_spec ((hmem_LM N.1).mp N.2) ⟨w₀, hw₀W₀⟩
        have hsub : (Classical.choose ((hmem_LM (M + N).1).mp (M + N).2) -
            (Classical.choose ((hmem_LM M.1).mp M.2) +
              Classical.choose ((hmem_LM N.1).mp N.2))) • (⟨w₀, hw₀W₀⟩ : W₀) = 0 := by
          rw [sub_smul, add_smul, ← h1, ← h2, ← h3, Submodule.coe_add, map_add]
          exact sub_self _
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right
          (fun h ↦ hw₀ne (congrArg Subtype.val h)))
      map_smul' := fun r M ↦ by
        have h1 :=
          Classical.choose_spec ((hmem_LM (r • M).1).mp (r • M).2) ⟨w₀, hw₀W₀⟩
        have h2 := Classical.choose_spec ((hmem_LM M.1).mp M.2) ⟨w₀, hw₀W₀⟩
        have hsub : (Classical.choose ((hmem_LM (r • M).1).mp (r • M).2) -
            r * Classical.choose ((hmem_LM M.1).mp M.2)) •
            (⟨w₀, hw₀W₀⟩ : W₀) = 0 := by
          rw [sub_smul, mul_smul, ← h1, ← h2, SetLike.val_smul, map_smul]
          exact sub_self _
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right
          (fun h ↦ hw₀ne (congrArg Subtype.val h))) }
  let E₀ : Submodule F LM := LinearMap.ker scalarOf
  have hmem_E₀ : ∀ M : LM, M ∈ E₀ ↔ ∀ w : W₀, eM.symm M.1 (inc w) = 0 := fun M ↦ by
    have hM := Classical.choose_spec ((hmem_LM M.1).mp M.2)
    change Classical.choose ((hmem_LM M.1).mp M.2) = 0 ↔ _
    constructor
    · intro h0 w; rw [hM w, h0, zero_smul]
    · intro hall
      have h0 : Classical.choose ((hmem_LM M.1).mp M.2) • (⟨w₀, hw₀W₀⟩ : W₀) = 0 := by
        rw [← hM, hall]
      exact (smul_eq_zero.mp h0).resolve_right (fun h ↦ hw₀ne (congrArg Subtype.val h))
  obtain ⟨Wcompl, hWcompl⟩ := Submodule.exists_isCompl (W₀.comap W₁.subtype)
  let π₀ : W₁ →ₗ[F] W₀ :=
    (Submodule.comapSubtypeEquivOfLe hle).toLinearMap ∘ₗ
      (Submodule.projectionOnto _ _ hWcompl)
  have hπ₀_inc : ∀ w : W₀, π₀ (inc w) = w := fun w ↦ by
    apply Subtype.ext
    have hw : inc w ∈ W₀.comap W₁.subtype := w.2
    change ((Submodule.projectionOnto (W₀.comap W₁.subtype) Wcompl hWcompl) (inc w)).1.1 = w.1
    have hproj := Submodule.projectionOnto_apply_left hWcompl ⟨inc w, hw⟩
    exact congrArg (fun x : W₀.comap W₁.subtype ↦ x.1.1) hproj
  have hπ₀_mem : π₀ ∈ L₁ := ⟨1, fun w ↦ by rw [hπ₀_inc w, one_smul]⟩
  let Mπ₀ : LM := ⟨eM π₀, ⟨π₀, hπ₀_mem, rfl⟩⟩
  have hscalar_π₀ : scalarOf Mπ₀ = 1 := by
    have h1 := Classical.choose_spec ((hmem_LM Mπ₀.1).mp Mπ₀.2) ⟨w₀, hw₀W₀⟩
    have h1' : π₀ (inc ⟨w₀, hw₀W₀⟩) = scalarOf Mπ₀ • ⟨w₀, hw₀W₀⟩ := by
      simpa [Mπ₀, scalarOf] using h1
    have hsub : (scalarOf Mπ₀ - 1) • (⟨w₀, hw₀W₀⟩ : W₀) = 0 := by
      rw [sub_smul, one_smul, ← h1', hπ₀_inc, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right
      (fun h ↦ hw₀ne (congrArg Subtype.val h)))
  have hscalar_surj : Function.Surjective scalarOf := fun r ↦
    ⟨r • Mπ₀, by rw [map_smul, hscalar_π₀, smul_eq_mul, mul_one]⟩
  have hcodim : Module.finrank F (LM ⧸ E₀) = 1 := by
    rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivOfSurjective scalarOf hscalar_surj),
      Module.finrank_self]
  have htrivE : ∀ k (X : slSub F (d k)) (M : LM), actLM k X M ∈ E₀ := by
    intro k X M
    rw [hmem_E₀]; intro w
    obtain ⟨c, hc⟩ := (hmem_LM M.1).mp M.2
    have h1 : eM.symm (actLM k X M).1 = actHom k X (eM.symm M.1) := by
      simp [actLM]
    rw [h1]
    change act₀ k X (eM.symm M.1 (inc w)) - eM.symm M.1 (act₁ k X (inc w)) = 0
    have hinc : act₁ k X (inc w) = inc (act₀ k X w) := rfl
    rw [hc w, hinc, hc (act₀ k X w), map_smul, sub_self]
  have hactLM_br : ∀ k (X Y : slSub F (d k)),
      actLM k (slBracket X Y) = actLM k X ∘ₗ actLM k Y - actLM k Y ∘ₗ actLM k X := by
    intro k X Y
    apply LinearMap.ext; intro M; apply Subtype.ext; apply eM.symm.injective
    simp only [actLM, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.restrict_apply, Submodule.coe_sub, map_sub, LinearEquiv.coe_coe,
      eM.symm_apply_apply]
    apply LinearMap.ext; intro x; apply Subtype.ext
    let φ := eM.symm M.1
    have hbx : act k (slBracket X Y) x.1 = act k X (act k Y x.1) - act k Y (act k X x.1) :=
      congrArg (· x.1) (hbr k X Y)
    have hbφ : act k (slBracket X Y) (φ x).1 =
        act k X (act k Y (φ x).1) - act k Y (act k X (φ x).1) :=
      congrArg (· (φ x).1) (hbr k X Y)
    have hbx' :
        act₁ k (slBracket X Y) x = act₁ k X (act₁ k Y x) - act₁ k Y (act₁ k X x) :=
      Subtype.ext hbx
    change act k (slBracket X Y) (φ x).1 - (φ (act₁ k (slBracket X Y) x)).1 =
      (act k X (act k Y (φ x).1 - (φ (act₁ k Y x)).1) -
        (act k Y (φ (act₁ k X x)).1 - (φ (act₁ k Y (act₁ k X x))).1)) -
      (act k Y (act k X (φ x).1 - (φ (act₁ k X x)).1) -
        (act k X (φ (act₁ k Y x)).1 - (φ (act₁ k X (act₁ k Y x))).1))
    rw [hbφ, hbx', map_sub, map_sub, map_sub, Submodule.coe_sub]; abel
  have hactLM_comm :
      ∀ k₁ k₂, k₁ ≠ k₂ → ∀ (X : slSub F (d k₁)) (Y : slSub F (d k₂)),
      actLM k₁ X ∘ₗ actLM k₂ Y = actLM k₂ Y ∘ₗ actLM k₁ X := by
    intro k₁ k₂ hk X Y
    apply LinearMap.ext; intro M; apply Subtype.ext; apply eM.symm.injective
    simp only [actLM, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearMap.restrict_apply, LinearEquiv.coe_coe, eM.symm_apply_apply]
    apply LinearMap.ext; intro x; apply Subtype.ext
    let φ := eM.symm M.1
    have h1 : act k₁ X (act k₂ Y (φ x).1) = act k₂ Y (act k₁ X (φ x).1) :=
      congrArg (· (φ x).1) (hcomm k₁ k₂ hk X Y)
    have h2 : act₁ k₁ X (act₁ k₂ Y x) = act₁ k₂ Y (act₁ k₁ X x) :=
      Subtype.ext (congrArg (· x.1) (hcomm k₁ k₂ hk X Y))
    change (act k₁ X (act k₂ Y (φ x).1 - (φ (act₁ k₂ Y x)).1) -
        (act k₂ Y (φ (act₁ k₁ X x)).1 - (φ (act₁ k₂ Y (act₁ k₁ X x))).1)) =
      (act k₂ Y (act k₁ X (φ x).1 - (φ (act₁ k₁ X x)).1) -
        (act k₁ X (φ (act₁ k₂ Y x)).1 - (φ (act₁ k₁ X (act₁ k₂ Y x))).1))
    rw [map_sub, map_sub, h1, h2]; abel
  obtain ⟨K, hK_inv, hK_sup, hK_inf⟩ := exists_lie_compl_codim_one
    (Module.finrank F E₀) LM actLM hactLM_br hactLM_comm
    (fun k p q ↦ isIntDiag_restrict
      (isIntDiag_conj eM (isIntDiag_hom (isIntDiag_restrict (hdiag k p q) (hW₁ k _))
        (isIntDiag_restrict (hdiag k p q) (hW₀ k _))))
      (fun M hM ↦ (hmem_LM _).mpr
        (by simpa [actHom, act₁, act₀] using hL₁_inv k _ (eM.symm M) ((hmem_LM M).mp hM))))
    E₀ le_rfl hcodim htrivE
  have hmem : Mπ₀ ∈ E₀ ⊔ K := hK_sup ▸ Submodule.mem_top
  obtain ⟨M₀, hM₀, Mπ, hMπK, hsum⟩ := Submodule.mem_sup.mp hmem
  have hscalar_Mπ : scalarOf Mπ = 1 := by
    have h1 := congrArg scalarOf hsum
    rw [map_add, hscalar_π₀, LinearMap.mem_ker.mp hM₀, zero_add] at h1
    exact h1
  let π : W₁ →ₗ[F] W₀ := eM.symm Mπ.1
  have hπ_inc : ∀ w : W₀, π (inc w) = w := fun w ↦ by
    have h := Classical.choose_spec ((hmem_LM Mπ.1).mp Mπ.2) w
    change π (inc w) = (scalarOf Mπ) • w at h
    rw [h, hscalar_Mπ, one_smul]
  have hπ_comm : ∀ k (X : slSub F (d k)) (w : W₁), π (act₁ k X w) = act₀ k X (π w) := by
    intro k X w
    have h0 : actLM k X Mπ = 0 := (Submodule.mem_bot F).mp
      (hK_inf ▸ Submodule.mem_inf.mpr ⟨htrivE k X Mπ, hK_inv k X Mπ hMπK⟩)
    have h0' : actHom k X π = 0 := by
      have := congrArg (fun Z : LM ↦ eM.symm Z.1) h0
      simpa [actLM, π] using this
    have hw := LinearMap.congr_fun h0' w
    exact (sub_eq_zero.mp hw).symm
  refine ⟨(LinearMap.ker π).map W₁.subtype,
    fun x hx ↦ by obtain ⟨⟨v, hv⟩, _, rfl⟩ := hx; exact hv,
    fun k X u hu ↦ ?_, ?_, ?_⟩
  · obtain ⟨⟨v, hv⟩, hvker, rfl⟩ := hu
    refine ⟨act₁ k X ⟨v, hv⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hπ_comm, LinearMap.mem_ker.mp hvker, map_zero]
  · refine le_antisymm
      (sup_le hle fun x hx ↦ by obtain ⟨⟨v, hv⟩, _, rfl⟩ := hx; exact hv) fun x hx ↦ ?_
    let w : W₁ := ⟨x, hx⟩
    have hsub : w - inc (π w) ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub, hπ_inc, sub_self]
    have heq : (π w).1 + (w - inc (π w)).1 = x := by simp [w, inc]
    rw [← heq]
    exact Submodule.add_mem_sup (π w).2 ⟨w - inc (π w), hsub, rfl⟩
  · rw [eq_bot_iff]; intro u hu
    obtain ⟨huW₀, ⟨⟨v, hvW₁⟩, hvker, rfl⟩⟩ := Submodule.mem_inf.mp hu
    have h1 := hπ_inc ⟨v, huW₀⟩
    have h2 : π (inc ⟨v, huW₀⟩) = 0 := LinearMap.mem_ker.mp hvker
    rw [h2] at h1
    exact (Submodule.mem_bot F).mpr (congrArg Subtype.val h1.symm)

/-! ### Nontrivial Witnesses -/

/-- The identity endomorphism on `Fin 2 → ℚ` is integer-diagonalizable. -/
lemma isIntDiag_id_rat_two : IsIntDiag (LinearMap.id : Module.End ℚ (Fin 2 → ℚ)) :=
  ⟨{1}, fun v ↦ ⟨fun _ ↦ v, fun _ hz ↦ by simp [Finset.mem_singleton.mp hz], by simp⟩⟩

/-- Scaling by `1 / 2` on `Fin 2 → ℚ` is not integer-diagonalizable. -/
lemma not_isIntDiag_half_id_rat_two :
    ¬ IsIntDiag (((1 / 2 : ℚ) • LinearMap.id) : Module.End ℚ (Fin 2 → ℚ)) := by
  rintro ⟨S, hS⟩
  obtain ⟨c, hc, hv⟩ := hS (fun _ ↦ 1)
  have hzero : ∀ z ∈ S, c z = 0 := fun z hz ↦ by
    have hcz := hc z hz
    have hne : (1 / 2 : ℚ) - (z : ℚ) ≠ 0 := by
      intro h
      have h2 : (2 : ℚ) * (z : ℚ) = 1 := by
        have := congrArg (fun q : ℚ ↦ 2 * q) h
        ring_nf at this
        linarith
      have h2z : (2 * z : ℤ) = 1 := by exact_mod_cast h2
      omega
    ext i
    have hi := congrFun hcz i
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul] at hi
    have hmul : ((1 / 2 : ℚ) - (z : ℚ)) * c z i = 0 := by
      rw [sub_mul, hi, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hsum : (fun _ : Fin 2 ↦ (1 : ℚ)) = 0 := by
    rw [hv]; exact Finset.sum_eq_zero hzero
  exact one_ne_zero (congrFun hsum 0)

/-- The Cartan element `E_{00} - E_{11}` is a nonzero element of `slSub ℚ 2`. -/
lemma diagDiffSl_rat_two_ne_zero : diagDiffSl (F := ℚ) (0 : Fin 2) 1 ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : slSub ℚ 2 ↦ M.1 0 0) h
  simp [diagDiffSl] at h00

/-- The `2 × 2` identity matrix over `ℚ` has trace `2 ≠ 0` and does not lie in `slSub ℚ 2`. -/
lemma not_one_mem_slSub_rat_two : (1 : Matrix (Fin 2) (Fin 2) ℚ) ∉ slSub ℚ 2 := by
  rw [mem_slSub, Matrix.trace_one, Fintype.card_fin]
  norm_num

end

end TauCeti.AlgebraicGeometry.KempfFlag
