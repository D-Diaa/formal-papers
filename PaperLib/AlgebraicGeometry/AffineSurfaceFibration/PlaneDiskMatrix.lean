module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PolynomialLuroth
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Artinian Evaluation, Free Rank-`m` Basis, and Lifted Multiplication Matrix

This module provides the Artinian reduction and linear algebra bridge for Sathaye's degree
divisibility theorem:
1. DVR residue arithmetic (`isUnit_natCast_of_dvr_res`, `DvrModPow`, `dvrModMk`, `dvrModRes`).
2. `exists_artinian_eval_hom`: constructs a `V`-algebra evaluation hom
   `ev : A →+* (V ⧸ (π^L))[X]` reducing modulo `π` to `a ↦ (ρ a).eval 0`.
3. `bijective_polyBasisEval_field` and `bijective_polyBasisEval_modPow`: proves that
   `(V ⧸ (π^L))[u]` is free of rank `m = f.natDegree` over `(V ⧸ (π^L))[X]` with basis
   `{1, u, ..., u^{m-1}}`.
4. `exists_multMatrix_lift`: lifts multiplication by `ev Y` to `Mlift : Matrix (Fin m) (Fin m) V[X]`
   such that whenever `π^R * Z = Q(X, Y)` with `R < L`, `aeval Mlift Q = π^R • N` where `N mod π`
   represents multiplication by `(ρ Z).eval 0` on `κ[u]` over `κ[f]`.
5. `charpoly_multMatrix_field`: computes the characteristic polynomial of multiplication by
   `h ∈ κ[u]` on `κ[u]` over `κ[f]` as `(minpoly K₀ h) ^ [κ(u) : K₀(h)]`.
-/

open scoped Polynomial

namespace Polynomial.PlaneFibration

/-! ### 1. DVR Residue Field and Artinian Quotients -/

/-- If `V` is a DVR with uniformizer `π` and residue map `res : V →+* κ` to a
characteristic-zero field `κ` with kernel `(π)`, then every positive natural number is a unit
in `V`. -/
public theorem isUnit_natCast_of_dvr_res {V κ : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field κ] [CharZero κ] {π : V} (hπ : Irreducible π)
    (res : V →+* κ) (hker : RingHom.ker res = Ideal.span {π}) {n : ℕ} (hn : n ≠ 0) :
    IsUnit (n : V) := by
  by_contra hnu
  have hpi_dvd : π ∣ (n : V) := by
    by_cases h0 : (n : V) = 0
    · rw [h0]; exact dvd_zero π
    · obtain ⟨k, u, hk⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hπ
      rcases k with _ | k
      · exfalso; apply hnu; rw [hk]; simp [u.isUnit]
      · refine ⟨(u : V) * π ^ k, ?_⟩
        rw [hk, pow_succ]
        ring
  have hmem : (n : V) ∈ RingHom.ker res := by
    rw [hker, Ideal.mem_span_singleton]
    exact hpi_dvd
  rw [RingHom.mem_ker, map_natCast] at hmem
  exact hn (Nat.cast_eq_zero.mp hmem)

/-- A ring with a ring homomorphism to a characteristic-zero field has characteristic zero. -/
public theorem charZero_of_ringHom_charZero {V κ : Type*} [CommRing V]
    [Field κ] [CharZero κ] (res : V →+* κ) : CharZero V := by
  refine ⟨fun a b hab ↦ ?_⟩
  have h := congrArg res hab
  simp only [map_natCast] at h
  exact Nat.cast_injective h

/-- `π ∣ a` iff `res a = 0` when `ker res = (π)`. -/
private theorem dvd_iff_res_eq_zero {V κ : Type*} [CommRing V] [Field κ]
    {π : V} (res : V →+* κ) (hker : RingHom.ker res = Ideal.span {π}) (a : V) :
    π ∣ a ↔ res a = 0 := by
  rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker]

/-- In `V[X]`, `p.map res = 0` iff `C π ∣ p`. -/
public theorem map_res_eq_zero_iff_dvd_C {V κ : Type*} [CommRing V] [Field κ]
    {π : V} (res : V →+* κ) (hker : RingHom.ker res = Ideal.span {π}) (p : V[X]) :
    p.map res = 0 ↔ Polynomial.C π ∣ p := by
  constructor
  · intro h0
    have hall : ∀ n : ℕ, π ∣ p.coeff n := fun n ↦ by
      rw [dvd_iff_res_eq_zero res hker, ← Polynomial.coeff_map, h0, Polynomial.coeff_zero]
    refine ⟨∑ n ∈ p.support, Polynomial.monomial n (Classical.choose (hall n)), ?_⟩
    ext k
    rw [Polynomial.coeff_C_mul]
    have hsum : (∑ n ∈ p.support, Polynomial.monomial n (Classical.choose (hall n))).coeff k =
        ∑ n ∈ p.support, (Polynomial.monomial n (Classical.choose (hall n))).coeff k :=
      map_sum (Polynomial.lcoeff V k) _ _
    rw [hsum]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hk : k ∈ p.support
    · simp only [hk, ↓reduceIte]
      exact Classical.choose_spec (hall k)
    · simp only [hk, ↓reduceIte, mul_zero]
      exact Polynomial.notMem_support_iff.mp hk
  · rintro ⟨q, rfl⟩
    rw [Polynomial.map_mul, Polynomial.map_C]
    have hπ0 : res π = 0 := (dvd_iff_res_eq_zero res hker π).mp dvd_rfl
    rw [hπ0, map_zero, zero_mul]

/-- The Artinian quotient ring `V ⧸ (π^L)`. -/
public abbrev DvrModPow (V : Type*) [CommRing V] (π : V) (L : ℕ) :=
  V ⧸ Ideal.span ({π ^ L} : Set V)

/-- The canonical quotient ring hom `V →+* V ⧸ (π^L)`. -/
@[expose] public def dvrModMk {V : Type*} [CommRing V] (π : V) (L : ℕ) :
    V →+* DvrModPow V π L :=
  Ideal.Quotient.mk (Ideal.span {π ^ L})

/-- The residue hom `V ⧸ (π^L) →+* κ` for `L ≥ 1`. -/
@[expose] public def dvrModRes {V κ : Type*} [CommRing V] [Field κ]
    {π : V} (res : V →+* κ) (hker : RingHom.ker res = Ideal.span {π})
    {L : ℕ} (hL : 0 < L) : DvrModPow V π L →+* κ :=
  Ideal.Quotient.lift (Ideal.span {π ^ L}) res fun a ha ↦ by
    rw [Ideal.mem_span_singleton] at ha
    have hdvd : π ∣ a := dvd_trans (dvd_pow_self π (Nat.ne_of_gt hL)) ha
    exact (dvd_iff_res_eq_zero res hker a).mp hdvd

@[simp]
public theorem dvrModRes_comp_mk {V κ : Type*} [CommRing V] [Field κ]
    {π : V} (res : V →+* κ) (hker : RingHom.ker res = Ideal.span {π})
    {L : ℕ} (hL : 0 < L) (a : V) :
    dvrModRes res hker hL (dvrModMk π L a) = res a :=
  rfl

public theorem dvrModMk_surjective {V : Type*} [CommRing V] (π : V) (L : ℕ) :
    Function.Surjective (dvrModMk π L) :=
  Ideal.Quotient.mk_surjective

public theorem dvrModMk_eq_zero_iff {V : Type*} [CommRing V] (π : V) (L : ℕ) (a : V) :
    dvrModMk π L a = 0 ↔ π ^ L ∣ a := by
  rw [dvrModMk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private theorem dvrModMk_mul_pow_eq_zero_iff {V : Type*} [CommRing V] [IsDomain V]
    {π : V} (hπ0 : π ≠ 0) {L k : ℕ} (hk : k ≤ L) (a : V) :
    dvrModMk π L (π ^ k * a) = 0 ↔ π ^ (L - k) ∣ a := by
  rw [dvrModMk_eq_zero_iff]
  have hpow : π ^ L = π ^ k * π ^ (L - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hpow]
  exact mul_dvd_mul_iff_left (pow_ne_zero k hπ0)

/-- Evaluation of a bivariate polynomial `P ∈ R[X][X]` at `(x, y)` in a ring `S` via
`φ : R →+* S`. -/
@[expose] public noncomputable def polyBivarEval {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x y : S) : R[X][X] →+* S :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom φ x) y

public theorem polyBivarEval_C_C {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x y : S) (a : R) :
    polyBivarEval φ x y (Polynomial.C (Polynomial.C a)) = φ a := by
  simp [polyBivarEval]

public theorem polyBivarEval_C_X {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x y : S) :
    polyBivarEval φ x y (Polynomial.C Polynomial.X) = x := by
  simp [polyBivarEval]

@[simp]
public theorem polyBivarEval_X {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x y : S) :
    polyBivarEval φ x y Polynomial.X = y := by
  simp [polyBivarEval]

@[simp]
public theorem polyBivarEval_C {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x y : S) (p : R[X]) :
    polyBivarEval φ x y (Polynomial.C p) = Polynomial.eval₂ φ x p := by
  simp [polyBivarEval]

private theorem map_polyBivarEval {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (φ : R →+* S) (ψ : S →+* T) (x y : S) (Q : R[X][X]) :
    ψ (polyBivarEval φ x y Q) = polyBivarEval (ψ.comp φ) (ψ x) (ψ y) Q := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n p =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, polyBivarEval_C, polyBivarEval_X]
    congr 1
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp [Polynomial.eval₂_add, map_add, hp₁, hp₂]
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]

/-! ### 2. Artinian Evaluation Homomorphism `A →+* (V ⧸ (π^L))[X]` -/

private theorem exists_lift_bivar {V κ : Type*} [CommRing V] [Field κ]
    (res : V →+* κ) (hres : Function.Surjective res) (P : κ[X][X]) :
    ∃ Q : V[X][X], Q.map (Polynomial.mapRingHom res) = P :=
  Polynomial.map_surjective _ (Polynomial.map_surjective res hres) P

private theorem dvd_CC_of_map_res_bivar_eq_zero {V κ : Type*} [CommRing V] [Field κ]
    {π : V} (res : V →+* κ) (hker : RingHom.ker res = Ideal.span {π}) (Q : V[X][X])
    (h0 : Q.map (Polynomial.mapRingHom res) = 0) :
    Polynomial.C (Polynomial.C π) ∣ Q := by
  have hall : ∀ n : ℕ, Polynomial.C π ∣ Q.coeff n := fun n ↦ by
    rw [← map_res_eq_zero_iff_dvd_C res hker]
    have := congrArg (fun p : κ[X][X] ↦ p.coeff n) h0
    simpa [Polynomial.coeff_map] using this
  refine ⟨∑ n ∈ Q.support, Polynomial.monomial n (Classical.choose (hall n)), ?_⟩
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ ?_
  rw [Polynomial.coeff_C_mul]
  have hsum : (∑ n ∈ Q.support, Polynomial.monomial n (Classical.choose (hall n))).coeff k =
      ∑ n ∈ Q.support, (Polynomial.monomial n (Classical.choose (hall n))).coeff k :=
    map_sum (Polynomial.lcoeff V[X] k) _ _
  rw [hsum]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  by_cases hk : k ∈ Q.support
  · simp only [hk, ↓reduceIte]
    exact Classical.choose_spec (hall k)
  · simp only [hk, ↓reduceIte, mul_zero]
    exact Polynomial.notMem_support_iff.mp hk

/-- **Artinian evaluation homomorphism**: for any `L ≥ 1`, given a `V`-subalgebra `A ⊆ K[X][X]`
with surjective reduction `ρ : A →+* κ[X][X]` of kernel `(π)`, there exists a ring hom
`ev : A →+* (DvrModPow V π L)[X]` preserving `V` and reducing modulo `π` to `a ↦ (ρ a).eval 0`. -/
public theorem exists_artinian_eval_hom {V K κ : Type*}
    [CommRing V]
    [Field K] [Algebra V K] [IsFractionRing V K]
    [Field κ] {π : V} (hπ : Irreducible π)
    (res : V →+* κ) (hres_surj : Function.Surjective res)
    (hker : RingHom.ker res = Ideal.span {π})
    (A : Subalgebra V K[X][X])
    (ρ : A →+* κ[X][X]) (hρ_surj : Function.Surjective ρ)
    (hρ_alg : ∀ a : V, ρ (algebraMap V A a) = Polynomial.C (Polynomial.C (res a)))
    (hρ_ker : RingHom.ker ρ = Ideal.span {algebraMap V A π})
    (L : ℕ) (hL : 0 < L) :
    ∃ ev : A →+* (DvrModPow V π L)[X],
      (∀ a : V, ev (algebraMap V A a) = Polynomial.C (dvrModMk π L a)) ∧
      (∀ a : A, (ev a).map (dvrModRes res hker hL) = (ρ a).eval 0) := by
  obtain ⟨U, hU⟩ := hρ_surj (Polynomial.C Polynomial.X)
  obtain ⟨W, hW⟩ := hρ_surj Polynomial.X
  let φ : V[X][X] →+* A := polyBivarEval (algebraMap V A) U W
  have hρ_φ : ∀ Q : V[X][X], ρ (φ Q) = Q.map (Polynomial.mapRingHom res) := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n p =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      simp only [φ, polyBivarEval_X, hW]
      congr 1
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        simp only [map_add, hp₁, hp₂]
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          map_mul, map_pow, Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X]
        simp only [polyBivarEval_C_C, polyBivarEval_C_X, hρ_alg, hU]
        simp
  have hπA_cancel : ∀ x y : A, algebraMap V A π * x = algebraMap V A π * y → x = y := by
    intro x y hxy
    ext1
    have hval := congrArg Subtype.val hxy
    have hπK : algebraMap V K π ≠ 0 :=
      fun h ↦ hπ.ne_zero (IsFractionRing.injective V K (h.trans (map_zero _).symm))
    have hCπ : (Polynomial.C (Polynomial.C (algebraMap V K π)) : K[X][X]) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (Polynomial.C_ne_zero.mpr hπK)
    have hmul : Polynomial.C (Polynomial.C (algebraMap V K π)) * (x : K[X][X]) =
        Polynomial.C (Polynomial.C (algebraMap V K π)) * (y : K[X][X]) := by
      simpa [Polynomial.algebraMap_apply] using hval
    exact mul_left_cancel₀ hCπ hmul
  have hsurj : ∀ k : ℕ, ∀ a : A, ∃ Q : V[X][X], ∃ b : A,
      a = φ Q + (algebraMap V A π) ^ k * b := by
    intro k
    induction k with
    | zero => intro a; exact ⟨0, a, by simp⟩
    | succ k ih =>
      intro a
      obtain ⟨Q₀, hQ₀⟩ := exists_lift_bivar res hres_surj (ρ a)
      have hdiff_ker : a - φ Q₀ ∈ RingHom.ker ρ := by
        rw [RingHom.mem_ker, map_sub, hρ_φ, hQ₀, sub_self]
      rw [hρ_ker, Ideal.mem_span_singleton] at hdiff_ker
      obtain ⟨a₁, ha₁⟩ := hdiff_ker
      obtain ⟨Q₁, b₁, hb₁⟩ := ih a₁
      refine ⟨Q₀ + Polynomial.C (Polynomial.C π) * Q₁, b₁, ?_⟩
      have hCC : φ (Polynomial.C (Polynomial.C π)) = algebraMap V A π := by simp [φ]
      rw [map_add, map_mul, hCC]
      have ha_eq : a = φ Q₀ + algebraMap V A π * a₁ := eq_add_of_sub_eq' ha₁
      rw [ha_eq, hb₁, mul_add, pow_succ']
      ring
  have hker_pow : ∀ k : ℕ, ∀ Q : V[X][X],
      (∃ b : A, φ Q = (algebraMap V A π) ^ k * b) →
      Polynomial.C (Polynomial.C (π ^ k)) ∣ Q := by
    intro k
    induction k with
    | zero => intro Q _; simp
    | succ k ih =>
      rintro Q ⟨b, hb⟩
      have hQ0 : Q.map (Polynomial.mapRingHom res) = 0 := by
        rw [← hρ_φ, hb, map_mul, map_pow, hρ_alg]
        have hπ0 : res π = 0 := (dvd_iff_res_eq_zero res hker π).mp dvd_rfl
        rw [hπ0, map_zero, map_zero, zero_pow (Nat.succ_ne_zero k), zero_mul]
      obtain ⟨Q', hQ'⟩ := dvd_CC_of_map_res_bivar_eq_zero res hker Q hQ0
      have hCC : φ (Polynomial.C (Polynomial.C π)) = algebraMap V A π := by simp [φ]
      have hb' : φ Q' = (algebraMap V A π) ^ k * b := by
        apply hπA_cancel
        have h1 : algebraMap V A π * φ Q' = φ Q := by rw [hQ', map_mul, hCC]
        rw [h1, hb, pow_succ', mul_assoc]
      obtain ⟨Q'', hQ''⟩ := ih Q' ⟨b, hb'⟩
      refine ⟨Q'', ?_⟩
      rw [hQ', hQ'', ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, pow_succ']
  let proj : V[X][X] →+* (DvrModPow V π L)[X] :=
    (Polynomial.mapRingHom (dvrModMk π L)).comp (Polynomial.evalRingHom 0)
  have hproj_apply : ∀ Q : V[X][X], proj Q = (Q.eval 0).map (dvrModMk π L) := fun _ ↦ rfl
  have hproj_ker : ∀ Q : V[X][X], Polynomial.C (Polynomial.C (π ^ L)) ∣ Q → proj Q = 0 := by
    rintro Q ⟨R, rfl⟩
    rw [hproj_apply, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.map_mul, Polynomial.map_C]
    have h0 : dvrModMk π L (π ^ L) = 0 := (dvrModMk_eq_zero_iff π L _).mpr dvd_rfl
    rw [h0, map_zero, zero_mul]
  have hwd : ∀ Q₁ Q₂ : V[X][X], ∀ b₁ b₂ : A,
      φ Q₁ + (algebraMap V A π) ^ L * b₁ = φ Q₂ + (algebraMap V A π) ^ L * b₂ →
      proj Q₁ = proj Q₂ := by
    intro Q₁ Q₂ b₁ b₂ heq
    have hdiff : φ (Q₁ - Q₂) = (algebraMap V A π) ^ L * (b₂ - b₁) := by
      rw [map_sub]
      linear_combination heq
    have hdvd := hker_pow L (Q₁ - Q₂) ⟨b₂ - b₁, hdiff⟩
    have h0 := hproj_ker (Q₁ - Q₂) hdvd
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  let evFn : A → (DvrModPow V π L)[X] := fun a ↦ proj (Classical.choose (hsurj L a))
  have hev_eq : ∀ a : A, ∀ Q : V[X][X], ∀ b : A,
      a = φ Q + (algebraMap V A π) ^ L * b → evFn a = proj Q := by
    intro a Q b hab
    obtain ⟨b', hb'⟩ := Classical.choose_spec (hsurj L a)
    exact hwd _ Q b' b (hb'.symm.trans hab)
  let ev : A →+* (DvrModPow V π L)[X] :=
    { toFun := evFn
      map_one' := by
        have h1 : (1 : A) = φ 1 + (algebraMap V A π) ^ L * 0 := by simp
        rw [hev_eq 1 1 0 h1, map_one]
      map_mul' := fun x y ↦ by
        set Qx := Classical.choose (hsurj L x)
        obtain ⟨bx, hbx⟩ := Classical.choose_spec (hsurj L x)
        set Qy := Classical.choose (hsurj L y)
        obtain ⟨by_, hby⟩ := Classical.choose_spec (hsurj L y)
        have hxy : x * y = φ (Qx * Qy) + (algebraMap V A π) ^ L *
            (φ Qx * by_ + φ Qy * bx + (algebraMap V A π) ^ L * (bx * by_)) := by
          rw [hbx, hby, map_mul]
          ring
        rw [hev_eq (x * y) (Qx * Qy) _ hxy, hev_eq x Qx bx hbx, hev_eq y Qy by_ hby, map_mul]
      map_zero' := by
        have h0 : (0 : A) = φ 0 + (algebraMap V A π) ^ L * 0 := by simp
        rw [hev_eq 0 0 0 h0, map_zero]
      map_add' := fun x y ↦ by
        set Qx := Classical.choose (hsurj L x)
        obtain ⟨bx, hbx⟩ := Classical.choose_spec (hsurj L x)
        set Qy := Classical.choose (hsurj L y)
        obtain ⟨by_, hby⟩ := Classical.choose_spec (hsurj L y)
        have hxy : x + y = φ (Qx + Qy) + (algebraMap V A π) ^ L * (bx + by_) := by
          rw [hbx, hby, map_add]
          ring
        rw [hev_eq (x + y) (Qx + Qy) _ hxy, hev_eq x Qx bx hbx, hev_eq y Qy by_ hby, map_add] }
  refine ⟨ev, ?_, ?_⟩
  · intro a
    have ha : algebraMap V A a = φ (Polynomial.C (Polynomial.C a)) +
        (algebraMap V A π) ^ L * 0 := by simp [φ]
    change evFn (algebraMap V A a) = _
    rw [hev_eq _ _ 0 ha, hproj_apply, Polynomial.eval_C, Polynomial.map_C]
  · intro a
    obtain ⟨b, hb⟩ := Classical.choose_spec (hsurj L a)
    set Q := Classical.choose (hsurj L a)
    have hρa : ρ a = Q.map (Polynomial.mapRingHom res) := by
      rw [hb, map_add, map_mul, map_pow, hρ_φ, hρ_alg]
      have hπ0 : res π = 0 := (dvd_iff_res_eq_zero res hker π).mp dvd_rfl
      rw [hπ0, map_zero, map_zero, zero_pow (Nat.ne_of_gt hL), zero_mul, add_zero]
    change (proj Q).map (dvrModRes res hker hL) = (ρ a).eval 0
    rw [hρa, hproj_apply, Polynomial.map_map]
    have hcomp : (dvrModRes res hker hL).comp (dvrModMk π L) = res := RingHom.ext fun _ ↦ rfl
    rw [hcomp, ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_map, Polynomial.coe_mapRingHom]

/-! ### 3. Free Rank-`m` Basis over `(V ⧸ (π^L))[X]` and `κ[X]` -/

/-- Evaluation of a coefficient vector `c : Fin m → R[X]` at `x : R[X]` in the basis
`1, X, ..., X^{m-1}`: `∑ i : Fin m, (c i).comp x * X ^ i.1`. -/
@[expose] public noncomputable def polyBasisEval {R : Type*} [CommRing R] {m : ℕ} (x : R[X])
    (c : Fin m → R[X]) : R[X] :=
  ∑ i : Fin m, (c i).comp x * Polynomial.X ^ i.1

@[simp]
public theorem polyBasisEval_zero {R : Type*} [CommRing R] {m : ℕ} (x : R[X]) :
    polyBasisEval x (0 : Fin m → R[X]) = 0 := by
  simp [polyBasisEval]

public theorem polyBasisEval_add {R : Type*} [CommRing R] {m : ℕ} (x : R[X])
    (c₁ c₂ : Fin m → R[X]) :
    polyBasisEval x (c₁ + c₂) = polyBasisEval x c₁ + polyBasisEval x c₂ := by
  simp only [polyBasisEval, Pi.add_apply, Polynomial.add_comp, add_mul, Finset.sum_add_distrib]

public theorem polyBasisEval_sub {R : Type*} [CommRing R] {m : ℕ} (x : R[X])
    (c₁ c₂ : Fin m → R[X]) :
    polyBasisEval x (c₁ - c₂) = polyBasisEval x c₁ - polyBasisEval x c₂ := by
  simp only [polyBasisEval, Pi.sub_apply, Polynomial.sub_comp, sub_mul, Finset.sum_sub_distrib]

public theorem polyBasisEval_smul_comp {R : Type*} [CommRing R] {m : ℕ} (x : R[X])
    (p : R[X]) (c : Fin m → R[X]) :
    polyBasisEval x (fun i ↦ p * c i) = p.comp x * polyBasisEval x c := by
  simp only [polyBasisEval, Polynomial.mul_comp, mul_assoc, Finset.mul_sum]

public theorem map_polyBasisEval {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (x : R[X]) (c : Fin m → R[X]) :
    (polyBasisEval x c).map φ = polyBasisEval (x.map φ) (fun i ↦ (c i).map φ) := by
  simp only [polyBasisEval, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_comp,
    Polynomial.map_pow, Polynomial.map_X]

/-- Over a field `κ`, if `f : κ[X]` has positive degree `m = f.natDegree`, then `κ[X]` is free
of rank `m` over `κ[f]` with basis `1, X, ..., X^{m-1}`. -/
public theorem bijective_polyBasisEval_field {κ : Type*} [Field κ] (f : κ[X])
    (hf : 0 < f.natDegree) :
    Function.Bijective (polyBasisEval (m := f.natDegree) f) := by
  classical
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hf
  set m := f.natDegree
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  let f₁ : κ[X] := Polynomial.C f.leadingCoeff⁻¹ * f
  have hf₁_monic : f₁.Monic := by
    dsimp only [f₁]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hlc
  have hf₁_deg : f₁.natDegree = m := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc)]
  constructor
  · -- Injectivity: distinct terms `(c i).comp f * X^i` have distinct `natDegree`s mod `m`.
    intro c₁ c₂ hEq
    have h0 : polyBasisEval f (c₁ - c₂) = 0 := by
      rw [polyBasisEval_sub, hEq, sub_self]
    suffices hc : c₁ - c₂ = 0 by exact sub_eq_zero.mp hc
    by_contra hne
    set d := c₁ - c₂
    have hex : ∃ i : Fin m, d i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (_root_.funext fun i ↦ hall i)
    let S : Finset (Fin m) := Finset.univ.filter fun i ↦ d i ≠ 0
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let degFn : Fin m → ℕ := fun i ↦ ((d i).comp f * Polynomial.X ^ i.1).natDegree
    have hdeg_eq : ∀ i ∈ S, degFn i = (d i).natDegree * m + i.1 := by
      intro i hi
      have hdi : d i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hcomp_ne : (d i).comp f ≠ 0 := by
        intro hc0
        have hdeg_c := Polynomial.natDegree_comp (p := d i) (q := f)
        by_cases hd0 : (d i).natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.C_comp] at hc0
          exact hdi (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc0])
        · rw [hc0, Polynomial.natDegree_zero] at hdeg_c
          change 0 = (d i).natDegree * m at hdeg_c
          have : 0 < (d i).natDegree * m := Nat.mul_pos (Nat.pos_of_ne_zero hd0) hf
          omega
      rw [show degFn i = ((d i).comp f * Polynomial.X ^ i.1).natDegree from rfl,
        Polynomial.natDegree_mul hcomp_ne (pow_ne_zero _ Polynomial.X_ne_zero),
        Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
    obtain ⟨i₀, hi₀S, hi₀_max⟩ := Finset.exists_max_image S degFn hS
    have hdeg_strict : ∀ i ∈ S, i ≠ i₀ → degFn i < degFn i₀ := by
      intro i hi hne_i
      have hle := hi₀_max i hi
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        rw [hdeg_eq i hi, hdeg_eq i₀ hi₀S] at heq
        have hmod := congrArg (· % m) heq
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2,
          Nat.mod_eq_of_lt i₀.2] at hmod
        exact hne_i (Fin.ext hmod)
    have hcoeff0 : (polyBasisEval f d).coeff (degFn i₀) = 0 := by rw [h0, Polynomial.coeff_zero]
    have hsum_coeff : (polyBasisEval f d).coeff (degFn i₀) =
        ∑ i : Fin m, ((d i).comp f * Polynomial.X ^ i.1).coeff (degFn i₀) :=
      map_sum (Polynomial.lcoeff κ (degFn i₀)) _ _
    rw [hsum_coeff, Finset.sum_eq_single i₀] at hcoeff0
    · have hne0 : (d i₀).comp f * Polynomial.X ^ i₀.1 ≠ 0 := by
        have hdi₀ : d i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
        have hcomp_ne : (d i₀).comp f ≠ 0 := by
          intro hc0
          by_cases hd0 : (d i₀).natDegree = 0
          · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.C_comp] at hc0
            exact hdi₀ (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc0])
          · have hdeg_c := Polynomial.natDegree_comp (p := d i₀) (q := f)
            rw [hc0, Polynomial.natDegree_zero] at hdeg_c
            change 0 = (d i₀).natDegree * m at hdeg_c
            have : 0 < (d i₀).natDegree * m := Nat.mul_pos (Nat.pos_of_ne_zero hd0) hf
            omega
        exact mul_ne_zero hcomp_ne (pow_ne_zero _ Polynomial.X_ne_zero)
      exact Polynomial.leadingCoeff_ne_zero.mpr hne0 hcoeff0
    · intro i _ hi_ne
      by_cases hiS : i ∈ S
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_strict i hiS hi_ne)
      · have hdi0 : d i = 0 := by
          by_contra h
          exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        simp [hdi0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · -- Surjectivity by strong induction on `h.natDegree`.
    intro h
    suffices hs : ∀ n : ℕ, ∀ p : κ[X], p.natDegree ≤ n →
        ∃ c : Fin m → κ[X], polyBasisEval f c = p from hs h.natDegree h le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p hp
      by_cases hlt : p.natDegree < m
      · refine ⟨fun i ↦ Polynomial.C (p.coeff i.1), ?_⟩
        simp only [polyBasisEval, Polynomial.C_comp]
        ext k
        have hsum : (∑ i : Fin m, Polynomial.C (p.coeff i.1) * Polynomial.X ^ i.1).coeff k =
            ∑ i : Fin m, (Polynomial.C (p.coeff i.1) * Polynomial.X ^ i.1).coeff k :=
          map_sum (Polynomial.lcoeff κ k) _ _
        rw [hsum]
        by_cases hk : k < m
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro i _ hi
            rw [Polynomial.coeff_C_mul_X_pow]
            have : k ≠ i.1 := fun h ↦ hi (Fin.ext h.symm)
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [Polynomial.coeff_C_mul_X_pow]
          have : k ≠ i.1 := by omega
          simp [this]
      · set q := p /ₘ f₁
        set r := p %ₘ f₁
        have hdiv : r + f₁ * q = p := Polynomial.modByMonic_add_div p f₁
        have hr_deg : r.natDegree < m := by
          have hlt' := Polynomial.degree_modByMonic_lt p hf₁_monic
          by_cases hr0 : r = 0
          · rw [hr0, Polynomial.natDegree_zero]; exact hf
          · rw [Polynomial.degree_eq_natDegree hr0,
              Polynomial.degree_eq_natDegree hf₁_monic.ne_zero, hf₁_deg, Nat.cast_lt] at hlt'
            exact hlt'
        have hq_deg : q.natDegree < n := by
          have hq_eq : q.natDegree = p.natDegree - m := by
            rw [← hf₁_deg]
            exact Polynomial.natDegree_divByMonic p hf₁_monic
          omega
        obtain ⟨cq, hcq⟩ := ih q.natDegree hq_deg q le_rfl
        let cr : Fin m → κ[X] := fun i ↦ Polynomial.C (r.coeff i.1)
        have hcr : polyBasisEval f cr = r := by
          simp only [polyBasisEval, cr, Polynomial.C_comp]
          ext k
          have hsum : (∑ i : Fin m, Polynomial.C (r.coeff i.1) * Polynomial.X ^ i.1).coeff k =
              ∑ i : Fin m, (Polynomial.C (r.coeff i.1) * Polynomial.X ^ i.1).coeff k :=
            map_sum (Polynomial.lcoeff κ k) _ _
          rw [hsum]
          by_cases hk : k < m
          · rw [Finset.sum_eq_single ⟨k, hk⟩]
            · simp
            · intro i _ hi
              rw [Polynomial.coeff_C_mul_X_pow]
              have : k ≠ i.1 := fun h ↦ hi (Fin.ext h.symm)
              simp [this]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rw [Polynomial.coeff_C_mul_X_pow]
            have : k ≠ i.1 := by omega
            simp [this]
        refine ⟨fun i ↦ cr i + (Polynomial.C f.leadingCoeff⁻¹ * Polynomial.X) * cq i, ?_⟩
        rw [show (fun i ↦ cr i + (Polynomial.C f.leadingCoeff⁻¹ * Polynomial.X) * cq i) =
            cr + (fun i ↦ (Polynomial.C f.leadingCoeff⁻¹ * Polynomial.X) * cq i) from rfl,
          polyBasisEval_add, polyBasisEval_smul_comp, hcr, hcq]
        have hcomp_f1 : (Polynomial.C f.leadingCoeff⁻¹ * Polynomial.X).comp f = f₁ := by
          simp [f₁]
        rw [hcomp_f1, hdiv]

/-- Over `R_L = V ⧸ (π^L)`, if `x : R_L[X]` reduces mod `π` to `f : κ[X]` of positive degree `m`,
then `R_L[X]` is free of rank `m` over `R_L[x]` with basis `1, X, ..., X^{m-1}`. -/
public theorem bijective_polyBasisEval_modPow {V κ : Type*} [CommRing V] [IsDomain V]
    [Field κ] {π : V} (hπ0 : π ≠ 0)
    (res : V →+* κ) (hres_surj : Function.Surjective res)
    (hker : RingHom.ker res = Ideal.span {π})
    {L : ℕ} (hL : 0 < L) (x : (DvrModPow V π L)[X]) (f : κ[X])
    (hx : x.map (dvrModRes res hker hL) = f) (hf : 0 < f.natDegree) :
    Function.Bijective (polyBasisEval (m := f.natDegree) x) := by
  set m := f.natDegree
  have hfield := bijective_polyBasisEval_field f hf
  let qL := dvrModMk π L
  let rL := dvrModRes res hker hL
  have hlift_poly : ∀ p : κ[X], ∃ q : (DvrModPow V π L)[X], q.map rL = p := by
    intro p
    obtain ⟨qV, hqV⟩ := Polynomial.map_surjective res hres_surj p
    refine ⟨qV.map qL, ?_⟩
    rw [Polynomial.map_map]
    have hcomp : rL.comp qL = res := RingHom.ext fun _ ↦ rfl
    rw [hcomp, hqV]
  have hdvd_of_map_zero : ∀ p : (DvrModPow V π L)[X], p.map rL = 0 →
      ∃ q : (DvrModPow V π L)[X], p = Polynomial.C (qL π) * q := by
    intro p hp0
    obtain ⟨pV, rfl⟩ := Polynomial.map_surjective qL (dvrModMk_surjective π L) p
    rw [Polynomial.map_map] at hp0
    have hcomp : rL.comp qL = res := RingHom.ext fun _ ↦ rfl
    rw [hcomp] at hp0
    obtain ⟨qV, hqV⟩ := (map_res_eq_zero_iff_dvd_C res hker pV).mp hp0
    refine ⟨qV.map qL, ?_⟩
    rw [hqV, Polynomial.map_mul, Polynomial.map_C]
  constructor
  · -- Injectivity: show by induction on `k ≤ L` that `C (qL π)^k ∣ (c₁ - c₂) i`.
    intro c₁ c₂ heq
    have h0 : polyBasisEval x (c₁ - c₂) = 0 := by
      rw [polyBasisEval_sub, heq, sub_self]
    suffices hpow : ∀ k ≤ L, ∀ i : Fin m,
        ∃ d : (DvrModPow V π L)[X], (c₁ - c₂) i = Polynomial.C (qL (π ^ k)) * d by
      refine _root_.funext fun i ↦ ?_
      obtain ⟨d, hd⟩ := hpow L le_rfl i
      have hπL : qL (π ^ L) = 0 := (dvrModMk_eq_zero_iff π L _).mpr dvd_rfl
      rw [hπL, map_zero, zero_mul] at hd
      exact sub_eq_zero.mp hd
    intro k hk
    induction k with
    | zero => intro i; exact ⟨(c₁ - c₂) i, by simp⟩
    | succ k ih =>
      have hk_le : k ≤ L := by omega
      have hex := ih hk_le
      let d : Fin m → (DvrModPow V π L)[X] := fun i ↦ Classical.choose (hex i)
      have hd : ∀ i : Fin m, (c₁ - c₂) i = Polynomial.C (qL (π ^ k)) * d i :=
        fun i ↦ Classical.choose_spec (hex i)
      have hmul0 : Polynomial.C (qL (π ^ k)) * polyBasisEval x d = 0 := by
        have hEq : c₁ - c₂ = fun i ↦ Polynomial.C (qL (π ^ k)) * d i :=
          _root_.funext fun i ↦ hd i
        rw [hEq, polyBasisEval_smul_comp, Polynomial.C_comp] at h0
        exact h0
      -- Every coefficient of `polyBasisEval x d` is killed by `qL (π ^ k)`,
      -- hence divisible by `π`.
      have hmap0 : (polyBasisEval x d).map rL = 0 := by
        obtain ⟨pV, hpV⟩ := Polynomial.map_surjective qL (dvrModMk_surjective π L)
          (polyBasisEval x d)
        rw [← hpV, Polynomial.map_map]
        have hcomp : rL.comp qL = res := RingHom.ext fun _ ↦ rfl
        rw [hcomp]
        ext n
        rw [Polynomial.coeff_map, Polynomial.coeff_zero]
        have hc0 : (Polynomial.C (qL (π ^ k)) * pV.map qL).coeff n = 0 := by
          rw [hpV, hmul0, Polynomial.coeff_zero]
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, ← map_mul] at hc0
        have hdvd := (dvrModMk_mul_pow_eq_zero_iff hπ0 hk_le (pV.coeff n)).mp hc0
        have hπ_dvd : π ∣ pV.coeff n := dvd_trans (dvd_pow_self π (by omega)) hdvd
        exact (dvd_iff_res_eq_zero res hker (pV.coeff n)).mp hπ_dvd
      rw [map_polyBasisEval, hx] at hmap0
      have hd_map0 : (fun i ↦ (d i).map rL) = 0 :=
        hfield.1 (by simpa [polyBasisEval_zero] using hmap0)
      intro i
      have hdi0 : (d i).map rL = 0 := congrFun hd_map0 i
      obtain ⟨e, he⟩ := hdvd_of_map_zero (d i) hdi0
      refine ⟨e, ?_⟩
      rw [hd i, he, ← mul_assoc, ← map_mul, ← map_mul, pow_succ]
  · -- Surjectivity: show by induction on `k ≤ L` that `h - polyBasisEval x c ∈ (qL (π^k))`.
    intro h
    suffices hstep : ∀ k ≤ L, ∃ c : Fin m → (DvrModPow V π L)[X],
        ∃ rem : (DvrModPow V π L)[X],
          h = polyBasisEval x c + Polynomial.C (qL (π ^ k)) * rem by
      obtain ⟨c, rem, hrem⟩ := hstep L le_rfl
      have hπL : qL (π ^ L) = 0 := (dvrModMk_eq_zero_iff π L _).mpr dvd_rfl
      rw [hπL, map_zero, zero_mul, add_zero] at hrem
      exact ⟨c, hrem.symm⟩
    intro k hk
    induction k with
    | zero => exact ⟨0, h, by simp⟩
    | succ k ih =>
      obtain ⟨c, rem, hrem⟩ := ih (by omega)
      obtain ⟨c₀κ, hc₀κ⟩ := hfield.2 (rem.map rL)
      let c₀ : Fin m → (DvrModPow V π L)[X] :=
        fun i ↦ Classical.choose (hlift_poly (c₀κ i))
      have hc₀ : ∀ i : Fin m, (c₀ i).map rL = c₀κ i :=
        fun i ↦ Classical.choose_spec (hlift_poly _)
      have hdiff0 : (rem - polyBasisEval x c₀).map rL = 0 := by
        rw [Polynomial.map_sub, map_polyBasisEval, hx]
        simp only [hc₀, hc₀κ, sub_self]
      obtain ⟨rem', hrem'⟩ := hdvd_of_map_zero (rem - polyBasisEval x c₀) hdiff0
      refine ⟨c + fun i ↦ Polynomial.C (qL (π ^ k)) * c₀ i, rem', ?_⟩
      rw [polyBasisEval_add, polyBasisEval_smul_comp, Polynomial.C_comp]
      have hrem_eq : rem = polyBasisEval x c₀ + Polynomial.C (qL π) * rem' :=
        eq_add_of_sub_eq' hrem'
      rw [hrem, hrem_eq, mul_add, ← mul_assoc, ← map_mul, ← map_mul, pow_succ]
      ring

/-! ### 4. Lifted Multiplication Matrix `Mlift` -/

/-- Mapping a matrix polynomial evaluation through a ring homomorphism `φ : R →+* S`. -/
public theorem map_aeval_matrix {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (M : Matrix (Fin m) (Fin m) R) (P : R[X]) :
    (Polynomial.aeval M P).map φ = Polynomial.aeval (M.map φ) (P.map φ) := by
  have hmap_add : ∀ A B : Matrix (Fin m) (Fin m) R, (A + B).map φ = A.map φ + B.map φ :=
    fun A B ↦ Matrix.ext fun i j ↦ map_add φ (A i j) (B i j)
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, map_add, hmap_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    have hmap_mul : ∀ A B : Matrix (Fin m) (Fin m) R, (A * B).map φ = A.map φ * B.map φ :=
      fun A B ↦ RingHom.mapMatrix_apply φ (A * B) ▸ map_mul φ.mapMatrix A B
    have hmap_pow : ∀ k : ℕ, (M ^ k).map φ = (M.map φ) ^ k := fun k ↦
      RingHom.mapMatrix_apply φ (M ^ k) ▸ map_pow φ.mapMatrix M k
    rw [hmap_mul, hmap_pow]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, apply_ite φ]

/-- Matrix representation of multiplication by an element `a : R[X]` in the basis
`1, X, ..., X^{m-1}` over `R[x]`. -/
private theorem multMatrix_mul_repr {R : Type*} [CommRing R] {m : ℕ} (x : R[X])
    (a b : R[X]) (Ma Mb : Matrix (Fin m) (Fin m) R[X])
    (ha : ∀ j : Fin m, a * Polynomial.X ^ j.1 = polyBasisEval x (fun i ↦ Ma i j))
    (hb : ∀ j : Fin m, b * Polynomial.X ^ j.1 = polyBasisEval x (fun i ↦ Mb i j)) :
    ∀ j : Fin m, (a * b) * Polynomial.X ^ j.1 = polyBasisEval x (fun i ↦ (Ma * Mb) i j) := by
  have hsum_comp : ∀ (s : Finset (Fin m)) (g : Fin m → R[X]),
      (∑ k ∈ s, g k).comp x = ∑ k ∈ s, (g k).comp x := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp
    | cons k s hk ih => rw [Finset.sum_cons, Polynomial.add_comp, ih, Finset.sum_cons]
  intro j
  calc (a * b) * Polynomial.X ^ j.1
      = a * (b * Polynomial.X ^ j.1) := mul_assoc _ _ _
    _ = a * ∑ k : Fin m, (Mb k j).comp x * Polynomial.X ^ k.1 := by rw [hb j]; rfl
    _ = ∑ k : Fin m, (Mb k j).comp x * (a * Polynomial.X ^ k.1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : Fin m, (Mb k j).comp x *
          ∑ i : Fin m, (Ma i k).comp x * Polynomial.X ^ i.1 := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [ha k]; rfl
    _ = ∑ i : Fin m, (∑ k : Fin m, (Ma i k).comp x * (Mb k j).comp x) * Polynomial.X ^ i.1 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = polyBasisEval x (fun i ↦ (Ma * Mb) i j) := by
        simp only [polyBasisEval, Matrix.mul_apply, hsum_comp, Polynomial.mul_comp]

private theorem multMatrix_aeval_repr {R : Type*} [CommRing R] {m : ℕ} (x y : R[X])
    (M : Matrix (Fin m) (Fin m) R[X])
    (hy : ∀ j : Fin m, y * Polynomial.X ^ j.1 = polyBasisEval x (fun i ↦ M i j))
    (P : R[X][X]) :
    ∀ j : Fin m, (polyBivarEval Polynomial.C x y P) * Polynomial.X ^ j.1 =
      polyBasisEval x (fun i ↦ (Polynomial.aeval M P) i j) := by
  have hpow : ∀ n : ℕ, ∀ j : Fin m,
      y ^ n * Polynomial.X ^ j.1 = polyBasisEval x (fun i ↦ (M ^ n) i j) := by
    intro n
    induction n with
    | zero =>
      intro j
      simp only [pow_zero, one_mul, polyBasisEval, Matrix.one_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ n ih =>
      intro j
      rw [pow_succ', pow_succ']
      exact multMatrix_mul_repr x y (y ^ n) M (M ^ n) hy ih j
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    intro j
    rw [map_add, add_mul, map_add, hp j, hq j, ← polyBasisEval_add]
    rfl
  | monomial n p =>
    intro j
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polyBivarEval_C, polyBivarEval_X,
      map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    have hev_p : Polynomial.eval₂ Polynomial.C x p = p.comp x := rfl
    rw [hev_p, mul_assoc, hpow n j, ← polyBasisEval_smul_comp]
    congr 1
    refine _root_.funext fun i ↦ ?_
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]

/-- **Lifted multiplication matrix**: for `L > 0`, lifts multiplication by `ev Y` on
`(V ⧸ (π^L))[u]` over `(V ⧸ (π^L))[X]` to a matrix `Mlift : Matrix (Fin m) (Fin m) V[X]` such that
whenever `Z ∈ A` and `Q ∈ V[X][X]` satisfy `π^R * Z = Q(X, Y)` with `R < L`, `aeval Mlift Q` is
divisible by `π^R` in `Matrix (Fin m) (Fin m) V[X]`, and `(π^{-R} aeval Mlift Q) mod π` is the
multiplication matrix of `(ρ Z).eval 0` on `κ[u]` over `κ[f]`. -/
public theorem exists_multMatrix_lift {V K κ : Type*}
    [CommRing V] [IsDomain V]
    [Field K] [Algebra V K] [IsFractionRing V K]
    [Field κ] {π : V} (hπ : Irreducible π)
    (res : V →+* κ) (hres_surj : Function.Surjective res)
    (hker : RingHom.ker res = Ideal.span {π})
    (A : Subalgebra V K[X][X])
    (hX : Polynomial.C Polynomial.X ∈ A) (hY : Polynomial.X ∈ A)
    (ρ : A →+* κ[X][X]) (hρ_surj : Function.Surjective ρ)
    (hρ_alg : ∀ a : V, ρ (algebraMap V A a) = Polynomial.C (Polynomial.C (res a)))
    (hρ_ker : RingHom.ker ρ = Ideal.span {algebraMap V A π})
    (f : κ[X]) (hf : 0 < f.natDegree) (hρX : ρ ⟨Polynomial.C Polynomial.X, hX⟩ = Polynomial.C f)
    (L : ℕ) (hL : 0 < L) :
    ∃ Mlift : Matrix (Fin f.natDegree) (Fin f.natDegree) V[X],
      ∀ (Z : A) (Q : V[X][X]) (R : ℕ), R < L →
        Polynomial.C (Polynomial.C (algebraMap V K (π ^ R))) * (Z : K[X][X]) =
          Q.map (Polynomial.mapRingHom (algebraMap V K)) →
        ∃ N : Matrix (Fin f.natDegree) (Fin f.natDegree) V[X],
          Polynomial.aeval Mlift Q = Polynomial.C (π ^ R) • N ∧
          ∀ j : Fin f.natDegree,
            (ρ Z).eval 0 * Polynomial.X ^ j.1 =
              polyBasisEval f (fun i ↦ (N i j).map res) := by
  set m := f.natDegree
  obtain ⟨ev, hev_alg, hev_res⟩ :=
    exists_artinian_eval_hom hπ res hres_surj hker A ρ hρ_surj hρ_alg hρ_ker L hL
  let qL := dvrModMk π L
  let rL := dvrModRes res hker hL
  let xL : (DvrModPow V π L)[X] := ev ⟨Polynomial.C Polynomial.X, hX⟩
  let yL : (DvrModPow V π L)[X] := ev ⟨Polynomial.X, hY⟩
  have hxL_res : xL.map rL = f := by
    rw [hev_res, hρX, Polynomial.eval_C]
  have hbij := bijective_polyBasisEval_modPow hπ.ne_zero res hres_surj hker hL xL f hxL_res hf
  let ML : Matrix (Fin m) (Fin m) (DvrModPow V π L)[X] :=
    Matrix.of fun i j ↦ Classical.choose (hbij.2 (yL * Polynomial.X ^ j.1)) i
  have hML : ∀ j : Fin m, yL * Polynomial.X ^ j.1 = polyBasisEval xL (fun i ↦ ML i j) :=
    fun j ↦ (Classical.choose_spec (hbij.2 (yL * Polynomial.X ^ j.1))).symm
  have hlift_M : ∀ p : (DvrModPow V π L)[X], ∃ q : V[X], q.map qL = p :=
    Polynomial.map_surjective qL (dvrModMk_surjective π L)
  let Mlift : Matrix (Fin m) (Fin m) V[X] :=
    Matrix.of fun i j ↦ Classical.choose (hlift_M (ML i j))
  have hMlift_map : Mlift.map (Polynomial.mapRingHom qL) = ML := by
    refine Matrix.ext fun i j ↦ ?_
    exact Classical.choose_spec (hlift_M (ML i j))
  refine ⟨Mlift, ?_⟩
  intro Z Q R hRL hQZ
  -- Step 1: relate `Q(X, Y)` in `A` to `polyBivarEval Polynomial.C xL yL (Q mod π^L)` under `ev`.
  have hQ_mem : Q.map (Polynomial.mapRingHom (algebraMap V K)) ∈ A := by
    rw [← hQZ]
    exact mul_mem (A.algebraMap_mem (π ^ R)) Z.2
  have hev_Q : ev ⟨Q.map (Polynomial.mapRingHom (algebraMap V K)), hQ_mem⟩ =
      polyBivarEval Polynomial.C xL yL (Q.map (Polynomial.mapRingHom qL)) := by
    have hp_mem : ∀ p : V[X], Polynomial.C (p.map (algebraMap V K)) ∈ A := by
      intro p
      induction p using Polynomial.induction_on' with
      | add a b ha hb => rw [Polynomial.map_add, map_add]; exact add_mem ha hb
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow]
        exact mul_mem (A.algebraMap_mem c) (pow_mem hX k)
    have hev_C : ∀ p : V[X], ev ⟨Polynomial.C (p.map (algebraMap V K)), hp_mem p⟩ =
        Polynomial.eval₂ Polynomial.C xL (p.map qL) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add a b ha hb =>
        have heq' : (⟨Polynomial.C ((a + b).map (algebraMap V K)), hp_mem (a + b)⟩ : A) =
            ⟨_, hp_mem a⟩ + ⟨_, hp_mem b⟩ :=
          Subtype.ext (by simp only [Subalgebra.coe_add, Polynomial.map_add, map_add])
        rw [heq', map_add, ha, hb, Polynomial.map_add, Polynomial.eval₂_add]
      | monomial k c =>
        have heq' : (⟨Polynomial.C ((Polynomial.monomial k c).map (algebraMap V K)),
            hp_mem (Polynomial.monomial k c)⟩ : A) =
              algebraMap V A c * ⟨Polynomial.C Polynomial.X, hX⟩ ^ k := by
          apply Subtype.ext
          simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
            Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul,
            map_pow]
          rfl
        rw [heq', map_mul, map_pow, hev_alg, ← Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    have h1 : ∀ P : V[X][X], ∃ hmem : P.map (Polynomial.mapRingHom (algebraMap V K)) ∈ A,
        ev ⟨P.map (Polynomial.mapRingHom (algebraMap V K)), hmem⟩ =
          polyBivarEval Polynomial.C xL yL (P.map (Polynomial.mapRingHom qL)) := by
      intro P
      induction P using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        obtain ⟨hm₁, he₁⟩ := hp₁
        obtain ⟨hm₂, he₂⟩ := hp₂
        have hm12 : (p₁ + p₂).map (Polynomial.mapRingHom (algebraMap V K)) ∈ A := by
          rw [Polynomial.map_add]; exact add_mem hm₁ hm₂
        refine ⟨hm12, ?_⟩
        have hsub : (⟨(p₁ + p₂).map (Polynomial.mapRingHom (algebraMap V K)), hm12⟩ : A) =
            ⟨p₁.map _, hm₁⟩ + ⟨p₂.map _, hm₂⟩ :=
          Subtype.ext (by simp only [Subalgebra.coe_add, Polynomial.map_add])
        rw [hsub, map_add, he₁, he₂, Polynomial.map_add, map_add]
      | monomial n p =>
        have hm : (Polynomial.monomial n p).map (Polynomial.mapRingHom (algebraMap V K)) ∈ A := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_pow, Polynomial.map_X, Polynomial.coe_mapRingHom]
          exact mul_mem (hp_mem p) (pow_mem hY n)
        refine ⟨hm, ?_⟩
        have hsub : (⟨(Polynomial.monomial n p).map (Polynomial.mapRingHom (algebraMap V K)),
            hm⟩ : A) = ⟨Polynomial.C (p.map (algebraMap V K)), hp_mem p⟩ *
              ⟨Polynomial.X, hY⟩ ^ n := by
          apply Subtype.ext
          simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
            Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.coe_mapRingHom]
        rw [hsub, map_mul, map_pow, hev_C p]
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.coe_mapRingHom, map_mul, map_pow,
          polyBivarEval_C, polyBivarEval_X]
    obtain ⟨_, he⟩ := h1 Q
    exact he
  -- Step 2: compute the multiplication matrix `NL` of `ev Z` over `R_L[xL]` and lift to `N₀`.
  let NL : Matrix (Fin m) (Fin m) (DvrModPow V π L)[X] :=
    Matrix.of fun i j ↦ Classical.choose (hbij.2 (ev Z * Polynomial.X ^ j.1)) i
  have hNL : ∀ j : Fin m, ev Z * Polynomial.X ^ j.1 = polyBasisEval xL (fun i ↦ NL i j) :=
    fun j ↦ (Classical.choose_spec (hbij.2 (ev Z * Polynomial.X ^ j.1))).symm
  let N₀ : Matrix (Fin m) (Fin m) V[X] :=
    Matrix.of fun i j ↦ Classical.choose (hlift_M (NL i j))
  have hN₀_map : N₀.map (Polynomial.mapRingHom qL) = NL := by
    refine Matrix.ext fun i j ↦ ?_
    exact Classical.choose_spec (hlift_M (NL i j))
  -- Step 3: show `(aeval Mlift Q) mod π^L = (C (π^R) • N₀) mod π^L`.
  have hmat_mod : (Polynomial.aeval Mlift Q).map (Polynomial.mapRingHom qL) =
      (Polynomial.C (π ^ R) • N₀).map (Polynomial.mapRingHom qL) := by
    have hQZ_A : algebraMap V A (π ^ R) * Z =
        ⟨Q.map (Polynomial.mapRingHom (algebraMap V K)), hQ_mem⟩ := Subtype.ext hQZ
    have hev_QZ : Polynomial.C (qL (π ^ R)) * ev Z =
        polyBivarEval Polynomial.C xL yL (Q.map (Polynomial.mapRingHom qL)) := by
      rw [← hev_Q, ← hQZ_A, map_mul, hev_alg]
    have hQ_repr := multMatrix_aeval_repr xL yL ML hML (Q.map (Polynomial.mapRingHom qL))
    refine Matrix.ext fun i j ↦ ?_
    have hcol : (fun k ↦ ((Polynomial.aeval Mlift Q).map (Polynomial.mapRingHom qL)) k j) =
        (fun k ↦ ((Polynomial.C (π ^ R) • N₀).map (Polynomial.mapRingHom qL)) k j) := by
      apply hbij.1
      have hC_comp : Polynomial.C (qL (π ^ R)) = (Polynomial.C (qL (π ^ R))).comp xL :=
        Polynomial.C_comp.symm
      rw [map_aeval_matrix (Polynomial.mapRingHom qL) Mlift Q, hMlift_map, ← hQ_repr j, ← hev_QZ,
        mul_assoc, hNL j, hC_comp, ← polyBasisEval_smul_comp]
      congr 1
      refine _root_.funext fun k ↦ ?_
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coe_mapRingHom,
        Polynomial.map_mul, Polynomial.map_C]
      have hN₀k : (N₀ k j).map qL = NL k j := by
        simpa [Matrix.map_apply] using congrFun (congrFun hN₀_map k) j
      rw [hN₀k]
    exact congrFun hcol i
  -- Step 4: write `aeval Mlift Q - C (π^R) • N₀ = C (π^L) • E` over `V[X]`.
  have hdiff_dvd : ∀ i j : Fin m,
      Polynomial.C (π ^ L) ∣ (Polynomial.aeval Mlift Q i j - Polynomial.C (π ^ R) * N₀ i j) := by
    intro i j
    set p := Polynomial.aeval Mlift Q i j - Polynomial.C (π ^ R) * N₀ i j
    have hp0 : p.map qL = 0 := by
      have hij := congrFun (congrFun hmat_mod i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        Polynomial.coe_mapRingHom] at hij
      rw [Polynomial.map_sub, hij, sub_self]
    have hall : ∀ n : ℕ, π ^ L ∣ p.coeff n := fun n ↦ by
      rw [← dvrModMk_eq_zero_iff]
      have := congrArg (fun r : (DvrModPow V π L)[X] ↦ r.coeff n) hp0
      simpa [Polynomial.coeff_map] using this
    refine ⟨∑ n ∈ p.support, Polynomial.monomial n (Classical.choose (hall n)), ?_⟩
    ext k
    rw [Polynomial.coeff_C_mul]
    have hsum : (∑ n ∈ p.support, Polynomial.monomial n (Classical.choose (hall n))).coeff k =
        ∑ n ∈ p.support, (Polynomial.monomial n (Classical.choose (hall n))).coeff k :=
      map_sum (Polynomial.lcoeff V k) _ _
    rw [hsum]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hk : k ∈ p.support
    · simp only [hk, ↓reduceIte]
      exact Classical.choose_spec (hall k)
    · simp only [hk, ↓reduceIte, mul_zero]
      exact Polynomial.notMem_support_iff.mp hk
  let E : Matrix (Fin m) (Fin m) V[X] :=
    Matrix.of fun i j ↦ Classical.choose (hdiff_dvd i j)
  let N : Matrix (Fin m) (Fin m) V[X] := N₀ + Polynomial.C (π ^ (L - R)) • E
  refine ⟨N, ?_, ?_⟩
  · refine Matrix.ext fun i j ↦ ?_
    simp only [N, E, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul, mul_add]
    have hspec := Classical.choose_spec (hdiff_dvd i j)
    have hpow : Polynomial.C (π ^ R) * Polynomial.C (π ^ (L - R)) = Polynomial.C (π ^ L) := by
      rw [← map_mul, ← pow_add, Nat.add_sub_of_le (le_of_lt hRL)]
    rw [← mul_assoc, hpow, ← hspec]
    ring
  · intro j
    have h1 := congrArg (Polynomial.map rL) (hNL j)
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, hev_res, map_polyBasisEval,
      hxL_res] at h1
    rw [h1]
    congr 1
    refine _root_.funext fun i ↦ ?_
    have hN₀i : (N₀ i j).map qL = NL i j := by
      simpa [Matrix.map_apply] using congrFun (congrFun hN₀_map i) j
    rw [← hN₀i, Polynomial.map_map]
    have hcomp : rL.comp qL = res := RingHom.ext fun _ ↦ rfl
    rw [hcomp]
    simp only [N, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_C]
    have hπ0 : res π = 0 := (dvd_iff_res_eq_zero res hker π).mp dvd_rfl
    rw [map_pow, hπ0, zero_pow (by omega), map_zero, zero_mul, add_zero]

/-! ### 5. Characteristic Polynomial of Multiplication on `κ[u]` over `κ[f]` -/

/-- Characteristic polynomial of left multiplication by an element `a` in a finite field extension
`L / K`: `charpoly(lmul a) = (minpoly K a) ^ [L : K(a)]`. -/
public theorem charpoly_leftMulMatrix_eq_minpoly_pow {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] {m : ℕ} (b : Module.Basis (Fin m) K L) (a : L) :
    let E : IntermediateField K L := IntermediateField.adjoin K ({a} : Set L)
    (Algebra.leftMulMatrix b a).charpoly = (minpoly K a) ^ (Module.finrank E L) := by
  intro E
  have hint : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  let pb : PowerBasis K E := IntermediateField.adjoin.powerBasis hint
  have hpb_gen : (pb.gen : L) = a :=
    congrArg Subtype.val (IntermediateField.adjoin.powerBasis_gen hint)
  have hmin_eq : minpoly K pb.gen = minpoly K a := by
    have h1 : E.val pb.gen = a := hpb_gen
    rw [← h1]
    exact (minpoly.algHom_eq E.val E.val.injective pb.gen).symm
  let d := Module.finrank E L
  let bE : Module.Basis (Fin d) E L := Module.finBasis E L
  let bProd : Module.Basis (Fin pb.dim × Fin d) K L := pb.basis.smulTower bE
  have hchar_eq : (Algebra.leftMulMatrix b a).charpoly =
      (Algebra.leftMulMatrix bProd a).charpoly := by
    change (LinearMap.toMatrix b b (Algebra.lmul K L a)).charpoly =
      (LinearMap.toMatrix bProd bProd (Algebra.lmul K L a)).charpoly
    rw [LinearMap.charpoly_toMatrix (Algebra.lmul K L a) b,
      LinearMap.charpoly_toMatrix (Algebra.lmul K L a) bProd]
  rw [hchar_eq]
  let B : Matrix (Fin pb.dim) (Fin pb.dim) K := Algebra.leftMulMatrix pb.basis pb.gen
  have hblk : Algebra.leftMulMatrix bProd a = Matrix.blockDiagonal (fun _ : Fin d ↦ B) := by
    refine Matrix.ext fun ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ ↦ ?_
    rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.blockDiagonal_apply']
    have hbProd_app : ∀ (j : Fin pb.dim) (i : Fin d), bProd (j, i) = pb.basis j • bE i :=
      fun j i ↦ pb.basis.smulTower_apply bE (j, i)
    have hmul : a * bProd (j₂, i₂) = (pb.gen * pb.basis j₂) • bE i₂ := by
      rw [hbProd_app, Algebra.smul_def, Algebra.smul_def, map_mul, ← mul_assoc]
      congr 2
    have hmul' : a * bProd (j₂, i₂) = ∑ j : Fin pb.dim, B j j₂ • bProd (j, i₂) := by
      rw [hmul]
      have hrepr : pb.gen * pb.basis j₂ = ∑ j : Fin pb.dim, B j j₂ • pb.basis j := by
        conv_lhs => rw [← pb.basis.sum_repr (pb.gen * pb.basis j₂)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [B]
        rw [Algebra.leftMulMatrix_eq_repr_mul]
      rw [hrepr, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hbProd_app, smul_assoc]
    rw [hmul', map_sum, Finsupp.finsetSum_apply]
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_apply]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [Finset.sum_eq_single j₁]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have : (j, i₂) ≠ (j₁, i₁) := fun h ↦ hi (congrArg Prod.snd h).symm
      simp [this]
  rw [hblk, Matrix.charpoly]
  have hcm : (Matrix.blockDiagonal (fun _ : Fin d ↦ B)).charmatrix =
      Matrix.blockDiagonal (fun _ : Fin d ↦ B.charmatrix) := by
    refine Matrix.ext fun ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ ↦ ?_
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.blockDiagonal_apply', RingHom.mapMatrix_apply, Matrix.map_apply]
    by_cases hi : i₁ = i₂
    · subst hi
      by_cases hj : j₁ = j₂ <;> simp [hj]
    · simp [hi]
  rw [hcm, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change (B.charpoly) ^ d = (minpoly K a) ^ d
  rw [charpoly_leftMulMatrix pb, hmin_eq]

/-- For `f : κ[X]` of positive degree `m`, the powers `1, X, ..., X^{m-1}` form a basis of
`RatFunc κ` over `K₀ = κ(f)`, and for any `h : κ[X]` whose multiplication matrix over `κ[f]`
is `N₀ : Matrix (Fin m) (Fin m) κ[X]`, the characteristic polynomial of `N₀` mapped into `K₀[X]`
equals `(minpoly K₀ h) ^ [κ(X) : K₀(h)]`. -/
public theorem charpoly_multMatrix_field {κ : Type*} [Field κ] (f : κ[X])
    (hf : 0 < f.natDegree) :
    let K₀ : IntermediateField κ (RatFunc κ) :=
      IntermediateField.adjoin κ ({algebraMap κ[X] (RatFunc κ) f} : Set (RatFunc κ))
    let ι : κ[X] →+* K₀ :=
      { toFun := fun p ↦ ⟨algebraMap κ[X] (RatFunc κ) (p.comp f), by
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ hp₁ hp₂ =>
            rw [Polynomial.add_comp, map_add]; exact add_mem hp₁ hp₂
          | monomial n c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
              Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow]
            exact mul_mem (K₀.algebraMap_mem c)
              (pow_mem (IntermediateField.subset_adjoin κ _ rfl) n)⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun p q ↦ Subtype.ext (by simp [Polynomial.mul_comp])
        map_zero' := Subtype.ext (by simp)
        map_add' := fun p q ↦ Subtype.ext (by simp [Polynomial.add_comp]) }
    ∃ (_ : FiniteDimensional K₀ (RatFunc κ)),
      Module.finrank K₀ (RatFunc κ) = f.natDegree ∧
      ∀ (h : κ[X]) (N₀ : Matrix (Fin f.natDegree) (Fin f.natDegree) κ[X]),
        (∀ j : Fin f.natDegree, h * Polynomial.X ^ j.1 =
          polyBasisEval f (fun i ↦ N₀ i j)) →
        let a : RatFunc κ := algebraMap κ[X] (RatFunc κ) h
        let E : IntermediateField K₀ (RatFunc κ) :=
          IntermediateField.adjoin K₀ ({a} : Set (RatFunc κ))
        (N₀.charpoly).map ι = (minpoly K₀ a) ^ (Module.finrank E (RatFunc κ)) := by
  intro K₀ ι
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hf
  set m := f.natDegree
  have hbij := bijective_polyBasisEval_field f hf
  set u : RatFunc κ := algebraMap κ[X] (RatFunc κ) Polynomial.X
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  let f₁ : κ[X] := Polynomial.C f.leadingCoeff⁻¹ * f
  have hf₁_monic : f₁.Monic := by
    dsimp only [f₁]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hlc
  have hf₁_deg : f₁.natDegree = m := Polynomial.natDegree_C_mul (inv_ne_zero hlc)
  have hf₁_mem : algebraMap κ[X] (RatFunc κ) f₁ ∈ K₀ := by
    rw [map_mul]
    exact mul_mem (K₀.algebraMap_mem _) (IntermediateField.subset_adjoin κ _ rfl)
  let F₁ : K₀[X] := f₁.map (algebraMap κ K₀) -
    Polynomial.C ⟨algebraMap κ[X] (RatFunc κ) f₁, hf₁_mem⟩
  have hF₁_monic : F₁.Monic := by
    have hlt : (Polynomial.C (⟨algebraMap κ[X] (RatFunc κ) f₁, hf₁_mem⟩ : K₀)).degree <
        (f₁.map (algebraMap κ K₀)).degree := by
      rw [Polynomial.degree_eq_natDegree (hf₁_monic.map _).ne_zero,
        Polynomial.natDegree_map_eq_of_injective (algebraMap κ K₀).injective, hf₁_deg]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hf)
    exact (hf₁_monic.map (algebraMap κ K₀)).sub_of_left hlt
  have hF₁_deg : F₁.natDegree = m := by
    dsimp only [F₁]
    rw [Polynomial.natDegree_sub_C,
      Polynomial.natDegree_map_eq_of_injective (algebraMap κ K₀).injective, hf₁_deg]
  have hF₁_eval : Polynomial.aeval u F₁ = 0 := by
    have hmap : ∀ p : κ[X], Polynomial.aeval u (p.map (algebraMap κ K₀)) =
        algebraMap κ[X] (RatFunc κ) p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, map_mul, map_pow]
        rfl
    simp only [F₁, map_sub, Polynomial.aeval_C]
    change Polynomial.aeval u (f₁.map (algebraMap κ K₀)) - algebraMap κ[X] (RatFunc κ) f₁ = 0
    rw [hmap, sub_self]
  have hint_u : IsIntegral K₀ u := ⟨F₁, hF₁_monic, hF₁_eval⟩
  have htop : Algebra.adjoin K₀ ({u} : Set (RatFunc κ)) = ⊤ := by
    have hfield := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint_u.isAlgebraic
    rw [eq_top_iff]
    intro z _
    rw [← hfield]
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := κ[X]) z
    have hpoly : ∀ p : κ[X], algebraMap κ[X] (RatFunc κ) p ∈
        IntermediateField.adjoin K₀ ({u} : Set (RatFunc κ)) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact add_mem hp₁ hp₂
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        exact mul_mem (IntermediateField.algebraMap_mem _ (algebraMap κ K₀ c))
          (pow_mem (IntermediateField.subset_adjoin K₀ _ rfl) k)
    change algebraMap κ[X] (RatFunc κ) a / algebraMap κ[X] (RatFunc κ) b ∈
      IntermediateField.adjoin K₀ ({u} : Set (RatFunc κ))
    exact div_mem (hpoly a) (hpoly b)
  -- Express every element of `K₀` as `ι a / ι b` with `b ≠ 0`.
  have hK₀_frac : ∀ x : K₀, ∃ a b : κ[X], b ≠ 0 ∧ x * ι b = ι a := by
    intro x
    let S : IntermediateField κ (RatFunc κ) :=
      { carrier := { z : RatFunc κ | ∃ a b : κ[X], b ≠ 0 ∧
          z * algebraMap κ[X] (RatFunc κ) (b.comp f) = algebraMap κ[X] (RatFunc κ) (a.comp f) }
        mul_mem' := by
          rintro z₁ z₂ ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
          refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          rw [Polynomial.mul_comp, Polynomial.mul_comp, map_mul, map_mul]
          linear_combination h₁ * (z₂ * algebraMap κ[X] (RatFunc κ) (b₂.comp f)) +
            algebraMap κ[X] (RatFunc κ) (a₁.comp f) * h₂
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro z₁ z₂ ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
          refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.mul_comp,
            map_add, map_mul, map_mul, map_mul]
          linear_combination h₁ * algebraMap κ[X] (RatFunc κ) (b₂.comp f) +
            h₂ * algebraMap κ[X] (RatFunc κ) (b₁.comp f)
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        inv_mem' := by
          rintro z ⟨a, b, hb, h⟩
          by_cases ha : a = 0
          · have hb_comp : b.comp f ≠ 0 := by
              intro hc
              have h0 := hbij.1 (a₁ := fun i ↦ if i.1 = 0 then b else 0) (a₂ := 0) (by
                rw [polyBasisEval_zero]
                simp only [polyBasisEval]
                refine Finset.sum_eq_zero fun i _ ↦ ?_
                by_cases hi : i.1 = 0 <;> simp [hi, hc])
              exact hb (by simpa using congrFun h0 ⟨0, hf⟩)
            have hz0 : z = 0 := by
              rw [ha, Polynomial.zero_comp, map_zero] at h
              exact (mul_eq_zero.mp h).resolve_right
                (fun h0 ↦ hb_comp (IsFractionRing.injective κ[X] (RatFunc κ)
                  (h0.trans (map_zero _).symm)))
            rw [hz0, inv_zero]
            exact ⟨0, 1, one_ne_zero, by simp⟩
          · refine ⟨b, a, ha, ?_⟩
            have hz0 : z ≠ 0 := by
              intro h0
              rw [h0, zero_mul] at h
              have ha_comp : a.comp f = 0 :=
                IsFractionRing.injective κ[X] (RatFunc κ) (h.symm.trans (map_zero _).symm)
              have h0' := hbij.1 (a₁ := fun i ↦ if i.1 = 0 then a else 0) (a₂ := 0) (by
                rw [polyBasisEval_zero]
                simp only [polyBasisEval]
                refine Finset.sum_eq_zero fun i _ ↦ ?_
                by_cases hi : i.1 = 0 <;> simp [hi, ha_comp])
              exact ha (by simpa using congrFun h0' ⟨0, hf⟩)
            calc z⁻¹ * algebraMap κ[X] (RatFunc κ) (a.comp f)
                = z⁻¹ * (z * algebraMap κ[X] (RatFunc κ) (b.comp f)) := by rw [← h]
              _ = algebraMap κ[X] (RatFunc κ) (b.comp f) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
        algebraMap_mem' := fun c ↦ ⟨Polynomial.C c, 1, one_ne_zero, by
          simp [IsScalarTower.algebraMap_apply κ κ[X] (RatFunc κ)]⟩ }
    have hle : K₀ ≤ S := IntermediateField.adjoin_le_iff.mpr fun z hz ↦ by
      rw [Set.mem_singleton_iff] at hz; subst hz
      exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
    obtain ⟨a, b, hb, hab⟩ := hle x.2
    exact ⟨a, b, hb, Subtype.ext hab⟩
  -- Build the `K₀`-basis `b : Fin m → RatFunc κ` given by `b j = u ^ j`.
  let v : Fin m → RatFunc κ := fun j ↦ u ^ j.1
  have hv_li : LinearIndependent K₀ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hex : ∀ j : Fin m, ∃ a b : κ[X], b ≠ 0 ∧ g j * ι b = ι a := fun j ↦ hK₀_frac (g j)
    let a : Fin m → κ[X] := fun j ↦ Classical.choose (hex j)
    let b : Fin m → κ[X] := fun j ↦ Classical.choose (Classical.choose_spec (hex j))
    have hb0 : ∀ j : Fin m, b j ≠ 0 :=
      fun j ↦ (Classical.choose_spec (Classical.choose_spec (hex j))).1
    have hgab : ∀ j : Fin m, g j * ι (b j) = ι (a j) :=
      fun j ↦ (Classical.choose_spec (Classical.choose_spec (hex j))).2
    let B : κ[X] := ∏ j : Fin m, b j
    have hB0 : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hb0 j
    let c : Fin m → κ[X] := fun j ↦ a j * ∏ k ∈ Finset.univ.erase j, b k
    have hgc : ∀ j : Fin m, g j * ι B = ι (c j) := by
      intro j
      have hB_split : B = b j * ∏ k ∈ Finset.univ.erase j, b k :=
        (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ j)).symm
      rw [hB_split, map_mul, ← mul_assoc, hgab j, ← map_mul]
    have hsum0 : algebraMap κ[X] (RatFunc κ) (polyBasisEval f c) = 0 := by
      have hmul := congrArg (fun z : RatFunc κ ↦ (ι B : RatFunc κ) * z) hg
      rw [mul_zero, Finset.mul_sum] at hmul
      rw [← hmul]
      simp only [polyBasisEval, map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((ι (c j) : K₀) : RatFunc κ) * u ^ j.1 =
        ((ι B : K₀) : RatFunc κ) * (((g j : K₀) : RatFunc κ) * u ^ j.1)
      have hgc_val := congrArg Subtype.val (hgc j)
      change ((g j : K₀) : RatFunc κ) * ((ι B : K₀) : RatFunc κ) =
        ((ι (c j) : K₀) : RatFunc κ) at hgc_val
      rw [← hgc_val]
      ring
    have hpoly0 : polyBasisEval f c = 0 :=
      IsFractionRing.injective κ[X] (RatFunc κ) (hsum0.trans (map_zero _).symm)
    have hc0 : c = 0 := hbij.1 (by simpa [polyBasisEval_zero] using hpoly0)
    intro j
    have hcj0 : c j = 0 := congrFun hc0 j
    have hιB_ne : ι B ≠ 0 := by
      intro h0
      have hBcomp : B.comp f = 0 :=
        IsFractionRing.injective κ[X] (RatFunc κ)
          ((congrArg Subtype.val h0).trans (map_zero _).symm)
      have h0' := hbij.1 (a₁ := fun i ↦ if i.1 = 0 then B else 0) (a₂ := 0) (by
        rw [polyBasisEval_zero]
        simp only [polyBasisEval]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : i.1 = 0 <;> simp [hi, hBcomp])
      exact hB0 (by simpa using congrFun h0' ⟨0, hf⟩)
    have hmul0 : g j * ι B = 0 := by rw [hgc j, hcj0, map_zero]
    exact (mul_eq_zero.mp hmul0).resolve_right hιB_ne
  have hv_span : Submodule.span K₀ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Algebra.adjoin K₀ ({u} : Set (RatFunc κ)) := by rw [htop]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨q, rfl⟩ := hz
    set r := q %ₘ F₁
    have hq_eq : Polynomial.aeval u r = Polynomial.aeval u q := by
      have hdiv := Polynomial.modByMonic_add_div q F₁
      have hev := congrArg (Polynomial.aeval u) hdiv
      rw [map_add, map_mul, hF₁_eval, zero_mul, add_zero] at hev
      exact hev
    change Polynomial.aeval u q ∈ Submodule.span K₀ (Set.range v)
    rw [← hq_eq]
    have hr_deg : r.natDegree < m := by
      by_cases hr0 : r = 0
      · rw [hr0, Polynomial.natDegree_zero]; exact hf
      · have hlt := Polynomial.degree_modByMonic_lt q hF₁_monic
        rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hF₁_monic.ne_zero,
          hF₁_deg, Nat.cast_lt] at hlt
        exact hlt
    have hr_sum : Polynomial.aeval u r = ∑ i : Fin m, r.coeff i.1 • v i := by
      rw [Polynomial.aeval_eq_sum_range' (n := m) hr_deg, ← Fin.sum_univ_eq_sum_range]
    rw [hr_sum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let basis_u : Module.Basis (Fin m) K₀ (RatFunc κ) := Module.Basis.mk hv_li hv_span.ge
  have hfd : FiniteDimensional K₀ (RatFunc κ) := Module.Finite.of_basis basis_u
  refine ⟨hfd, ?_, ?_⟩
  · rw [Module.finrank_eq_card_basis basis_u, Fintype.card_fin]
  · intro h N₀ hN₀ a E
    have hmat_eq : N₀.map ι = Algebra.leftMulMatrix basis_u a := by
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
      have hmul : a * basis_u j = ∑ k : Fin m, ι (N₀ k j) • basis_u k := by
        have h1 := congrArg (algebraMap κ[X] (RatFunc κ)) (hN₀ j)
        simp only [polyBasisEval, map_mul, map_pow, map_sum] at h1
        simp only [basis_u, Module.Basis.coe_mk, v]
        change algebraMap κ[X] (RatFunc κ) h * u ^ j.1 =
          ∑ k : Fin m, algebraMap κ[X] (RatFunc κ) ((N₀ k j).comp f) * u ^ k.1
        exact h1
      rw [hmul, map_sum, Finsupp.finsetSum_apply]
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
        Finsupp.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    rw [← Matrix.charpoly_map N₀ ι, hmat_eq]
    exact charpoly_leftMulMatrix_eq_minpoly_pow basis_u a

end Polynomial.PlaneFibration

