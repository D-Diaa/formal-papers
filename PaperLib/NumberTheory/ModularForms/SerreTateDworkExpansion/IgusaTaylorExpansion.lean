module

public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import
  PaperLib.NumberTheory.ModularForms.SerreTateDworkExpansion.FrobeniusDepletion
public import
  PaperLib.NumberTheory.ModularForms.SerreTateDworkExpansion.MahlerAmiceMeasure
public import
  PaperLib.NumberTheory.ModularForms.SerreTateDworkExpansion.SerreTateCoordinates
public import
  PaperLib.NumberTheory.ModularForms.SerreTateDworkExpansion.SerreTatePullback
public import
  PaperLib.NumberTheory.ModularForms.SerreTateDworkExpansion.TorusThetaIdentity

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Serre–Tate `t`-Coordinate Taylor Expansions, `θ`-Action, and Mahler–Amice Measures

Primary synthesis module connecting the formal Serre–Tate completion
`O^_{Ig_∞, x_0} ≃ₐ[W(k)] W(k)⟦t⟧` (`q = 1 + t`), injective `p`-adically integral
`t`-expansion homomorphisms `t_exp : V →ₐ[W] W⟦t⟧` equipped with Katz's differential operator
`θ`, the exact intertwining `t_exp (θ f) = ((1 + t) d/dt) (t_exp f)` and Stirling-moment
formula `(θ^k f)(x_0) = ∑ n ≤ k, n! * S(k, n) * c_n(f; x_0)`, the Frobenius/Atkin/depletion
operators `V_p`, `U_p`, and `(1 - V_p U_p)`, and the paired `ℤ_pˣ`-supported Mahler–Amice
measures `μ_{f, x_0}` and Kummer congruences for `(θ^k f)(x_0)`.

## Main definitions

* `PaperLib.SerreTate.serreTateCompletionEquiv`: canonical `W(k)`-algebra isomorphism
  `W(k)⟦X⟧ ≃ₐ[W(k)] AdicCompletion (maximalIdeal p k) (W(k)⟦X⟧)`.
* `PaperLib.SerreTate.igusaTowerExpansion`: `W(k)`-algebra homomorphism `V →ₐ[W(k)] W(k)⟦X⟧`
  induced by a compatible projective system of evaluations `V →ₐ[W(k)] truncatedRing p k m`.
* `PaperLib.SerreTate.SerreTateExpansionAlgebra`: `W`-algebra `V` equipped with an injective
  `t`-expansion `toAlgHom : V →ₐ[W] W⟦X⟧` and derivation `theta : Derivation W V V`
  intertwining `torusTheta W`.
* `PaperLib.SerreTate.seriesExpansionAlgebra`,
  `PaperLib.SerreTate.completionExpansionAlgebra`,
  `PaperLib.SerreTate.polyExpansionAlgebra`: canonical instantiations on `W⟦X⟧`,
  `AdicCompletion (maximalIdeal p k) (W(k)⟦X⟧)`, and `W[X]` (`q ↦ 1 + t`).
* `PaperLib.SerreTate.igusaMeasure`, `PaperLib.SerreTate.igusaUnitMeasure`,
  `PaperLib.SerreTate.igusaNormedMeasure`, `PaperLib.SerreTate.igusaAdicMeasure`: paired
  Mahler–Amice measures attached to `f : V`.

## Main results

* `PaperLib.SerreTate.igusaTowerExpansion_injective`: injectivity from finite-level separation.
* `PaperLib.SerreTate.evalOrigin_iterate_theta_eq_sum_stirlingSecond`:
  `(θ^k f)(x_0) = ∑ n ≤ k, n! * S(k, n) * c_n(f; x_0)`.
* `PaperLib.SerreTate.igusaMeasure_moment_eq_evalOrigin_iterate_theta`,
  `PaperLib.SerreTate.igusaNormedMeasure_moment_eq_evalOrigin_iterate_theta`,
  `PaperLib.SerreTate.igusaAdicMeasure_moment_eq_evalOrigin_iterate_theta`:
  `∫ x^k dμ_{f, x_0} = (θ^k f)(x_0)`.
* `PaperLib.SerreTate.igusaMeasure_pDeplete_eq_zero_of_vanish_units`: `ℤ_[p]ˣ`-support under
  `p`-depletion.
* `PaperLib.SerreTate.kummer_congruence_evalOrigin_iterate_theta_of_le`,
  `PaperLib.SerreTate.kummer_congruence_evalOrigin_iterate_theta_of_pDeplete`: Kummer congruences
  for `(θ^k f)(x_0)` modulo `I^m`.

## References

* N. M. Katz, *Serre–Tate local moduli*, Lecture Notes in Math. 868, Springer, 1981, pp. 138–202.
* N. M. Katz, *p-adic L-functions for CM fields*, Invent. Math. 49 (1978), 199–297, Ch. III–V.
* H. Hida, *p-Adic Automorphic Forms on Shimura Varieties*, Springer, 2004, Ch. 8.2–8.3.
* F. Q. Gouvêa, *Arithmetic of p-adic Modular Forms*, Lecture Notes in Math. 1304, Springer, 1988.
-/

public section

noncomputable section

namespace PaperLib.SerreTate

open AbstractMeasure PowerSeries

section FormalCompletion

variable (p : ℕ) [hp : Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]

/-- Canonical `WittVector p k`-algebra isomorphism between `(WittVector p k)⟦X⟧` (`q = 1 + X`)
and its `maximalIdeal p k`-adic completion `O^_{Ig_∞, x_0}`. -/
def serreTateCompletionEquiv :
    (WittVector p k)⟦X⟧ ≃ₐ[WittVector p k]
      AdicCompletion (maximalIdeal p k) (WittVector p k)⟦X⟧ :=
  AlgEquiv.ofBijective
    ((Algebra.ofId (WittVector p k)⟦X⟧
      (AdicCompletion (maximalIdeal p k) (WittVector p k)⟦X⟧)).restrictScalars (WittVector p k))
    (by
      change Function.Bijective (AdicCompletion.of (maximalIdeal p k) (WittVector p k)⟦X⟧)
      exact AdicCompletion.of_bijective (maximalIdeal p k) (WittVector p k)⟦X⟧)

/-- `PaperLib.SerreTate.serreTateCompletionEquiv` agrees with `AdicCompletion.of`. -/
@[simp, grind =]
theorem serreTateCompletionEquiv_apply (F : (WittVector p k)⟦X⟧) :
    serreTateCompletionEquiv p k F =
      AdicCompletion.of (maximalIdeal p k) (WittVector p k)⟦X⟧ F := by
  unfold serreTateCompletionEquiv
  rfl

/-- Applying `serreTateCompletionEquiv.symm` to `AdicCompletion.of` recovers `F`. -/
@[simp, grind =]
theorem serreTateCompletionEquiv_symm_of (F : (WittVector p k)⟦X⟧) :
    (serreTateCompletionEquiv p k).symm
        (AdicCompletion.of (maximalIdeal p k) (WittVector p k)⟦X⟧ F) = F :=
  (serreTateCompletionEquiv p k).symm_apply_apply F

/-- Projective evaluation system `V →ₐ[W(k)] R_m` along the universal truncated Artinian tower
`R_m = W(k)⟦X⟧ / 𝔪^m` induces a `W(k)`-algebra homomorphism `V →ₐ[W(k)] W(k)⟦X⟧`. -/
def igusaTowerExpansion {V : Type*} [CommRing V] [Algebra (WittVector p k) V]
    (f : (m : ℕ) → V →ₐ[WittVector p k] truncatedRing p k m)
    (hcompat : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorₐ (WittVector p k) (Ideal.pow_le_pow_right hle)).comp (f n) = f m) :
    V →ₐ[WittVector p k] (WittVector p k)⟦X⟧ :=
  IsAdicComplete.liftAlgHom (maximalIdeal p k) f hcompat

/-- Componentwise congruence of `igusaTowerExpansion` at every finite Artinian level `R_m`. -/
theorem mkₐ_comp_igusaTowerExpansion {V : Type*} [CommRing V] [Algebra (WittVector p k) V]
    (f : (m : ℕ) → V →ₐ[WittVector p k] truncatedRing p k m)
    (hcompat : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorₐ (WittVector p k) (Ideal.pow_le_pow_right hle)).comp (f n) = f m)
    (m : ℕ) :
    (Ideal.Quotient.mkₐ (WittVector p k) ((maximalIdeal p k) ^ m)).comp
        (igusaTowerExpansion p k f hcompat) = f m :=
  IsAdicComplete.mkₐ_comp_liftAlgHom (maximalIdeal p k) f hcompat m

/-- If the Artinian evaluation tower `(f m)` separates points of `V`, then
`PaperLib.SerreTate.igusaTowerExpansion` is injective. -/
theorem igusaTowerExpansion_injective {V : Type*} [CommRing V] [Algebra (WittVector p k) V]
    (f : (m : ℕ) → V →ₐ[WittVector p k] truncatedRing p k m)
    (hcompat : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorₐ (WittVector p k) (Ideal.pow_le_pow_right hle)).comp (f n) = f m)
    (hsep : ∀ ⦃x y : V⦄, (∀ m, f m x = f m y) → x = y) :
    Function.Injective (igusaTowerExpansion p k f hcompat) := by
  intro x y hxy
  refine hsep fun m ↦ ?_
  have h1 := congrArg (fun φ : V →ₐ[WittVector p k] truncatedRing p k m ↦ φ x)
    (mkₐ_comp_igusaTowerExpansion p k f hcompat m)
  have h2 := congrArg (fun φ : V →ₐ[WittVector p k] truncatedRing p k m ↦ φ y)
    (mkₐ_comp_igusaTowerExpansion p k f hcompat m)
  dsimp at h1 h2
  rw [← h1, ← h2, hxy]

/-- Evaluating the `t`-expansion along `evalAtOneUnit` over an Artinian `W(k)`-algebra `(A, I)`
with `I^m = ⊥` and `p ∈ I` factors through the level-`m` universal truncated evaluation
`evalTruncOneUnit`. -/
theorem evalAtOneUnit_comp_igusaTowerExpansion {V : Type*} [CommRing V]
    [Algebra (WittVector p k) V]
    (f : (n : ℕ) → V →ₐ[WittVector p k] truncatedRing p k n)
    (hcompat : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorₐ (WittVector p k) (Ideal.pow_le_pow_right hle)).comp (f n) = f m)
    {A : Type*} [CommRing A] [Algebra (WittVector p k) A]
    {I : Ideal A} [IsAdicComplete I A] {m : ℕ} (hIm : I ^ m = ⊥) (hpI : (p : A) ∈ I)
    (q : multFormalSubgroup A I) (x : V) :
    evalAtOneUnit (p := p) (k := k) (I := I) ((q : Aˣ) : A)
        ((mem_multFormalSubgroup_iff q.1).mp q.2) (igusaTowerExpansion p k f hcompat x) =
      evalTruncOneUnit (p := p) (k := k) hIm hpI q (f m x) := by
  have hmk := congrArg (fun φ : V →ₐ[WittVector p k] truncatedRing p k m ↦ φ x)
    (mkₐ_comp_igusaTowerExpansion p k f hcompat m)
  dsimp at hmk
  rw [← hmk]
  have heq : (evalTruncOneUnit (p := p) (k := k) hIm hpI q).comp
      (Ideal.Quotient.mkₐ (WittVector p k) ((maximalIdeal p k) ^ m)) =
      evalAtOneUnit (p := p) (k := k) (I := I) ((q : Aˣ) : A)
        ((mem_multFormalSubgroup_iff q.1).mp q.2) := by
    refine eq_evalAtOneUnit_of_apply_serreTateQ ((q : Aˣ) : A)
      ((mem_multFormalSubgroup_iff q.1).mp q.2) _ ?_
    have hu := congrArg (fun u : multFormalSubgroup A I ↦ ((u : Aˣ) : A))
      (evalTruncOneUnit_universalCoord k hIm hpI q)
    rw [coe_multFormalSubgroupMap, coe_universalCoord] at hu
    exact hu
  exact (AlgHom.congr_fun heq (igusaTowerExpansion p k f hcompat x)).symm

end FormalCompletion

section ExpansionAlgebra

/-- A `W`-algebra `V` equipped with an injective Serre–Tate `t`-expansion
`toAlgHom : V →ₐ[W] W⟦X⟧` and Katz derivation `theta : Derivation W V V` intertwining
`torusTheta W = (1 + t) d/dt`. -/
@[ext]
structure SerreTateExpansionAlgebra (W : Type*) (V : Type*) [CommRing W] [CommRing V]
    [Algebra W V] where
  /-- The Serre–Tate `t`-expansion ring homomorphism `t_exp_{x_0} : V →ₐ[W] W⟦X⟧`. -/
  toAlgHom : V →ₐ[W] W⟦X⟧
  /-- Injectivity of the Serre–Tate `t`-expansion (`t`-expansion principle). -/
  injective : Function.Injective toAlgHom
  /-- Katz's differential operator `θ` on `V`. -/
  theta : Derivation W V V
  /-- Exact intertwining `t_exp(θ f) = ((1 + t) d/dt)(t_exp f)`. -/
  theta_intertwine : ∀ f : V, toAlgHom (theta f) = torusTheta W (toAlgHom f)

namespace SerreTateExpansionAlgebra

variable {W : Type*} {V : Type*} [CommRing W] [CommRing V] [Algebra W V]
  (E : SerreTateExpansionAlgebra W V)

/-- The `n`-th Serre–Tate Taylor coefficient `c_n(f; x_0)` of `f : V`. -/
def taylorCoeff (n : ℕ) (f : V) : W :=
  (E.toAlgHom f).coeff n

/-- Evaluation `f(x_0) = c_0(f; x_0)` at the ordinary base point `x_0`, as a `W`-algebra
homomorphism `V →ₐ[W] W`. -/
def evalOrigin : V →ₐ[W] W :=
  ({ toRingHom := PowerSeries.constantCoeff
     commutes' := fun w ↦ by
       change PowerSeries.constantCoeff (algebraMap W W⟦X⟧ w) = w
       rw [PowerSeries.algebraMap_eq, PowerSeries.constantCoeff_C] } : W⟦X⟧ →ₐ[W] W).comp
    E.toAlgHom

/-- Pointwise evaluation formula `evalOrigin E f = constantCoeff (E.toAlgHom f)`. -/
@[simp, grind =]
theorem evalOrigin_apply (f : V) :
    E.evalOrigin f = PowerSeries.constantCoeff (E.toAlgHom f) := by
  unfold evalOrigin
  rfl

/-- `evalOrigin E f` equals the zero-th Taylor coefficient `c_0(f; x_0)`. -/
theorem evalOrigin_eq_taylorCoeff_zero (f : V) :
    E.evalOrigin f = E.taylorCoeff 0 f := by
  rw [evalOrigin_apply, taylorCoeff, coeff_zero_eq_constantCoeff_apply]

/-- Reconstructing `t_exp(f)` from its Taylor coefficients `∑_{n ≥ 0} c_n(f; x_0) t^n`. -/
theorem tExp_eq_mk (f : V) :
    E.toAlgHom f = PowerSeries.mk (fun n ↦ E.taylorCoeff n f) := by
  ext n
  rw [coeff_mk, taylorCoeff]

/-- Exact intertwining `t_exp(θ f) = torusTheta W (t_exp f)`. -/
@[simp, grind =]
theorem tExp_theta (f : V) :
    E.toAlgHom (E.theta f) = torusTheta W (E.toAlgHom f) :=
  E.theta_intertwine f

/-- Iterated intertwining `t_exp(θ^[k] f) = (torusTheta W)^[k] (t_exp f)` for all `k : ℕ`. -/
@[simp, grind =]
theorem tExp_iterate_theta (k : ℕ) (f : V) :
    E.toAlgHom (E.theta^[k] f) = (torusTheta W)^[k] (E.toAlgHom f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', E.tExp_theta, ih]

/-- **Stirling-number moment evaluation**: for every `k : ℕ` and `f : V`,
`(θ^[k] f)(x_0) = ∑ n ≤ k, (S(k, n) * n!) • c_n(f; x_0)`. -/
theorem evalOrigin_iterate_theta_eq_sum_stirlingSecond (k : ℕ) (f : V) :
    E.evalOrigin (E.theta^[k] f) =
      ∑ n ∈ Finset.range (k + 1),
        (Nat.stirlingSecond k n * n.factorial : W) * E.taylorCoeff n f := by
  rw [evalOrigin_apply, tExp_iterate_theta, constantCoeff_iterate_torusTheta]
  rfl

end SerreTateExpansionAlgebra

section CanonicalInstances

/-- Canonical `SerreTateExpansionAlgebra` on the formal power series ring `W⟦X⟧` itself. -/
def seriesExpansionAlgebra (W : Type*) [CommRing W] :
    SerreTateExpansionAlgebra W W⟦X⟧ where
  toAlgHom := AlgHom.id W W⟦X⟧
  injective := Function.injective_id
  theta := torusTheta W
  theta_intertwine _ := rfl

/-- Canonical `SerreTateExpansionAlgebra` on the formal Serre–Tate completion
`O^_{Ig_∞, x_0} = AdicCompletion (maximalIdeal p k) (W(k)⟦X⟧)`. -/
def completionExpansionAlgebra (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    [PerfectRing k p] :
    SerreTateExpansionAlgebra (WittVector p k)
      (AdicCompletion (maximalIdeal p k) (WittVector p k)⟦X⟧) where
  toAlgHom := (serreTateCompletionEquiv p k).symm.toAlgHom
  injective := (serreTateCompletionEquiv p k).symm.injective
  theta :=
    { toFun := fun g ↦ (serreTateCompletionEquiv p k)
        (torusTheta (WittVector p k) ((serreTateCompletionEquiv p k).symm g))
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp
      map_one_eq_zero' := by simp
      leibniz' := fun a b ↦ by
        change (serreTateCompletionEquiv p k)
            (torusTheta (WittVector p k) ((serreTateCompletionEquiv p k).symm (a * b))) =
          a • (serreTateCompletionEquiv p k)
            (torusTheta (WittVector p k) ((serreTateCompletionEquiv p k).symm b)) +
          b • (serreTateCompletionEquiv p k)
            (torusTheta (WittVector p k) ((serreTateCompletionEquiv p k).symm a))
        rw [map_mul, Derivation.leibniz, map_add]
        simp only [smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply] }
  theta_intertwine g := by
    change (serreTateCompletionEquiv p k).symm
        ((serreTateCompletionEquiv p k)
          (torusTheta (WittVector p k) ((serreTateCompletionEquiv p k).symm g))) =
      torusTheta (WittVector p k) ((serreTateCompletionEquiv p k).symm g)
    exact (serreTateCompletionEquiv p k).symm_apply_apply _

private theorem poly_aeval_serreTateQ_injective (W : Type*) [CommRing W] :
    Function.Injective (Polynomial.aeval (serreTateQ W) : Polynomial W →ₐ[W] W⟦X⟧) := by
  let shift : Polynomial W →ₐ[W] Polynomial W := Polynomial.aeval (1 + Polynomial.X)
  let unshift : Polynomial W →ₐ[W] Polynomial W := Polynomial.aeval (Polynomial.X - 1)
  have hshift_inv : Function.LeftInverse unshift shift := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simp only [map_add, hP, hQ]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [shift, unshift]
  have hfactor : (Polynomial.aeval (serreTateQ W) : Polynomial W →ₐ[W] W⟦X⟧) =
      (Polynomial.coeToPowerSeries.algHom W).comp shift := by
    apply Polynomial.algHom_ext
    simp [shift, serreTateQ_def]
  rw [hfactor]
  exact (Polynomial.coe_injective W).comp hshift_inv.injective

private def polyThetaDeriv (W : Type*) [CommRing W] :
    Derivation W (Polynomial W) (Polynomial W) where
  toLinearMap :=
    { toFun := fun P ↦ Polynomial.X * Polynomial.derivative P
      map_add' := fun P Q ↦ by simp only [Polynomial.derivative_add, mul_add]
      map_smul' := fun r P ↦ by simp only [map_smul, RingHom.id_apply, mul_smul_comm] }
  map_one_eq_zero' := by simp
  leibniz' := fun P Q ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Polynomial.derivative_mul, smul_eq_mul]
    ring

private theorem aeval_serreTateQ_polyThetaDeriv (W : Type*) [CommRing W] (P : Polynomial W) :
    Polynomial.aeval (serreTateQ W) (polyThetaDeriv W P) =
      torusTheta W (Polynomial.aeval (serreTateQ W) P) := by
  change Polynomial.aeval (serreTateQ W) (Polynomial.X * Polynomial.derivative P) =
    torusTheta W (Polynomial.aeval (serreTateQ W) P)
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [mul_add, map_add, hP, hQ]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_natCast,
      PowerSeries.algebraMap_eq (R := W)]
    rw [← PowerSeries.smul_eq_C_mul (R := W) (serreTateQ W ^ n) a, Derivation.map_smul,
      torusTheta_serreTateQ_pow]
    rcases n with _ | n
    · simp
    · simp only [Nat.succ_sub_one, PowerSeries.smul_eq_C_mul]
      rw [← map_natCast (PowerSeries.C : W →+* W⟦X⟧), pow_succ (serreTateQ W) n]
      ring

/-- Canonical `SerreTateExpansionAlgebra` on the polynomial `q`-expansion ring `W[X]` sending
`q = X` to `serreTateQ W = 1 + t` and equipped with `θ = q d/dq`. -/
def polyExpansionAlgebra (W : Type*) [CommRing W] :
    SerreTateExpansionAlgebra W (Polynomial W) where
  toAlgHom := Polynomial.aeval (serreTateQ W)
  injective := poly_aeval_serreTateQ_injective W
  theta := polyThetaDeriv W
  theta_intertwine P := aeval_serreTateQ_polyThetaDeriv W P

end CanonicalInstances

end ExpansionAlgebra

section DepletionAndMeasures

variable {p : ℕ} [hp : Fact p.Prime]

/-- `p`-depletion of the Serre–Tate `t`-expansion `E.toAlgHom f` over an `I`-adically complete
`ℤ_[p]`-algebra `(W, I)` with `(p : W) ∈ I`. -/
def pDepleteTExp {W V : Type*} [CommRing W] [Algebra ℤ_[p] W] [CommRing V] [Algebra W V]
    (E : SerreTateExpansionAlgebra W V) (I : Ideal W) [IsAdicComplete I W] (hpI : (p : W) ∈ I)
    (f : V) : W⟦X⟧ :=
  pDeplete p I hpI (E.toAlgHom f)

/-- `U_p` annihilates `pDepleteTExp E I hpI f`. -/
@[simp, grind =]
theorem serreTateUp_pDepleteTExp {W V : Type*} [CommRing W] [Algebra ℤ_[p] W] [CommRing V]
    [Algebra W V] (E : SerreTateExpansionAlgebra W V) (I : Ideal W) [IsAdicComplete I W]
    (hpI : (p : W) ∈ I) (f : V) :
    serreTateUp p I hpI (pDepleteTExp E I hpI f) = 0 :=
  serreTateUp_pDeplete hpI (E.toAlgHom f)

/-- `pDepleteTExp` is idempotent on `t`-expansions. -/
@[simp, grind =]
theorem pDepleteTExp_idem {W V : Type*} [CommRing W] [Algebra ℤ_[p] W] [CommRing V] [Algebra W V]
    (E : SerreTateExpansionAlgebra W V) (I : Ideal W) [IsAdicComplete I W] (hpI : (p : W) ∈ I)
    (f : V) :
    pDeplete p I hpI (pDepleteTExp E I hpI f) = pDepleteTExp E I hpI f :=
  pDeplete_idem hpI (E.toAlgHom f)

/-- Intertwining of iterated `θ` with `p`-depletion on `t`-expansions:
`(torusTheta W)^[k] (pDeplete (tExp f)) = pDeplete (tExp (θ^[k] f))`. -/
@[simp, grind =]
theorem iterate_torusTheta_pDepleteTExp {W V : Type*} [CommRing W] [Algebra ℤ_[p] W] [CommRing V]
    [Algebra W V] (E : SerreTateExpansionAlgebra W V) (I : Ideal W) [IsAdicComplete I W]
    (hpI : (p : W) ∈ I) (k : ℕ) (f : V) :
    (torusTheta W)^[k] (pDepleteTExp E I hpI f) =
      pDeplete p I hpI (E.toAlgHom (E.theta^[k] f)) := by
  rw [pDepleteTExp, iterate_torusTheta_pDeplete, E.tExp_iterate_theta]

/-- Paired integral Mahler–Amice measure `μ_{f, x_0} ∈ D(ℤ_p, ℤ_p)` attached to `f : V` over
`ℤ_[p]`. -/
def igusaMeasure {V : Type*} [CommRing V] [Algebra ℤ_[p] V]
    (E : SerreTateExpansionAlgebra ℤ_[p] V) (f : V) : D(ℤ_[p], ℤ_[p]) :=
  serreTateMeasure (E.toAlgHom f)

/-- Paired unit-locus Mahler–Amice measure `μ_{f, x_0}^× ∈ D(ℤ_pˣ, ℤ_p)` attached to `f : V`. -/
def igusaUnitMeasure {V : Type*} [CommRing V] [Algebra ℤ_[p] V]
    (E : SerreTateExpansionAlgebra ℤ_[p] V) (f : V) : D(ℤ_[p]ˣ, ℤ_[p]) :=
  serreTateUnitMeasure (E.toAlgHom f)

/-- `PaperLib.SerreTate.igusaMeasure` is injective. -/
theorem igusaMeasure_injective {V : Type*} [CommRing V] [Algebra ℤ_[p] V]
    (E : SerreTateExpansionAlgebra ℤ_[p] V) : Function.Injective (igusaMeasure (p := p) E) := by
  intro f g hfg
  apply E.injective
  have h1 := congrArg AbstractMeasure.amiceTransform hfg
  simpa [igusaMeasure, amiceTransform_serreTateMeasure] using h1

/-- **Moment formula for `igusaMeasure`**: `∫_{ℤ_p} x^k dμ_{f, x_0} = (θ^[k] f)(x_0)`. -/
@[simp, grind =]
theorem igusaMeasure_moment_eq_evalOrigin_iterate_theta {V : Type*} [CommRing V]
    [Algebra ℤ_[p] V] (E : SerreTateExpansionAlgebra ℤ_[p] V) (k : ℕ) (f : V) :
    igusaMeasure (p := p) E f (ContinuousMap.id ℤ_[p] ^ k) = E.evalOrigin (E.theta^[k] f) := by
  rw [igusaMeasure, serreTateMeasure_moment_eq_constantCoeff, E.evalOrigin_apply,
    E.tExp_iterate_theta]

/-- **Stirling-moment formula for `igusaMeasure`**:
`∫_{ℤ_p} x^k dμ_{f, x_0} = ∑ n ≤ k, (S(k, n) * n!) * c_n(f; x_0)`. -/
theorem igusaMeasure_moment_eq_sum_stirlingSecond {V : Type*} [CommRing V] [Algebra ℤ_[p] V]
    (E : SerreTateExpansionAlgebra ℤ_[p] V) (k : ℕ) (f : V) :
    igusaMeasure (p := p) E f (ContinuousMap.id ℤ_[p] ^ k) =
      ∑ n ∈ Finset.range (k + 1),
        (Nat.stirlingSecond k n * n.factorial : ℤ_[p]) * E.taylorCoeff n f := by
  rw [igusaMeasure_moment_eq_evalOrigin_iterate_theta,
    E.evalOrigin_iterate_theta_eq_sum_stirlingSecond]

/-- Pushing `igusaUnitMeasure E f` forward along `ℤ_pˣ ↪ ℤ_p` recovers the measure of
`pDepleteTExp`, which vanishes identically on functions supported off `ℤ_pˣ`. -/
theorem igusaUnitMeasure_map_unitsVal {V : Type*} [CommRing V] [Algebra ℤ_[p] V]
    (E : SerreTateExpansionAlgebra ℤ_[p] V)
    (hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p]) (f : V) :
    AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩ (igusaUnitMeasure (p := p) E f) =
      serreTateMeasure (pDepleteTExp E (IsLocalRing.maximalIdeal ℤ_[p]) hp_mem f) :=
  map_unitsVal_serreTateUnitMeasure hp_mem (E.toAlgHom f)

/-- Every continuous function vanishing on `ℤ_pˣ` integrates to `0` against the `p`-depleted
measure attached to `f : V`. -/
theorem igusaMeasure_pDeplete_eq_zero_of_vanish_units {V : Type*} [CommRing V]
    [Algebra ℤ_[p] V] (E : SerreTateExpansionAlgebra ℤ_[p] V)
    (hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p]) (f : V)
    {φ : C(ℤ_[p], ℤ_[p])} (hφ : ∀ u : ℤ_[p]ˣ, φ (u : ℤ_[p]) = 0) :
    serreTateMeasure (pDepleteTExp E (IsLocalRing.maximalIdeal ℤ_[p]) hp_mem f) φ = 0 :=
  serreTateMeasure_pDeplete_eq_zero_of_vanish_units hp_mem (E.toAlgHom f) hφ

/-- Moments of `igusaUnitMeasure E f` on `ℤ_pˣ` equal `(ϑ^[k] (t_exp f)^[p])(0)`. -/
@[simp, grind =]
theorem igusaUnitMeasure_moment_eq_constantCoeff {V : Type*} [CommRing V] [Algebra ℤ_[p] V]
    (E : SerreTateExpansionAlgebra ℤ_[p] V)
    (hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p]) (f : V) (k : ℕ) :
    igusaUnitMeasure (p := p) E f (PadicInt.unitsPowCharacter p k) =
      PowerSeries.constantCoeff
        ((torusTheta ℤ_[p])^[k] (pDepleteTExp E (IsLocalRing.maximalIdeal ℤ_[p]) hp_mem f)) :=
  serreTateUnitMeasure_moment_eq_constantCoeff hp_mem (E.toAlgHom f) k

/-- Paired `W`-valued Mahler–Amice measure `μ_{f, x_0} ∈ D(ℤ_p, W)` for any complete
ultrametric contractive `ℤ_[p]`-algebra `W` with `‖w‖ ≤ 1`. -/
def igusaNormedMeasure {W V : Type*} [NormedCommRing W] [Algebra ℤ_[p] W]
    [IsBoundedSMul ℤ_[p] W] [IsUltrametricDist W] [CompleteSpace W] [CommRing V] [Algebra W V]
    (E : SerreTateExpansionAlgebra W V) (hW : ∀ w : W, ‖w‖ ≤ 1) (f : V) : D(ℤ_[p], W) :=
  invAmiceOfNormLeOne p hW (E.toAlgHom f)

/-- `PaperLib.SerreTate.igusaNormedMeasure` is injective. -/
theorem igusaNormedMeasure_injective {W V : Type*} [NormedCommRing W] [Algebra ℤ_[p] W]
    [IsBoundedSMul ℤ_[p] W] [IsUltrametricDist W] [CompleteSpace W] [CommRing V] [Algebra W V]
    (E : SerreTateExpansionAlgebra W V) (hW : ∀ w : W, ‖w‖ ≤ 1) :
    Function.Injective (igusaNormedMeasure (p := p) E hW) := by
  intro f g hfg
  apply E.injective
  have h1 := congrArg AbstractMeasure.amiceTransform hfg
  simpa [igusaNormedMeasure, amiceTransform_invAmiceOfNormLeOne] using h1

/-- **Moment formula for `igusaNormedMeasure`**:
`∫_{ℤ_p} x^k dμ_{f, x_0} = (θ^[k] f)(x_0)` in `W`. -/
@[simp, grind =]
theorem igusaNormedMeasure_moment_eq_evalOrigin_iterate_theta {W V : Type*} [NormedCommRing W]
    [Algebra ℤ_[p] W] [IsBoundedSMul ℤ_[p] W] [IsUltrametricDist W] [CompleteSpace W]
    [CommRing V] [Algebra W V] (E : SerreTateExpansionAlgebra W V) (hW : ∀ w : W, ‖w‖ ≤ 1)
    (f : V) (k : ℕ) :
    igusaNormedMeasure (p := p) E hW f ((ContinuousMap.id ℤ_[p] • 1 : C(ℤ_[p], W)) ^ k) =
      E.evalOrigin (E.theta^[k] f) := by
  rw [igusaNormedMeasure, invAmiceOfNormLeOne_moment_eq_constantCoeff, E.evalOrigin_apply,
    E.tExp_iterate_theta]

/-- Paired `I`-adic `W`-valued Mahler integration functional attached to `f : V` over any
`I`-adically complete `ℤ_[p]`-algebra `(W, I)` with `(p : W) ∈ I`. -/
def igusaAdicMeasure {W V : Type*} [CommRing W] [Algebra ℤ_[p] W] [CommRing V] [Algebra W V]
    (E : SerreTateExpansionAlgebra W V) (I : Ideal W) [IsAdicComplete I W] (hpI : (p : W) ∈ I)
    (f : V) : C(ℤ_[p], ℤ_[p]) →ₗ[ℤ_[p]] W :=
  adicMahlerEval p I hpI (E.toAlgHom f)

/-- **Moment formula for `igusaAdicMeasure`**:
`∫_{ℤ_p} x^k dμ_{f, x_0} = (θ^[k] f)(x_0)` over `(W, I)`. -/
@[simp, grind =]
theorem igusaAdicMeasure_moment_eq_evalOrigin_iterate_theta {W V : Type*} [CommRing W]
    [Algebra ℤ_[p] W] [CommRing V] [Algebra W V] (E : SerreTateExpansionAlgebra W V)
    (I : Ideal W) [IsAdicComplete I W] (hpI : (p : W) ∈ I) (f : V) (k : ℕ) :
    igusaAdicMeasure E I hpI f (ContinuousMap.id ℤ_[p] ^ k) = E.evalOrigin (E.theta^[k] f) := by
  rw [igusaAdicMeasure, adicMahlerEval_pow_eq_constantCoeff_iterate_torusTheta,
    E.evalOrigin_apply, E.tExp_iterate_theta]

/-- `adicMahlerEval` of the `p`-depletion of `E.toAlgHom f` vanishes on any continuous test
function vanishing on `ℤ_pˣ`. -/
theorem igusaAdicMeasure_pDeplete_eq_zero_of_vanish_units {W V : Type*} [CommRing W]
    [Algebra ℤ_[p] W] [CommRing V] [Algebra W V] (E : SerreTateExpansionAlgebra W V)
    (I : Ideal W) [IsAdicComplete I W] (hpI : (p : W) ∈ I) (f : V)
    {φ : C(ℤ_[p], ℤ_[p])} (hφ : ∀ u : ℤ_[p]ˣ, φ (u : ℤ_[p]) = 0) :
    adicMahlerEval p I hpI (pDepleteTExp E I hpI f) φ = 0 :=
  adicMahlerEval_pDeplete_eq_zero_of_vanish_units hpI (E.toAlgHom f) hφ

/-- **Kummer congruence for `(θ^[k] f)(x_0)` (high weight `m ≤ k₁, k₂`)**: for `1 ≤ m` and
`k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)]`, `(θ^[k₁] f)(x_0) - (θ^[k₂] f)(x_0) ∈ I ^ m`. -/
theorem kummer_congruence_evalOrigin_iterate_theta_of_le {W V : Type*} [CommRing W]
    [Algebra ℤ_[p] W] [CommRing V] [Algebra W V] (E : SerreTateExpansionAlgebra W V)
    {I : Ideal W} (hpI : (p : W) ∈ I) (f : V) {m k₁ k₂ : ℕ} (hm : 1 ≤ m) (hk₁ : m ≤ k₁)
    (hk₂ : m ≤ k₂) (hmod : k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)]) :
    E.evalOrigin (E.theta^[k₁] f) - E.evalOrigin (E.theta^[k₂] f) ∈ I ^ m := by
  rw [E.evalOrigin_apply, E.evalOrigin_apply, E.tExp_iterate_theta, E.tExp_iterate_theta]
  exact kummer_congruence_of_le hpI (E.toAlgHom f) hm hk₁ hk₂ hmod

/-- **Kummer congruence for `p`-depleted forms `f^[p]` across all weights `k₁, k₂ ≥ 0`**:
if `fp : V` satisfies `t_exp fp = pDeplete (t_exp f)` and `1 ≤ m` with
`k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)]`, then `(θ^[k₁] fp)(x_0) - (θ^[k₂] fp)(x_0) ∈ I ^ m`. -/
theorem kummer_congruence_evalOrigin_iterate_theta_of_pDeplete {W V : Type*} [CommRing W]
    [Algebra ℤ_[p] W] [CommRing V] [Algebra W V] (E : SerreTateExpansionAlgebra W V)
    (I : Ideal W) [IsAdicComplete I W] (hpI : (p : W) ∈ I) (f fp : V)
    (hfp : E.toAlgHom fp = pDepleteTExp E I hpI f) {m k₁ k₂ : ℕ} (hm : 1 ≤ m)
    (hmod : k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)]) :
    E.evalOrigin (E.theta^[k₁] fp) - E.evalOrigin (E.theta^[k₂] fp) ∈ I ^ m := by
  rw [E.evalOrigin_apply, E.evalOrigin_apply, E.tExp_iterate_theta, E.tExp_iterate_theta, hfp,
    pDepleteTExp]
  exact kummer_congruence_pDeplete hpI (E.toAlgHom f) hm hmod

end DepletionAndMeasures

section Witnesses

private theorem poly_tExp_binomial_unit_witness :
    let _inst : Fact (Nat.Prime 5) := ⟨by decide⟩
    let E := polyExpansionAlgebra ℤ_[5]
    let f : Polynomial ℤ_[5] := Polynomial.X ^ 2
    let a : ℤ_[5]ˣ := (PadicInt.isUnit_natCast_iff.mpr (by decide) : IsUnit (2 : ℤ_[5])).unit
    let hp5 : (5 : ℤ_[5]) ∈ IsLocalRing.maximalIdeal ℤ_[5] :=
      (@PadicInt.maximalIdeal_eq_span_p 5 ⟨by decide⟩) ▸
        Ideal.mem_span_singleton_self (5 : ℤ_[5])
    E.toAlgHom f = PowerSeries.binomialSeries ℤ_[5] (a : ℤ_[5]) ∧
      serreTateUp 5 (IsLocalRing.maximalIdeal ℤ_[5]) hp5 (E.toAlgHom f) = 0 ∧
      igusaUnitMeasure (p := 5) E f = AbstractMeasure.dirac ℤ_[5] a ∧
      (∀ k : ℕ, E.evalOrigin (E.theta^[k] f) = (2 : ℤ_[5]) ^ k) := by
  intro _inst E f a hp5
  have htExp : E.toAlgHom f = PowerSeries.binomialSeries ℤ_[5] (a : ℤ_[5]) := by
    change Polynomial.aeval (serreTateQ ℤ_[5]) ((Polynomial.X : Polynomial ℤ_[5]) ^ 2) =
      PowerSeries.binomialSeries ℤ_[5] ((2 : ℕ) : ℤ_[5])
    rw [map_pow, Polynomial.aeval_X, serreTateQ_def, PowerSeries.binomialSeries_nat]
  have hnotdvd : ¬ (5 : ℤ_[5]) ∣ (a : ℤ_[5]) :=
    mt PadicInt.not_isUnit_iff_dvd.mpr (not_not.mpr a.isUnit)
  refine ⟨htExp, ?_, ?_, ?_⟩
  · rw [htExp]
    exact serreTateUp_binomialSeries_of_not_dvd hp5 hnotdvd
  · rw [igusaUnitMeasure, htExp]
    exact serreTateUnitMeasure_binomialSeries a
  · intro k
    rw [← igusaMeasure_moment_eq_evalOrigin_iterate_theta E k f, igusaMeasure, htExp,
      serreTateMeasure_binomialSeries, dirac_apply]
    simp [a]

private theorem igusa_kummer_depletion_witness :
    let _inst : Fact (Nat.Prime 3) := ⟨by decide⟩
    let E := polyExpansionAlgebra ℤ_[3]
    let f : Polynomial ℤ_[3] := Polynomial.X ^ 2 + Polynomial.X ^ 3
    let F_rat : ℤ_[3]⟦X⟧ := PowerSeries.mk fun n ↦ (3 : ℤ_[3]) ^ n
    let hp3 : (3 : ℤ_[3]) ∈ IsLocalRing.maximalIdeal ℤ_[3] :=
      (@PadicInt.maximalIdeal_eq_span_p 3 ⟨by decide⟩) ▸
        Ideal.mem_span_singleton_self (3 : ℤ_[3])
    E.evalOrigin (E.theta^[2] f) = 13 ∧
      serreTateUp 3 (IsLocalRing.maximalIdeal ℤ_[3]) hp3 (serreTateVp ℤ_[3] 3 F_rat) = F_rat ∧
      AbstractMeasure.restrictMultiples
        (serreTateMeasure (pDepleteTExp E (IsLocalRing.maximalIdeal ℤ_[3]) hp3 f)) = 0 ∧
      (3 : ℤ_[3]) ^ 2 ∣
        PowerSeries.constantCoeff
            ((torusTheta ℤ_[3])^[1] (pDepleteTExp E (IsLocalRing.maximalIdeal ℤ_[3]) hp3 f)) -
          PowerSeries.constantCoeff
            ((torusTheta ℤ_[3])^[7] (pDepleteTExp E (IsLocalRing.maximalIdeal ℤ_[3]) hp3 f)) := by
  intro _inst E f F_rat hp3
  have htExp : E.toAlgHom f = serreTateQ ℤ_[3] ^ 2 + serreTateQ ℤ_[3] ^ 3 := by
    change Polynomial.aeval (serreTateQ ℤ_[3])
        ((Polynomial.X : Polynomial ℤ_[3]) ^ 2 + (Polynomial.X : Polynomial ℤ_[3]) ^ 3) =
      serreTateQ ℤ_[3] ^ 2 + serreTateQ ℤ_[3] ^ 3
    simp
  have hadd : ∀ k (x y : ℤ_[3]⟦X⟧),
      (torusTheta ℤ_[3])^[k] (x + y) =
        (torusTheta ℤ_[3])^[k] x + (torusTheta ℤ_[3])^[k] y := by
    intro k x y
    induction k with
    | zero => simp
    | succ k ih => simp [Function.iterate_succ_apply', ih, Derivation.map_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [E.evalOrigin_apply, E.tExp_iterate_theta, htExp, hadd,
      iterate_torusTheta_serreTateQ_pow, iterate_torusTheta_serreTateQ_pow]
    simp only [map_add, Algebra.smul_def, PowerSeries.algebraMap_eq (R := ℤ_[3]), map_natCast,
      map_mul, map_pow, constantCoeff_serreTateQ, one_pow, mul_one]
    norm_num
  · exact serreTateUp_serreTateVp hp3 F_rat
  · rw [pDepleteTExp]
    exact restrictMultiples_serreTateMeasure_pDeplete hp3 (E.toAlgHom f)
  · exact kummer_congruence_pDeplete_padicInt hp3 (E.toAlgHom f) (m := 2) (by decide) (by decide)

end Witnesses

end PaperLib.SerreTate
