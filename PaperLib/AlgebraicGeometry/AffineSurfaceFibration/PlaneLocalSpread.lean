module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TensorProduct.Basic
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneQuillenAxiom
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneReesAlgebra

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Noetherian.Basic
import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneAugmentation

/-!
# Local Spreading Out and Cotangent Generators for Locally Plane PID Algebras

Over a principal ideal domain `R`, given a flat finite-type `R`-algebra `B` whose localizations at
all prime ideals of `R` are isomorphic to two-variable polynomial algebras, this module:
1. Embeds `B` as a subalgebra `A ⊆ MvPolynomial (Fin 2) (FractionRing R)` aligned with a global
   augmentation `ε : B →ₐ[R] R` so that `I = ker ε` consists of polynomials with zero constant
   term.
2. Spreads out local trivializations at every prime ideal `𝔪` of `R` to a principal open `D(f)`.
3. Characterizes `I ^ 2` by vanishing of linear coefficients and constructs two global elements
   `x₀, x₁ ∈ I` spanning `I / I²` over `R`.

## Main declarations

- `Polynomial.PlaneFibration.exists_embedded_spread_and_cotangent_generators`:
  bundled global embedding, local spreading out, and two-element spanning set of `I / I²`.
-/

open scoped Polynomial TensorProduct

namespace Polynomial.PlaneFibration

universe u

private lemma exists_denom_mul_mem_range_of_fractionRing
    {R B : Type u} [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]
    (eK : FractionRing R ⊗[R] B ≃ₐ[FractionRing R] MvPolynomial (Fin 2) (FractionRing R))
    (P : MvPolynomial (Fin 2) (FractionRing R)) :
    ∃ d : R, d ≠ 0 ∧
      MvPolynomial.C (algebraMap R (FractionRing R) d) * P ∈
        ((eK.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight).range := by
  let K := FractionRing R
  suffices h : ∀ z : K ⊗[R] B, ∃ d : R, d ≠ 0 ∧
      ∃ b : B, (algebraMap R K d ⊗ₜ[R] (1 : B)) * z = 1 ⊗ₜ[R] b by
    obtain ⟨d, hd, b, hb⟩ := h (eK.symm P)
    refine ⟨d, hd, b, ?_⟩
    have hmap := congr_arg eK hb
    rw [map_mul, AlgEquiv.apply_symm_apply] at hmap
    have h1 : eK (algebraMap R K d ⊗ₜ[R] (1 : B)) = MvPolynomial.C (algebraMap R K d) := by
      change eK (algebraMap K (K ⊗[R] B) (algebraMap R K d)) = _
      rw [eK.commutes, MvPolynomial.algebraMap_eq]
    rw [h1] at hmap
    exact hmap.symm
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul c b =>
    obtain ⟨⟨a, ⟨d, hd⟩⟩, hc⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) c
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hdc : algebraMap R K d * c = algebraMap R K a := by
      rw [← hc]; exact IsLocalization.mk'_spec' K a ⟨d, hd⟩
    refine ⟨d, hd0, algebraMap R B a * b, ?_⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hdc,
      ← mul_one (algebraMap R K a), ← Algebra.smul_def, TensorProduct.smul_tmul,
      Algebra.smul_def]
  | add z₁ z₂ hz₁ hz₂ =>
    obtain ⟨d₁, hd₁, b₁, hb₁⟩ := hz₁
    obtain ⟨d₂, hd₂, b₂, hb₂⟩ := hz₂
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂,
      algebraMap R B d₂ * b₁ + algebraMap R B d₁ * b₂, ?_⟩
    rw [mul_add, TensorProduct.tmul_add]
    have h1 : (algebraMap R K (d₁ * d₂) ⊗ₜ[R] (1 : B)) * z₁ =
        1 ⊗ₜ[R] (algebraMap R B d₂ * b₁) := by
      have hfac : (algebraMap R K (d₁ * d₂) ⊗ₜ[R] (1 : B)) =
          (algebraMap R K d₂ ⊗ₜ[R] (1 : B)) * (algebraMap R K d₁ ⊗ₜ[R] (1 : B)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul, mul_comm]
      rw [hfac, mul_assoc, hb₁, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        ← mul_one (algebraMap R K d₂), ← Algebra.smul_def, TensorProduct.smul_tmul,
        Algebra.smul_def]
    have h2 : (algebraMap R K (d₁ * d₂) ⊗ₜ[R] (1 : B)) * z₂ =
        1 ⊗ₜ[R] (algebraMap R B d₁ * b₂) := by
      have hfac : (algebraMap R K (d₁ * d₂) ⊗ₜ[R] (1 : B)) =
          (algebraMap R K d₁ ⊗ₜ[R] (1 : B)) * (algebraMap R K d₂ ⊗ₜ[R] (1 : B)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul]
      rw [hfac, mul_assoc, hb₂, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        ← mul_one (algebraMap R K d₁), ← Algebra.smul_def, TensorProduct.smul_tmul,
        Algebra.smul_def]
    rw [h1, h2]

private lemma exists_origin_aligned_generic_fiber
    {R B : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing B] [Algebra R B] [Algebra.FiniteType R B]
    (hloc : ∀ (p : Ideal R) [p.IsPrime],
      Nonempty ((Localization.AtPrime p ⊗[R] B) ≃ₐ[Localization.AtPrime p]
        MvPolynomial (Fin 2) (Localization.AtPrime p))) :
    ∃ (εB : B →ₐ[R] R)
      (eK : FractionRing R ⊗[R] B ≃ₐ[FractionRing R] MvPolynomial (Fin 2) (FractionRing R)),
      ∀ b : B, (eK (1 ⊗ₜ[R] b)).coeff 0 = algebraMap R (FractionRing R) (εB b) := by
  classical
  let K := FractionRing R
  obtain ⟨εB⟩ := exists_augmentation_of_locally_plane_pid hloc
  have hbot : (⊥ : Ideal R).primeCompl = nonZeroDivisors R := by
    ext x; simp [Ideal.mem_primeCompl_iff, mem_nonZeroDivisors_iff_ne_zero]
  let jbot : Localization.AtPrime (⊥ : Ideal R) →ₐ[R] K :=
    IsLocalization.liftAlgHom (M := (⊥ : Ideal R).primeCompl) (f := Algebra.ofId R K)
      fun ⟨y, hy⟩ ↦ IsLocalization.map_units K (⟨y, hbot ▸ hy⟩ : nonZeroDivisors R)
  let jbotInv : K →ₐ[R] Localization.AtPrime (⊥ : Ideal R) :=
    IsLocalization.liftAlgHom (M := nonZeroDivisors R)
      (f := Algebra.ofId R (Localization.AtPrime (⊥ : Ideal R)))
      fun ⟨y, hy⟩ ↦ IsLocalization.map_units (Localization.AtPrime (⊥ : Ideal R))
        (⟨y, hbot.symm ▸ hy⟩ : (⊥ : Ideal R).primeCompl)
  let ebot : Localization.AtPrime (⊥ : Ideal R) ≃ₐ[R] K :=
    AlgEquiv.ofAlgHom jbot jbotInv
      (IsLocalization.algHom_ext (nonZeroDivisors R) (AlgHom.ext fun r ↦ by
        change jbot (jbotInv (algebraMap R K r)) = algebraMap R K r
        rw [jbotInv.commutes, jbot.commutes]))
      (IsLocalization.algHom_ext (⊥ : Ideal R).primeCompl (AlgHom.ext fun r ↦ by
        change jbotInv (jbot (algebraMap R (Localization.AtPrime (⊥ : Ideal R)) r)) =
          algebraMap R (Localization.AtPrime (⊥ : Ideal R)) r
        rw [jbot.commutes, jbotInv.commutes]))
  obtain ⟨eBot⟩ := hloc (⊥ : Ideal R)
  let fwdK : K ⊗[R] B →ₐ[K] MvPolynomial (Fin 2) K :=
    Algebra.TensorProduct.lift (Algebra.ofId K (MvPolynomial (Fin 2) K))
      ((MvPolynomial.mapAlgHom ebot.toAlgHom).comp
        ((eBot.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight))
      (fun _ _ ↦ Commute.all _ _)
  let bwdK : MvPolynomial (Fin 2) K →ₐ[K] K ⊗[R] B :=
    MvPolynomial.aeval fun i ↦
      (Algebra.TensorProduct.map ebot.toAlgHom (AlgHom.id R B))
        (eBot.symm (MvPolynomial.X i))
  have hfwd_map : ∀ z : Localization.AtPrime (⊥ : Ideal R) ⊗[R] B,
      fwdK (Algebra.TensorProduct.map ebot.toAlgHom (AlgHom.id R B) z) =
        MvPolynomial.map ebot.toRingHom (eBot z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul r b =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, fwdK,
        Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, MvPolynomial.mapAlgHom_apply]
      have h1 : eBot (r ⊗ₜ[R] b) = MvPolynomial.C r * eBot (1 ⊗ₜ[R] b) := by
        have hsmul : r ⊗ₜ[R] b = algebraMap (Localization.AtPrime (⊥ : Ideal R))
            (Localization.AtPrime (⊥ : Ideal R) ⊗[R] B) r * (1 ⊗ₜ[R] b) := by
          change r ⊗ₜ[R] b = (r ⊗ₜ[R] 1) * (1 ⊗ₜ[R] b)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [hsmul, map_mul, eBot.commutes, MvPolynomial.algebraMap_eq]
      rw [h1, map_mul, MvPolynomial.map_C]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hbwd_map : ∀ Q : MvPolynomial (Fin 2) (Localization.AtPrime (⊥ : Ideal R)),
      bwdK (MvPolynomial.map ebot.toRingHom Q) =
        Algebra.TensorProduct.map ebot.toAlgHom (AlgHom.id R B) (eBot.symm Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, bwdK.commutes]
      have h1 : eBot.symm (MvPolynomial.C r) = r ⊗ₜ[R] (1 : B) := by
        rw [← MvPolynomial.algebraMap_eq, eBot.symm.commutes]; rfl
      rw [h1, Algebra.TensorProduct.map_tmul]; rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp, MvPolynomial.map_X, bwdK, MvPolynomial.aeval_X]
  let eK₀ : K ⊗[R] B ≃ₐ[K] MvPolynomial (Fin 2) K :=
    AlgEquiv.ofAlgHom fwdK bwdK
      (MvPolynomial.algHom_ext fun i ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, bwdK, MvPolynomial.aeval_X]
        rw [hfwd_map, AlgEquiv.apply_symm_apply, MvPolynomial.map_X])
      (Algebra.TensorProduct.ext
        (AlgHom.ext fun c ↦ by
          change bwdK (fwdK (algebraMap K (K ⊗[R] B) c)) = algebraMap K (K ⊗[R] B) c
          rw [fwdK.commutes, bwdK.commutes])
        (AlgHom.ext fun b ↦ by
          change bwdK (fwdK (1 ⊗ₜ[R] b)) = 1 ⊗ₜ[R] b
          have h1 :
              fwdK (1 ⊗ₜ[R] b) = MvPolynomial.map ebot.toRingHom (eBot (1 ⊗ₜ[R] b)) := by
            have := hfwd_map (1 ⊗ₜ[R] b)
            simpa [Algebra.TensorProduct.map_tmul] using this
          rw [h1, hbwd_map, AlgEquiv.symm_apply_apply, Algebra.TensorProduct.map_tmul]
          simp))
  let εK : MvPolynomial (Fin 2) K →ₐ[K] K :=
    (Algebra.TensorProduct.lift (Algebra.ofId K K) ((Algebra.ofId R K).comp εB)
      (fun _ _ ↦ Commute.all _ _)).comp eK₀.symm.toAlgHom
  let u₀ : Fin 2 → K := fun i ↦ εK (MvPolynomial.X i)
  let eK : K ⊗[R] B ≃ₐ[K] MvPolynomial (Fin 2) K := eK₀.trans (shiftAut u₀)
  refine ⟨εB, eK, fun b ↦ ?_⟩
  have hcomp : ((MvPolynomial.aeval (0 : Fin 2 → K)).comp (shiftAut u₀).toAlgHom) = εK := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp [shiftAut_X, u₀]
  have hval := AlgHom.congr_fun hcomp (eK₀ (1 ⊗ₜ[R] b))
  have hlhs : (MvPolynomial.aeval (0 : Fin 2 → K)) (eK (1 ⊗ₜ[R] b)) =
      (eK (1 ⊗ₜ[R] b)).coeff 0 := by
    change MvPolynomial.eval₂ (RingHom.id K) (0 : Fin 2 → K) (eK (1 ⊗ₜ[R] b)) = _
    rw [MvPolynomial.eval₂_id, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  have hrhs : εK (eK₀ (1 ⊗ₜ[R] b)) = algebraMap R K (εB b) := by simp [εK]
  exact hlhs.symm.trans (hval.trans hrhs)

private lemma exists_local_spread_at_prime
    {R B : Type u} [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]
    [Algebra.FiniteType R B]
    (εB : B →ₐ[R] R)
    (eK : FractionRing R ⊗[R] B ≃ₐ[FractionRing R] MvPolynomial (Fin 2) (FractionRing R))
    (heK_coeff0 : ∀ b : B, (eK (1 ⊗ₜ[R] b)).coeff 0 = algebraMap R (FractionRing R) (εB b))
    (𝔪 : Ideal R) [h𝔪 : 𝔪.IsPrime]
    (e𝔪₀ : Localization.AtPrime 𝔪 ⊗[R] B ≃ₐ[Localization.AtPrime 𝔪]
      MvPolynomial (Fin 2) (Localization.AtPrime 𝔪)) :
    let ι : B →ₐ[R] MvPolynomial (Fin 2) (FractionRing R) :=
      (eK.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
    ∃ (f : R) (_ : f ∉ 𝔪)
      (α : MvPolynomial (Fin 2) (FractionRing R) ≃ₐ[FractionRing R]
        MvPolynomial (Fin 2) (FractionRing R)),
      (∀ P, (α P).coeff 0 = P.coeff 0) ∧
      (∀ P, (α.symm P).coeff 0 = P.coeff 0) ∧
      (∀ P,
        (∃ n : ℕ, MvPolynomial.C (algebraMap R (FractionRing R) (f ^ n)) * P ∈ ι.range) ↔
          α.symm P ∈ poly2Sub (locRing (algebraMap R (FractionRing R)).range
            ⟨algebraMap R (FractionRing R) f, f, rfl⟩)) := by
  classical
  let K := FractionRing R
  have hRK_inj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let ι : B →ₐ[R] MvPolynomial (Fin 2) K :=
    (eK.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
  let A : Subalgebra R (MvPolynomial (Fin 2) K) := ι.range
  have hι_alg : ∀ r : R, ι (algebraMap R B r) = MvPolynomial.C (algebraMap R K r) := by
    intro r
    change eK (1 ⊗ₜ[R] algebraMap R B r) = MvPolynomial.C (algebraMap R K r)
    rw [← mul_one (algebraMap R B r), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
    change eK (algebraMap K (K ⊗[R] B) (algebraMap R K r)) = MvPolynomial.C (algebraMap R K r)
    rw [eK.commutes, MvPolynomial.algebraMap_eq]
  have hR_mem_A : ∀ r : R, MvPolynomial.C (algebraMap R K r) ∈ A := fun r ↦
    ⟨algebraMap R B r, hι_alg r⟩
  let Rsub : Subring K := (algebraMap R K).range
  let rOf (s : R) : Rsub := ⟨algebraMap R K s, s, rfl⟩
  have hrOf_val : ∀ s : R, ((rOf s : Rsub) : K) = algebraMap R K s := fun _ ↦ rfl
  let locSubA (s : R) : Subring (MvPolynomial (Fin 2) K) :=
    { carrier := { P | ∃ n : ℕ, MvPolynomial.C (algebraMap R K (s ^ n)) * P ∈ A }
      mul_mem' := by
        rintro P Q ⟨m, hm⟩ ⟨n, hn⟩
        refine ⟨m + n, ?_⟩
        have heq : MvPolynomial.C (algebraMap R K (s ^ (m + n))) * (P * Q) =
            (MvPolynomial.C (algebraMap R K (s ^ m)) * P) *
              (MvPolynomial.C (algebraMap R K (s ^ n)) * Q) := by
          rw [pow_add, map_mul, map_mul]; ring
        rw [heq]; exact A.mul_mem hm hn
      one_mem' := ⟨0, by simp [A.one_mem]⟩
      add_mem' := by
        rintro P Q ⟨m, hm⟩ ⟨n, hn⟩
        refine ⟨m + n, ?_⟩
        have heq : MvPolynomial.C (algebraMap R K (s ^ (m + n))) * (P + Q) =
            MvPolynomial.C (algebraMap R K (s ^ n)) *
              (MvPolynomial.C (algebraMap R K (s ^ m)) * P) +
            MvPolynomial.C (algebraMap R K (s ^ m)) *
              (MvPolynomial.C (algebraMap R K (s ^ n)) * Q) := by
          rw [pow_add, map_mul, map_mul]; ring
        rw [heq]
        exact A.add_mem (A.mul_mem (hR_mem_A _) hm) (A.mul_mem (hR_mem_A _) hn)
      zero_mem' := ⟨0, by simp [A.zero_mem]⟩
      neg_mem' := by
        rintro P ⟨m, hm⟩
        refine ⟨m, ?_⟩
        rw [mul_neg]; exact A.neg_mem hm }
  let R𝔪 := Localization.AtPrime 𝔪
  let j𝔪 : R𝔪 →ₐ[R] K :=
    IsLocalization.liftAlgHom (M := 𝔪.primeCompl) (f := Algebra.ofId R K) fun ⟨d, hd⟩ ↦ by
      have hd0 : d ≠ 0 := fun h0 ↦ hd (h0 ▸ 𝔪.zero_mem)
      exact IsLocalization.map_units K
        (⟨d, mem_nonZeroDivisors_of_ne_zero hd0⟩ : nonZeroDivisors R)
  let ε𝔪 : MvPolynomial (Fin 2) R𝔪 →ₐ[R𝔪] R𝔪 :=
    (Algebra.TensorProduct.lift (Algebra.ofId R𝔪 R𝔪) ((Algebra.ofId R R𝔪).comp εB)
      (fun _ _ ↦ Commute.all _ _)).comp e𝔪₀.symm.toAlgHom
  let v𝔪 : Fin 2 → R𝔪 := fun i ↦ ε𝔪 (MvPolynomial.X i)
  let e𝔪 : R𝔪 ⊗[R] B ≃ₐ[R𝔪] MvPolynomial (Fin 2) R𝔪 :=
    e𝔪₀.trans (shiftAut v𝔪)
  have he𝔪_coeff0 : ∀ b : B, (e𝔪 (1 ⊗ₜ[R] b)).coeff 0 = algebraMap R R𝔪 (εB b) := by
    intro b
    have hcomp :
        ((MvPolynomial.aeval (0 : Fin 2 → R𝔪)).comp (shiftAut v𝔪).toAlgHom) = ε𝔪 := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      simp [shiftAut_X, v𝔪]
    have hval := AlgHom.congr_fun hcomp (e𝔪₀ (1 ⊗ₜ[R] b))
    have hlhs : (MvPolynomial.aeval (0 : Fin 2 → R𝔪)) (e𝔪 (1 ⊗ₜ[R] b)) =
        (e𝔪 (1 ⊗ₜ[R] b)).coeff 0 := by
      change MvPolynomial.eval₂ (RingHom.id R𝔪) (0 : Fin 2 → R𝔪)
        (e𝔪 (1 ⊗ₜ[R] b)) = _
      rw [MvPolynomial.eval₂_id, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    have hrhs : ε𝔪 (e𝔪₀ (1 ⊗ₜ[R] b)) = algebraMap R R𝔪 (εB b) := by simp [ε𝔪]
    exact hlhs.symm.trans (hval.trans hrhs)
  let ψ𝔪 : R𝔪 ⊗[R] B →ₐ[R] K ⊗[R] B :=
    Algebra.TensorProduct.map j𝔪 (AlgHom.id R B)
  let αInv : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    (Algebra.TensorProduct.lift (Algebra.ofId K (MvPolynomial (Fin 2) K))
      ((MvPolynomial.mapAlgHom j𝔪).comp
        ((e𝔪.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight))
      (fun _ _ ↦ Commute.all _ _)).comp eK.symm.toAlgHom
  let αFwd : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    MvPolynomial.aeval fun i ↦ eK (ψ𝔪 (e𝔪.symm (MvPolynomial.X i)))
  have hαInv_eK : ∀ z : R𝔪 ⊗[R] B,
      αInv (eK (ψ𝔪 z)) = MvPolynomial.map j𝔪.toRingHom (e𝔪 z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul r b =>
      simp only [αInv, ψ𝔪, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.symm_apply_apply,
        Algebra.TensorProduct.lift_tmul, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, MvPolynomial.mapAlgHom_apply]
      have h1 : e𝔪 (r ⊗ₜ[R] b) = MvPolynomial.C r * e𝔪 (1 ⊗ₜ[R] b) := by
        have hsmul : r ⊗ₜ[R] b = algebraMap R𝔪 (R𝔪 ⊗[R] B) r * (1 ⊗ₜ[R] b) := by
          change r ⊗ₜ[R] b = (r ⊗ₜ[R] 1) * (1 ⊗ₜ[R] b)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [hsmul, map_mul, e𝔪.commutes, MvPolynomial.algebraMap_eq]
      rw [h1, map_mul, MvPolynomial.map_C]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hαFwd_map : ∀ Q : MvPolynomial (Fin 2) R𝔪,
      αFwd (MvPolynomial.map j𝔪.toRingHom Q) = eK (ψ𝔪 (e𝔪.symm Q)) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, αFwd.commutes]
      have h1 : e𝔪.symm (MvPolynomial.C r) = r ⊗ₜ[R] (1 : B) := by
        rw [← MvPolynomial.algebraMap_eq, e𝔪.symm.commutes]; rfl
      rw [h1]
      dsimp only [ψ𝔪]
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      change MvPolynomial.C (j𝔪 r) = eK (algebraMap K (K ⊗[R] B) (j𝔪 r))
      rw [eK.commutes, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp, MvPolynomial.map_X, αFwd, MvPolynomial.aeval_X]
  have hαInv_ι :
      ∀ b : B, αInv (ι b) = MvPolynomial.map j𝔪.toRingHom (e𝔪 (1 ⊗ₜ[R] b)) := by
    intro b
    have := hαInv_eK (1 ⊗ₜ[R] b)
    simpa [ι, ψ𝔪, Algebra.TensorProduct.map_tmul] using this
  let α : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
    AlgEquiv.ofAlgHom αFwd αInv
      (by
        refine MvPolynomial.algHom_ext fun i ↦ ?_
        change αFwd (αInv (MvPolynomial.X i)) = MvPolynomial.X i
        obtain ⟨d, hd0, b, hb⟩ :=
          exists_denom_mul_mem_range_of_fractionRing eK (MvPolynomial.X i)
        change ι b = MvPolynomial.C (algebraMap R K d) * MvPolynomial.X i at hb
        have hdK : algebraMap R K d ≠ 0 := fun h0 ↦ hd0 (hRK_inj (by rw [h0, map_zero]))
        have h1 : MvPolynomial.C (algebraMap R K d) * αFwd (αInv (MvPolynomial.X i)) =
            MvPolynomial.C (algebraMap R K d) * MvPolynomial.X i := by
          calc MvPolynomial.C (algebraMap R K d) * αFwd (αInv (MvPolynomial.X i))
              = αFwd (αInv (MvPolynomial.C (algebraMap R K d) * MvPolynomial.X i)) := by
                rw [map_mul, map_mul, ← MvPolynomial.algebraMap_eq, αInv.commutes,
                  αFwd.commutes, MvPolynomial.algebraMap_eq]
            _ = αFwd (αInv (ι b)) := by rw [← hb]
            _ = αFwd (MvPolynomial.map j𝔪.toRingHom (e𝔪 (1 ⊗ₜ[R] b))) := by
                rw [hαInv_ι]
            _ = eK (ψ𝔪 (1 ⊗ₜ[R] b)) := by rw [hαFwd_map, AlgEquiv.symm_apply_apply]
            _ = ι b := by simp [ι, ψ𝔪, Algebra.TensorProduct.map_tmul]
            _ = MvPolynomial.C (algebraMap R K d) * MvPolynomial.X i := hb
        exact mul_left_cancel₀ (by simpa using hdK) h1)
      (by
        refine MvPolynomial.algHom_ext fun i ↦ ?_
        simp only [AlgHom.comp_apply, AlgHom.id_apply, αFwd, MvPolynomial.aeval_X]
        rw [hαInv_eK, AlgEquiv.apply_symm_apply, MvPolynomial.map_X])
  have hα_symm_coeff0 : ∀ P : MvPolynomial (Fin 2) K, (α.symm P).coeff 0 = P.coeff 0 := by
    intro P
    obtain ⟨d, hd0, b, hb⟩ := exists_denom_mul_mem_range_of_fractionRing eK P
    change ι b = MvPolynomial.C (algebraMap R K d) * P at hb
    have hdK : algebraMap R K d ≠ 0 := fun h0 ↦ hd0 (hRK_inj (by rw [h0, map_zero]))
    have h1 : algebraMap R K d * (α.symm P).coeff 0 = algebraMap R K d * P.coeff 0 := by
      have hmul : MvPolynomial.C (algebraMap R K d) * α.symm P = αInv (ι b) := by
        rw [hb]; change _ = α.symm (MvPolynomial.C (algebraMap R K d) * P)
        rw [map_mul, ← MvPolynomial.algebraMap_eq, α.symm.commutes, MvPolynomial.algebraMap_eq]
      have hc := congr_arg (fun Q : MvPolynomial (Fin 2) K ↦ Q.coeff 0) hmul
      rw [MvPolynomial.coeff_C_mul, hαInv_ι, MvPolynomial.coeff_map, he𝔪_coeff0] at hc
      change algebraMap R K d * (α.symm P).coeff 0 = j𝔪 (algebraMap R R𝔪 (εB b)) at hc
      rw [j𝔪.commutes] at hc
      have hc2 := congr_arg (fun Q : MvPolynomial (Fin 2) K ↦ Q.coeff 0) hb
      rw [MvPolynomial.coeff_C_mul] at hc2
      have hc3 : (ι b).coeff 0 = algebraMap R K (εB b) := heK_coeff0 b
      rw [hc, ← hc3, hc2]
    exact mul_left_cancel₀ hdK h1
  have hα_coeff0 : ∀ P : MvPolynomial (Fin 2) K, (α P).coeff 0 = P.coeff 0 := by
    intro P
    have := hα_symm_coeff0 (α P)
    simpa using this.symm
  have hclear_tmul : ∀ z : R𝔪 ⊗[R] B, ∃ d : R, d ∉ 𝔪 ∧
      MvPolynomial.C (algebraMap R K d) * eK (ψ𝔪 z) ∈ A := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul r b =>
      obtain ⟨⟨a, ⟨d, hd⟩⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl r
      have hj :
          algebraMap R K d * j𝔪 (IsLocalization.mk' R𝔪 a ⟨d, hd⟩) = algebraMap R K a := by
        have hspec := IsLocalization.mk'_spec R𝔪 a ⟨d, hd⟩
        have hmap := congr_arg j𝔪 hspec
        simp only [map_mul, j𝔪.commutes] at hmap
        rw [mul_comm]; exact hmap
      refine ⟨d, hd, ?_⟩
      have heq : MvPolynomial.C (algebraMap R K d) *
          eK (ψ𝔪 (IsLocalization.mk' R𝔪 a ⟨d, hd⟩ ⊗ₜ[R] b)) =
          MvPolynomial.C (algebraMap R K a) * ι b := by
        have h1 : ψ𝔪 (IsLocalization.mk' R𝔪 a ⟨d, hd⟩ ⊗ₜ[R] b) =
            algebraMap K (K ⊗[R] B) (j𝔪 (IsLocalization.mk' R𝔪 a ⟨d, hd⟩)) *
              (1 ⊗ₜ[R] b) := by
          simp only [ψ𝔪, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
          change _ = (j𝔪 (IsLocalization.mk' R𝔪 a ⟨d, hd⟩) ⊗ₜ[R] 1) * (1 ⊗ₜ[R] b)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [h1, map_mul, eK.commutes, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul, hj]
        rfl
      rw [heq]
      exact A.mul_mem (hR_mem_A a) ⟨b, rfl⟩
    | add x y hx hy =>
      obtain ⟨d₁, hd₁, hx₁⟩ := hx
      obtain ⟨d₂, hd₂, hy₂⟩ := hy
      refine ⟨d₁ * d₂, h𝔪.mul_notMem hd₁ hd₂, ?_⟩
      rw [map_mul, map_mul, map_add, map_add, mul_add]
      have h1 : MvPolynomial.C (algebraMap R K d₁) * MvPolynomial.C (algebraMap R K d₂) *
          eK (ψ𝔪 x) = MvPolynomial.C (algebraMap R K d₂) *
            (MvPolynomial.C (algebraMap R K d₁) * eK (ψ𝔪 x)) := by ring
      have h2 : MvPolynomial.C (algebraMap R K d₁) * MvPolynomial.C (algebraMap R K d₂) *
          eK (ψ𝔪 y) = MvPolynomial.C (algebraMap R K d₁) *
            (MvPolynomial.C (algebraMap R K d₂) * eK (ψ𝔪 y)) := by ring
      rw [h1, h2]
      exact A.add_mem (A.mul_mem (hR_mem_A d₂) hx₁) (A.mul_mem (hR_mem_A d₁) hy₂)
  obtain ⟨dX0, hdX0, hX0⟩ := hclear_tmul (e𝔪.symm (MvPolynomial.X 0))
  obtain ⟨dX1, hdX1, hX1⟩ := hclear_tmul (e𝔪.symm (MvPolynomial.X 1))
  let d₁ : R := dX0 * dX1
  have hd₁ : d₁ ∉ 𝔪 := h𝔪.mul_notMem hdX0 hdX1
  have hαX_eq :
      ∀ i : Fin 2, α (MvPolynomial.X i) = eK (ψ𝔪 (e𝔪.symm (MvPolynomial.X i))) := by
    intro i
    simp only [α, AlgEquiv.ofAlgHom_apply, αFwd, MvPolynomial.aeval_X]
  have hd₁_X :
      ∀ i : Fin 2, MvPolynomial.C (algebraMap R K d₁) * α (MvPolynomial.X i) ∈ A := by
    intro i
    rw [hαX_eq]
    fin_cases i
    · change MvPolynomial.C (algebraMap R K d₁) *
          eK (ψ𝔪 (e𝔪.symm (MvPolynomial.X 0))) ∈ A
      have heq : MvPolynomial.C (algebraMap R K d₁) *
            eK (ψ𝔪 (e𝔪.symm (MvPolynomial.X 0))) =
          MvPolynomial.C (algebraMap R K dX1) *
            (MvPolynomial.C (algebraMap R K dX0) *
              eK (ψ𝔪 (e𝔪.symm (MvPolynomial.X 0)))) := by
        simp only [d₁, map_mul]; ring
      rw [heq]; exact A.mul_mem (hR_mem_A dX1) hX0
    · change MvPolynomial.C (algebraMap R K d₁) *
          eK (ψ𝔪 (e𝔪.symm (MvPolynomial.X 1))) ∈ A
      have heq : MvPolynomial.C (algebraMap R K d₁) *
            eK (ψ𝔪 (e𝔪.symm (MvPolynomial.X 1))) =
          MvPolynomial.C (algebraMap R K dX0) *
            (MvPolynomial.C (algebraMap R K dX1) *
              eK (ψ𝔪 (e𝔪.symm (MvPolynomial.X 1)))) := by
        simp only [d₁, map_mul]; ring
      rw [heq]; exact A.mul_mem (hR_mem_A dX0) hX1
  obtain ⟨sGen, hsGen⟩ := Algebra.FiniteType.out (R := R) (A := B)
  have hclear_poly : ∀ Q : MvPolynomial (Fin 2) R𝔪,
      ∃ d : R, d ∉ 𝔪 ∧
        MvPolynomial.map j𝔪.toRingHom Q ∈ poly2Sub (locRing Rsub (rOf d)) := by
    intro Q
    have hcoeff : ∀ m : Fin 2 →₀ ℕ, ∃ d : R, d ∉ 𝔪 ∧
        algebraMap R K d * j𝔪 (Q.coeff m) ∈ Rsub := by
      intro m
      obtain ⟨⟨a, ⟨d, hd⟩⟩, hm⟩ :=
        IsLocalization.mk'_surjective 𝔪.primeCompl (Q.coeff m)
      refine ⟨d, hd, a, ?_⟩
      rw [← hm]
      have hspec := IsLocalization.mk'_spec R𝔪 a ⟨d, hd⟩
      have hmap := congr_arg j𝔪 hspec
      simp only [map_mul, j𝔪.commutes] at hmap
      rw [mul_comm]; exact hmap.symm
    let dOf (m : Fin 2 →₀ ℕ) : R := Classical.choose (hcoeff m)
    have hdOf : ∀ m, dOf m ∉ 𝔪 ∧ algebraMap R K (dOf m) * j𝔪 (Q.coeff m) ∈ Rsub :=
      fun m ↦ Classical.choose_spec (hcoeff m)
    let d : R := ∏ m ∈ Q.support, dOf m
    have hd : d ∉ 𝔪 := by
      intro hmem
      obtain ⟨m, _, hm⟩ := h𝔪.prod_mem_iff.mp hmem
      exact (hdOf m).1 hm
    refine ⟨d, hd, mem_poly2Sub_iff.mpr fun m ↦ ?_⟩
    rw [MvPolynomial.coeff_map]
    by_cases hm : m ∈ Q.support
    · rw [mem_locRing_iff]
      refine ⟨1, ?_⟩
      rw [pow_one, hrOf_val]
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem dOf hm
      change algebraMap R K (∏ m' ∈ Q.support, dOf m') * j𝔪 (Q.coeff m) ∈ Rsub
      rw [hq, map_mul, mul_comm (algebraMap R K (dOf m)), mul_assoc]
      exact Rsub.mul_mem ⟨q, rfl⟩ (hdOf m).2
    · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
      exact (locRing Rsub (rOf d)).zero_mem
  let dGen (b : B) : R := Classical.choose (hclear_poly (e𝔪 (1 ⊗ₜ[R] b)))
  have hdGen : ∀ b : B, dGen b ∉ 𝔪 ∧
      MvPolynomial.map j𝔪.toRingHom (e𝔪 (1 ⊗ₜ[R] b)) ∈
        poly2Sub (locRing Rsub (rOf (dGen b))) :=
    fun b ↦ Classical.choose_spec (hclear_poly (e𝔪 (1 ⊗ₜ[R] b)))
  let d₂ : R := ∏ b ∈ sGen, dGen b
  have hd₂ : d₂ ∉ 𝔪 := by
    intro hmem
    obtain ⟨b, _, hb⟩ := h𝔪.prod_mem_iff.mp hmem
    exact (hdGen b).1 hb
  let f : R := d₁ * d₂
  have hf : f ∉ 𝔪 := h𝔪.mul_notMem hd₁ hd₂
  have hf_dvd_le : ∀ r : R, r ∣ f → locRing Rsub (rOf r) ≤ locRing Rsub (rOf f) := by
    rintro r ⟨q, hq⟩
    have hmul : rOf f = rOf r * rOf q := Subtype.ext (by
      change algebraMap R K f = algebraMap R K r * algebraMap R K q; rw [hq, map_mul])
    rw [hmul]
    exact locRing_le_locRing_mul_left Rsub (rOf r) (rOf q)
  have hαInv_A : ∀ P : MvPolynomial (Fin 2) K, P ∈ A →
      α.symm P ∈ poly2Sub (locRing Rsub (rOf f)) := by
    rintro P ⟨b, rfl⟩
    have hb : b ∈ Algebra.adjoin R (sGen : Set B) := by rw [hsGen]; trivial
    refine Algebra.adjoin_induction ?_ ?_
      (fun x y _ _ hx hy ↦ by rw [map_add, map_add]; exact (poly2Sub _).add_mem hx hy)
      (fun x y _ _ hx hy ↦ by rw [map_mul, map_mul]; exact (poly2Sub _).mul_mem hx hy) hb
    · intro x hx
      change αInv (ι x) ∈ poly2Sub (locRing Rsub (rOf f))
      rw [hαInv_ι]
      have hle : locRing Rsub (rOf (dGen x)) ≤ locRing Rsub (rOf f) :=
        hf_dvd_le (dGen x) (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem dGen hx) d₁)
      exact mem_poly2Sub_iff.mpr fun m ↦ hle (mem_poly2Sub_iff.mp (hdGen x).2 m)
    · intro r
      change α.symm (ι (algebraMap R B r)) ∈ poly2Sub (locRing Rsub (rOf f))
      rw [hι_alg r, ← MvPolynomial.algebraMap_eq, α.symm.commutes, MvPolynomial.algebraMap_eq]
      refine mem_poly2Sub_iff.mpr fun m ↦ ?_
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact le_locRing Rsub (rOf f) ⟨r, rfl⟩
      · exact (locRing Rsub (rOf f)).zero_mem
  refine ⟨f, hf, α, hα_coeff0, hα_symm_coeff0, fun P ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨n, hn⟩
    have h1 := hαInv_A _ hn
    rw [map_mul, ← MvPolynomial.algebraMap_eq, α.symm.commutes, MvPolynomial.algebraMap_eq] at h1
    refine mem_poly2Sub_iff.mpr fun m ↦ ?_
    have hm := mem_poly2Sub_iff.mp h1 m
    rw [MvPolynomial.coeff_C_mul, mem_locRing_iff] at hm
    obtain ⟨k, hk⟩ := hm
    rw [mem_locRing_iff]
    refine ⟨k + n, ?_⟩
    rw [pow_add, mul_assoc]
    simp only [hrOf_val, ← map_pow] at hk ⊢
    exact hk
  · intro hQ
    have hP : P = α (α.symm P) := (AlgEquiv.apply_symm_apply α P).symm
    change P ∈ locSubA f
    rw [hP, MvPolynomial.as_sum (α.symm P), map_sum]
    refine (locSubA f).sum_mem fun m _ ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, α.commutes,
      MvPolynomial.algebraMap_eq]
    refine (locSubA f).mul_mem ?_ ?_
    · obtain ⟨n, ⟨r, hr⟩⟩ := mem_locRing_iff.mp (mem_poly2Sub_iff.mp hQ m)
      refine ⟨n, ?_⟩
      rw [← map_mul, map_pow, ← hrOf_val, ← hr]
      exact hR_mem_A r
    · rw [map_finsuppProd, Finsupp.prod]
      simp only [map_pow]
      refine (locSubA f).prod_mem fun i _ ↦ (locSubA f).pow_mem ⟨1, ?_⟩ _
      rw [pow_one]
      have heq : MvPolynomial.C (algebraMap R K f) * α (MvPolynomial.X i) =
          MvPolynomial.C (algebraMap R K d₂) *
            (MvPolynomial.C (algebraMap R K d₁) * α (MvPolynomial.X i)) := by
        simp only [f, map_mul]; ring
      rw [heq]
      exact A.mul_mem (hR_mem_A d₂) (hd₁_X i)

private lemma mem_sq_iff_coeff_single_eq_zero
    {R : Type u} [CommRing R] [IsDomain R]
    (A : Subalgebra R (MvPolynomial (Fin 2) (FractionRing R)))
    (I : Ideal A)
    (hI_iff : ∀ a : A, a ∈ I ↔ (a : MvPolynomial (Fin 2) (FractionRing R)).coeff 0 = 0)
    (hspread : ∀ (𝔪 : Ideal R) [𝔪.IsPrime],
      ∃ (f : R) (_ : f ∉ 𝔪)
        (α : MvPolynomial (Fin 2) (FractionRing R) ≃ₐ[FractionRing R]
          MvPolynomial (Fin 2) (FractionRing R)),
        (∀ P, (α P).coeff 0 = P.coeff 0) ∧
        (∀ P, (α.symm P).coeff 0 = P.coeff 0) ∧
        (∀ P, (∃ n : ℕ, MvPolynomial.C (algebraMap R (FractionRing R) (f ^ n)) * P ∈ A) ↔
          α.symm P ∈ poly2Sub (locRing (algebraMap R (FractionRing R)).range
            ⟨algebraMap R (FractionRing R) f, f, rfl⟩)))
    {a : A} (haI : a ∈ I) :
    a ∈ I ^ 2 ↔
      ∀ i : Fin 2,
        (a : MvPolynomial (Fin 2) (FractionRing R)).coeff (Finsupp.single i 1) = 0 := by
  classical
  let K := FractionRing R
  let Rsub : Subring K := (algebraMap R K).range
  let rOf (s : R) : Rsub := ⟨algebraMap R K s, s, rfl⟩
  have hrOf_val : ∀ s : R, ((rOf s : Rsub) : K) = algebraMap R K s := fun _ ↦ rfl
  have halgMap_A_val : ∀ r : R,
      (algebraMap R A r : MvPolynomial (Fin 2) K) =
        MvPolynomial.C (algebraMap R K r) := fun r ↦ by
    rw [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply R K (MvPolynomial (Fin 2) K),
      MvPolynomial.algebraMap_eq]
  constructor
  · intro ha2 i
    rw [sq] at ha2
    refine Submodule.mul_induction_on ha2 (fun x hx y hy ↦ ?_)
      (fun x y hx hy ↦ by
        rw [Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, add_zero])
    exact coeff_single_mul_of_coeff_zero ((hI_iff x).mp hx) ((hI_iff y).mp hy) i
  · intro hlin
    let J : Ideal R :=
      { carrier := { s : R | algebraMap R A s * a ∈ I ^ 2 }
        add_mem' := fun {s t} hs ht ↦ by
          change algebraMap R A (s + t) * a ∈ I ^ 2
          rw [map_add, add_mul]; exact (I ^ 2).add_mem hs ht
        zero_mem' := by
          change algebraMap R A 0 * a ∈ I ^ 2
          rw [map_zero, zero_mul]; exact (I ^ 2).zero_mem
        smul_mem' := fun r {s} hs ↦ by
          change algebraMap R A (r * s) * a ∈ I ^ 2
          rw [map_mul, mul_assoc]; exact (I ^ 2).mul_mem_left _ hs }
    by_cases hJtop : J = ⊤
    · have h1 : (1 : R) ∈ J := by rw [hJtop]; trivial
      simpa [J] using h1
    · exfalso
      obtain ⟨𝔪, h𝔪_max, hJle⟩ := Ideal.exists_le_maximal J hJtop
      have h𝔪_prime : 𝔪.IsPrime := h𝔪_max.isPrime
      obtain ⟨f, hf𝔪, α, hα0, hα0', hαloc⟩ := hspread 𝔪
      have hαX0 : ∀ i : Fin 2, (α (MvPolynomial.X i)).coeff 0 = 0 := fun i ↦ by
        rw [hα0, MvPolynomial.coeff_zero_X]
      have hα'X0 : ∀ i : Fin 2, (α.symm (MvPolynomial.X i)).coeff 0 = 0 := fun i ↦ by
        rw [hα0', MvPolynomial.coeff_zero_X]
      let Q : MvPolynomial (Fin 2) K := α.symm (a : MvPolynomial (Fin 2) K)
      have hQ_mem : Q ∈ poly2Sub (locRing Rsub (rOf f)) :=
        (hαloc (a : MvPolynomial (Fin 2) K)).mp ⟨0, by simp⟩
      have hQ0 : Q.coeff 0 = 0 := (hα0' _).trans ((hI_iff a).mp haI)
      have hQ1 : ∀ i : Fin 2, Q.coeff (Finsupp.single i 1) = 0 := fun i ↦
        coeff_single_map_eq_zero_of_origin α.symm.toAlgHom hα'X0 ((hI_iff a).mp haI) hlin i
      have hαX_loc : ∀ i : Fin 2, ∃ k : ℕ,
          MvPolynomial.C (algebraMap R K (f ^ k)) * α (MvPolynomial.X i) ∈ A := fun i ↦
        (hαloc (α (MvPolynomial.X i))).mpr (by
          rw [AlgEquiv.symm_apply_apply]
          exact mem_poly2Sub_iff.mpr fun m ↦ by
            rw [MvPolynomial.coeff_X]
            split_ifs
            · exact (locRing Rsub (rOf f)).one_mem
            · exact (locRing Rsub (rOf f)).zero_mem)
      have hterm : ∀ m ∈ Q.support, ∃ k : ℕ, ∃ z : A, z ∈ I ^ 2 ∧
          (z : MvPolynomial (Fin 2) K) =
            MvPolynomial.C (algebraMap R K (f ^ k)) *
              α (MvPolynomial.monomial m (Q.coeff m)) := by
        intro m hm
        have hdeg : 2 ≤ m 0 + m 1 := by
          by_contra hlt
          push Not at hlt
          have hnz : Q.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
          rcases Nat.eq_zero_or_pos (m 0 + m 1) with h0 | hpos
          · exact hnz ((by ext i; fin_cases i <;> simp <;> omega : m = 0) ▸ hQ0)
          · rcases Nat.eq_zero_or_pos (m 0) with hm0 | hm0pos
            · exact hnz ((by ext i; fin_cases i <;> simp <;> omega :
                m = Finsupp.single 1 1) ▸ hQ1 1)
            · exact hnz ((by ext i; fin_cases i <;> simp <;> omega :
                m = Finsupp.single 0 1) ▸ hQ1 0)
        obtain ⟨i₁, i₂, m', hm'⟩ : ∃ (i₁ i₂ : Fin 2) (m' : Fin 2 →₀ ℕ),
            m = Finsupp.single i₁ 1 + Finsupp.single i₂ 1 + m' := by
          by_cases h02 : 2 ≤ m 0
          · refine ⟨0, 0, Finsupp.single 0 (m 0 - 2) + Finsupp.single 1 (m 1), ?_⟩
            ext i; fin_cases i <;> simp; omega
          · by_cases h01 : 1 ≤ m 0
            · refine ⟨0, 1, Finsupp.single 1 (m 1 - 1), ?_⟩
              ext i; fin_cases i <;> simp <;> omega
            · refine ⟨1, 1, Finsupp.single 1 (m 1 - 2), ?_⟩
              ext i; fin_cases i <;> simp <;> omega
        obtain ⟨k₁, ⟨r₁, hr₁⟩⟩ := mem_locRing_iff.mp (mem_poly2Sub_iff.mp hQ_mem m)
        obtain ⟨k₂, hk₂⟩ := hαX_loc i₁
        obtain ⟨k₃, hk₃⟩ := hαX_loc i₂
        have hm'_loc : ∃ k : ℕ,
            MvPolynomial.C (algebraMap R K (f ^ k)) * α (MvPolynomial.monomial m' 1) ∈ A :=
          (hαloc _).mpr (by
            rw [AlgEquiv.symm_apply_apply]
            exact mem_poly2Sub_iff.mpr fun m'' ↦ by
              rw [MvPolynomial.coeff_monomial]
              split_ifs
              · exact (locRing Rsub (rOf f)).one_mem
              · exact (locRing Rsub (rOf f)).zero_mem)
        obtain ⟨k₄, hk₄⟩ := hm'_loc
        let u₁ : A :=
          ⟨MvPolynomial.C (algebraMap R K (f ^ k₂)) * α (MvPolynomial.X i₁), hk₂⟩
        let u₂ : A :=
          ⟨MvPolynomial.C (algebraMap R K (f ^ k₃)) * α (MvPolynomial.X i₂), hk₃⟩
        let u₃ : A :=
          ⟨MvPolynomial.C (algebraMap R K (f ^ k₄)) * α (MvPolynomial.monomial m' 1), hk₄⟩
        have hu₁ : u₁ ∈ I := (hI_iff u₁).mpr (by
          change (MvPolynomial.C (algebraMap R K (f ^ k₂)) * α (MvPolynomial.X i₁)).coeff 0 = 0
          rw [MvPolynomial.coeff_C_mul, hαX0 i₁, mul_zero])
        have hu₂ : u₂ ∈ I := (hI_iff u₂).mpr (by
          change (MvPolynomial.C (algebraMap R K (f ^ k₃)) * α (MvPolynomial.X i₂)).coeff 0 = 0
          rw [MvPolynomial.coeff_C_mul, hαX0 i₂, mul_zero])
        refine ⟨k₁ + k₂ + k₃ + k₄, algebraMap R A r₁ * (u₁ * u₂) * u₃, ?_, ?_⟩
        · rw [sq]
          exact (I * I).mul_mem_right u₃ ((I * I).mul_mem_left _ (Ideal.mul_mem_mul hu₁ hu₂))
        · have hmon : MvPolynomial.monomial m (Q.coeff m) =
              MvPolynomial.C (Q.coeff m) * MvPolynomial.X i₁ * MvPolynomial.X i₂ *
                MvPolynomial.monomial m' 1 := by
            rw [hm']
            simp only [MvPolynomial.X, MvPolynomial.C_mul_monomial,
              MvPolynomial.monomial_mul_monomial, mul_one]
          rw [hmon, map_mul, map_mul, map_mul, ← MvPolynomial.algebraMap_eq, α.commutes,
            MvPolynomial.algebraMap_eq]
          simp only [Subalgebra.coe_mul, halgMap_A_val, u₁, u₂, u₃]
          have hfr : (MvPolynomial.C (algebraMap R K r₁) : MvPolynomial (Fin 2) K) =
              MvPolynomial.C (algebraMap R K (f ^ k₁)) * MvPolynomial.C (Q.coeff m) := by
            rw [← map_mul, map_pow, ← hrOf_val, ← hr₁]
          rw [hfr]
          simp only [pow_add, map_mul]
          ring
      let kOf (m : Fin 2 →₀ ℕ) : ℕ :=
        if hm : m ∈ Q.support then Classical.choose (hterm m hm) else 0
      let N : ℕ := Q.support.sup kOf
      have hN : algebraMap R A (f ^ N) * a ∈ I ^ 2 := by
        have hsum_eq : algebraMap R A (f ^ N) * a =
            ∑ m ∈ Q.support, if hm : m ∈ Q.support then
              algebraMap R A (f ^ (N - kOf m)) *
                Classical.choose (Classical.choose_spec (hterm m hm))
            else 0 := by
          apply Subtype.ext
          change (algebraMap R A (f ^ N) : MvPolynomial (Fin 2) K) * (a : MvPolynomial (Fin 2) K) =
            A.val _
          rw [halgMap_A_val, map_sum]
          have ha_eq : (a : MvPolynomial (Fin 2) K) =
              ∑ m ∈ Q.support, α (MvPolynomial.monomial m (Q.coeff m)) := by
            rw [← map_sum, ← MvPolynomial.as_sum Q]
            exact (AlgEquiv.apply_symm_apply α _).symm
          rw [ha_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          simp only [hm, ↓reduceDIte]
          have hspec := Classical.choose_spec (Classical.choose_spec (hterm m hm))
          change _ = (algebraMap R A (f ^ (N - kOf m)) : MvPolynomial (Fin 2) K) * _
          rw [halgMap_A_val, hspec.2]
          have hle : kOf m ≤ N := Finset.le_sup (f := kOf) hm
          have hk_eq : kOf m = Classical.choose (hterm m hm) := by
            simp only [kOf, hm, ↓reduceDIte]
          rw [← mul_assoc, ← map_mul, ← map_mul, ← pow_add, ← hk_eq,
            Nat.sub_add_cancel hle]
        rw [hsum_eq]
        refine (I ^ 2).sum_mem fun m hm ↦ ?_
        simp only [hm, ↓reduceDIte]
        exact (I ^ 2).mul_mem_left _ (Classical.choose_spec (Classical.choose_spec (hterm m hm))).1
      have hfN : f ^ N ∈ 𝔪 := hJle hN
      exact hf𝔪 (h𝔪_prime.mem_of_pow_mem N hfN)

private lemma rank_le_two_of_injective_to_fin_two
    {R M : Type u} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    {n : ℕ} (b : Module.Basis (Fin n) R M)
    (f : M →ₗ[R] (Fin 2 → FractionRing R)) (hf : Function.Injective f) :
    n ≤ 2 := by
  classical
  let K := FractionRing R
  have hRK_inj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hlin_indep : LinearIndependent K (fun j : Fin n ↦ f (b j)) := by
    rw [linearIndependent_iff]
    intro c hc
    have hclear : ∀ j : Fin n, ∃ (a d : R), d ≠ 0 ∧
        algebraMap R K d * c j = algebraMap R K a := by
      intro j
      obtain ⟨⟨a, ⟨d, hd⟩⟩, hcj⟩ :=
        IsLocalization.mk'_surjective (nonZeroDivisors R) (c j)
      exact ⟨a, d, nonZeroDivisors.ne_zero hd, by
        rw [← hcj]; exact IsLocalization.mk'_spec' K a ⟨d, hd⟩⟩
    let dOf (j : Fin n) : R := Classical.choose (Classical.choose_spec (hclear j))
    let aOf (j : Fin n) : R := Classical.choose (hclear j)
    have hda : ∀ j, dOf j ≠ 0 ∧ algebraMap R K (dOf j) * c j = algebraMap R K (aOf j) :=
      fun j ↦ Classical.choose_spec (Classical.choose_spec (hclear j))
    let D : R := ∏ j : Fin n, dOf j
    have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hda j).1
    let rOfj (j : Fin n) : R := (∏ j' ∈ Finset.univ.erase j, dOf j') * aOf j
    have hDc : ∀ j : Fin n, algebraMap R K D * c j = algebraMap R K (rOfj j) := by
      intro j
      have hsplit : D = (∏ j' ∈ Finset.univ.erase j, dOf j') * dOf j := by
        rw [mul_comm]; exact (Finset.mul_prod_erase Finset.univ dOf (Finset.mem_univ j)).symm
      rw [hsplit, map_mul, mul_assoc, (hda j).2, ← map_mul]
    have hsumR : ∑ j : Fin n, rOfj j • b j = 0 := by
      apply hf
      rw [map_zero, map_sum]
      ext i
      have h1 : (∑ j : Fin n, f (rOfj j • b j)) i =
          algebraMap R K D * (Finsupp.linearCombination K (fun j ↦ f (b j)) c) i := by
        rw [Finsupp.linearCombination_apply,
          Finsupp.sum_fintype c (fun j a ↦ a • f (b j)) (fun _ ↦ zero_smul _ _),
          Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, smul_eq_mul,
          ← mul_assoc, hDc j]
      rw [h1, hc, Pi.zero_apply, mul_zero]
    have hr0 : ∀ j : Fin n, rOfj j = 0 := by
      have hlinR := b.linearIndependent
      let g : Fin n →₀ R := Finsupp.equivFunOnFinite.symm rOfj
      have hg : Finsupp.linearCombination R b g = 0 := by
        rw [Finsupp.linearCombination_apply,
          Finsupp.sum_fintype g (fun j a ↦ a • b j) (fun _ ↦ zero_smul _ _)]
        exact hsumR
      have hg0 := linearIndependent_iff.mp hlinR g hg
      intro j
      exact congr_arg (fun h : Fin n →₀ R ↦ h j) hg0
    ext j
    have h0 := hDc j
    rw [hr0 j, map_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (fun h ↦ hD0 (hRK_inj (by rw [h, map_zero])))
  exact card_le_two_of_linearIndependent_fin_two hlin_indep

private lemma exists_two_cotangent_generators
    {R A : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (φ : A →ₐ[R] MvPolynomial (Fin 2) (FractionRing R))
    (εA : A →ₐ[R] R)
    (I : Ideal A)
    (hI_ker : I = RingHom.ker εA.toRingHom)
    (hI2_iff : ∀ a : A, a ∈ I →
      (a ∈ I ^ 2 ↔ ∀ i : Fin 2, (φ a).coeff (Finsupp.single i 1) = 0)) :
    ∃ x : Fin 2 → A, (∀ i : Fin 2, x i ∈ I) ∧
      (∀ a : A, a ∈ I → ∃ c : Fin 2 → R,
        a - (algebraMap R A (c 0) * x 0 + algebraMap R A (c 1) * x 1) ∈ I ^ 2) := by
  classical
  let K := FractionRing R
  have hRK_inj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hφ_alg : ∀ r : R,
      φ (algebraMap R A r) = MvPolynomial.C (algebraMap R K r) := fun r ↦ by
    rw [φ.commutes, IsScalarTower.algebraMap_apply R K (MvPolynomial (Fin 2) K),
      MvPolynomial.algebraMap_eq]
  have hmk_smul : ∀ (r : R) (a : A),
      r • Ideal.Quotient.mk (I ^ 2) a = Ideal.Quotient.mk (I ^ 2) (algebraMap R A r * a) := by
    intro r a
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A (A ⧸ I ^ 2), map_mul]
    rfl
  let Qmod : Submodule R (A ⧸ I ^ 2) := (I.map (Ideal.Quotient.mk (I ^ 2))).restrictScalars R
  have hq_ex : ∀ q : Qmod, ∃ a : A, a ∈ I ∧ Ideal.Quotient.mk (I ^ 2) a = q := fun q ↦
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp q.2
  have hQ_fg : ∃ (S : Finset Qmod), Submodule.span R (S : Set Qmod) = ⊤ := by
    have hA_noeth : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
    obtain ⟨S_I, hSI⟩ := IsNoetherian.noetherian I
    let toQ : A → Qmod := fun a ↦
      if ha : a ∈ I then ⟨Ideal.Quotient.mk (I ^ 2) a, Ideal.mem_map_of_mem _ ha⟩ else 0
    refine ⟨S_I.image toQ, eq_top_iff.mpr fun q _ ↦ ?_⟩
    obtain ⟨a, haI, haq⟩ := hq_ex q
    have ha_span : a ∈ Submodule.span A (S_I : Set A) := by rwa [hSI]
    obtain ⟨c, hc⟩ := Submodule.mem_span_finset.mp ha_span
    have hq_eq : q = ∑ g ∈ S_I, εA (c g) • toQ g := by
      apply Subtype.ext
      have hsub : ((∑ g ∈ S_I, εA (c g) • toQ g : Qmod) : A ⧸ I ^ 2) =
          ∑ g ∈ S_I, ((εA (c g) • toQ g : Qmod) : A ⧸ I ^ 2) :=
        map_sum Qmod.subtype _ _
      rw [hsub, ← haq, ← hc.2, map_sum]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hgI : g ∈ I := by rw [← hSI]; exact Submodule.subset_span hg
      have hdiff : c g - algebraMap R A (εA (c g)) ∈ I := by
        rw [hI_ker, RingHom.mem_ker]
        change εA (c g - algebraMap R A (εA (c g))) = 0
        rw [map_sub, εA.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      have hmul2 : (c g - algebraMap R A (εA (c g))) * g ∈ I ^ 2 := by
        rw [sq]; exact Ideal.mul_mem_mul hdiff hgI
      have hmk : Ideal.Quotient.mk (I ^ 2) (c g * g) =
          Ideal.Quotient.mk (I ^ 2) (algebraMap R A (εA (c g)) * g) := by
        rw [← sub_eq_zero, ← map_sub, ← sub_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact hmul2
      rw [smul_eq_mul, hmk, Submodule.coe_smul_of_tower]
      simp only [toQ, hgI, ↓reduceDIte]
      exact (hmk_smul (εA (c g)) g).symm
    rw [hq_eq]
    refine Submodule.sum_mem _ fun g hg ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem toQ hg))
  let linMapFun : Qmod → (Fin 2 → K) := fun q i ↦
    (φ (Classical.choose (hq_ex q))).coeff (Finsupp.single i 1)
  have hlinMap_mk : ∀ (a : A) (ha : a ∈ I) (i : Fin 2),
      linMapFun ⟨Ideal.Quotient.mk (I ^ 2) a, Ideal.mem_map_of_mem _ ha⟩ i =
        (φ a).coeff (Finsupp.single i 1) := by
    intro a ha i
    let q : Qmod := ⟨Ideal.Quotient.mk (I ^ 2) a, Ideal.mem_map_of_mem _ ha⟩
    have hspec := Classical.choose_spec (hq_ex q)
    have hdiff_mem : Classical.choose (hq_ex q) - a ∈ I ^ 2 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact hspec.2
    have h0 := (hI2_iff _ (I.sub_mem hspec.1 ha)).mp hdiff_mem i
    rw [map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at h0
    exact h0
  let linMap : Qmod →ₗ[R] (Fin 2 → K) :=
    { toFun := linMapFun
      map_add' := fun q₁ q₂ ↦ by
        obtain ⟨a₁, ha₁, hq₁⟩ := hq_ex q₁
        obtain ⟨a₂, ha₂, hq₂⟩ := hq_ex q₂
        have h1 : q₁ = ⟨Ideal.Quotient.mk (I ^ 2) a₁, Ideal.mem_map_of_mem _ ha₁⟩ :=
          Subtype.ext hq₁.symm
        have h2 : q₂ = ⟨Ideal.Quotient.mk (I ^ 2) a₂, Ideal.mem_map_of_mem _ ha₂⟩ :=
          Subtype.ext hq₂.symm
        have h12 : q₁ + q₂ = ⟨Ideal.Quotient.mk (I ^ 2) (a₁ + a₂),
            Ideal.mem_map_of_mem _ (I.add_mem ha₁ ha₂)⟩ :=
          Subtype.ext (by
            rw [Submodule.coe_add, ← hq₁, ← hq₂]; exact (map_add _ a₁ a₂).symm)
        ext i
        rw [h12, hlinMap_mk (a₁ + a₂) (I.add_mem ha₁ ha₂) i, h1, h2, Pi.add_apply,
          hlinMap_mk a₁ ha₁ i, hlinMap_mk a₂ ha₂ i, map_add, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply]
      map_smul' := fun r q ↦ by
        obtain ⟨a, ha, hq⟩ := hq_ex q
        have h1 : q = ⟨Ideal.Quotient.mk (I ^ 2) a, Ideal.mem_map_of_mem _ ha⟩ :=
          Subtype.ext hq.symm
        have h2 : r • q = ⟨Ideal.Quotient.mk (I ^ 2) (algebraMap R A r * a),
            Ideal.mem_map_of_mem _ (I.mul_mem_left _ ha)⟩ :=
          Subtype.ext (by rw [Submodule.coe_smul_of_tower, ← hq, hmk_smul])
        ext i
        rw [h2, hlinMap_mk _ (I.mul_mem_left _ ha) i, h1, RingHom.id_apply, Pi.smul_apply,
          hlinMap_mk a ha i]
        simp only [map_mul, hφ_alg, MvPolynomial.coeff_C_mul, Algebra.smul_def] }
  have hlinMap_inj : Function.Injective linMap := by
    intro q₁ q₂ h
    obtain ⟨a₁, ha₁, hq₁⟩ := hq_ex q₁
    obtain ⟨a₂, ha₂, hq₂⟩ := hq_ex q₂
    have h1 : q₁ = ⟨Ideal.Quotient.mk (I ^ 2) a₁, Ideal.mem_map_of_mem _ ha₁⟩ :=
      Subtype.ext hq₁.symm
    have h2 : q₂ = ⟨Ideal.Quotient.mk (I ^ 2) a₂, Ideal.mem_map_of_mem _ ha₂⟩ :=
      Subtype.ext hq₂.symm
    apply Subtype.ext
    rw [← hq₁, ← hq₂, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    refine (hI2_iff _ (I.sub_mem ha₁ ha₂)).mpr fun i ↦ ?_
    have hi := congr_fun h i
    rw [h1, h2] at hi
    change linMapFun _ i = linMapFun _ i at hi
    rw [hlinMap_mk a₁ ha₁ i, hlinMap_mk a₂ ha₂ i] at hi
    rw [map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hi, sub_self]
  have hQ_tf : Module.IsTorsionFree R Qmod :=
    Module.IsTorsionFree.of_smul_eq_zero fun r q hrq ↦ by
      by_cases hr : r = 0
      · exact Or.inl hr
      · right
        apply hlinMap_inj
        rw [map_zero]
        have h0 := congr_arg linMap hrq
        rw [map_smul, map_zero] at h0
        ext i
        have hi := congr_fun h0 i
        simp only [Pi.smul_apply, Algebra.smul_def, Pi.zero_apply] at hi
        exact (mul_eq_zero.mp hi).resolve_left (fun h ↦ hr (hRK_inj (by rw [h, map_zero])))
  obtain ⟨S_Q, hSQ⟩ := hQ_fg
  have hSQ_range : Submodule.span R (Set.range (Subtype.val : S_Q → Qmod)) = ⊤ := by
    simpa [Subtype.range_coe_subtype] using hSQ
  obtain ⟨nQ, bQ⟩ := @Module.basisOfFiniteTypeTorsionFree S_Q R _ Qmod _ _ _ _ _
    (Subtype.val : S_Q → Qmod) hSQ_range hQ_tf
  have hnQ_le : nQ ≤ 2 := rank_le_two_of_injective_to_fin_two bQ linMap hlinMap_inj
  let x : Fin 2 → A := fun i ↦
    if h : i.val < nQ then Classical.choose (hq_ex (bQ ⟨i.val, h⟩)) else 0
  have hx_mem : ∀ i : Fin 2, x i ∈ I := by
    intro i
    simp only [x]
    split_ifs with h
    · exact (Classical.choose_spec (hq_ex (bQ ⟨i.val, h⟩))).1
    · exact I.zero_mem
  refine ⟨x, hx_mem, fun a haI ↦ ?_⟩
  let q : Qmod := ⟨Ideal.Quotient.mk (I ^ 2) a, Ideal.mem_map_of_mem _ haI⟩
  let c : Fin 2 → R := fun i ↦ if h : i.val < nQ then bQ.repr q ⟨i.val, h⟩ else 0
  refine ⟨c, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have hq_rep : q = ∑ j : Fin nQ, bQ.repr q j • bQ j := (bQ.sum_repr q).symm
  have hq_two :
      q = c 0 • ⟨Ideal.Quotient.mk (I ^ 2) (x 0), Ideal.mem_map_of_mem _ (hx_mem 0)⟩ +
      c 1 • ⟨Ideal.Quotient.mk (I ^ 2) (x 1), Ideal.mem_map_of_mem _ (hx_mem 1)⟩ := by
    have hterm : ∀ i : Fin 2,
        c i • (⟨Ideal.Quotient.mk (I ^ 2) (x i), Ideal.mem_map_of_mem _ (hx_mem i)⟩ : Qmod) =
          if h : i.val < nQ then bQ.repr q ⟨i.val, h⟩ • bQ ⟨i.val, h⟩ else 0 := by
      intro i
      split_ifs with h
      · simp only [c, h, ↓reduceDIte]
        congr 1
        apply Subtype.ext
        simp only [x, h, ↓reduceDIte]
        exact (Classical.choose_spec (hq_ex (bQ ⟨i.val, h⟩))).2
      · simp [c, h]
    rw [hterm 0, hterm 1]
    refine hq_rep.trans ?_
    have hn : nQ = 0 ∨ nQ = 1 ∨ nQ = 2 := by omega
    rcases hn with rfl | rfl | rfl
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.val_zero, Fin.val_one,
        lt_self_iff_false, Nat.not_lt_zero, ↓reduceDIte, add_zero]
    · rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, Fin.val_one, Nat.zero_lt_one, lt_self_iff_false,
        ↓reduceDIte, add_zero]
      rfl
    · rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.zero_lt_two, Nat.one_lt_two, ↓reduceDIte]
      rfl
  have hval := congr_arg Subtype.val hq_two
  rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower] at hval
  change Ideal.Quotient.mk (I ^ 2) a =
    c 0 • Ideal.Quotient.mk (I ^ 2) (x 0) + c 1 • Ideal.Quotient.mk (I ^ 2) (x 1) at hval
  rw [hmk_smul, hmk_smul, ← map_add] at hval
  exact hval

/-- Global embedding into `MvPolynomial (Fin 2) (FractionRing R)`, local spreading out at every
prime ideal of `R`, characterization of `I ^ 2`, and two-element spanning set of `I / I²`. -/
public theorem exists_embedded_spread_and_cotangent_generators
    {R B : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing B] [Algebra R B] [Algebra.FiniteType R B] [Module.Flat R B]
    (hloc : ∀ (p : Ideal R) [p.IsPrime],
      Nonempty ((Localization.AtPrime p ⊗[R] B) ≃ₐ[Localization.AtPrime p]
        MvPolynomial (Fin 2) (Localization.AtPrime p))) :
    ∃ (A : Subalgebra R (MvPolynomial (Fin 2) (FractionRing R)))
      (_ : B ≃ₐ[R] A) (I : Ideal A) (x : Fin 2 → A),
      (∀ a : A, a ∈ I ↔ (a : MvPolynomial (Fin 2) (FractionRing R)).coeff 0 = 0) ∧
      (∀ r : R, MvPolynomial.C (algebraMap R (FractionRing R) r) ∈ A) ∧
      (∀ i : Fin 2, x i ∈ I) ∧
      (∀ a : A, a ∈ I →
        (a ∈ I ^ 2 ↔ ∀ i : Fin 2,
          (a : MvPolynomial (Fin 2) (FractionRing R)).coeff (Finsupp.single i 1) = 0)) ∧
      (∀ a : A, a ∈ I → ∃ c : Fin 2 → R,
        a - (algebraMap R A (c 0) * x 0 + algebraMap R A (c 1) * x 1) ∈ I ^ 2) ∧
      (∀ (𝔪 : Ideal R) [𝔪.IsPrime],
        ∃ (f : R) (_ : f ∉ 𝔪)
          (α : MvPolynomial (Fin 2) (FractionRing R) ≃ₐ[FractionRing R]
            MvPolynomial (Fin 2) (FractionRing R)),
          (∀ P, (α P).coeff 0 = P.coeff 0) ∧
          (∀ P, (α.symm P).coeff 0 = P.coeff 0) ∧
          (∀ P,
            (∃ n : ℕ, MvPolynomial.C (algebraMap R (FractionRing R) (f ^ n)) * P ∈ A) ↔
              α.symm P ∈ poly2Sub (locRing (algebraMap R (FractionRing R)).range
                ⟨algebraMap R (FractionRing R) f, f, rfl⟩))) := by
  classical
  let K := FractionRing R
  have hRK_inj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  obtain ⟨εB, eK, heK_coeff0⟩ := exists_origin_aligned_generic_fiber hloc
  let ι : B →ₐ[R] MvPolynomial (Fin 2) K :=
    (eK.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
  have hι_inj : Function.Injective ι :=
    eK.injective.comp (Algebra.TensorProduct.includeRight_injective hRK_inj)
  let A : Subalgebra R (MvPolynomial (Fin 2) K) := ι.range
  let eBA : B ≃ₐ[R] A := AlgEquiv.ofInjective ι hι_inj
  let εA : A →ₐ[R] R := εB.comp eBA.symm.toAlgHom
  let I : Ideal A := RingHom.ker εA.toRingHom
  have hI_iff : ∀ a : A, a ∈ I ↔ (a : MvPolynomial (Fin 2) K).coeff 0 = 0 := by
    intro a
    obtain ⟨b, hb⟩ := a.2
    have ha_eq : a = eBA b := Subtype.ext hb.symm
    have hεa : εA a = εB b := by simp [εA, ha_eq]
    change εA a = 0 ↔ (a : MvPolynomial (Fin 2) K).coeff 0 = 0
    rw [hεa, ← hb]
    change εB b = 0 ↔ (eK (1 ⊗ₜ[R] b)).coeff 0 = 0
    rw [heK_coeff0 b]
    exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ hRK_inj (by rw [h, map_zero])⟩
  have hR_mem_A : ∀ r : R, MvPolynomial.C (algebraMap R K r) ∈ A := by
    intro r
    refine ⟨algebraMap R B r, ?_⟩
    change eK (1 ⊗ₜ[R] algebraMap R B r) = MvPolynomial.C (algebraMap R K r)
    rw [← mul_one (algebraMap R B r), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
    change eK (algebraMap K (K ⊗[R] B) (algebraMap R K r)) = MvPolynomial.C (algebraMap R K r)
    rw [eK.commutes, MvPolynomial.algebraMap_eq]
  have hspread : ∀ (𝔪 : Ideal R) [𝔪.IsPrime],
      ∃ (f : R) (_ : f ∉ 𝔪)
        (α : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K),
        (∀ P, (α P).coeff 0 = P.coeff 0) ∧
        (∀ P, (α.symm P).coeff 0 = P.coeff 0) ∧
        (∀ P, (∃ n : ℕ, MvPolynomial.C (algebraMap R K (f ^ n)) * P ∈ A) ↔
          α.symm P ∈ poly2Sub
            (locRing (algebraMap R K).range ⟨algebraMap R K f, f, rfl⟩)) := by
    intro 𝔪 h𝔪
    obtain ⟨e𝔪₀⟩ := hloc 𝔪
    exact exists_local_spread_at_prime εB eK heK_coeff0 𝔪 e𝔪₀
  have hI2_iff : ∀ a : A, a ∈ I →
      (a ∈ I ^ 2 ↔
        ∀ i : Fin 2, (a : MvPolynomial (Fin 2) K).coeff (Finsupp.single i 1) = 0) :=
    fun _ haI ↦ mem_sq_iff_coeff_single_eq_zero A I hI_iff hspread haI
  have hA_ft : Algebra.FiniteType R A := Algebra.FiniteType.equiv ‹Algebra.FiniteType R B› eBA
  obtain ⟨x, hx_mem, hx_span⟩ :=
    @exists_two_cotangent_generators R A _ _ _ _ _ hA_ft A.val εA I rfl hI2_iff
  exact ⟨A, eBA, I, x, hI_iff, hR_mem_A, hx_mem, hI2_iff, hx_span, hspread⟩

end Polynomial.PlaneFibration
