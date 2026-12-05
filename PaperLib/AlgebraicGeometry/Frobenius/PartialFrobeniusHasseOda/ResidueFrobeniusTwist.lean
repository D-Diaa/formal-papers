module

public import PaperLib.NumberTheory.ShimuraVariety.PelStratification.PolarizedDieudonne
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

import Mathlib.Algebra.Algebra.Pi
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Ring

/-!
# Residue Embeddings, Frobenius Twists, and Mod-`p` Module Reductions

This module develops the residue embedding action and unramified decomposition of `k ⊗[ℤ] 𝓞 F`,
together with the Frobenius twist functor `FrobTwistMod p k N` over a perfect field `k` of
characteristic `p` and the modulo-`p` reduction functor `ModPReduction W p k red N`.

All results are proved under standard Lean axioms.
-/

public section

open scoped NumberField TensorProduct

namespace AlgebraicGeometry.RMRosatiSerreTate

/-! ### 1. Residue Embeddings and Unramified `k ⊗[ℤ] 𝓞 F` Decomposition -/

section ResidueEmbeddings

/-- The Frobenius permutation `β ↦ (frobeniusEquiv k p).toRingHom.comp β` on `(𝓞 F →+* k)`. -/
noncomputable def residueFrobPerm (F : Type*) [Field F]
    (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p] :
    Equiv.Perm (𝓞 F →+* k) where
  toFun β := (frobeniusEquiv k p).toRingHom.comp β
  invFun β := (frobeniusEquiv k p).symm.toRingHom.comp β
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

theorem residueFrobPerm_def (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    (k : Type*) [Field k] [CharP k p] [PerfectRing k p] :
    residueFrobPerm F p k =
      { toFun := fun β ↦ (frobeniusEquiv k p).toRingHom.comp β
        invFun := fun β ↦ (frobeniusEquiv k p).symm.toRingHom.comp β
        left_inv := fun _ ↦ (by ext; simp)
        right_inv := fun _ ↦ (by ext; simp) } := by
  rw [residueFrobPerm]

@[simp, grind =] theorem residueFrobPerm_apply {F : Type*} [Field F]
    {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (β : 𝓞 F →+* k) (x : 𝓞 F) : residueFrobPerm F p k β x = (β x) ^ p := by
  rw [residueFrobPerm_def]; rfl

@[simp, grind =] theorem residueFrobPerm_symm_apply {F : Type*} [Field F]
    {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (β : 𝓞 F →+* k) (x : 𝓞 F) :
    (residueFrobPerm F p k).symm β x = (frobeniusEquiv k p).symm (β x) := by
  rw [residueFrobPerm_def]; rfl

theorem residueFrobPerm_comp {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p] (β : 𝓞 F →+* k) :
    (residueFrobPerm F p k β : 𝓞 F →+* k) = (frobeniusEquiv k p).toRingHom.comp β := by
  rw [residueFrobPerm_def]; rfl

theorem residueFrobPerm_symm_comp {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p] (β : 𝓞 F →+* k) :
    ((residueFrobPerm F p k).symm β : 𝓞 F →+* k) =
      (frobeniusEquiv k p).symm.toRingHom.comp β := by
  rw [residueFrobPerm_def]; rfl

/-- Evaluation `k`-algebra homomorphism `k ⊗[ℤ] 𝓞 F →ₐ[k] k` induced by `β : 𝓞 F →+* k`. -/
noncomputable def tensorRingOfIntegersEvalHom (F : Type*) [Field F]
    (k : Type*) [Field k] (β : 𝓞 F →+* k) : k ⊗[ℤ] 𝓞 F →ₐ[k] k :=
  Algebra.TensorProduct.lift (Algebra.ofId k k) β.toIntAlgHom (fun _ _ ↦ mul_comm _ _)

theorem tensorRingOfIntegersEvalHom_def (F : Type*) [Field F]
    (k : Type*) [Field k] (β : 𝓞 F →+* k) :
    tensorRingOfIntegersEvalHom F k β =
      Algebra.TensorProduct.lift (Algebra.ofId k k) β.toIntAlgHom (fun _ _ ↦ mul_comm _ _) := by
  rw [tensorRingOfIntegersEvalHom]

@[simp, grind =] theorem tensorRingOfIntegersEvalHom_tmul {F : Type*} [Field F]
    {k : Type*} [Field k] (β : 𝓞 F →+* k) (c : k) (x : 𝓞 F) :
    tensorRingOfIntegersEvalHom F k β (c ⊗ₜ[ℤ] x) = c * β x := by
  rw [tensorRingOfIntegersEvalHom_def]; erw [Algebra.TensorProduct.lift_tmul]; simp

/-- Dedekind independence of characters for the evaluation functionals `k ⊗[ℤ] 𝓞 F →ₗ[k] k`. -/
theorem linearIndependent_tensorRingOfIntegersEvalHom (F : Type*) [Field F]
    (k : Type*) [Field k] :
    LinearIndependent k
      (fun β : 𝓞 F →+* k ↦ (tensorRingOfIntegersEvalHom F k β).toLinearMap) := by
  refine (linearIndependent_algHom_toLinearMap k (k ⊗[ℤ] 𝓞 F) k).comp
    (tensorRingOfIntegersEvalHom F k) fun β₁ β₂ h ↦ ?_
  ext x; simpa using congrArg (fun f : (k ⊗[ℤ] 𝓞 F) →ₐ[k] k ↦ f (1 ⊗ₜ[ℤ] x)) h

/-- The `k`-tensor product `k ⊗[ℤ] 𝓞 F` has `k`-dimension `[F : ℚ]`. -/
theorem finrank_tensorRingOfIntegers (F : Type*) [Field F] [NumberField F]
    (k : Type*) [Field k] : Module.finrank k (k ⊗[ℤ] 𝓞 F) = Module.finrank ℚ F := by
  let b := NumberField.RingOfIntegers.basis F
  have : FiniteDimensional k (k ⊗[ℤ] 𝓞 F) := Module.Finite.of_basis (b.baseChange k)
  rw [Module.finrank_eq_card_basis (b.baseChange k), ← Module.finrank_eq_card_basis b,
    NumberField.RingOfIntegers.rank]

/-- Finiteness of `𝓞 F →+* k` from Dedekind independence inside `(k ⊗[ℤ] 𝓞 F)*`. -/
theorem finite_ringHom_ringOfIntegers (F : Type*) [Field F] [NumberField F]
    (k : Type*) [Field k] : Finite (𝓞 F →+* k) :=
  have : Module.Finite k (k ⊗[ℤ] 𝓞 F) :=
    Module.Finite.of_basis ((NumberField.RingOfIntegers.basis F).baseChange k)
  (linearIndependent_tensorRingOfIntegersEvalHom F k).finite

/-- The evaluation `k`-algebra homomorphism `k ⊗[ℤ] 𝓞 F →ₐ[k] ((𝓞 F →+* k) → k)`. -/
noncomputable def tensorRingOfIntegersToPi (F : Type*) [Field F]
    (k : Type*) [Field k] : k ⊗[ℤ] 𝓞 F →ₐ[k] ((𝓞 F →+* k) → k) :=
  Algebra.TensorProduct.lift (Algebra.ofId k ((𝓞 F →+* k) → k))
    (AlgHom.pi fun β : 𝓞 F →+* k ↦ RingHom.toIntAlgHom β) (fun _ _ ↦ mul_comm _ _)

theorem tensorRingOfIntegersToPi_def (F : Type*) [Field F]
    (k : Type*) [Field k] :
    tensorRingOfIntegersToPi F k =
      Algebra.TensorProduct.lift (Algebra.ofId k ((𝓞 F →+* k) → k))
        (AlgHom.pi fun β : 𝓞 F →+* k ↦ RingHom.toIntAlgHom β) (fun _ _ ↦ mul_comm _ _) := by
  rw [tensorRingOfIntegersToPi]

@[simp, grind =] theorem tensorRingOfIntegersToPi_tmul {F : Type*} [Field F]
    {k : Type*} [Field k] (c : k) (x : 𝓞 F) (β : 𝓞 F →+* k) :
    tensorRingOfIntegersToPi F k (c ⊗ₜ[ℤ] x) β = c * β x := by
  rw [tensorRingOfIntegersToPi_def]; erw [Algebra.TensorProduct.lift_tmul]; simp

/-- Surjectivity of `tensorRingOfIntegersToPi` via Dedekind linear independence. -/
theorem surjective_tensorRingOfIntegersToPi (F : Type*) [Field F] [NumberField F]
    (k : Type*) [Field k] : Function.Surjective (tensorRingOfIntegersToPi F k) := by
  classical
  have : Finite (𝓞 F →+* k) := finite_ringHom_ringOfIntegers F k
  let : Fintype (𝓞 F →+* k) := Fintype.ofFinite _
  let E := (tensorRingOfIntegersToPi F k).toLinearMap
  change Function.Surjective E; rw [← LinearMap.range_eq_top]; by_contra hne
  obtain ⟨φ, hφ_ne, hle⟩ :=
    Submodule.exists_le_ker_of_lt_top (LinearMap.range E) (lt_top_iff_ne_top.mpr hne)
  have hrel : ∑ β : 𝓞 F →+* k,
      φ (Pi.single β 1) • (tensorRingOfIntegersEvalHom F k β).toLinearMap = 0 := by
    refine LinearMap.ext fun z ↦ ?_
    have hE : E z = ∑ β : 𝓞 F →+* k,
        (tensorRingOfIntegersEvalHom F k β).toLinearMap z • Pi.single β (1 : k) := by
      ext γ; rw [Finset.sum_apply, Finset.sum_eq_single γ (fun _ _ h ↦ by simp [h.symm])
        (by simp), Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      change tensorRingOfIntegersToPi F k z γ = tensorRingOfIntegersEvalHom F k γ z
      induction z using TensorProduct.inductionOn <;> simp [*]
    have hφE : φ (E z) = 0 := hle (LinearMap.mem_range.mpr ⟨z, rfl⟩)
    rw [hE, map_sum] at hφE
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm] using hφE
  have hli := (linearIndependent_iff'.mp (linearIndependent_tensorRingOfIntegersEvalHom F k))
    Finset.univ (fun β ↦ φ (Pi.single β 1)) hrel
  apply hφ_ne; refine LinearMap.ext fun f ↦ ?_
  have hf : f = ∑ β : 𝓞 F →+* k, f β • Pi.single β (1 : k) := by
    ext γ; rw [Finset.sum_apply, Finset.sum_eq_single γ (fun _ _ h ↦ by simp [h.symm]) (by simp)]
    simp
  rw [hf, map_sum]
  exact Finset.sum_eq_zero fun β _ ↦ by rw [map_smul, hli β (Finset.mem_univ β), smul_zero]

/-- **Unramified `k ⊗[ℤ] 𝓞 F` decomposition**: when `Fintype.card (𝓞 F →+* k) = [F : ℚ]`,
`k ⊗[ℤ] 𝓞 F ≃ₐ[k] ((𝓞 F →+* k) → k)`. -/
noncomputable def tensorRingOfIntegersEquivPi (F : Type*) [Field F] [NumberField F]
    (k : Type*) [Field k] [Fintype (𝓞 F →+* k)]
    (hcard : Fintype.card (𝓞 F →+* k) = Module.finrank ℚ F) :
    k ⊗[ℤ] 𝓞 F ≃ₐ[k] ((𝓞 F →+* k) → k) :=
  AlgEquiv.ofBijective (tensorRingOfIntegersToPi F k)
    ⟨have : FiniteDimensional k (k ⊗[ℤ] 𝓞 F) :=
        Module.Finite.of_basis ((NumberField.RingOfIntegers.basis F).baseChange k)
      have heq : Module.finrank k (k ⊗[ℤ] 𝓞 F) = Module.finrank k ((𝓞 F →+* k) → k) := by
        rw [finrank_tensorRingOfIntegers, Module.finrank_pi_fintype, Module.finrank_self,
          Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard]
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr
        (surjective_tensorRingOfIntegersToPi F k), surjective_tensorRingOfIntegersToPi F k⟩

theorem tensorRingOfIntegersEquivPi_def (F : Type*) [Field F] [NumberField F]
    (k : Type*) [Field k] [Fintype (𝓞 F →+* k)]
    (hcard : Fintype.card (𝓞 F →+* k) = Module.finrank ℚ F) :
    ⇑(tensorRingOfIntegersEquivPi F k hcard) = tensorRingOfIntegersToPi F k := by
  rw [tensorRingOfIntegersEquivPi]; rfl

@[simp, grind =] theorem tensorRingOfIntegersEquivPi_tmul {F : Type*} [Field F] [NumberField F]
    {k : Type*} [Field k] [Fintype (𝓞 F →+* k)]
    (hcard : Fintype.card (𝓞 F →+* k) = Module.finrank ℚ F) (c : k) (x : 𝓞 F) (β : 𝓞 F →+* k) :
    tensorRingOfIntegersEquivPi F k hcard (c ⊗ₜ[ℤ] x) β = c * β x := by
  rw [tensorRingOfIntegersEquivPi_def, tensorRingOfIntegersToPi_tmul]

/-- The Frobenius endomorphism `(frobenius k p).toRingHom ⊗ id` on `k ⊗[ℤ] 𝓞 F`. -/
noncomputable def tensorFrobEnd (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    (k : Type*) [Field k] [CharP k p] : k ⊗[ℤ] 𝓞 F →ₐ[ℤ] k ⊗[ℤ] 𝓞 F :=
  Algebra.TensorProduct.map (RingHom.toIntAlgHom (frobenius k p)) (AlgHom.id ℤ (𝓞 F))

theorem tensorFrobEnd_def (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    (k : Type*) [Field k] [CharP k p] :
    tensorFrobEnd F p k =
      Algebra.TensorProduct.map (RingHom.toIntAlgHom (frobenius k p)) (AlgHom.id ℤ (𝓞 F)) := by
  rw [tensorFrobEnd]

@[simp, grind =] theorem tensorFrobEnd_tmul {F : Type*} [Field F]
    {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] (c : k) (x : 𝓞 F) :
    tensorFrobEnd F p k (c ⊗ₜ[ℤ] x) = (c ^ p) ⊗ₜ[ℤ] x := by
  rw [tensorFrobEnd, Algebra.TensorProduct.map_tmul]; rfl

/-- The Frobenius-twisted permutation endomorphism `fun f β ↦ (f (σ⁻¹ β)) ^ p` on
`((𝓞 F →+* k) → k)`. -/
noncomputable def piTwistFrobEnd (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    (k : Type*) [Field k] [CharP k p] [PerfectRing k p] :
    ((𝓞 F →+* k) → k) →ₐ[ℤ] ((𝓞 F →+* k) → k) where
  toFun f β := (f ((residueFrobPerm F p k).symm β)) ^ p
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_pow]
  map_zero' := by ext; simp [(Fact.out : p.Prime).ne_zero]
  map_add' _ _ := by ext; simp [add_pow_char]
  commutes' n := by ext; change (n : k) ^ p = (n : k); rw [← frobenius_def, map_intCast]

theorem piTwistFrobEnd_def (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    (k : Type*) [Field k] [CharP k p] [PerfectRing k p] :
    ⇑(piTwistFrobEnd F p k) = fun f β ↦ (f ((residueFrobPerm F p k).symm β)) ^ p := by
  rw [piTwistFrobEnd]; rfl

@[simp, grind =] theorem piTwistFrobEnd_apply {F : Type*} [Field F]
    {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (f : (𝓞 F →+* k) → k) (β : 𝓞 F →+* k) :
    piTwistFrobEnd F p k f β = (f ((residueFrobPerm F p k).symm β)) ^ p := by
  rw [piTwistFrobEnd]; rfl

/-- Under `tensorRingOfIntegersEquivPi`, `(frobenius k p).toRingHom ⊗ id` corresponds to
`fun f β ↦ (f (σ⁻¹ β)) ^ p`. -/
theorem tensorRingOfIntegersEquivPi_tensorFrobEnd (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    [Fintype (𝓞 F →+* k)] (hcard : Fintype.card (𝓞 F →+* k) = Module.finrank ℚ F)
    (z : k ⊗[ℤ] 𝓞 F) :
    tensorRingOfIntegersEquivPi F k hcard (tensorFrobEnd F p k z) =
      piTwistFrobEnd F p k (tensorRingOfIntegersEquivPi F k hcard z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => simp [hx, hy]
  | tmul _ _ =>
    ext; simp only [tensorFrobEnd_tmul, tensorRingOfIntegersEquivPi_tmul, piTwistFrobEnd_apply,
      residueFrobPerm_symm_apply, mul_pow, frobeniusEquiv_symm_pow_p]

/-- A prime `P` of `𝓞 F` lying over `(p : ℤ)` is unramified over `ℤ` iff
`¬ P ∣ differentIdeal ℤ (𝓞 F)`. -/
theorem not_dvd_differentIdeal_iff_unramified (F : Type*) [Field F] [NumberField F]
    {P : Ideal (𝓞 F)} [P.IsPrime] :
    ¬ P ∣ differentIdeal ℤ (𝓞 F) ↔ Algebra.IsUnramifiedAt ℤ P := not_dvd_differentIdeal_iff

private lemma span_p_ne_bot (p : ℕ) [hp : Fact p.Prime] : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.out.ne_zero

private lemma span_p_isPrime (p : ℕ) [hp : Fact p.Prime] :
    (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp.out)

private noncomputable def ringHomToQuotFiberEquiv (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k] [CharP k p] :
    (𝓞 F →+* k) ≃ Σ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F), (𝓞 F ⧸ P.1 →+* k) where
  toFun β :=
    have hkp := RingHom.ker_isPrime β
    have hlo : (RingHom.ker β).LiesOver (Ideal.span {(p : ℤ)}) :=
      (Ideal.liesOver_span_iff hkp.ne_top (Nat.prime_iff_prime_int.mp hp.out)).mpr <| by
        rw [RingHom.mem_ker, algebraMap_int_eq, eq_intCast, map_intCast, Int.cast_natCast,
          CharP.cast_eq_zero]
    ⟨⟨RingHom.ker β, ⟨hkp, hlo⟩⟩, Ideal.Quotient.lift (RingHom.ker β) β (fun _ h ↦ h)⟩
  invFun s := s.2.comp (Ideal.Quotient.mk s.1.1)
  left_inv _ := by ext _; rfl
  right_inv := by
    rintro ⟨⟨P, hPp, hPlo⟩, φ⟩
    have : P.IsMaximal := hPp.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot (span_p_ne_bot p) P)
    let : Field (𝓞 F ⧸ P) := Ideal.Quotient.field P
    have hker : RingHom.ker (φ.comp (Ideal.Quotient.mk P)) = P := by
      ext x; rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff φ φ.injective,
        Ideal.Quotient.eq_zero_iff_mem]
    refine Sigma.ext (Subtype.ext hker) ?_
    have hlift : ∀ (K : Ideal (𝓞 F)) (_ : K = P)
        (h : K ≤ RingHom.ker (φ.comp (Ideal.Quotient.mk P))),
        Ideal.Quotient.lift K (φ.comp (Ideal.Quotient.mk P)) h ≍ φ := by
      rintro K rfl h
      refine heq_of_eq (RingHom.ext fun x ↦ ?_)
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
    exact hlift _ hker _

@[instance_reducible] private noncomputable def zmodAlg (p : ℕ) (k : Type*) [Field k] [CharP k p] :
    Algebra (ℤ ⧸ Ideal.span {(p : ℤ)}) k := RingHom.toAlgebra
  ((ZMod.castHom (dvd_refl p) k).comp (Int.quotientSpanNatEquivZMod p).toRingHom)

@[instance_reducible] private noncomputable def fintypeQuotRingHom (F : Type*) [Field F]
    (p : ℕ) (k : Type*) [Field k] [Fintype (𝓞 F →+* k)]
    (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F)) : Fintype (𝓞 F ⧸ P.1 →+* k) :=
  Fintype.ofInjective (fun φ ↦ φ.comp (Ideal.Quotient.mk P.1)) fun _ _ h ↦ RingHom.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x; exact DFunLike.congr_fun h y

private noncomputable def quotRingHomEquivAlgHom (F : Type*) [Field F]
    (p : ℕ) (k : Type*) [Field k] [CharP k p] (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F))
    [Algebra (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 F ⧸ P.1)]
    [IsScalarTower ℤ (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 F ⧸ P.1)] :
    let _ := zmodAlg p k; (𝓞 F ⧸ P.1 →+* k) ≃ (𝓞 F ⧸ P.1 →ₐ[ℤ ⧸ Ideal.span {(p : ℤ)}] k) :=
  let _ := zmodAlg p k
  { toFun := fun φ ↦
      { toRingHom := φ
        commutes' := fun r ↦ by
          obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
          change φ (algebraMap (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 F ⧸ P.1)
            (Ideal.Quotient.mk _ z)) = _
          rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply, eq_intCast,
            map_intCast]
          change (z : k) = algebraMap (ℤ ⧸ Ideal.span {(p : ℤ)}) k (Ideal.Quotient.mk _ z)
          simp }
    invFun := AlgHom.toRingHom, left_inv := fun _ ↦ rfl, right_inv :=
      fun _ ↦ AlgHom.ext fun _ ↦ rfl }

private lemma card_algHom_le_finrank {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra F K] [FiniteDimensional F E] [Fintype (E →ₐ[F] K)] :
    Fintype.card (E →ₐ[F] K) ≤ Module.finrank F E := by
  let b := Module.Free.chooseBasis F E
  let e : (E →ₗ[F] K) ≃ₗ[K] (Module.Free.ChooseBasisIndex F E → K) :=
    (b.constr K : (Module.Free.ChooseBasisIndex F E → K) ≃ₗ[K] (E →ₗ[F] K)).symm
  have : FiniteDimensional K (E →ₗ[F] K) := Module.Finite.equiv e.symm
  have hfin : Module.finrank K (E →ₗ[F] K) = Module.finrank F E := by
    rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Module.finrank_self,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← Module.finrank_eq_card_basis b]
  rw [← hfin]; exact (linearIndependent_algHom_toLinearMap F E K).fintype_card_le_finrank

private lemma sum_ramification_inertia_p (F : Type*) [Field F] [NumberField F] (p : ℕ)
    [(Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime] [Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F))] :
    ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
      P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ = Module.finrank ℚ F := by
  rw [Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 F),
    NumberField.RingOfIntegers.rank]

/-- If `Fintype.card (𝓞 F →+* k) = Module.finrank ℚ F`, then `p` is unramified in `𝓞 F`,
i.e., no prime `P` above `(p : ℤ)` divides `differentIdeal ℤ (𝓞 F)`. -/
theorem not_dvd_differentIdeal_of_card_ringHom_eq_finrank (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [Fintype (𝓞 F →+* k)]
    (hcard : Fintype.card (𝓞 F →+* k) = Module.finrank ℚ F) :
    ∀ (P : Ideal (𝓞 F)) [P.IsPrime], P.LiesOver (Ideal.span {(p : ℤ)}) →
      ¬ P ∣ differentIdeal ℤ (𝓞 F) := by
  classical
  have hp0 := span_p_ne_bot p; have : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime := span_p_isPrime p
  have : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)) :=
    (Algebra.QuasiFinite.finite_primesOver _).fintype
  let : Field (ℤ ⧸ Ideal.span {(p : ℤ)}) := Ideal.Quotient.field _
  let : Algebra (ℤ ⧸ Ideal.span {(p : ℤ)}) k := zmodAlg p k
  let : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F), Fintype (𝓞 F ⧸ P.1 →+* k) :=
    fintypeQuotRingHom F p k
  have hle_deg : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
      Fintype.card (𝓞 F ⧸ P.1 →+* k) ≤ P.1.inertiaDeg ℤ := fun P ↦ by
    have := P.2.1; have := P.2.2
    have : P.1.IsMaximal := P.2.1.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P.1)
    let : Field (𝓞 F ⧸ P.1) := Ideal.Quotient.field P.1
    have : Module.Finite (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 F ⧸ P.1) :=
      Module.Finite.of_restrictScalars_finite ℤ _ _
    let : Fintype (𝓞 F ⧸ P.1 →ₐ[ℤ ⧸ Ideal.span {(p : ℤ)}] k) :=
      Fintype.ofEquiv _ (quotRingHomEquivAlgHom F p k P)
    rw [Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {(p : ℤ)}) P.1,
      Fintype.card_congr (quotRingHomEquivAlgHom F p k P)]
    exact card_algHom_le_finrank (F := ℤ ⧸ Ideal.span {(p : ℤ)}) (E := 𝓞 F ⧸ P.1) (K := k)
  have hsum_fund := sum_ramification_inertia_p F p
  have hcard_sum : Fintype.card (𝓞 F →+* k) =
      ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F), Fintype.card (𝓞 F ⧸ P.1 →+* k) := by
    rw [Fintype.card_congr (ringHomToQuotFiberEquiv F p k), Fintype.card_sigma]
  have hle_each : ∀ Q ∈ (Finset.univ : Finset ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F))),
      Q.1.inertiaDeg ℤ ≤ Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ := fun Q _ ↦ by
    have := Q.2.1; have := Q.2.2
    exact Nat.le_mul_of_pos_left _
      (Ideal.ramificationIdx_pos_of_isDedekindDomain Q.1 (Ideal.map_ne_bot_of_ne_bot hp0))
  have hle_sum := Finset.sum_le_sum fun P (_ : P ∈ Finset.univ) ↦ hle_deg P
  have hle_ram := Finset.sum_le_sum hle_each
  have hsum_eq : ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F), P.1.inertiaDeg ℤ =
      ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
        P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := by omega
  intro P hPp hPlo; rw [not_dvd_differentIdeal_iff]
  refine (Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr fun Q hQp hQlo ↦ ?_)
    P hPp hPlo
  exact Nat.eq_of_mul_eq_mul_right (Ideal.inertiaDeg_pos Q ℤ) (by
    simpa using ((Finset.sum_eq_sum_iff_of_le hle_each).mp hsum_eq ⟨Q, ⟨hQp, hQlo⟩⟩
      (Finset.mem_univ _)).symm)

/-- When `p` is unramified in `𝓞 F` and `k` is algebraically closed,
`Fintype.card (𝓞 F →+* k) = Module.finrank ℚ F`. -/
theorem card_ringHom_eq_finrank_of_not_dvd_differentIdeal (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [IsAlgClosed k]
    [Fintype (𝓞 F →+* k)]
    (hunram : ∀ (P : Ideal (𝓞 F)) [P.IsPrime], P.LiesOver (Ideal.span {(p : ℤ)}) →
      ¬ P ∣ differentIdeal ℤ (𝓞 F)) :
    Fintype.card (𝓞 F →+* k) = Module.finrank ℚ F := by
  classical
  have hp0 := span_p_ne_bot p; have : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime := span_p_isPrime p
  have : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)) :=
    (Algebra.QuasiFinite.finite_primesOver _).fintype
  let : Field (ℤ ⧸ Ideal.span {(p : ℤ)}) := Ideal.Quotient.field _
  let : Algebra (ℤ ⧸ Ideal.span {(p : ℤ)}) k := zmodAlg p k
  let : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F), Fintype (𝓞 F ⧸ P.1 →+* k) :=
    fintypeQuotRingHom F p k
  rw [Fintype.card_congr (ringHomToQuotFiberEquiv F p k), Fintype.card_sigma,
    ← sum_ramification_inertia_p F p]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have := P.2.1; have := P.2.2
  have : Algebra.IsUnramifiedAt ℤ P.1 := (not_dvd_differentIdeal_iff).mp (hunram P.1 P.2.2)
  have hram : P.1.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have : P.1.IsMaximal := P.2.1.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P.1)
  let : Field (𝓞 F ⧸ P.1) := Ideal.Quotient.field P.1
  have : Finite (𝓞 F ⧸ P.1) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P.1)
  have : Module.Finite (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 F ⧸ P.1) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Algebra.IsSeparable (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 F ⧸ P.1) := inferInstance
  rw [hram, one_mul, Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {(p : ℤ)}) P.1]
  exact (Fintype.card_congr (quotRingHomEquivAlgHom F p k P)).trans
    (AlgHom.card (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 F ⧸ P.1) k)

/-- Over an algebraically closed field `k` of characteristic `p`, `p` is unramified in `𝓞 F` iff
`Fintype.card (𝓞 F →+* k) = Module.finrank ℚ F`. -/
theorem card_ringHom_eq_finrank_iff_not_dvd_differentIdeal (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [IsAlgClosed k]
    [Fintype (𝓞 F →+* k)] :
    Fintype.card (𝓞 F →+* k) = Module.finrank ℚ F ↔
      ∀ (P : Ideal (𝓞 F)) [P.IsPrime], P.LiesOver (Ideal.span {(p : ℤ)}) →
        ¬ P ∣ differentIdeal ℤ (𝓞 F) :=
  ⟨not_dvd_differentIdeal_of_card_ringHom_eq_finrank F p k,
    card_ringHom_eq_finrank_of_not_dvd_differentIdeal F p k⟩

/-- When `k` is algebraically closed of characteristic `p` and `p` is unramified in `𝓞 F`,
`k ⊗[ℤ] 𝓞 F ≃ₐ[k] ((𝓞 F →+* k) → k)`. -/
noncomputable def tensorRingOfIntegersEquivPiOfUnramified (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [IsAlgClosed k]
    [Fintype (𝓞 F →+* k)]
    (hunram : ∀ (P : Ideal (𝓞 F)) [P.IsPrime], P.LiesOver (Ideal.span {(p : ℤ)}) →
      ¬ P ∣ differentIdeal ℤ (𝓞 F)) :
    k ⊗[ℤ] 𝓞 F ≃ₐ[k] ((𝓞 F →+* k) → k) :=
  tensorRingOfIntegersEquivPi F k (card_ringHom_eq_finrank_of_not_dvd_differentIdeal F p k hunram)

theorem tensorRingOfIntegersEquivPiOfUnramified_def (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [IsAlgClosed k]
    [Fintype (𝓞 F →+* k)]
    (hunram : ∀ (P : Ideal (𝓞 F)) [P.IsPrime], P.LiesOver (Ideal.span {(p : ℤ)}) →
      ¬ P ∣ differentIdeal ℤ (𝓞 F)) :
    tensorRingOfIntegersEquivPiOfUnramified F p k hunram =
      tensorRingOfIntegersEquivPi F k
        (card_ringHom_eq_finrank_of_not_dvd_differentIdeal F p k hunram) := by
  rw [tensorRingOfIntegersEquivPiOfUnramified]

@[simp, grind =] theorem tensorRingOfIntegersEquivPiOfUnramified_tmul
    {F : Type*} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [IsAlgClosed k] [Fintype (𝓞 F →+* k)]
    (hunram : ∀ (P : Ideal (𝓞 F)) [P.IsPrime], P.LiesOver (Ideal.span {(p : ℤ)}) →
      ¬ P ∣ differentIdeal ℤ (𝓞 F))
    (c : k) (x : 𝓞 F) (β : 𝓞 F →+* k) :
    tensorRingOfIntegersEquivPiOfUnramified F p k hunram (c ⊗ₜ[ℤ] x) β = c * β x := by
  rw [tensorRingOfIntegersEquivPiOfUnramified_def, tensorRingOfIntegersEquivPi_tmul]

private lemma cyclotomicFour_poly : Polynomial.cyclotomic 4 ℤ = Polynomial.X ^ 2 + 1 := by
  have h4' : (4 : ℕ) = 2 ^ (1 + 1) := by norm_num
  rw [h4', Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp [Finset.sum_range_succ, add_comm]

private noncomputable def cyclotomicFourIso
    (hcycl : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ)) :
    ↥(Algebra.adjoin ℤ ({IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)} :
      Set (CyclotomicField 4 ℚ))) ≃ₐ[ℤ] 𝓞 (CyclotomicField 4 ℚ) := by
  have h4 : ({4} : Set ℕ) = {2 ^ 2} := by norm_num
  have : IsCyclotomicExtension {2 ^ 2} ℚ (CyclotomicField 4 ℚ) := by rwa [← h4]
  let ζ := IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)
  have hζ : IsPrimitiveRoot ζ (2 ^ 2) := by convert IsCyclotomicExtension.zeta_spec 4 ℚ _
  have : IsIntegralClosure ↥(Algebra.adjoin ℤ ({ζ} : Set _)) ℤ (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime_pow hζ
  exact IsIntegralClosure.equiv ℤ _ (CyclotomicField 4 ℚ) (𝓞 (CyclotomicField 4 ℚ))

private noncomputable def cyclotomicFourGen : 𝓞 (CyclotomicField 4 ℚ) :=
  let : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  cyclotomicFourIso ‹_› ⟨IsCyclotomicExtension.zeta 4 ℚ _, Algebra.subset_adjoin rfl⟩

private lemma cyclotomicFourGen_sq : cyclotomicFourGen ^ 2 + 1 = 0 := by
  let hcycl : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  let ζ := IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)
  have hζ4 : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ _
  have h0 : Polynomial.aeval ζ (Polynomial.X ^ 2 + 1 : Polynomial ℤ) = 0 := by
    rw [← cyclotomicFour_poly, Polynomial.cyclotomic_eq_minpoly hζ4 (by norm_num)]
    exact minpoly.aeval ℤ ζ
  have h4 : ({4} : Set ℕ) = {2 ^ 2} := by norm_num
  let : IsCyclotomicExtension {2 ^ 2} ℚ (CyclotomicField 4 ℚ) := by rw [← h4]; exact hcycl
  have hζ : IsPrimitiveRoot ζ (2 ^ 2) := by convert hζ4
  let : IsIntegralClosure ↥(Algebra.adjoin ℤ ({ζ} : Set _)) ℤ (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime_pow hζ
  have hval : (cyclotomicFourGen : CyclotomicField 4 ℚ) = ζ :=
    IsIntegralClosure.algebraMap_equiv ℤ ↥(Algebra.adjoin ℤ ({ζ} : Set _))
      (CyclotomicField 4 ℚ) (𝓞 (CyclotomicField 4 ℚ)) ⟨ζ, Algebra.subset_adjoin rfl⟩
  apply Subtype.ext; change (cyclotomicFourGen : CyclotomicField 4 ℚ) ^ 2 + 1 = 0
  rw [hval]; simpa using h0

private noncomputable def cyclotomicFourRingHomEquiv (k : Type*) [CommRing k] :
    (𝓞 (CyclotomicField 4 ℚ) →+* k) ≃ { y : k // y ^ 2 + 1 = 0 } := by
  let hcycl : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  let ζ := IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)
  have hζ4 : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ _
  let pb := Algebra.adjoin.powerBasis' (hζ4.isIntegral (by norm_num))
  have hmin : minpoly ℤ pb.gen = Polynomial.X ^ 2 + 1 := by
    have h_eq : minpoly ℤ pb.gen = minpoly ℤ ζ := by
      rw [← minpoly.algHom_eq (Subalgebra.val _) Subtype.val_injective pb.gen]
      congr 1; simp [pb, Algebra.adjoin.powerBasis'_gen]
    convert h_eq.trans ((Polynomial.cyclotomic_eq_minpoly hζ4 (by norm_num)).symm.trans
      cyclotomicFour_poly)
  let iso := cyclotomicFourIso hcycl
  let e1 : (𝓞 (CyclotomicField 4 ℚ) →+* k) ≃
      (↥(Algebra.adjoin ℤ ({ζ} : Set (CyclotomicField 4 ℚ))) →ₐ[ℤ] k) :=
    { toFun := fun f ↦ (f.comp iso.toRingHom).toIntAlgHom
      invFun := fun g ↦ g.toRingHom.comp iso.symm.toRingHom
      left_inv := fun f ↦ RingHom.ext fun x ↦ by change f (iso (iso.symm x)) = f x; simp
      right_inv := fun g ↦ AlgHom.ext fun x ↦ by change g (iso.symm (iso x)) = g x; simp }
  exact e1.trans (pb.liftEquiv.trans (Equiv.subtypeEquivRight fun y ↦ by rw [hmin]; simp))

private lemma finrank_cyclotomicFour : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
  let : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [IsCyclotomicExtension.Rat.finrank 4 (CyclotomicField 4 ℚ)]; decide

/-- **Positive split unramified witness (`p = 5`)** in `ℚ(i)` over `ZMod 5`. -/
theorem witness_cyclotomicFour_split_five :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Fintype (𝓞 F →+* ZMod 5)),
      Fintype.card (𝓞 F →+* ZMod 5) = Module.finrank ℚ F ∧ Module.finrank ℚ F = 2 ∧
      (∀ (P : Ideal (𝓞 F)) [P.IsPrime], P.LiesOver (Ideal.span {(5 : ℤ)}) →
        ¬ P ∣ differentIdeal ℤ (𝓞 F)) ∧
      Nonempty (ZMod 5 ⊗[ℤ] 𝓞 F ≃ₐ[ZMod 5] ((𝓞 F →+* ZMod 5) → ZMod 5)) := by
  let : Fintype (𝓞 (CyclotomicField 4 ℚ) →+* ZMod 5) :=
    Fintype.ofEquiv _ (cyclotomicFourRingHomEquiv (ZMod 5)).symm
  have hcard : Fintype.card (𝓞 (CyclotomicField 4 ℚ) →+* ZMod 5) = 2 := by
    rw [Fintype.card_congr (cyclotomicFourRingHomEquiv (ZMod 5))]; decide
  have hcard_eq := hcard.trans finrank_cyclotomicFour.symm; have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨CyclotomicField 4 ℚ, inferInstance, inferInstance, inferInstance, hcard_eq,
    finrank_cyclotomicFour, not_dvd_differentIdeal_of_card_ringHom_eq_finrank _ 5 (ZMod 5) hcard_eq,
    ⟨tensorRingOfIntegersEquivPi _ (ZMod 5) hcard_eq⟩⟩

/-- **Inert unramified (`p = 3`) and ramified (`p = 2`) witnesses** in `ℚ(i)`. -/
theorem witness_cyclotomicFour_inert_three_and_ramified_two :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F), Module.finrank ℚ F = 2 ∧
      IsEmpty (𝓞 F →+* ZMod 3) ∧
      (∀ (P : Ideal (𝓞 F)) [P.IsPrime], P.LiesOver (Ideal.span {(3 : ℤ)}) →
        ¬ P ∣ differentIdeal ℤ (𝓞 F)) ∧
      (∃ (_ : Fintype (𝓞 F →+* AlgebraicClosure (ZMod 3))),
        Fintype.card (𝓞 F →+* AlgebraicClosure (ZMod 3)) = 2 ∧
        (∀ β : 𝓞 F →+* AlgebraicClosure (ZMod 3),
          residueFrobPerm F 3 (AlgebraicClosure (ZMod 3)) β ≠ β)) ∧
      ((∃ (_ : Fintype (𝓞 F →+* AlgebraicClosure (ZMod 2))),
          Fintype.card (𝓞 F →+* AlgebraicClosure (ZMod 2)) = 1) ∧
        ∃ (P : Ideal (𝓞 F)), P.IsPrime ∧ P.LiesOver (Ideal.span {(2 : ℤ)}) ∧
          P ∣ differentIdeal ℤ (𝓞 F)) := by
  let F := CyclotomicField 4 ℚ
  have hemp : IsEmpty (𝓞 F →+* ZMod 3) := ⟨fun β ↦ by
    obtain ⟨y, hy⟩ := cyclotomicFourRingHomEquiv (ZMod 3) β; revert y hy; decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩; have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : IsCyclotomicExtension {4} ℚ F := CyclotomicField.isCyclotomicExtension 4 ℚ
  have hunram3 : ∀ (P : Ideal (𝓞 F)) [P.IsPrime], P.LiesOver (Ideal.span {(3 : ℤ)}) →
      ¬ P ∣ differentIdeal ℤ (𝓞 F) := fun P hPp hPlo ↦ not_dvd_differentIdeal_iff.mpr
    ((Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr fun Q _ _ ↦
      IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd (m := 4) 3 F Q (by decide))
      P hPp hPlo)
  let k3 := AlgebraicClosure (ZMod 3); let k2 := AlgebraicClosure (ZMod 2)
  have : Finite (𝓞 F →+* k3) := finite_ringHom_ringOfIntegers F k3
  let : Fintype (𝓞 F →+* k3) := Fintype.ofFinite _
  have hcard3 : Fintype.card (𝓞 F →+* k3) = 2 := by
    rw [card_ringHom_eq_finrank_of_not_dvd_differentIdeal F 3 k3 hunram3, finrank_cyclotomicFour]
  have hnofix : ∀ β : 𝓞 F →+* k3, residueFrobPerm F 3 k3 β ≠ β := fun β hfix ↦ by
    have hx2 : β cyclotomicFourGen ^ 2 + 1 = 0 := by simpa using congrArg β cyclotomicFourGen_sq
    have hx3 : β cyclotomicFourGen ^ 3 = β cyclotomicFourGen :=
      DFunLike.congr_fun hfix cyclotomicFourGen
    have h2x : ((2 : ℕ) : k3) * β cyclotomicFourGen = 0 := by
      have hneg : β cyclotomicFourGen = -β cyclotomicFourGen := by
        calc β cyclotomicFourGen = β cyclotomicFourGen ^ 2 * β cyclotomicFourGen := by
              rw [← pow_succ, hx3]
          _ = -β cyclotomicFourGen := by rw [eq_neg_of_add_eq_zero_left hx2, neg_one_mul]
      simpa [Nat.cast_ofNat, two_mul] using add_eq_zero_iff_eq_neg.mpr hneg
    have hne2 : ((2 : ℕ) : k3) ≠ 0 := fun h0 ↦ by
      rw [CharP.cast_eq_zero_iff k3 3] at h0; revert h0; decide
    rw [(mul_eq_zero.mp h2x).resolve_left hne2, zero_pow two_ne_zero, zero_add] at hx2
    exact one_ne_zero hx2
  have : Finite (𝓞 F →+* k2) := finite_ringHom_ringOfIntegers F k2
  let : Fintype (𝓞 F →+* k2) := Fintype.ofFinite _
  have huniq : ∀ y : k2, y ^ 2 + 1 = 0 ↔ y = 1 := fun y ↦ by
    have hsq : (y + 1) ^ 2 = y ^ 2 + 1 := by
      calc (y + 1) ^ 2 = y ^ 2 + ((2 : ℕ) : k2) * y + 1 := by push_cast; ring
        _ = y ^ 2 + 1 := by rw [CharP.cast_eq_zero k2 2]; ring
    rw [← hsq, sq_eq_zero_iff, add_eq_zero_iff_eq_neg, CharTwo.neg_eq]
  let : Fintype { y : k2 // y ^ 2 + 1 = 0 } := Fintype.ofEquiv _ (cyclotomicFourRingHomEquiv k2)
  have hcard2 : Fintype.card (𝓞 F →+* k2) = 1 := by
    rw [Fintype.card_congr (cyclotomicFourRingHomEquiv k2), Fintype.card_eq_one_iff]
    exact ⟨⟨1, (huniq 1).mpr rfl⟩, fun ⟨y, hy⟩ ↦ Subtype.ext ((huniq y).mp hy)⟩
  have hram2 : ∃ (P : Ideal (𝓞 F)), P.IsPrime ∧ P.LiesOver (Ideal.span {(2 : ℤ)}) ∧
      P ∣ differentIdeal ℤ (𝓞 F) := by
    by_contra hno; push Not at hno
    have hc := card_ringHom_eq_finrank_of_not_dvd_differentIdeal F 2 k2 hno
    rw [hcard2, finrank_cyclotomicFour] at hc; omega
  exact ⟨F, inferInstance, inferInstance, finrank_cyclotomicFour, hemp, hunram3,
    ⟨inferInstance, hcard3, hnofix⟩, ⟨⟨inferInstance, hcard2⟩, hram2⟩⟩

end ResidueEmbeddings

/-! ### 2. Frobenius Twists and Mod-`p` Module Reductions -/

section TwistsAndReductions

/-- The Frobenius twist `N^{(p)}` of a `k`-module `N` over a perfect field `k` of characteristic
`p`, defined via `c • ⟨x⟩ = ⟨(frobeniusEquiv k p).symm c • x⟩`. -/
@[ext]
structure FrobTwistMod (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    (N : Type*) [AddCommGroup N] [Module k N] : Type _ where
  /-- Underlying element of `N`. -/
  toMod : N

namespace FrobTwistMod
variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  {N : Type*} [AddCommGroup N] [Module k N]

instance instAddCommGroup : AddCommGroup (FrobTwistMod p k N) where
  add x y := ⟨x.toMod + y.toMod⟩; zero := ⟨0⟩; neg x := ⟨-x.toMod⟩
  sub x y := ⟨x.toMod - y.toMod⟩; nsmul n x := ⟨n • x.toMod⟩; zsmul n x := ⟨n • x.toMod⟩
  add_assoc _ _ _ := FrobTwistMod.ext (add_assoc _ _ _)
  zero_add _ := FrobTwistMod.ext (zero_add _); add_zero _ := FrobTwistMod.ext (add_zero _)
  nsmul_zero _ := FrobTwistMod.ext (zero_nsmul _)
  nsmul_succ _ _ := FrobTwistMod.ext (succ_nsmul _ _)
  sub_eq_add_neg x y := FrobTwistMod.ext (sub_eq_add_neg x.toMod y.toMod)
  zsmul_zero' _ := FrobTwistMod.ext (zero_zsmul _)
  zsmul_succ' n x := FrobTwistMod.ext (SubNegMonoid.zsmul_succ' n x.toMod)
  zsmul_neg' n x := FrobTwistMod.ext (SubNegMonoid.zsmul_neg' n x.toMod)
  neg_add_cancel _ := FrobTwistMod.ext (neg_add_cancel _)
  add_comm _ _ := FrobTwistMod.ext (add_comm _ _)

noncomputable instance instModule : Module k (FrobTwistMod p k N) where
  smul c x := ⟨(frobeniusEquiv k p).symm c • x.toMod⟩
  one_smul x := FrobTwistMod.ext <| by change (frobeniusEquiv k p).symm 1 • x.toMod = x.toMod; simp
  mul_smul c d x := FrobTwistMod.ext <| by
    change (frobeniusEquiv k p).symm (c * d) • x.toMod = _
    rw [map_mul, mul_smul]; rfl
  smul_zero c := FrobTwistMod.ext <| by change (frobeniusEquiv k p).symm c • (0 : N) = 0; simp
  smul_add _ _ _ := FrobTwistMod.ext (smul_add _ _ _)
  add_smul c d x := FrobTwistMod.ext <| by
    change (frobeniusEquiv k p).symm (c + d) • x.toMod = _
    rw [map_add, add_smul]; rfl
  zero_smul x := FrobTwistMod.ext <| by change (frobeniusEquiv k p).symm 0 • x.toMod = 0; simp

@[simp, grind =] theorem toMod_zero : (0 : FrobTwistMod p k N).toMod = 0 := rfl

@[simp, grind =] theorem toMod_add (x y : FrobTwistMod p k N) :
    (x + y).toMod = x.toMod + y.toMod := rfl

@[simp, grind =] theorem toMod_neg (x : FrobTwistMod p k N) : (-x).toMod = -x.toMod := rfl

@[simp, grind =] theorem toMod_sub (x y : FrobTwistMod p k N) :
    (x - y).toMod = x.toMod - y.toMod := rfl

@[simp, grind =] theorem toMod_nsmul (n : ℕ) (x : FrobTwistMod p k N) :
    (n • x).toMod = n • x.toMod := rfl

@[simp, grind =] theorem toMod_zsmul (n : ℤ) (x : FrobTwistMod p k N) :
    (n • x).toMod = n • x.toMod := rfl

@[simp, grind =] theorem toMod_smul (c : k) (x : FrobTwistMod p k N) :
    (c • x).toMod = (frobeniusEquiv k p).symm c • x.toMod := rfl

variable (p k N) in
/-- Canonical Frobenius-semilinear map `N →ₛₗ[frobeniusEquiv k p] FrobTwistMod p k N`. -/
noncomputable def of : N →ₛₗ[(frobeniusEquiv k p).toRingHom] FrobTwistMod p k N where
  toFun x := ⟨x⟩; map_add' _ _ := rfl
  map_smul' c x := FrobTwistMod.ext <| by
    change c • x = (frobeniusEquiv k p).symm (frobeniusEquiv k p c) • x
    rw [(frobeniusEquiv k p).symm_apply_apply]

theorem of_def : ⇑(of p k N) = FrobTwistMod.mk := by rw [of]; rfl

@[simp, grind =] theorem toMod_of (x : N) : (of p k N x).toMod = x := by rw [of]; rfl

@[simp, grind =] theorem of_toMod (x : FrobTwistMod p k N) : of p k N x.toMod = x := by
  rw [of]; exact FrobTwistMod.ext rfl

/-- `k`-linear functoriality of `FrobTwistMod`. -/
noncomputable def map {N₁ N₂ : Type*} [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] (f : N₁ →ₗ[k] N₂) :
    FrobTwistMod p k N₁ →ₗ[k] FrobTwistMod p k N₂ where
  toFun x := ⟨f x.toMod⟩; map_add' x y := FrobTwistMod.ext (map_add f x.toMod y.toMod)
  map_smul' c x := FrobTwistMod.ext (map_smul f ((frobeniusEquiv k p).symm c) x.toMod)

theorem map_def {N₁ N₂ : Type*} [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] (f : N₁ →ₗ[k] N₂) :
    ⇑(map (p := p) (k := k) f) = fun x ↦ ⟨f x.toMod⟩ := by rw [map]; rfl

@[simp, grind =] theorem map_toMod {N₁ N₂ : Type*} [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] (f : N₁ →ₗ[k] N₂) (x : FrobTwistMod p k N₁) :
    (map f x).toMod = f x.toMod := by rw [map]; rfl

@[simp] theorem map_id : map (LinearMap.id : N →ₗ[k] N) = LinearMap.id :=
  LinearMap.ext fun _ ↦ FrobTwistMod.ext (map_toMod _ _)

@[simp, grind =] theorem map_comp {N₁ N₂ N₃ : Type*} [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] [AddCommGroup N₃] [Module k N₃]
    (g : N₂ →ₗ[k] N₃) (f : N₁ →ₗ[k] N₂) :
    map (p := p) (k := k) (g.comp f) = (map g).comp (map f) :=
  LinearMap.ext fun x ↦ FrobTwistMod.ext (by simp)

@[simp, grind =] theorem map_of {N₁ N₂ : Type*} [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] (f : N₁ →ₗ[k] N₂) (x : N₁) :
    map (p := p) (k := k) f (of p k N₁ x) = of p k N₂ (f x) :=
  FrobTwistMod.ext (by rw [map_toMod, toMod_of, toMod_of])

@[simp, grind =] theorem map_smul_id (c : k) :
    map (c • (LinearMap.id : N →ₗ[k] N)) = (c ^ p) • (LinearMap.id : FrobTwistMod p k N →ₗ[k] _) :=
  LinearMap.ext fun x ↦ FrobTwistMod.ext <| by
    simp only [map_toMod, LinearMap.smul_apply, LinearMap.id_apply, toMod_smul]
    rw [← frobenius_def (R := k) (p := p) c, ← frobeniusEquiv_apply k p c,
      (frobeniusEquiv k p).symm_apply_apply]

/-- Descent of `N₁ →ₛₗ[φ] N₂` to a `k`-linear map `FrobTwistMod p k N₁ →ₗ[k] N₂`. -/
noncomputable def lift {N₁ N₂ : Type*} [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] (f : N₁ →ₛₗ[(frobeniusEquiv k p).toRingHom] N₂) :
    FrobTwistMod p k N₁ →ₗ[k] N₂ where
  toFun x := f x.toMod; map_add' x y := map_add f x.toMod y.toMod
  map_smul' c x := by
    change f ((frobeniusEquiv k p).symm c • x.toMod) = c • f x.toMod; rw [map_smulₛₗ]; simp

theorem lift_def {N₁ N₂ : Type*} [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] (f : N₁ →ₛₗ[(frobeniusEquiv k p).toRingHom] N₂) :
    ⇑(lift (p := p) (k := k) f) = fun x ↦ f x.toMod := by rw [lift]; rfl

@[simp, grind =] theorem lift_apply {N₁ N₂ : Type*} [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] (f : N₁ →ₛₗ[(frobeniusEquiv k p).toRingHom] N₂)
    (x : FrobTwistMod p k N₁) : lift f x = f x.toMod := by rw [lift]; rfl

theorem lift_of {N₁ N₂ : Type*} [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] (f : N₁ →ₛₗ[(frobeniusEquiv k p).toRingHom] N₂)
    (x : N₁) : lift (p := p) (k := k) f (of p k N₁ x) = f x := by rw [lift_apply, toMod_of]

/-- Descent of `N₁ →ₛₗ[φ⁻¹] N₂` to a `k`-linear map `N₁ →ₗ[k] FrobTwistMod p k N₂`. -/
noncomputable def desc {N₁ N₂ : Type*} [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] (g : N₁ →ₛₗ[(frobeniusEquiv k p).symm.toRingHom] N₂) :
    N₁ →ₗ[k] FrobTwistMod p k N₂ where
  toFun x := ⟨g x⟩; map_add' x y := FrobTwistMod.ext (map_add g x y)
  map_smul' c x := FrobTwistMod.ext <| by
    change g (c • x) = (frobeniusEquiv k p).symm c • g x; rw [map_smulₛₗ]; rfl

theorem desc_def {N₁ N₂ : Type*} [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] (g : N₁ →ₛₗ[(frobeniusEquiv k p).symm.toRingHom] N₂) :
    ⇑(desc (p := p) (k := k) g) = fun x ↦ ⟨g x⟩ := by rw [desc]; rfl

@[simp, grind =] theorem desc_toMod {N₁ N₂ : Type*} [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] (g : N₁ →ₛₗ[(frobeniusEquiv k p).symm.toRingHom] N₂)
    (x : N₁) : (desc g x).toMod = g x := by rw [desc]; rfl

variable (p k) in
/-- Frobenius twist `S^{(p)} ⊆ N^{(p)}` of a `k`-submodule `S ⊆ N`. -/
def twistSubmodule (S : Submodule k N) : Submodule k (FrobTwistMod p k N) where
  carrier := {x | x.toMod ∈ S}; zero_mem' := S.zero_mem
  add_mem' hx hy := S.add_mem hx hy; smul_mem' _ _ hx := S.smul_mem _ hx

theorem twistSubmodule_def (S : Submodule k N) :
    (twistSubmodule p k S : Set (FrobTwistMod p k N)) = {x | x.toMod ∈ S} := by
  rw [twistSubmodule]; rfl

@[simp, grind =] theorem mem_twistSubmodule_iff (S : Submodule k N) (x : FrobTwistMod p k N) :
    x ∈ twistSubmodule p k S ↔ x.toMod ∈ S := by rw [twistSubmodule]; rfl

variable (p k) in
/-- Canonical `k`-linear isomorphism `FrobTwistMod p k S ≃ₗ[k] twistSubmodule p k S`. -/
def twistSubmoduleEquiv (S : Submodule k N) :
    FrobTwistMod p k S ≃ₗ[k] twistSubmodule p k S where
  toFun x := ⟨⟨x.toMod.1⟩, x.toMod.2⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun y := ⟨⟨y.1.toMod, y.2⟩⟩; left_inv _ := rfl; right_inv _ := rfl

@[simp, grind =] theorem twistSubmoduleEquiv_apply_toMod (S : Submodule k N)
    (x : FrobTwistMod p k S) :
    ((twistSubmoduleEquiv p k S x : FrobTwistMod p k N).toMod) = (x.toMod : N) := by
  rw [twistSubmoduleEquiv]; rfl

@[simp, grind =] theorem twistSubmoduleEquiv_symm_toMod (S : Submodule k N)
    (y : twistSubmodule p k S) :
    (((twistSubmoduleEquiv p k S).symm y).toMod : N) = y.1.toMod := by
  rw [twistSubmoduleEquiv]; rfl

theorem ker_lift_eq_twistSubmodule {N₁ N₂ : Type*} [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] (f : N₁ →ₛₗ[(frobeniusEquiv k p).toRingHom] N₂) :
    LinearMap.ker (lift f) = twistSubmodule p k (LinearMap.ker f) :=
  Submodule.ext fun _ ↦ by simp only [LinearMap.mem_ker, lift_apply, mem_twistSubmodule_iff]

theorem mem_range_desc_iff {N₁ N₂ : Type*} [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] (g : N₁ →ₛₗ[(frobeniusEquiv k p).symm.toRingHom] N₂)
    (x : FrobTwistMod p k N₂) :
    x ∈ LinearMap.range (desc g) ↔ ∃ y : N₁, g y = x.toMod :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨y, by rw [← hy, desc_toMod]⟩,
    fun ⟨y, hy⟩ ↦ ⟨y, FrobTwistMod.ext (by rw [desc_toMod, hy])⟩⟩

/-- Inverse-Frobenius-semilinear projection `FrobTwistMod p k N →ₛₗ[φ⁻¹] N`. -/
noncomputable def toModSemilinear :
    FrobTwistMod p k N →ₛₗ[(frobeniusEquiv k p).symm.toRingHom] N where
  toFun := toMod; map_add' _ _ := rfl; map_smul' _ _ := rfl

theorem toModSemilinear_def :
    ⇑(toModSemilinear (p := p) (k := k) (N := N)) = toMod := by rw [toModSemilinear]; rfl

@[simp, grind =] theorem toModSemilinear_apply (x : FrobTwistMod p k N) :
    toModSemilinear x = x.toMod := by rw [toModSemilinear]; rfl

/-- Basis of `FrobTwistMod p k N` induced by a `k`-basis `b` of `N`. -/
noncomputable def basis {ι : Type*} (b : Module.Basis ι k N) :
    Module.Basis ι k (FrobTwistMod p k N) := by
  classical
  refine Module.Basis.mk (v := fun i ↦ of p k N (b i)) ?_ ?_
  · rw [linearIndependent_iff]; intro l hl
    let l' : ι →₀ k := l.mapRange (frobeniusEquiv k p).symm (map_zero _)
    have h1 : toModSemilinear (l.linearCombination k (fun i ↦ of p k N (b i))) =
        l.sum fun i c ↦ (frobeniusEquiv k p).symm c • b i := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smulₛₗ]; rfl
    have h2 : l'.linearCombination k b = l.sum fun i c ↦ (frobeniusEquiv k p).symm c • b i := by
      rw [Finsupp.linearCombination_apply]; exact Finsupp.sum_mapRange_index (fun _ ↦ zero_smul k _)
    have hmod := h1.trans h2.symm; rw [hl, map_zero] at hmod
    have hl0 := (linearIndependent_iff.mp b.linearIndependent) l' hmod.symm
    ext i; exact (map_eq_zero (frobeniusEquiv k p).symm).mp (congrArg (fun f : ι →₀ k ↦ f i) hl0)
  · intro x _; have hx := congrArg (of p k N) (b.linearCombination_repr x.toMod).symm
    rw [of_toMod, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hx
    rw [hx]; exact Submodule.sum_mem _ fun i _ ↦ by
      rw [(of p k N).map_smulₛₗ]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

@[simp, grind =] theorem basis_apply {ι : Type*} (b : Module.Basis ι k N) (i : ι) :
    basis b i = of p k N (b i) := by rw [basis, Module.Basis.mk_apply]

theorem finrank_eq : Module.finrank k (FrobTwistMod p k N) = Module.finrank k N := by
  let b := Module.Free.chooseBasis k N
  exact congrArg Cardinal.toNat (by rw [← (basis b).mk_eq_rank'', b.mk_eq_rank''])

theorem finrank_twistSubmodule (S : Submodule k N) :
    Module.finrank k (twistSubmodule p k S) = Module.finrank k S := by
  rw [← (twistSubmoduleEquiv p k S).finrank_eq, finrank_eq]

/-- Product-commutation equivalence
`(∀ β, FrobTwistMod p k (M β)) ≃ₗ[k] FrobTwistMod p k (∀ β, M β)`. -/
def piEquiv {B : Type*} (M : B → Type*) [∀ β, AddCommGroup (M β)] [∀ β, Module k (M β)] :
    (∀ β, FrobTwistMod p k (M β)) ≃ₗ[k] FrobTwistMod p k (∀ β, M β) where
  toFun f := ⟨fun β ↦ (f β).toMod⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun z β := ⟨z.toMod β⟩; left_inv _ := rfl; right_inv _ := rfl

theorem piEquiv_def {B : Type*} (M : B → Type*)
    [∀ β, AddCommGroup (M β)] [∀ β, Module k (M β)] :
    ⇑(piEquiv (p := p) (k := k) M) = fun f ↦ ⟨fun β ↦ (f β).toMod⟩ := by rw [piEquiv]; rfl

theorem piEquiv_symm_def {B : Type*} (M : B → Type*)
    [∀ β, AddCommGroup (M β)] [∀ β, Module k (M β)] :
    ⇑(piEquiv (p := p) (k := k) M).symm = fun z β ↦ ⟨z.toMod β⟩ := by rw [piEquiv]; rfl

@[simp, grind =] theorem piEquiv_apply_toMod {B : Type*} (M : B → Type*)
    [∀ β, AddCommGroup (M β)] [∀ β, Module k (M β)] (f : ∀ β, FrobTwistMod p k (M β)) (β : B) :
    (piEquiv (p := p) (k := k) M f).toMod β = (f β).toMod := by rw [piEquiv]; rfl

@[simp, grind =] theorem piEquiv_symm_apply {B : Type*} (M : B → Type*)
    [∀ β, AddCommGroup (M β)] [∀ β, Module k (M β)] (z : FrobTwistMod p k (∀ β, M β)) (β : B) :
    ((piEquiv (p := p) (k := k) M).symm z β).toMod = z.toMod β := by rw [piEquiv]; rfl
end FrobTwistMod

/-- Modulo-`p` reduction `N ⧸ PaperLib.DieudonneModule.pSubmodule p N`, equipped with its
canonical `k`-module structure via `red : W ⧸ Ideal.span {p} ≃+* k`. -/
@[ext]
structure ModPReduction (W : Type*) [CommRing W] (p : W) (k : Type*) [CommRing k]
    (red : W ⧸ Ideal.span {p} ≃+* k) (N : Type*) [AddCommGroup N] [Module W N] : Type _ where
  /-- Underlying quotient coset in `N ⧸ PaperLib.DieudonneModule.pSubmodule p N`. -/
  toQuot : N ⧸ PaperLib.DieudonneModule.pSubmodule p N

namespace ModPReduction

/-- Quotient scalar action of `W ⧸ Ideal.span {p}` on
`N ⧸ PaperLib.DieudonneModule.pSubmodule p N`. -/
def quotSmul (W : Type*) [CommRing W] (p : W) (N : Type*) [AddCommGroup N] [Module W N] :
    (W ⧸ Ideal.span {p}) → (N ⧸ PaperLib.DieudonneModule.pSubmodule p N) →
      (N ⧸ PaperLib.DieudonneModule.pSubmodule p N) :=
  Quotient.lift (fun (w : W) (q : N ⧸ PaperLib.DieudonneModule.pSubmodule p N) ↦ w • q)
    fun w₁ w₂ h ↦ by
    funext q; rcases Ideal.mem_span_singleton.mp
      ((Submodule.quotientRel_def (Ideal.span {p})).mp h) with ⟨a, ha⟩
    symm; apply sub_eq_zero.mp; rw [← sub_smul, ← neg_sub w₁ w₂, ha]
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      change (-(p * a)) • Submodule.Quotient.mk x = 0; rw [neg_mul_eq_mul_neg, mul_comm, mul_smul]
      have hp : p • (Submodule.Quotient.mk x : N ⧸ PaperLib.DieudonneModule.pSubmodule p N) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
      rw [hp, smul_zero]

@[simp, grind =] theorem quotSmul_mk {W : Type*} [CommRing W] {p : W} {N : Type*} [AddCommGroup N]
    [Module W N] (w : W) (q : N ⧸ PaperLib.DieudonneModule.pSubmodule p N) :
    quotSmul W p N (Ideal.Quotient.mk _ w) q = w • q := by rw [quotSmul]; rfl

section CommRing
variable {W : Type*} [CommRing W] {p : W} {k : Type*} [CommRing k]
  {red : W ⧸ Ideal.span {p} ≃+* k} {N : Type*} [AddCommGroup N] [Module W N]

instance instAddCommGroup : AddCommGroup (ModPReduction W p k red N) where
  add x y := ⟨x.toQuot + y.toQuot⟩; zero := ⟨0⟩; neg x := ⟨-x.toQuot⟩
  sub x y := ⟨x.toQuot - y.toQuot⟩; nsmul n x := ⟨n • x.toQuot⟩; zsmul n x := ⟨n • x.toQuot⟩
  add_assoc _ _ _ := ModPReduction.ext (add_assoc _ _ _)
  zero_add _ := ModPReduction.ext (zero_add _); add_zero _ := ModPReduction.ext (add_zero _)
  nsmul_zero _ := ModPReduction.ext (zero_nsmul _)
  nsmul_succ _ _ := ModPReduction.ext (succ_nsmul _ _)
  sub_eq_add_neg x y := ModPReduction.ext (sub_eq_add_neg x.toQuot y.toQuot)
  zsmul_zero' _ := ModPReduction.ext (zero_zsmul _)
  zsmul_succ' n x := ModPReduction.ext (SubNegMonoid.zsmul_succ' n x.toQuot)
  zsmul_neg' n x := ModPReduction.ext (SubNegMonoid.zsmul_neg' n x.toQuot)
  neg_add_cancel _ := ModPReduction.ext (neg_add_cancel _)
  add_comm _ _ := ModPReduction.ext (add_comm _ _)

noncomputable instance instModule : Module k (ModPReduction W p k red N) where
  smul c x := ⟨quotSmul W p N (red.symm c) x.toQuot⟩
  one_smul x := ModPReduction.ext <| by
    change quotSmul W p N (red.symm 1) x.toQuot = x.toQuot; rw [map_one]; exact one_smul W _
  mul_smul c d x := ModPReduction.ext <| by
    obtain ⟨w₁, hw₁⟩ := Ideal.Quotient.mk_surjective (red.symm c)
    obtain ⟨w₂, hw₂⟩ := Ideal.Quotient.mk_surjective (red.symm d)
    change quotSmul W p N (red.symm (c * d)) x.toQuot =
      quotSmul W p N (red.symm c) (quotSmul W p N (red.symm d) x.toQuot)
    rw [map_mul, ← hw₁, ← hw₂, ← map_mul, quotSmul_mk, quotSmul_mk, quotSmul_mk, mul_smul]
  smul_zero c := ModPReduction.ext <| by
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (red.symm c)
    change quotSmul W p N (red.symm c) 0 = 0; rw [← hw, quotSmul_mk, smul_zero]
  smul_add c x y := ModPReduction.ext <| by
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (red.symm c)
    change quotSmul W p N (red.symm c) (x.toQuot + y.toQuot) =
      quotSmul W p N (red.symm c) x.toQuot + quotSmul W p N (red.symm c) y.toQuot
    rw [← hw, quotSmul_mk, quotSmul_mk, quotSmul_mk, smul_add]
  add_smul c d x := ModPReduction.ext <| by
    obtain ⟨w₁, hw₁⟩ := Ideal.Quotient.mk_surjective (red.symm c)
    obtain ⟨w₂, hw₂⟩ := Ideal.Quotient.mk_surjective (red.symm d)
    change quotSmul W p N (red.symm (c + d)) x.toQuot =
      quotSmul W p N (red.symm c) x.toQuot + quotSmul W p N (red.symm d) x.toQuot
    rw [map_add, ← hw₁, ← hw₂, ← map_add, quotSmul_mk, quotSmul_mk, quotSmul_mk, add_smul]
  zero_smul x := ModPReduction.ext <| by
    change quotSmul W p N (red.symm 0) x.toQuot = 0; rw [map_zero]; exact zero_smul W _

@[simp, grind =] theorem toQuot_zero : (0 : ModPReduction W p k red N).toQuot = 0 := rfl

@[simp, grind =] theorem toQuot_add (x y : ModPReduction W p k red N) :
    (x + y).toQuot = x.toQuot + y.toQuot := rfl

@[simp, grind =] theorem toQuot_neg (x : ModPReduction W p k red N) : (-x).toQuot = -x.toQuot := rfl

@[simp, grind =] theorem toQuot_sub (x y : ModPReduction W p k red N) :
    (x - y).toQuot = x.toQuot - y.toQuot := rfl

@[simp, grind =] theorem toQuot_nsmul (n : ℕ) (x : ModPReduction W p k red N) :
    (n • x).toQuot = n • x.toQuot := rfl

@[simp, grind =] theorem toQuot_zsmul (n : ℤ) (x : ModPReduction W p k red N) :
    (n • x).toQuot = n • x.toQuot := rfl

@[simp, grind =] theorem toQuot_smul (c : k) (x : ModPReduction W p k red N) :
    (c • x).toQuot = quotSmul W p N (red.symm c) x.toQuot := rfl

variable (W p k red N) in
/-- Quotient projection `N →+ ModPReduction W p k red N`. -/
def mkQuot : N →+ ModPReduction W p k red N where
  toFun x := ⟨Submodule.Quotient.mk x⟩; map_zero' := rfl; map_add' _ _ := rfl

theorem mkQuot_def :
    ⇑(mkQuot W p k red N) = fun x ↦ ⟨Submodule.Quotient.mk x⟩ := by rw [mkQuot]; rfl

@[simp, grind =] theorem mkQuot_toQuot (x : N) :
    (mkQuot W p k red N x).toQuot = Submodule.Quotient.mk x := by rw [mkQuot]; rfl

theorem mkQuot_surjective : Function.Surjective (mkQuot W p k red N) := by
  rintro ⟨q⟩; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective
    (p := PaperLib.DieudonneModule.pSubmodule p N) q; exact ⟨x, by rw [mkQuot]; rfl⟩

@[simp, grind =] theorem mkQuot_eq_zero_iff (x : N) :
    mkQuot W p k red N x = 0 ↔ x ∈ PaperLib.DieudonneModule.pSubmodule p N := by
  refine ⟨fun h ↦ (Submodule.Quotient.mk_eq_zero _).mp ?_, fun hx ↦
    ModPReduction.ext <| by rw [mkQuot_toQuot]; exact (Submodule.Quotient.mk_eq_zero _).mpr hx⟩
  rw [← mkQuot_toQuot (W := W) (p := p) (k := k) (red := red) (N := N) x, h]; rfl

@[simp, grind =] theorem mkQuot_smul (w : W) (x : N) :
    mkQuot W p k red N (w • x) = red (Ideal.Quotient.mk _ w) • mkQuot W p k red N x := by
  refine ModPReduction.ext ?_; rw [mkQuot_toQuot]; change Submodule.Quotient.mk (w • x) =
    quotSmul W p N (red.symm (red (Ideal.Quotient.mk _ w))) (mkQuot W p k red N x).toQuot
  rw [red.symm_apply_apply, mkQuot_toQuot, quotSmul_mk]; rfl

/-- Descent of `f : N₁ →ₛₗ[σW] N₂` to a `τ`-semilinear map on mod-`p` reductions. -/
noncomputable def mapSemilinear {N₁ N₂ : Type*} [AddCommGroup N₁] [Module W N₁]
    [AddCommGroup N₂] [Module W N₂] {σW : W →+* W} (hσp : σW p = p) {τ : k →+* k}
    (hred : ∀ w : W, red (Ideal.Quotient.mk _ (σW w)) = τ (red (Ideal.Quotient.mk _ w)))
    (f : N₁ →ₛₗ[σW] N₂) : ModPReduction W p k red N₁ →ₛₗ[τ] ModPReduction W p k red N₂ where
  toFun q := Quotient.liftOn q.toQuot (fun x ↦ mkQuot W p k red N₂ (f x)) fun x y h ↦ by
    rcases (PaperLib.DieudonneModule.mem_pSubmodule_iff p).mp
      ((Submodule.quotientRel_def (PaperLib.DieudonneModule.pSubmodule p N₁)).mp h) with ⟨z, hz⟩
    apply sub_eq_zero.mp; rw [← map_sub, ← map_sub, ← hz, map_smulₛₗ, hσp, mkQuot_eq_zero_iff]
    exact ⟨f z, rfl⟩
  map_add' q₁ q₂ := by
    obtain ⟨x₁, rfl⟩ := mkQuot_surjective (W := W) (p := p) (k := k) (red := red) (N := N₁) q₁
    obtain ⟨x₂, rfl⟩ := mkQuot_surjective (W := W) (p := p) (k := k) (red := red) (N := N₁) q₂
    change mkQuot W p k red N₂ (f (x₁ + x₂)) =
      mkQuot W p k red N₂ (f x₁) + mkQuot W p k red N₂ (f x₂); rw [map_add, map_add]
  map_smul' c q := by
    obtain ⟨x, rfl⟩ := mkQuot_surjective (W := W) (p := p) (k := k) (red := red) (N := N₁) q
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (red.symm c)
    rw [← show red (Ideal.Quotient.mk _ w) = c by rw [hw, red.apply_symm_apply], ← mkQuot_smul]
    change mkQuot W p k red N₂ (f (w • x)) =
      τ (red (Ideal.Quotient.mk _ w)) • mkQuot W p k red N₂ (f x)
    rw [map_smulₛₗ, mkQuot_smul, hred]

@[simp, grind =] theorem mapSemilinear_mkQuot {N₁ N₂ : Type*} [AddCommGroup N₁] [Module W N₁]
    [AddCommGroup N₂] [Module W N₂] {σW : W →+* W} (hσp : σW p = p) {τ : k →+* k}
    (hred : ∀ w : W, red (Ideal.Quotient.mk _ (σW w)) = τ (red (Ideal.Quotient.mk _ w)))
    (f : N₁ →ₛₗ[σW] N₂) (x : N₁) :
    mapSemilinear hσp hred f (mkQuot W p k red N₁ x) = mkQuot W p k red N₂ (f x) := by
  rw [mapSemilinear]; rfl

@[simp] theorem mapSemilinear_id :
    mapSemilinear (W := W) (p := p) (k := k) (red := red) (σW := RingHom.id W) rfl
      (fun _ ↦ rfl) (LinearMap.id : N →ₛₗ[RingHom.id W] N) =
      (LinearMap.id : ModPReduction W p k red N →ₛₗ[RingHom.id k] _) := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := mkQuot_surjective (W := W) (p := p) (k := k) (red := red) (N := N) q
  simp

theorem mapSemilinear_comp {N₁ N₂ N₃ : Type*} [AddCommGroup N₁] [Module W N₁]
    [AddCommGroup N₂] [Module W N₂] [AddCommGroup N₃] [Module W N₃]
    {σ₁ σ₂ σ₁₂ : W →+* W} [RingHomCompTriple σ₁ σ₂ σ₁₂] {hσ₁ : σ₁ p = p} {hσ₂ : σ₂ p = p}
    {hσ₁₂ : σ₁₂ p = p} {τ₁ τ₂ τ₁₂ : k →+* k} [RingHomCompTriple τ₁ τ₂ τ₁₂]
    {hred₁ : ∀ w : W, red (Ideal.Quotient.mk _ (σ₁ w)) = τ₁ (red (Ideal.Quotient.mk _ w))}
    {hred₂ : ∀ w : W, red (Ideal.Quotient.mk _ (σ₂ w)) = τ₂ (red (Ideal.Quotient.mk _ w))}
    {hred₁₂ : ∀ w : W, red (Ideal.Quotient.mk _ (σ₁₂ w)) = τ₁₂ (red (Ideal.Quotient.mk _ w))}
    (g : N₂ →ₛₗ[σ₂] N₃) (f : N₁ →ₛₗ[σ₁] N₂) :
    mapSemilinear hσ₁₂ hred₁₂ (g.comp f) =
      (mapSemilinear hσ₂ hred₂ g).comp (mapSemilinear hσ₁ hred₁ f) := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := mkQuot_surjective (W := W) (p := p) (k := k) (red := red) (N := N₁) q
  simp
end CommRing

section Field
variable {W : Type*} [CommRing W] {p : W} {k : Type*} [Field k]
  {red : W ⧸ Ideal.span {p} ≃+* k} {N : Type*} [AddCommGroup N] [Module W N]

/-- Basis of `ModPReduction W p k red N` induced by a `W`-basis `b` of `N`. -/
noncomputable def basis {ι : Type*} (b : Module.Basis ι W N) :
    Module.Basis ι k (ModPReduction W p k red N) := by
  classical
  let hsurj := red.surjective.comp (Ideal.Quotient.mk_surjective (I := Ideal.span {p}))
  let liftW : k → W := fun c ↦ if c = 0 then 0 else Classical.choose (hsurj c)
  have hliftW0 : liftW 0 = 0 := ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim
  have hliftW_spec : ∀ c : k, red (Ideal.Quotient.mk _ (liftW c)) = c := fun c ↦ by
    by_cases hc : c = 0
    · subst hc; simp [hliftW0]
    · dsimp [liftW]; rw [ite_eq_right_iff.mpr (fun h ↦ (hc h).elim)]
      exact Classical.choose_spec (hsurj c)
  refine Module.Basis.mk (v := fun i ↦ mkQuot W p k red N (b i)) ?_ ?_
  · rw [linearIndependent_iff]; intro l hl
    let lw : ι →₀ W := l.mapRange liftW hliftW0
    have hmk : mkQuot W p k red N (lw.linearCombination W b) =
        l.linearCombination k (fun i ↦ mkQuot W p k red N (b i)) := by
      have h1 : lw.linearCombination W b = l.sum fun i c ↦ liftW c • b i := by
        rw [Finsupp.linearCombination_apply]
        exact Finsupp.sum_mapRange_index (fun _ ↦ zero_smul W _)
      rw [h1, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (mkQuot_smul _ _).trans (by rw [hliftW_spec])
    rw [hl, mkQuot_eq_zero_iff, PaperLib.DieudonneModule.mem_pSubmodule_iff] at hmk
    rcases hmk with ⟨y, hy⟩
    have hcomb : lw.linearCombination W b = (p • b.repr y).linearCombination W b := by
      rw [← hy, map_smul, b.linearCombination_repr]
    have hrepr : lw = p • b.repr y := by apply_fun b.repr at hcomb; simpa using hcomb
    ext i; have hi : liftW (l i) = p * b.repr y i := congrArg (fun f : ι →₀ W ↦ f i) hrepr
    have hmk0 : (Ideal.Quotient.mk (Ideal.span {p}) (liftW (l i))) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton.mpr ⟨b.repr y i, hi⟩)
    rw [← hliftW_spec (l i), hmk0, map_zero]; rfl
  · rintro q _
    obtain ⟨x, rfl⟩ := mkQuot_surjective (W := W) (p := p) (k := k) (red := red) (N := N) q
    have hx := congrArg (mkQuot W p k red N) (b.linearCombination_repr x).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hx
    rw [hx]; exact Submodule.sum_mem _ fun i _ ↦ by
      rw [mkQuot_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

@[simp, grind =] theorem basis_apply {ι : Type*} (b : Module.Basis ι W N) (i : ι) :
    basis (k := k) (red := red) b i = mkQuot W p k red N (b i) := by
  rw [basis, Module.Basis.mk_apply]

theorem finrank_eq [Module.Free W N] [Module.Finite W N] :
    Module.finrank k (ModPReduction W p k red N) = Module.finrank W N := by
  have : Nontrivial (W ⧸ Ideal.span {p}) := red.toEquiv.nontrivial
  have : Nontrivial W := RingHom.domain_nontrivial (Ideal.Quotient.mk (Ideal.span {p}))
  let b := Module.Free.chooseBasis W N
  have : Module.Finite k (ModPReduction W p k red N) :=
    Module.Finite.of_basis (basis (k := k) (red := red) b)
  rw [Module.finrank_eq_card_basis (basis (k := k) (red := red) b),
    ← Module.finrank_eq_card_basis b]
end Field
end ModPReduction

end TwistsAndReductions

end AlgebraicGeometry.RMRosatiSerreTate
