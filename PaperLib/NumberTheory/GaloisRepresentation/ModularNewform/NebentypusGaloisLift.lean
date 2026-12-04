module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.Ring

/-!
# Galois Nebentypus Lift: Open Kernel, Archimedean Parity, and Good-Prime Frobenius

For a normalized cuspidal newform `f : HeckeRing.GL2.Newform N (k : ℤ)` of level `N ≥ 1` and
integer weight `k ≥ 2`, this module establishes the topological and arithmetic properties of the
finite-order Galois nebentypus lift `galoisNebentypusChar f : Gal(ℚ̄/ℚ) →* (𝓞 K_f)ˣ`:

1. **Open kernel and locally-constant continuity**: `(galoisNebentypusChar f).ker` contains the
   open fixing subgroup of `ℚ(μ_N)` in `Gal(ℚ̄/ℚ)`, hence is open, making every composition
   `φ ∘ galoisNebentypusChar f` into a topological space `X` continuous.
2. **Archimedean complex conjugation parity**: every archimedean complex conjugation `c` in
   `Gal(ℚ̄/ℚ)` inverts `μ_N(ℚ̄)` and therefore satisfies
   `(galoisNebentypusChar f c : 𝓞 K_f) = (-1) ^ k`.
3. **Unramifiedness and arithmetic Frobenius evaluation away from `N`**: for every rational prime
   `ℓ ∤ N` and every prime ideal `Q` of `𝓞_ℚ̄` lying over `(ℓ)ℤ`, the inertia subgroup
   `Q.inertia Gal(ℚ̄/ℚ)` lies in `(galoisNebentypusChar f).ker`, and every arithmetic Frobenius
   automorphism `σ` at `Q` satisfies
   `(galoisNebentypusChar f σ : 𝓞 K_f) = newformCharInt f (ZMod.unitOfCoprime ℓ ...)`.

## Main results

* `NebentypusGaloisLift.isOpen_ker_galoisNebentypusChar`,
  `NebentypusGaloisLift.continuous_comp_galoisNebentypusChar`:
  open kernel and universal Krull continuity of `galoisNebentypusChar f`.
* `NebentypusGaloisLift.galoisNebentypusChar_archimedeanConj`:
  parity identity `χ_{f, Gal}(c) = (-1)^k` on archimedean complex conjugations.
* `NebentypusGaloisLift.galoisNebentypusChar_inertia_le_ker`,
  `NebentypusGaloisLift.galoisNebentypusChar_isArithFrobAt`:
  unramifiedness and Frobenius value at primes `ℓ ∤ N`.
* `NebentypusGaloisLift.galoisNebentypusChar_openKer_parity_frobenius`:
  combined open-kernel, archimedean parity, and good-prime Frobenius theorem.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ.
  Press (1971), Chapter 3 and Section 7.5.
* K. A. Ribet, *Galois representations attached to eigenforms with Nebentypus*, Lecture Notes in
  Math. **601**, Springer (1977), Section 2.
-/

public section

open IsDedekindDomain PaperLib.GaloisRepresentation.ModularNewform
open scoped IntermediateField NumberField

namespace PaperLib.GaloisRepresentation.ModularNewform.NebentypusGaloisLift

/-! ### 1. Action of `modularCyclotomicCharacter` on Primitive `N`-th Roots of Unity -/

private theorem modCyclo_eq_of_apply_primRoot {N : ℕ} [NeZero N]
    {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ N)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) {m : ℕ}
    (hσ : σ ζ = ζ ^ m) :
    (modularCyclotomicCharacter (AlgebraicClosure ℚ)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) N)
      σ.toRingEquiv : ZMod N) = (m : ZMod N) := by
  let hn := HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) N
  let u := modularCyclotomicCharacter (AlgebraicClosure ℚ) hn σ.toRingEquiv
  let ζu : (AlgebraicClosure ℚ)ˣ := (hζ.isUnit (NeZero.ne N)).unit
  have hmem : ζu ∈ rootsOfUnity N (AlgebraicClosure ℚ) := by
    rw [mem_rootsOfUnity]
    ext
    change ζ ^ N = 1
    exact hζ.pow_eq_one
  have hspec : σ ζ = ζ ^ (u : ZMod N).val := by
    simpa [ζu] using modularCyclotomicCharacter.spec (AlgebraicClosure ℚ) hn σ.toRingEquiv hmem
  have hm_mod : ζ ^ m = ζ ^ (m % N) := by
    conv_lhs => rw [← Nat.div_add_mod m N]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hval_eq : (u : ZMod N).val = m % N :=
    hζ.pow_inj (ZMod.val_lt _) (Nat.mod_lt m (NeZero.pos N)) (hspec.symm.trans (hσ.trans hm_mod))
  have hcast : (((u : ZMod N).val : ℕ) : ZMod N) = ((m % N : ℕ) : ZMod N) :=
    congrArg Nat.cast hval_eq
  rwa [ZMod.natCast_zmod_val, ZMod.natCast_mod] at hcast

/-! ### 2. Open Kernel and Locally-Constant Krull Continuity -/

/-- The kernel of `galoisNebentypusChar f` is an open subgroup of `Gal(ℚ̄/ℚ)`. -/
theorem isOpen_ker_galoisNebentypusChar {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) :
    IsOpen ((galoisNebentypusChar f).ker :
      Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) N
  have hfin : FiniteDimensional ℚ ℚ⟮ζ⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  have hopen : IsOpen (ℚ⟮ζ⟯.fixingSubgroup :
      Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) :=
    IntermediateField.fixingSubgroup_isOpen ℚ⟮ζ⟯
  refine Subgroup.isOpen_of_mem_nhds (galoisNebentypusChar f).ker
    (Filter.mem_of_superset (hopen.mem_nhds ℚ⟮ζ⟯.fixingSubgroup.one_mem) fun σ hσ ↦ ?_)
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  have hfix : σ ζ = ζ ^ 1 := by
    rw [pow_one]
    exact (IntermediateField.mem_fixingSubgroup_iff ℚ⟮ζ⟯ σ).mp hσ ζ
      (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  have hu : modularCyclotomicCharacter (AlgebraicClosure ℚ)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) N) σ.toRingEquiv = 1 := by
    apply Units.ext
    simpa using modCyclo_eq_of_apply_primRoot hζ σ hfix
  apply Units.ext
  rw [coe_galoisNebentypusChar_apply, hu, Matrix.GeneralLinearGroup.newformCharInt_one,
    Units.val_one]

/-- Any function `φ : (𝓞 K_f)ˣ → X` into a topological space `X` composes with
`galoisNebentypusChar f` to a continuous map on `Gal(ℚ̄/ℚ)`. -/
theorem continuous_comp_galoisNebentypusChar {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) {X : Type*} [TopologicalSpace X]
    (φ : (𝓞 (TauCeti.CoefficientField f))ˣ → X) :
    Continuous (fun σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ ↦
      φ (galoisNebentypusChar f σ)) := by
  have hker := isOpen_ker_galoisNebentypusChar f
  rw [continuous_def]
  intro U _
  rw [isOpen_iff_mem_nhds]
  intro σ hσ
  refine Filter.mem_of_superset
    ((hker.smul σ).mem_nhds ⟨1, (galoisNebentypusChar f).ker.one_mem, mul_one σ⟩) ?_
  rintro _ ⟨τ, hτ, rfl⟩
  have hτ1 : galoisNebentypusChar f τ = 1 := MonoidHom.mem_ker.mp hτ
  have heq : galoisNebentypusChar f (σ * τ) = galoisNebentypusChar f σ := by
    rw [map_mul, hτ1, mul_one]
  simpa [Set.mem_preimage, smul_eq_mul, heq] using hσ

/-! ### 3. Archimedean Complex Conjugation Parity -/

/-- Every archimedean complex conjugation `c` satisfies `χ_{f, Gal}(c) = (-1)^k` in `𝓞 K_f`. -/
theorem galoisNebentypusChar_archimedeanConj {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ))
    {c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hc : AlgebraicClosure.IsArchimedeanConj c) :
    (galoisNebentypusChar f c : 𝓞 (TauCeti.CoefficientField f)) = (-1) ^ k := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) N
  rcases hc with ⟨ι, hι⟩
  have hcζ_mul : c ζ * ζ = 1 := by
    apply ι.injective
    have hpow : (ι ζ) ^ N = 1 := by
      rw [← map_pow, hζ.pow_eq_one, map_one]
    have hnorm_pow : ‖ι ζ‖ ^ N = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hnorm : ‖ι ζ‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne N)).mp hnorm_pow
    rw [map_mul, hι ζ, mul_comm, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow, map_one]
  have hcζ : c ζ = ζ ^ (N - 1) := by
    have hinv : ζ ^ (N - 1) * ζ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos N), hζ.pow_eq_one]
    exact mul_right_cancel₀ (hζ.ne_zero (NeZero.ne N)) (hcζ_mul.trans hinv.symm)
  have hu : modularCyclotomicCharacter (AlgebraicClosure ℚ)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) N) c.toRingEquiv = -1 := by
    apply Units.ext
    have hcast := modCyclo_eq_of_apply_primRoot hζ c hcζ
    have hN1 : ((N - 1 : ℕ) : ZMod N) = -1 := by
      have hadd : ((N - 1 : ℕ) : ZMod N) + 1 = 0 := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (NeZero.pos N), ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hadd
    rw [hcast, hN1, Units.val_neg, Units.val_one]
  rw [coe_galoisNebentypusChar_apply, hu, Matrix.GeneralLinearGroup.newformCharInt_neg_one]

/-! ### 4. Separability of `μ_N(ℚ̄)` Modulo Prime-to-`N` Ideals -/

private theorem eq_of_pow_eq_one_of_not_dvd_of_sub_mem {N ℓ : ℕ} [NeZero N]
    (hℓN : ¬ ℓ ∣ N) (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {x y : 𝓞 (AlgebraicClosure ℚ)}
    (hx : x ^ N = 1) (hy : y ^ N = 1) (hxy : x - y ∈ Q) :
    x = y := by
  have hy_inv : y * y ^ (N - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos N), hy]
  let y_inv : 𝓞 (AlgebraicClosure ℚ) := y ^ (N - 1)
  let z : 𝓞 (AlgebraicClosure ℚ) := x * y_inv
  have hzy : z * y = x := by
    calc
      z * y = x * (y * y_inv) := by ring
      _ = x * 1 := by rw [hy_inv]
      _ = x := mul_one x
  have hz_pow : z ^ N = 1 := by
    calc
      z ^ N = x ^ N * (y ^ N) ^ (N - 1) := by
        dsimp only [z, y_inv]
        rw [mul_pow, ← pow_mul, mul_comm (N - 1) N, pow_mul]
      _ = 1 := by rw [hx, hy, one_pow, mul_one]
  have hz_mod : z - 1 ∈ Q := by
    have hmul : (x - y) * y_inv ∈ Q := Q.mul_mem_right y_inv hxy
    have hsub : (x - y) * y_inv = z - 1 := by
      calc
        (x - y) * y_inv = x * y_inv - y * y_inv := sub_mul x y y_inv
        _ = z - 1 := by rw [hy_inv]
    rwa [hsub] at hmul
  have hgeom : (∑ i ∈ Finset.range N, z ^ i) * (z - 1) = 0 := by
    rw [geom_sum_mul, hz_pow, sub_self]
  rcases mul_eq_zero.mp hgeom with hsum | hz1
  · exfalso
    have hq_z : Ideal.Quotient.mk Q z = 1 :=
      Ideal.Quotient.eq.mpr (by simpa using hz_mod)
    have hq_sum : Ideal.Quotient.mk Q (∑ i ∈ Finset.range N, z ^ i) =
        (N : 𝓞 (AlgebraicClosure ℚ) ⧸ Q) := by
      simp [map_sum, map_pow, hq_z]
    rw [hsum, map_zero] at hq_sum
    have hmemZ : (N : ℤ) ∈ Q.under ℤ := by
      rw [Ideal.mem_under, map_natCast]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hq_sum.symm
    rw [← Ideal.LiesOver.over (P := Q) (p := Ideal.span {(ℓ : ℤ)}),
      Ideal.mem_span_singleton] at hmemZ
    exact hℓN (Int.natCast_dvd_natCast.mp hmemZ)
  · rw [← hzy, sub_eq_zero.mp hz1, one_mul]

/-- At any `ℓ ∤ N` and `Q ∣ (ℓ)`, `Q.inertia Gal(ℚ̄/ℚ) ≤ (galoisNebentypusChar f).ker`. -/
theorem galoisNebentypusChar_inertia_le_ker {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) {ℓ : ℕ} (hℓN : ¬ ℓ ∣ N)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] :
    Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤
      (galoisNebentypusChar f).ker := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) N
  let ζO : 𝓞 (AlgebraicClosure ℚ) :=
    ⟨ζ, ⟨Polynomial.X ^ N - 1,
      Polynomial.monic_X_pow_sub_C 1 (NeZero.ne N), by simp [hζ.pow_eq_one]⟩⟩
  have hζO_pow : ζO ^ N = 1 := Subtype.ext hζ.pow_eq_one
  intro τ hτ
  rw [MonoidHom.mem_ker]
  have hτO_pow : (τ • ζO) ^ N = 1 := by
    apply Subtype.ext
    change (τ ζ) ^ N = 1
    rw [← map_pow, hζ.pow_eq_one, map_one]
  have hfix : τ ζ = ζ ^ 1 := by
    rw [pow_one]
    exact congrArg (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ))
      (eq_of_pow_eq_one_of_not_dvd_of_sub_mem hℓN Q hτO_pow hζO_pow
        (Ideal.mem_inertia.mp hτ ζO))
  have hu : modularCyclotomicCharacter (AlgebraicClosure ℚ)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) N) τ.toRingEquiv = 1 := by
    apply Units.ext
    simpa using modCyclo_eq_of_apply_primRoot hζ τ hfix
  apply Units.ext
  rw [coe_galoisNebentypusChar_apply, hu, Matrix.GeneralLinearGroup.newformCharInt_one,
    Units.val_one]

/-- At any prime `ℓ ∤ N` and arithmetic Frobenius `σ` at `Q ∣ (ℓ)`, `galoisNebentypusChar f σ`
evaluates to `newformCharInt f (ZMod.unitOfCoprime ℓ ...)`. -/
theorem galoisNebentypusChar_isArithFrobAt {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    {σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} (hσ : IsArithFrobAt ℤ σ Q) :
    (galoisNebentypusChar f σ : 𝓞 (TauCeti.CoefficientField f)) =
      Matrix.GeneralLinearGroup.newformCharInt f
        (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) N
  let ζO : 𝓞 (AlgebraicClosure ℚ) :=
    ⟨ζ, ⟨Polynomial.X ^ N - 1,
      Polynomial.monic_X_pow_sub_C 1 (NeZero.ne N), by simp [hζ.pow_eq_one]⟩⟩
  have hζO_pow : ζO ^ N = 1 := Subtype.ext hζ.pow_eq_one
  have hζO_ℓ_pow : (ζO ^ ℓ) ^ N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζO_pow, one_pow]
  have hσO_pow : (σ • ζO) ^ N = 1 := by
    apply Subtype.ext
    change (σ ζ) ^ N = 1
    rw [← map_pow, hζ.pow_eq_one, map_one]
  have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = ℓ := by
    rw [← Ideal.LiesOver.over (P := Q) (p := Ideal.span {(ℓ : ℤ)})]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod ℓ).toEquiv).trans (Nat.card_zmod ℓ)
  have hmem : σ • ζO - ζO ^ ℓ ∈ Q := by
    have h := hσ ζO
    rwa [MulSemiringAction.toAlgHom_apply, hcard] at h
  have hσζ : σ ζ = ζ ^ ℓ :=
    congrArg (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ))
      (eq_of_pow_eq_one_of_not_dvd_of_sub_mem hℓN Q hσO_pow hζO_ℓ_pow hmem)
  have hu : modularCyclotomicCharacter (AlgebraicClosure ℚ)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) N) σ.toRingEquiv =
      ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN) := by
    apply Units.ext
    simpa [ZMod.coe_unitOfCoprime] using modCyclo_eq_of_apply_primRoot hζ σ hσζ
  rw [coe_galoisNebentypusChar_apply, hu]

/-! ### 5. Combined Open-Kernel, Parity, and Frobenius Theorem -/

/-- Combined open kernel, archimedean parity `(-1)^k`, and good-prime inertia/Frobenius
identities for `galoisNebentypusChar f`. -/
theorem galoisNebentypusChar_openKer_parity_frobenius {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) :
    IsOpen ((galoisNebentypusChar f).ker :
      Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧
    (∀ c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      AlgebraicClosure.IsArchimedeanConj c →
      (galoisNebentypusChar f c : 𝓞 (TauCeti.CoefficientField f)) = (-1) ^ k) ∧
    ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N),
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
        [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤
          (galoisNebentypusChar f).ker ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
          (galoisNebentypusChar f σ : 𝓞 (TauCeti.CoefficientField f)) =
            Matrix.GeneralLinearGroup.newformCharInt f
              (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :=
  ⟨isOpen_ker_galoisNebentypusChar f,
    fun _ hc ↦ galoisNebentypusChar_archimedeanConj f hc,
    fun _ hℓ hℓN Q _ _ ↦
      ⟨galoisNebentypusChar_inertia_le_ker f hℓN Q,
        fun _ hσ ↦ galoisNebentypusChar_isArithFrobAt f hℓ hℓN Q hσ⟩⟩

end PaperLib.GaloisRepresentation.ModularNewform.NebentypusGaloisLift

end
