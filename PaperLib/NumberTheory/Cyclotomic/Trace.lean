module

public import PaperLib.NumberTheory.Cyclotomic.Automorphism

import Mathlib.NumberTheory.Cyclotomic.Gal
import TauCeti.RingTheory.Cyclotomic.RingOfIntegers

/-!
# Galois Trace, Norm, the Hermitian Trace Form, and Kronecker's Theorem in Cyclotomic Rings

Because `TauCeti.Cyclotomic e` is a free $\mathbb{Z}$-module of finite rank $\varphi(e)$ for every
conductor $e \in \mathbb{N}$ (`PaperLib.NumberTheory.Cyclotomic.Automorphism`), left multiplication
defines an integer-valued trace `Algebra.trace ℤ (Cyclotomic e)` and norm `Algebra.norm ℤ`.
Combining the $\mathbb{Z}$-module trace with the canonical star involution
(`TauCeti.RingTheory.Cyclotomic.Conjugation`) equips `Cyclotomic e` with a positive-definite
integer-valued Hermitian quadratic form `hermitianTrace` governing torsion units via Cassels's
norm--trace inequality and Kronecker's theorem:

1. **Galois trace and norm formulas**: at $e = 0$, trace vanishes (`trace_of_zero`) and norm equals
   $1$ (`norm_of_zero`). Across all $e \in \mathbb{N}$, both invariants preserve `star`
   (`trace_star`, `norm_star`). When $e \ne 0$, both invariants are preserved by `unitRingEquiv u`
   (`trace_unitRingEquiv`, `norm_unitRingEquiv`), expand as Galois sums and products over
   `(ZMod e)ˣ` in `Cyclotomic e` and in `ℂ` (`sum_unitRingEquiv_eq_trace`, `complexEmbedding_trace`,
   `intCast_trace_complex`, `prod_unitRingEquiv_eq_norm`, `complexEmbedding_norm`,
   `intCast_norm_complex`), and satisfy `Algebra.norm ℤ x = 0 ↔ x = 0` (`norm_eq_zero_iff`) with
   `1 ≤ (Algebra.norm ℤ x) ^ 2` for $x \ne 0$ (`one_le_sq_norm`).
2. **Self-adjoint and totally real cyclotomic integers**: for $e \ne 0$, self-adjointness
   `star x = x`, vanishing imaginary part under `complexEmbedding`, and vanishing imaginary part
   across all Galois conjugates are equivalent (`star_eq_self_tfae`), with sharpness and
   nontriviality witnessed by `star_zeta_ne_zeta_of_two_lt`, `star_zeta_five_add_star`, and
   `zeta_five_add_star_ne_intCast`.
3. **Hermitian trace form and unitary group**: `hermitianTrace x = Tr_{ℤ[ζ_e]/ℤ}(star x * x)` is
   even, `star`-invariant, Galois-invariant, positive-definite for all $e \in \mathbb{N}$, satisfies
   the parallelogram identity (`hermitianTrace_add_add_hermitianTrace_sub`), and for $e \ne 0$ casts
   to $\sum_{u \in (\mathbb{Z}/e\mathbb{Z})^\times} \lvert \iota_e(\alpha_u(x)) \rvert^2$ in `ℝ`
   (`intCast_hermitianTrace_real`), while `mem_unitary_iff_star_mul_self` characterizes membership
   in `unitary (Cyclotomic e)` by `star x * x = 1`.
4. **Cassels's inequality, Kronecker's theorem, and unitary cardinality**: for $e \ne 0$, every
   $x \in \mathrm{Cyclotomic}\; e$ satisfies
   $\varphi(e)^{\varphi(e)} (\mathrm{N}(x))^2 \le \mathrm{hermitianTrace}(x)^{\varphi(e)}$
   (`cassels_norm_le_hermitianTrace`) and every $x \ne 0$ satisfies
   $\varphi(e) \le \mathrm{hermitianTrace}(x)$ (`totient_le_hermitianTrace`). Moreover, finite
   multiplicative order, being of the form $\pm \zeta_e^k$ ($0 \le k < e$, or $\zeta_e^k$ when $e$
   is even), membership in `unitary (Cyclotomic e)`, unit complex modulus at every Galois conjugate,
   and `hermitianTrace x = e.totient` are equivalent (`kronecker_tfae`,
   `mem_unitary_iff_exists_zeta_pow_of_even`). Consequently `unitary (Cyclotomic e)` is finite of
   cardinality $e$ when $e$ is even and $2 e$ when $e$ is odd (`instFiniteUnitary`,
   `natCard_unitary`), and $1 + \zeta_4 \in \mathrm{Cyclotomic}\; 4$ witnesses strict separation
   from $\varphi(4)$ alongside equality in Cassels's bound (`hermitianTrace_one_add_zeta_four`,
   `cassels_eq_one_add_zeta_four`).

## Main declarations

- `PaperLib.Cyclotomic.trace_of_zero`, `PaperLib.Cyclotomic.norm_of_zero`,
  `PaperLib.Cyclotomic.trace_star`, `PaperLib.Cyclotomic.norm_star`,
  `PaperLib.Cyclotomic.trace_unitRingEquiv`, `PaperLib.Cyclotomic.norm_unitRingEquiv`:
  conductor-$0$ values and conjugation / Galois invariance of `Algebra.trace` and `Algebra.norm`.
- `PaperLib.Cyclotomic.sum_unitRingEquiv_eq_trace`, `PaperLib.Cyclotomic.complexEmbedding_trace`,
  `PaperLib.Cyclotomic.intCast_trace_complex`, `PaperLib.Cyclotomic.prod_unitRingEquiv_eq_norm`,
  `PaperLib.Cyclotomic.complexEmbedding_norm`, `PaperLib.Cyclotomic.intCast_norm_complex`,
  `PaperLib.Cyclotomic.norm_eq_zero_iff`, `PaperLib.Cyclotomic.one_le_sq_norm`: Galois sum/product
  formulas and norm nonvanishing.
- `PaperLib.Cyclotomic.star_eq_self_tfae`,
  `PaperLib.Cyclotomic.star_eq_self_iff_im_complexEmbedding_eq_zero`,
  `PaperLib.Cyclotomic.isSelfAdjoint_iff_im_complexEmbedding_eq_zero`,
  `PaperLib.Cyclotomic.star_zeta_ne_zeta_of_two_lt`, `PaperLib.Cyclotomic.star_zeta_five_add_star`,
  `PaperLib.Cyclotomic.zeta_five_add_star_ne_intCast`: self-adjoint / totally real characterization
  and witnesses.
- `PaperLib.Cyclotomic.hermitianTrace`, `PaperLib.Cyclotomic.mem_unitary_iff_star_mul_self`,
  `PaperLib.Cyclotomic.intCast_hermitianTrace_real`, `PaperLib.Cyclotomic.hermitianTrace_nonneg`,
  `PaperLib.Cyclotomic.hermitianTrace_eq_zero_iff`, `PaperLib.Cyclotomic.hermitianTrace_pos_iff`,
  `PaperLib.Cyclotomic.hermitianTrace_add_add_hermitianTrace_sub`: the Hermitian trace quadratic
  form, unitary membership, positive definiteness, and parallelogram law.
- `PaperLib.Cyclotomic.cassels_norm_le_hermitianTrace`,
  `PaperLib.Cyclotomic.totient_le_hermitianTrace`, `PaperLib.Cyclotomic.kronecker_tfae`,
  `PaperLib.Cyclotomic.mem_unitary_iff_exists_zeta_pow_of_even`,
  `PaperLib.Cyclotomic.exists_pow_eq_one_iff_exists_zeta_pow_of_even`,
  `PaperLib.Cyclotomic.mem_unitary_iff_hermitianTrace_eq_totient`,
  `PaperLib.Cyclotomic.isOfFinOrder_iff_mem_unitary`, `PaperLib.Cyclotomic.instFiniteUnitary`,
  `PaperLib.Cyclotomic.natCard_unitary`: Cassels's inequality, Kronecker's theorem, and unitary
  group cardinality.
- `PaperLib.Cyclotomic.totient_lt_hermitianTrace_of_notMem_unitary`,
  `PaperLib.Cyclotomic.norm_one_add_zeta_four`,
  `PaperLib.Cyclotomic.hermitianTrace_one_add_zeta_four`,
  `PaperLib.Cyclotomic.totient_four_lt_hermitianTrace_one_add_zeta_four`,
  `PaperLib.Cyclotomic.one_add_zeta_four_notMem_unitary`,
  `PaperLib.Cyclotomic.cassels_eq_one_add_zeta_four`: discrete gap and Gaussian prime witness.

## References

- J. W. S. Cassels, *On a conjecture of R. M. Robinson about sums of roots of unity*, J. Reine
  Angew. Math. **238** (1969), 112–131, `doi:10.1515/crll.1969.238.112`.
- T. Y. Lam and K. H. Leung, *On vanishing sums of roots of unity*, J. Algebra **224** (2000),
  91–140, `doi:10.1006/jabr.1999.8089`.
- L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics
  **83**, Springer, 1997, `doi:10.1007/978-1-4612-1934-7`.
- J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften **322**,
  Springer, 1999, `doi:10.1007/978-3-662-03983-0`.
-/

public section

open NumberField Polynomial
open TauCeti (Cyclotomic)
open TauCeti.Cyclotomic
open scoped PaperLib.Cyclotomic

namespace PaperLib.Cyclotomic

/-! ## 1. Galois trace and norm formulas and invariance -/

section GaloisTraceAndNormAll

/-- At conductor `0`, `Cyclotomic 0` is the zero ring of `ℤ`-rank `0`, so its `ℤ`-trace vanishes
identically. -/
@[scoped simp, scoped grind =]
theorem trace_of_zero (x : Cyclotomic 0) : Algebra.trace ℤ (Cyclotomic 0) x = 0 := by
  rw [Subsingleton.elim x 0, map_zero]

/-- At conductor `0`, `Cyclotomic 0` has empty `ℤ`-basis, so its `ℤ`-norm is identically `1`. -/
@[scoped simp, scoped grind =]
theorem norm_of_zero (x : Cyclotomic 0) : Algebra.norm ℤ x = 1 := by
  rw [Subsingleton.elim x 1, map_one]

/-- For every conductor `e : ℕ`, the `ℤ`-trace on `Cyclotomic e` is invariant under `star`. -/
@[scoped simp, scoped grind =]
theorem trace_star {e : ℕ} (x : Cyclotomic e) :
    Algebra.trace ℤ (Cyclotomic e) (star x) = Algebra.trace ℤ (Cyclotomic e) x :=
  Algebra.trace_eq_of_algEquiv (starRingAut : Cyclotomic e ≃+* Cyclotomic e).toIntAlgEquiv x

/-- For every conductor `e : ℕ`, the `ℤ`-norm on `Cyclotomic e` is invariant under `star`. -/
@[scoped simp, scoped grind =]
theorem norm_star {e : ℕ} (x : Cyclotomic e) :
    Algebra.norm ℤ (star x) = Algebra.norm ℤ x :=
  Algebra.norm_eq_of_algEquiv (starRingAut : Cyclotomic e ≃+* Cyclotomic e).toIntAlgEquiv x

end GaloisTraceAndNormAll

section GaloisTraceAndNormNeZero

variable {e : ℕ} [NeZero e]

/-- For `e ≠ 0`, the `ℤ`-trace on `Cyclotomic e` is invariant under every Galois automorphism
`unitRingEquiv u`. -/
@[simp, grind =]
theorem trace_unitRingEquiv (u : (ZMod e)ˣ) (x : Cyclotomic e) :
    Algebra.trace ℤ (Cyclotomic e) (unitRingEquiv u x) = Algebra.trace ℤ (Cyclotomic e) x :=
  Algebra.trace_eq_of_algEquiv (unitRingEquiv u).toIntAlgEquiv x

/-- For `e ≠ 0`, the `ℤ`-norm on `Cyclotomic e` is invariant under every Galois automorphism
`unitRingEquiv u`. -/
@[simp, grind =]
theorem norm_unitRingEquiv (u : (ZMod e)ˣ) (x : Cyclotomic e) :
    Algebra.norm ℤ (unitRingEquiv u x) = Algebra.norm ℤ x :=
  Algebra.norm_eq_of_algEquiv (unitRingEquiv u).toIntAlgEquiv x

/-- Internal bridge aligning `unitRingEquiv` and `complexEmbedding` on `Cyclotomic e` with
`IsCyclotomicExtension.autEquivPow` on `CyclotomicField e ℚ`. -/
private lemma exists_ringOfIntegers_galois_bridge :
    have : IsCyclotomicExtension {e} ℚ (CyclotomicField e ℚ) :=
      CyclotomicField.isCyclotomicExtension e ℚ
    ∃ (E : Cyclotomic e ≃+* 𝓞 (CyclotomicField e ℚ))
      (ι : CyclotomicField e ℚ →+* ℂ)
      (hirr : Irreducible (cyclotomic e ℚ)),
      (∀ (u : (ZMod e)ˣ) (x : Cyclotomic e),
        ι ((IsCyclotomicExtension.autEquivPow (CyclotomicField e ℚ) hirr).symm u
            (algebraMap (𝓞 (CyclotomicField e ℚ)) (CyclotomicField e ℚ) (E x))) =
          complexEmbedding (unitRingEquiv u x)) := by
  have : IsCyclotomicExtension {e} ℚ (CyclotomicField e ℚ) :=
    CyclotomicField.isCyclotomicExtension e ℚ
  obtain ⟨E, ι, hι, hEζ, -, -⟩ := exists_ringOfIntegers_equiv_integralPowerBasis e
  have hirr : Irreducible (cyclotomic e ℚ) := cyclotomic.irreducible_rat (NeZero.pos e)
  refine ⟨E, ι, hirr, fun u x ↦ ?_⟩
  let σ := (IsCyclotomicExtension.autEquivPow (CyclotomicField e ℚ) hirr).symm u
  let g₁ : Cyclotomic e →+* ℂ :=
    ((ι.comp σ.toAlgHom.toRingHom).comp
      (algebraMap (𝓞 (CyclotomicField e ℚ)) (CyclotomicField e ℚ))).comp E.toRingHom
  let g₂ : Cyclotomic e →+* ℂ := complexEmbedding.comp (unitRingEquiv u).toRingHom
  refine DFunLike.congr_fun (ringHom_ext (g₁ := g₁) (g₂ := g₂) ?_) x
  change ι (σ (algebraMap (𝓞 (CyclotomicField e ℚ)) (CyclotomicField e ℚ) (E (zeta e)))) =
    complexEmbedding (unitRingEquiv u (zeta e))
  rw [hEζ, IsCyclotomicExtension.autEquivPow_symm_apply_zeta, map_pow, hι,
    unitRingEquiv_zeta, map_pow, complexEmbedding_zeta]

/-- For `e ≠ 0`, the `ℤ`-trace of `x : Cyclotomic e` cast to `ℂ` equals the sum of its complex
Galois conjugates `complexEmbedding (unitRingEquiv u x)` over `u : (ZMod e)ˣ`. -/
theorem intCast_trace_complex (x : Cyclotomic e) :
    (Algebra.trace ℤ (Cyclotomic e) x : ℂ) =
      ∑ u : (ZMod e)ˣ, complexEmbedding (unitRingEquiv u x) := by
  let K := CyclotomicField e ℚ
  have : IsCyclotomicExtension {e} ℚ K := CyclotomicField.isCyclotomicExtension e ℚ
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {e} ℚ K
  obtain ⟨E, ι, hirr, hgal⟩ := exists_ringOfIntegers_galois_bridge (e := e)
  have htr : Algebra.trace ℤ (Cyclotomic e) x = Algebra.trace ℤ (𝓞 K) (E x) :=
    (Algebra.trace_eq_of_algEquiv E.toIntAlgEquiv x).symm
  calc
    (Algebra.trace ℤ (Cyclotomic e) x : ℂ)
      = ι (algebraMap ℚ K (Algebra.trace ℤ (𝓞 K) (E x) : ℚ)) := by
          rw [htr, map_intCast, map_intCast]
    _ = ι (algebraMap ℚ K (Algebra.trace ℚ K (E x : K))) := by rw [Algebra.coe_trace_int]
    _ = ι (∑ σ : Gal(K/ℚ), σ (E x : K)) := by rw [trace_eq_sum_automorphisms]
    _ = ∑ σ : Gal(K/ℚ), ι (σ (E x : K)) := map_sum ι _ _
    _ = ∑ u : (ZMod e)ˣ,
          ι ((IsCyclotomicExtension.autEquivPow K hirr).symm u (E x : K)) :=
          (Fintype.sum_equiv (IsCyclotomicExtension.autEquivPow K hirr).symm.toEquiv
            _ _ fun σ ↦ rfl).symm
    _ = ∑ u : (ZMod e)ˣ, complexEmbedding (unitRingEquiv u x) :=
          Finset.sum_congr rfl fun u _ ↦ hgal u x

/-- For `e ≠ 0`, applying `complexEmbedding` to `(Algebra.trace ℤ (Cyclotomic e) x : Cyclotomic e)`
expands as the sum of complex Galois conjugates of `x`. -/
theorem complexEmbedding_trace (x : Cyclotomic e) :
    complexEmbedding (Algebra.trace ℤ (Cyclotomic e) x : Cyclotomic e) =
      ∑ u : (ZMod e)ˣ, complexEmbedding (unitRingEquiv u x) := by
  rw [map_intCast, intCast_trace_complex]

/-- For `e ≠ 0`, the sum of all Galois conjugates `unitRingEquiv u x` over `u : (ZMod e)ˣ` in
`Cyclotomic e` equals `(Algebra.trace ℤ (Cyclotomic e) x : Cyclotomic e)`. -/
theorem sum_unitRingEquiv_eq_trace (x : Cyclotomic e) :
    ∑ u : (ZMod e)ˣ, unitRingEquiv u x = (Algebra.trace ℤ (Cyclotomic e) x : Cyclotomic e) := by
  apply complexEmbedding_injective
  rw [map_sum, complexEmbedding_trace]

/-- For `e ≠ 0`, the `ℤ`-norm of `x : Cyclotomic e` cast to `ℂ` equals the product of its complex
Galois conjugates `complexEmbedding (unitRingEquiv u x)` over `u : (ZMod e)ˣ`. -/
theorem intCast_norm_complex (x : Cyclotomic e) :
    (Algebra.norm ℤ x : ℂ) =
      ∏ u : (ZMod e)ˣ, complexEmbedding (unitRingEquiv u x) := by
  let K := CyclotomicField e ℚ
  have : IsCyclotomicExtension {e} ℚ K := CyclotomicField.isCyclotomicExtension e ℚ
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {e} ℚ K
  obtain ⟨E, ι, hirr, hgal⟩ := exists_ringOfIntegers_galois_bridge (e := e)
  have hnm : Algebra.norm ℤ x = Algebra.norm ℤ (E x) :=
    (Algebra.norm_eq_of_algEquiv E.toIntAlgEquiv x).symm
  calc
    (Algebra.norm ℤ x : ℂ)
      = ι (algebraMap ℚ K (Algebra.norm ℤ (E x) : ℚ)) := by rw [hnm, map_intCast, map_intCast]
    _ = ι (algebraMap ℚ K (Algebra.norm ℚ (E x : K))) := by rw [Algebra.coe_norm_int]
    _ = ι (∏ σ : Gal(K/ℚ), σ (E x : K)) := by rw [Algebra.norm_eq_prod_automorphisms]
    _ = ∏ σ : Gal(K/ℚ), ι (σ (E x : K)) := map_prod ι _ _
    _ = ∏ u : (ZMod e)ˣ,
          ι ((IsCyclotomicExtension.autEquivPow K hirr).symm u (E x : K)) :=
          (Fintype.prod_equiv (IsCyclotomicExtension.autEquivPow K hirr).symm.toEquiv
            _ _ fun σ ↦ rfl).symm
    _ = ∏ u : (ZMod e)ˣ, complexEmbedding (unitRingEquiv u x) :=
          Finset.prod_congr rfl fun u _ ↦ hgal u x

/-- For `e ≠ 0`, applying `complexEmbedding` to `(Algebra.norm ℤ x : Cyclotomic e)` expands as the
product of complex Galois conjugates of `x`. -/
theorem complexEmbedding_norm (x : Cyclotomic e) :
    complexEmbedding (Algebra.norm ℤ x : Cyclotomic e) =
      ∏ u : (ZMod e)ˣ, complexEmbedding (unitRingEquiv u x) := by
  rw [map_intCast, intCast_norm_complex]

/-- For `e ≠ 0`, the product of all Galois conjugates `unitRingEquiv u x` over `u : (ZMod e)ˣ` in
`Cyclotomic e` equals `(Algebra.norm ℤ x : Cyclotomic e)`. -/
theorem prod_unitRingEquiv_eq_norm (x : Cyclotomic e) :
    ∏ u : (ZMod e)ˣ, unitRingEquiv u x = (Algebra.norm ℤ x : Cyclotomic e) := by
  apply complexEmbedding_injective
  rw [map_prod, complexEmbedding_norm]

/-- For `e ≠ 0`, `Algebra.norm ℤ x` vanishes if and only if `x = 0`. -/
@[scoped simp, scoped grind =]
theorem norm_eq_zero_iff {x : Cyclotomic e} :
    Algebra.norm ℤ x = 0 ↔ x = 0 :=
  Algebra.norm_eq_zero_iff

/-- Every nonzero element `x : Cyclotomic e` (`e ≠ 0`) satisfies `1 ≤ (Algebra.norm ℤ x) ^ 2`. -/
theorem one_le_sq_norm {x : Cyclotomic e} (hx : x ≠ 0) :
    1 ≤ (Algebra.norm ℤ x) ^ 2 := by
  have habs : 1 ≤ |Algebra.norm ℤ x| := Int.one_le_abs (norm_eq_zero_iff.not.mpr hx)
  nlinarith [sq_abs (Algebra.norm ℤ x)]

end GaloisTraceAndNormNeZero

/-! ## 2. Self-adjoint and totally real cyclotomic integers -/

section TotallyRealNeZero

variable {e : ℕ} [NeZero e]

/-- For `e ≠ 0` and `x : Cyclotomic e`, self-adjointness `star x = x`, vanishing imaginary part
under `complexEmbedding`, and vanishing imaginary part across all Galois conjugates are
equivalent. -/
theorem star_eq_self_tfae (x : Cyclotomic e) :
    List.TFAE
      [ star x = x,
        (complexEmbedding x).im = 0,
        ∀ u : (ZMod e)ˣ, (complexEmbedding (unitRingEquiv u x)).im = 0 ] := by
  tfae_have 1 → 3 := fun hx u ↦ by
    have hu : star (unitRingEquiv u x) = unitRingEquiv u x := by rw [star_unitRingEquiv, hx]
    have hc : (starRingEnd ℂ) (complexEmbedding (unitRingEquiv u x)) =
        complexEmbedding (unitRingEquiv u x) := by
      rw [starRingEnd_apply, ← complexEmbedding_star, hu]
    exact Complex.conj_eq_iff_im.mp hc
  tfae_have 3 → 2 := fun hall ↦ by simpa using hall 1
  tfae_have 2 → 1 := fun him ↦ by
    apply complexEmbedding_injective
    rw [complexEmbedding_star, ← starRingEnd_apply]
    exact Complex.conj_eq_iff_im.mpr him
  tfae_finish

/-- For `e ≠ 0`, `star x = x` in `Cyclotomic e` holds if and only if `(complexEmbedding x).im = 0`.
-/
theorem star_eq_self_iff_im_complexEmbedding_eq_zero {x : Cyclotomic e} :
    star x = x ↔ (complexEmbedding x).im = 0 := by
  exact (star_eq_self_tfae x).out 1 2

/-- For `e ≠ 0`, `IsSelfAdjoint x` in `Cyclotomic e` holds if and only if
`(complexEmbedding x).im = 0`. -/
theorem isSelfAdjoint_iff_im_complexEmbedding_eq_zero {x : Cyclotomic e} :
    IsSelfAdjoint x ↔ (complexEmbedding x).im = 0 :=
  isSelfAdjoint_iff.trans star_eq_self_iff_im_complexEmbedding_eq_zero

end TotallyRealNeZero

section TotallyRealWitnesses

/-- For every conductor `e > 2`, the distinguished generator `zeta e` is not self-adjoint. -/
theorem star_zeta_ne_zeta_of_two_lt {e : ℕ} (he : 2 < e) :
    star (zeta e) ≠ zeta e := by
  have : NeZero e := ⟨by omega⟩
  intro h
  have hmul : zeta e ^ 2 = 1 := by
    calc
      zeta e ^ 2 = zeta e * zeta e := sq (zeta e)
      _ = star (zeta e) * zeta e := by rw [h]
      _ = zeta e ^ (e - 1) * zeta e := by rw [star_zeta]
      _ = zeta e ^ (e - 1 + 1) := (pow_succ (zeta e) (e - 1)).symm
      _ = zeta e ^ e := by rw [Nat.sub_add_cancel (by omega)]
      _ = 1 := zeta_pow_self e
  have hle : e ≤ 2 := Nat.le_of_dvd (by decide) ((isPrimitiveRoot_zeta e).dvd_of_pow_eq_one 2 hmul)
  omega

/-- Non-vacuity witness in `Cyclotomic 5`: `zeta 5 + star (zeta 5)` is self-adjoint. -/
theorem star_zeta_five_add_star :
    star (zeta 5 + star (zeta 5)) = zeta 5 + star (zeta 5) := by
  rw [star_add, star_star, add_comm]

/-- Non-triviality witness in `Cyclotomic 5`: the self-adjoint element `zeta 5 + star (zeta 5)`
does not lie in the rational integer subring `ℤ`. -/
theorem zeta_five_add_star_ne_intCast (k : ℤ) :
    zeta 5 + star (zeta 5) ≠ (k : Cyclotomic 5) := by
  intro h
  have hc := congrArg (fun y : Cyclotomic 5 ↦ y.coeff 2) h
  have hcoef : (zeta 5 + star (zeta 5)).coeff 2 = -1 := by decide
  rw [hcoef, coeff_intCast] at hc
  simp at hc

end TotallyRealWitnesses

/-! ## 3. The Hermitian trace form and unitary group -/

section HermitianTrace

/-- The Hermitian trace quadratic form `x ↦ Tr_{ℤ[ζ_e]/ℤ}(star x * x)` on `Cyclotomic e`. -/
noncomputable def hermitianTrace {e : ℕ} (x : Cyclotomic e) : ℤ :=
  Algebra.trace ℤ (Cyclotomic e) (star x * x)

/-- Defining equation of `hermitianTrace` as `Algebra.trace ℤ (Cyclotomic e) (star x * x)`. -/
theorem hermitianTrace_def {e : ℕ} (x : Cyclotomic e) :
    hermitianTrace x = Algebra.trace ℤ (Cyclotomic e) (star x * x) := by
  rfl

/-- Because `Cyclotomic e` is commutative, membership in `unitary (Cyclotomic e)` is equivalent to
the single condition `star x * x = 1`. -/
theorem mem_unitary_iff_star_mul_self {e : ℕ} {x : Cyclotomic e} :
    x ∈ unitary (Cyclotomic e) ↔ star x * x = 1 := by
  rw [Unitary.mem_iff, mul_comm x (star x), and_self]

/-- For every conductor `e : ℕ`, the Hermitian trace of `0 : Cyclotomic e` is `0`. -/
@[simp, grind =]
theorem hermitianTrace_zero (e : ℕ) : hermitianTrace (0 : Cyclotomic e) = 0 := by
  simp [hermitianTrace_def]

/-- For every conductor `e : ℕ` (including `e = 0`), `hermitianTrace (1 : Cyclotomic e)` equals
`e.totient`. -/
@[simp, grind =]
theorem hermitianTrace_one (e : ℕ) : hermitianTrace (1 : Cyclotomic e) = e.totient := by
  rw [hermitianTrace_def, star_one, mul_one, ← map_one (algebraMap ℤ (Cyclotomic e)),
    Algebra.trace_algebraMap, finrank_int, nsmul_one]

/-- For every conductor `e : ℕ`, `hermitianTrace` is even:
`hermitianTrace (-x) = hermitianTrace x`. -/
@[simp, grind =]
theorem hermitianTrace_neg {e : ℕ} (x : Cyclotomic e) :
    hermitianTrace (-x) = hermitianTrace x := by
  simp [hermitianTrace_def]

/-- For every conductor `e : ℕ`, `hermitianTrace` is invariant under `star`. -/
@[simp, grind =]
theorem hermitianTrace_star {e : ℕ} (x : Cyclotomic e) :
    hermitianTrace (star x) = hermitianTrace x := by
  rw [hermitianTrace_def, star_star, mul_comm, ← hermitianTrace_def]

/-- For `e ≠ 0`, `hermitianTrace` is invariant under every Galois automorphism `unitRingEquiv u`. -/
@[simp, grind =]
theorem hermitianTrace_unitRingEquiv {e : ℕ} [NeZero e] (u : (ZMod e)ˣ) (x : Cyclotomic e) :
    hermitianTrace (unitRingEquiv u x) = hermitianTrace x := by
  rw [hermitianTrace_def, star_unitRingEquiv, ← map_mul, trace_unitRingEquiv, ← hermitianTrace_def]

/-- For `e ≠ 0`, casting `hermitianTrace x` to `ℝ` yields the sum of squared complex moduli across
all Galois conjugates `unitRingEquiv u x` (`u : (ZMod e)ˣ`). -/
theorem intCast_hermitianTrace_real {e : ℕ} [NeZero e] (x : Cyclotomic e) :
    (hermitianTrace x : ℝ) = ∑ u : (ZMod e)ˣ, ‖complexEmbedding (unitRingEquiv u x)‖ ^ 2 := by
  have hc := congrArg Complex.re (intCast_trace_complex (star x * x))
  rw [← hermitianTrace_def, Complex.intCast_re, Complex.re_sum] at hc
  refine hc.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
  rw [map_mul, map_mul, ← star_unitRingEquiv, complexEmbedding_star, ← starRingEnd_apply,
    mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- For every conductor `e : ℕ`, `hermitianTrace x` is nonnegative. -/
theorem hermitianTrace_nonneg {e : ℕ} (x : Cyclotomic e) : 0 ≤ hermitianTrace x := by
  rcases eq_or_ne e 0 with rfl | he
  · rw [hermitianTrace_def, trace_of_zero]
  · have : NeZero e := ⟨he⟩
    have h : (0 : ℝ) ≤ (hermitianTrace x : ℝ) := by
      rw [intCast_hermitianTrace_real]
      positivity
    exact_mod_cast h

/-- For every conductor `e : ℕ`, `hermitianTrace x = 0` holds if and only if `x = 0`. -/
@[simp, grind =]
theorem hermitianTrace_eq_zero_iff {e : ℕ} {x : Cyclotomic e} :
    hermitianTrace x = 0 ↔ x = 0 := by
  rcases eq_or_ne e 0 with rfl | he
  · simp [hermitianTrace_def, Subsingleton.elim x 0]
  · have : NeZero e := ⟨he⟩
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    have hreal : (∑ u : (ZMod e)ˣ, ‖complexEmbedding (unitRingEquiv u x)‖ ^ 2) = 0 := by
      rw [← intCast_hermitianTrace_real, h, Int.cast_zero]
    have h1 : ‖complexEmbedding (unitRingEquiv (1 : (ZMod e)ˣ) x)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ sq_nonneg _).mp hreal 1 (Finset.mem_univ 1)
    rw [unitRingEquiv_one, RingAut.one_apply, sq_eq_zero_iff, norm_eq_zero] at h1
    exact complexEmbedding_injective (by rwa [map_zero])

/-- For every conductor `e : ℕ`, `0 < hermitianTrace x` holds if and only if `x ≠ 0`. -/
theorem hermitianTrace_pos_iff {e : ℕ} {x : Cyclotomic e} :
    0 < hermitianTrace x ↔ x ≠ 0 :=
  ⟨fun h hx ↦ by simp [hx] at h,
   fun hx ↦ lt_of_le_of_ne (hermitianTrace_nonneg x)
     (Ne.symm (hermitianTrace_eq_zero_iff.not.mpr hx))⟩

/-- Parallelogram identity for `hermitianTrace` on `Cyclotomic e`. -/
theorem hermitianTrace_add_add_hermitianTrace_sub {e : ℕ} (x y : Cyclotomic e) :
    hermitianTrace (x + y) + hermitianTrace (x - y) =
      2 * (hermitianTrace x + hermitianTrace y) := by
  have hexp : star (x + y) * (x + y) + star (x - y) * (x - y) =
      (2 : ℕ) • (star x * x + star y * y) := by
    simp only [star_add, star_sub]
    ring
  rw [hermitianTrace_def, hermitianTrace_def, ← map_add, hexp, map_nsmul, map_add,
    nsmul_eq_mul, Nat.cast_ofNat, hermitianTrace_def, hermitianTrace_def]

end HermitianTrace

/-! ## 4. Cassels's inequality, Kronecker's theorem, and unitary cardinality -/

section CasselsAndKronecker

/-- Logarithmic arithmetic--geometric mean inequality with sharp equality criterion via
`Real.log_le_sub_one_of_pos` and `Real.add_one_lt_exp`. -/
private lemma prod_mul_card_pow_le_sum_pow_and_eq {ι : Type*} [Fintype ι] [Nonempty ι] {t : ι → ℝ}
    (ht : ∀ i, 0 < t i) :
    (Fintype.card ι : ℝ) ^ Fintype.card ι * ∏ i, t i ≤ (∑ i, t i) ^ Fintype.card ι ∧
      ((Fintype.card ι : ℝ) ^ Fintype.card ι * ∏ i, t i = (∑ i, t i) ^ Fintype.card ι →
        ∀ i, t i = (∑ j, t j) / Fintype.card ι) := by
  let d : ℕ := Fintype.card ι
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_pos : 0 < ∑ i, t i := Finset.sum_pos (fun i _ ↦ ht i) Finset.univ_nonempty
  set A : ℝ := (∑ i, t i) / d
  have hA_pos : 0 < A := div_pos hsum_pos hd_pos
  have hterm (i : ι) : Real.log (t i / A) ≤ t i / A - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (ht i) hA_pos)
  have hsum_eq : ∑ i : ι, (t i / A - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    have hdiv : (∑ i, t i) / A = d :=
      (div_eq_iff hA_pos.ne').mpr (mul_div_cancel₀ (∑ i, t i) hd_pos.ne').symm
    linarith
  have hlog_sum : ∑ i : ι, Real.log (t i / A) ≤ 0 :=
    (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq hsum_eq
  have hprod_pos : 0 < ∏ i, (t i / A) := Finset.prod_pos fun i _ ↦ div_pos (ht i) hA_pos
  have hlog_prod : Real.log (∏ i, (t i / A)) = ∑ i, Real.log (t i / A) :=
    Real.log_prod fun i _ ↦ (div_pos (ht i) hA_pos).ne'
  have hprod_le_one : ∏ i, (t i / A) ≤ 1 := by
    rw [← Real.exp_log hprod_pos, hlog_prod, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr hlog_sum
  have hprod_rw : ∏ i, (t i / A) = (∏ i, t i) / A ^ d := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  have hineq : (d : ℝ) ^ d * ∏ i, t i ≤ (∑ i, t i) ^ d := by
    have h1 : ∏ i, t i ≤ A ^ d := (div_le_one (pow_pos hA_pos d)).mp (hprod_rw ▸ hprod_le_one)
    rw [div_pow, le_div_iff₀ (pow_pos hd_pos d), mul_comm] at h1
    exact h1
  refine ⟨hineq, fun heq i ↦ ?_⟩
  have hprod_eq_one : ∏ j, (t j / A) = 1 := by
    rw [hprod_rw, div_eq_one_iff_eq (pow_pos hA_pos d).ne', div_pow,
      eq_div_iff (pow_pos hd_pos d).ne', mul_comm]
    exact heq
  have hsum_zero : ∑ j : ι, Real.log (t j / A) = 0 := by
    rw [← hlog_prod, hprod_eq_one, Real.log_one]
  have heq_term : Real.log (t i / A) = t i / A - 1 := by
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun j _ ↦ hterm j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hterm i) hne⟩
    linarith
  by_contra hti
  have hdiv_ne : t i / A ≠ 1 := fun h1 ↦ hti ((div_eq_one_iff_eq hA_pos.ne').mp h1)
  have hlog_ne : Real.log (t i / A) ≠ 0 := by
    intro h0
    rcases Real.log_eq_zero.mp h0 with h0' | h1 | hneg1
    · linarith [div_pos (ht i) hA_pos]
    · exact hdiv_ne h1
    · linarith [div_pos (ht i) hA_pos]
  have hexp := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log (div_pos (ht i) hA_pos)] at hexp
  linarith

section NeZero

variable {e : ℕ} [NeZero e]

private lemma prod_norm_sq_complexEmbedding_eq_sq_norm (x : Cyclotomic e) :
    (∏ u : (ZMod e)ˣ, ‖complexEmbedding (unitRingEquiv u x)‖ ^ 2) =
      ((Algebra.norm ℤ x : ℝ) ^ 2) := by
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (intCast_norm_complex x)
  rw [Complex.norm_intCast, norm_prod, ← Finset.prod_pow] at hnorm
  simpa only [sq_abs] using hnorm.symm

/-- **Cassels's norm--trace inequality** in `Cyclotomic e` (`e ≠ 0`): for all `x : Cyclotomic e`,
`φ(e) ^ φ(e) * (Algebra.norm ℤ x) ^ 2 ≤ hermitianTrace x ^ φ(e)`. -/
theorem cassels_norm_le_hermitianTrace (x : Cyclotomic e) :
    (e.totient : ℤ) ^ e.totient * (Algebra.norm ℤ x) ^ 2 ≤ hermitianTrace x ^ e.totient := by
  rcases eq_or_ne x 0 with rfl | hx
  · have htot : e.totient ≠ 0 := (Nat.totient_pos.mpr (NeZero.pos e)).ne'
    simp [Algebra.norm_zero, zero_pow htot]
  · have ht (u : (ZMod e)ˣ) : 0 < ‖complexEmbedding (unitRingEquiv u x)‖ ^ 2 := by
      have hux : unitRingEquiv u x ≠ 0 :=
        (unitRingEquiv u).injective.ne hx |>.trans_eq (map_zero _)
      have hcx : complexEmbedding (unitRingEquiv u x) ≠ 0 :=
        complexEmbedding_injective.ne hux |>.trans_eq (map_zero _)
      exact sq_pos_of_pos (norm_pos_iff.mpr hcx)
    have hineq := (prod_mul_card_pow_le_sum_pow_and_eq ht).1
    rw [ZMod.card_units_eq_totient, prod_norm_sq_complexEmbedding_eq_sq_norm,
      ← intCast_hermitianTrace_real] at hineq
    exact_mod_cast hineq

/-- Every nonzero cyclotomic integer `x : Cyclotomic e` (`e ≠ 0`) satisfies
`(e.totient : ℤ) ≤ hermitianTrace x`. -/
theorem totient_le_hermitianTrace {x : Cyclotomic e} (hx : x ≠ 0) :
    (e.totient : ℤ) ≤ hermitianTrace x := by
  have htot_ne : e.totient ≠ 0 := (Nat.totient_pos.mpr (NeZero.pos e)).ne'
  have hpow : (e.totient : ℤ) ^ e.totient ≤ hermitianTrace x ^ e.totient := by
    calc
      (e.totient : ℤ) ^ e.totient = (e.totient : ℤ) ^ e.totient * 1 := (mul_one _).symm
      _ ≤ (e.totient : ℤ) ^ e.totient * (Algebra.norm ℤ x) ^ 2 :=
        mul_le_mul_of_nonneg_left (one_le_sq_norm hx) (by positivity)
      _ ≤ hermitianTrace x ^ e.totient := cassels_norm_le_hermitianTrace x
  exact le_of_pow_le_pow_left₀ htot_ne (hermitianTrace_nonneg x) hpow

/-- Equality case of Cassels's inequality at `hermitianTrace x = e.totient`: every complex Galois
conjugate of `x` has squared modulus `1`. -/
private lemma forall_norm_sq_eq_one_of_hermitianTrace_eq_totient {x : Cyclotomic e}
    (hx : hermitianTrace x = e.totient) (u : (ZMod e)ˣ) :
    ‖complexEmbedding (unitRingEquiv u x)‖ ^ 2 = 1 := by
  have htot_pos : 0 < e.totient := Nat.totient_pos.mpr (NeZero.pos e)
  have hx0 : x ≠ 0 := hermitianTrace_pos_iff.mp (hx ▸ Nat.cast_pos.mpr htot_pos)
  have ht (v : (ZMod e)ˣ) : 0 < ‖complexEmbedding (unitRingEquiv v x)‖ ^ 2 := by
    have hvx : unitRingEquiv v x ≠ 0 :=
      (unitRingEquiv v).injective.ne hx0 |>.trans_eq (map_zero _)
    have hcx : complexEmbedding (unitRingEquiv v x) ≠ 0 :=
      complexEmbedding_injective.ne hvx |>.trans_eq (map_zero _)
    exact sq_pos_of_pos (norm_pos_iff.mpr hcx)
  have hnm_le : (e.totient : ℤ) ^ e.totient * (Algebra.norm ℤ x) ^ 2 ≤
      (e.totient : ℤ) ^ e.totient := by
    simpa only [hx] using cassels_norm_le_hermitianTrace x
  have hnm_ge : (e.totient : ℤ) ^ e.totient ≤
      (e.totient : ℤ) ^ e.totient * (Algebra.norm ℤ x) ^ 2 := by
    have hnn : (0 : ℤ) ≤ (e.totient : ℤ) ^ e.totient := by positivity
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_sq_norm hx0) hnn
  have hnm_sq : (Algebra.norm ℤ x) ^ 2 = 1 := by
    have hpow_pos : (0 : ℤ) < (e.totient : ℤ) ^ e.totient := pow_pos (Nat.cast_pos.mpr htot_pos) _
    nlinarith
  have heq_real :
      (Fintype.card (ZMod e)ˣ : ℝ) ^ Fintype.card (ZMod e)ˣ *
        ∏ v : (ZMod e)ˣ, ‖complexEmbedding (unitRingEquiv v x)‖ ^ 2 =
        (∑ v : (ZMod e)ˣ, ‖complexEmbedding (unitRingEquiv v x)‖ ^ 2) ^
          Fintype.card (ZMod e)ˣ := by
    rw [ZMod.card_units_eq_totient, prod_norm_sq_complexEmbedding_eq_sq_norm,
      ← intCast_hermitianTrace_real, hx]
    have h1 : ((Algebra.norm ℤ x : ℝ) ^ 2) = 1 := by exact_mod_cast hnm_sq
    rw [h1, mul_one, Int.cast_natCast]
  have hval := (prod_mul_card_pow_le_sum_pow_and_eq ht).2 heq_real u
  rwa [ZMod.card_units_eq_totient, ← intCast_hermitianTrace_real, hx, Int.cast_natCast,
    div_self (Nat.cast_ne_zero.mpr htot_pos.ne')] at hval

/-- Every cyclotomic integer whose complex Galois conjugates all have norm `1` has finite
multiplicative order. -/
private lemma exists_pow_eq_one_of_forall_norm_sq_eq_one {x : Cyclotomic e}
    (hx : ∀ u : (ZMod e)ˣ, ‖complexEmbedding (unitRingEquiv u x)‖ ^ 2 = 1) :
    ∃ m : ℕ, 0 < m ∧ x ^ m = 1 := by
  have : IsCyclotomicExtension {e} ℚ (CyclotomicField e ℚ) :=
    CyclotomicField.isCyclotomicExtension e ℚ
  obtain ⟨E, -, -, hEζ, -, -⟩ := exists_ringOfIntegers_equiv_integralPowerBasis e
  have hζK : IsPrimitiveRoot (IsCyclotomicExtension.zeta e ℚ (CyclotomicField e ℚ)) e :=
    IsCyclotomicExtension.zeta_spec e ℚ (CyclotomicField e ℚ)
  have hnorm : ∀ φ : CyclotomicField e ℚ →+* ℂ,
      ‖φ (algebraMap (𝓞 (CyclotomicField e ℚ)) (CyclotomicField e ℚ) (E x))‖ = 1 := by
    intro φ
    have hφζ : IsPrimitiveRoot (φ (IsCyclotomicExtension.zeta e ℚ (CyclotomicField e ℚ))) e :=
      hζK.map_of_injective φ.injective
    obtain ⟨k, -, hk⟩ :=
      (isPrimitiveRoot_complexRoot (e := e)).eq_pow_of_pow_eq_one hφζ.pow_eq_one
    have hk_cop : k.Coprime e :=
      ((isPrimitiveRoot_complexRoot (e := e)).pow_iff_coprime (NeZero.pos e) k).mp (hk ▸ hφζ)
    let u : (ZMod e)ˣ := ZMod.unitOfCoprime k hk_cop
    have huk : (u : ZMod e).val ≡ k [MOD e] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp [u]
    have hpow : zeta e ^ k = zeta e ^ (u : ZMod e).val := by
      have hmod (m : ℕ) : zeta e ^ m = zeta e ^ (m % e) := by
        conv_lhs => rw [← Nat.div_add_mod m e]
        rw [pow_add, pow_mul, zeta_pow_self, one_pow, one_mul]
      rw [hmod k, hmod (u : ZMod e).val, huk.symm]
    have hφ_eq :
        φ (algebraMap (𝓞 (CyclotomicField e ℚ)) (CyclotomicField e ℚ) (E x)) =
          complexEmbedding (unitRingEquiv u x) := by
      let g₁ : Cyclotomic e →+* ℂ :=
        (φ.comp (algebraMap (𝓞 (CyclotomicField e ℚ)) (CyclotomicField e ℚ))).comp E.toRingHom
      let g₂ : Cyclotomic e →+* ℂ := complexEmbedding.comp (unitRingEquiv u).toRingHom
      refine DFunLike.congr_fun (ringHom_ext (g₁ := g₁) (g₂ := g₂) ?_) x
      change φ (algebraMap (𝓞 (CyclotomicField e ℚ)) (CyclotomicField e ℚ) (E (zeta e))) =
        complexEmbedding (unitRingEquiv u (zeta e))
      rw [hEζ, ← hk, unitRingEquiv_zeta, ← complexEmbedding_zeta, ← map_pow, hpow]
    rw [hφ_eq]
    nlinarith [hx u, norm_nonneg (complexEmbedding (unitRingEquiv u x))]
  obtain ⟨m, hm, hpowK⟩ :=
    NumberField.Embeddings.pow_eq_one_of_norm_eq_one (CyclotomicField e ℚ) ℂ
      (E x).isIntegral_coe hnorm
  refine ⟨m, hm, E.injective (FaithfulSMul.algebraMap_injective
    (𝓞 (CyclotomicField e ℚ)) (CyclotomicField e ℚ) ?_)⟩
  simpa only [map_pow, map_one] using hpowK

/-- Classification of torsion elements in `Cyclotomic e` (`e ≠ 0`) via `NumberField.Units.torsion`
of `CyclotomicField e ℚ`. -/
private lemma exists_zeta_pow_of_exists_pow_eq_one {x : Cyclotomic e}
    (hx : ∃ m : ℕ, 0 < m ∧ x ^ m = 1) :
    (Even e → ∃ k < e, x = zeta e ^ k) ∧
      (∃ k < e, x = zeta e ^ k ∨ x = -zeta e ^ k) := by
  obtain ⟨m, hm, hxm⟩ := hx
  let K := CyclotomicField e ℚ
  have : IsCyclotomicExtension {e} ℚ K := CyclotomicField.isCyclotomicExtension e ℚ
  obtain ⟨E, -, -, hEζ, -, -⟩ := exists_ringOfIntegers_equiv_integralPowerBasis e
  have hζK : IsPrimitiveRoot (IsCyclotomicExtension.zeta e ℚ K) e :=
    IsCyclotomicExtension.zeta_spec e ℚ K
  let u : (𝓞 K)ˣ := Units.ofPowEqOne (E x) m (by rw [← map_pow, hxm, map_one]) hm.ne'
  have hu : u ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    refine ⟨m, hm, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    change E x ^ m = 1
    rw [← map_pow, hxm, map_one]
  have hinj : Function.Injective (fun y : Cyclotomic e ↦ (E y : K)) :=
    (FaithfulSMul.algebraMap_injective (𝓞 K) K).comp E.injective
  have heven : Even e → ∃ k < e, x = zeta e ^ k := fun he ↦ by
    have hpow := congrArg (fun v : (𝓞 K)ˣ ↦ ((v : 𝓞 K) : K))
      (NumberField.Units.pow_torsionOrder_eq_one K hu)
    have hpow' : (E x : K) ^ e = 1 := by
      simpa [u, IsCyclotomicExtension.Rat.torsionOrder_eq (n := e) (K := K), he] using hpow
    obtain ⟨k, hk, heq⟩ := hζK.eq_pow_of_pow_eq_one hpow'
    exact ⟨k, hk, hinj (by simpa only [map_pow, hEζ] using heq.symm)⟩
  refine ⟨heven, ?_⟩
  rcases Nat.even_or_odd e with he | ho
  · obtain ⟨k, hk, rfl⟩ := heven he
    exact ⟨k, hk, Or.inl rfl⟩
  · have hfin : IsOfFinOrder (E x : K) := by
      rw [isOfFinOrder_iff_pow_eq_one]
      exact ⟨m, hm, by rw [← map_pow, ← map_pow, hxm, map_one, map_one]⟩
    obtain ⟨k, hk, h | h⟩ := hζK.exists_pow_or_neg_mul_pow_of_isOfFinOrder ho hfin
    · exact ⟨k, hk, Or.inl (hinj (by simpa only [map_pow, hEζ] using h))⟩
    · exact ⟨k, hk, Or.inr (hinj (by simpa only [map_neg, map_pow, hEζ] using h))⟩

private lemma zeta_mem_unitary : zeta e ∈ unitary (Cyclotomic e) := by
  rw [mem_unitary_iff_star_mul_self, star_zeta, ← pow_succ,
    Nat.sub_add_cancel (NeZero.pos e), zeta_pow_self]

/-- **Kronecker's theorem** for `Cyclotomic e` (`e ≠ 0`): five-way equivalence between finite
multiplicative order, powers `± zeta e ^ k` (`k < e`), membership in `unitary (Cyclotomic e)`,
unit squared complex modulus at every Galois conjugate, and `hermitianTrace x = e.totient`. -/
theorem kronecker_tfae (x : Cyclotomic e) :
    List.TFAE
      [ ∃ m : ℕ, 0 < m ∧ x ^ m = 1,
        ∃ k < e, x = zeta e ^ k ∨ x = -zeta e ^ k,
        x ∈ unitary (Cyclotomic e),
        ∀ u : (ZMod e)ˣ, ‖complexEmbedding (unitRingEquiv u x)‖ ^ 2 = 1,
        hermitianTrace x = e.totient ] := by
  tfae_have 1 → 2 := fun hx ↦ (exists_zeta_pow_of_exists_pow_eq_one hx).2
  tfae_have 2 → 3 := by
    rintro ⟨k, -, rfl | rfl⟩
    · exact (unitary (Cyclotomic e)).pow_mem zeta_mem_unitary k
    · rw [mem_unitary_iff_star_mul_self, star_neg, neg_mul_neg, ← mem_unitary_iff_star_mul_self]
      exact (unitary (Cyclotomic e)).pow_mem zeta_mem_unitary k
  tfae_have 3 → 4 := fun hx u ↦ by
    have hmul : star x * x = 1 := mem_unitary_iff_star_mul_self.mp hx
    have hc := congrArg (fun y : Cyclotomic e ↦ (complexEmbedding (unitRingEquiv u y)).re) hmul
    rw [map_mul, map_mul, ← star_unitRingEquiv, complexEmbedding_star, ← starRingEnd_apply,
      mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      map_one, map_one, Complex.one_re] at hc
    exact hc
  tfae_have 4 → 5 := fun hall ↦ by
    rw [← @Int.cast_inj ℝ, intCast_hermitianTrace_real]
    simp [hall, ZMod.card_units_eq_totient]
  tfae_have 5 → 4 := forall_norm_sq_eq_one_of_hermitianTrace_eq_totient
  tfae_have 4 → 1 := exists_pow_eq_one_of_forall_norm_sq_eq_one
  tfae_finish

/-- When `e ≠ 0` is even, `-1 = zeta e ^ (e / 2)`, so finite multiplicative order in `Cyclotomic e`
is equivalent to `x = zeta e ^ k` for some `k < e`. -/
theorem exists_pow_eq_one_iff_exists_zeta_pow_of_even (he : Even e) {x : Cyclotomic e} :
    (∃ m : ℕ, 0 < m ∧ x ^ m = 1) ↔ ∃ k < e, x = zeta e ^ k := by
  refine ⟨fun hx ↦ (exists_zeta_pow_of_exists_pow_eq_one hx).1 he, ?_⟩
  rintro ⟨k, -, rfl⟩
  exact ⟨e, NeZero.pos e, by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]⟩

/-- When `e ≠ 0` is even, `x ∈ unitary (Cyclotomic e)` holds if and only if `x = zeta e ^ k` for
some `k < e`. -/
theorem mem_unitary_iff_exists_zeta_pow_of_even (he : Even e) {x : Cyclotomic e} :
    x ∈ unitary (Cyclotomic e) ↔ ∃ k < e, x = zeta e ^ k := by
  exact ((kronecker_tfae x).out 3 1).trans (exists_pow_eq_one_iff_exists_zeta_pow_of_even he)

/-- For `e ≠ 0`, `x ∈ unitary (Cyclotomic e)` holds if and only if `hermitianTrace x = e.totient`.
-/
theorem mem_unitary_iff_hermitianTrace_eq_totient {x : Cyclotomic e} :
    x ∈ unitary (Cyclotomic e) ↔ hermitianTrace x = e.totient := by
  exact (kronecker_tfae x).out 3 5

/-- For `e ≠ 0`, an element `x : Cyclotomic e` has finite multiplicative order (`IsOfFinOrder x`)
if and only if `x ∈ unitary (Cyclotomic e)`. -/
theorem isOfFinOrder_iff_mem_unitary {x : Cyclotomic e} :
    IsOfFinOrder x ↔ x ∈ unitary (Cyclotomic e) := by
  exact isOfFinOrder_iff_pow_eq_one.trans ((kronecker_tfae x).out 1 3)

/-- Discrete integer gap: every nonzero non-unitary element of `Cyclotomic e` (`e ≠ 0`) satisfies
`(e.totient : ℤ) < hermitianTrace x`. -/
theorem totient_lt_hermitianTrace_of_notMem_unitary {x : Cyclotomic e} (hx : x ≠ 0)
    (hu : x ∉ unitary (Cyclotomic e)) :
    (e.totient : ℤ) < hermitianTrace x :=
  lt_of_le_of_ne (totient_le_hermitianTrace hx)
    (Ne.symm (mem_unitary_iff_hermitianTrace_eq_totient.not.mp hu))

/-- Equivalence between `unitary (Cyclotomic e)` and `NumberField.Units.torsion` of
`CyclotomicField e ℚ` for `e ≠ 0`. -/
private noncomputable def unitaryEquivTorsion :
    unitary (Cyclotomic e) ≃ NumberField.Units.torsion (CyclotomicField e ℚ) := by
  let K := CyclotomicField e ℚ
  have : IsCyclotomicExtension {e} ℚ K := CyclotomicField.isCyclotomicExtension e ℚ
  let E : Cyclotomic e ≃+* 𝓞 K :=
    (IsCyclotomicExtension.zeta_spec e ℚ K).cyclotomicEquivRingOfIntegers
  refine
    { toFun := fun v ↦ ⟨Units.map E.toRingHom.toMonoidHom (Unitary.toUnits v), ?_⟩
      invFun := fun u ↦ ⟨E.symm ((u : (𝓞 K)ˣ) : 𝓞 K), ?_⟩
      left_inv := fun v ↦ Subtype.ext (E.symm_apply_apply v.1)
      right_inv := fun u ↦ Subtype.ext (Units.ext (E.apply_symm_apply _)) }
  · obtain ⟨m, hm, hvm⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_iff_mem_unitary.mpr v.2)
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨m, hm, Units.ext (by simp [← map_pow, hvm])⟩
  · obtain ⟨m, hm, hum⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion u.1).mp u.2)
    refine isOfFinOrder_iff_mem_unitary.mp (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩)
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hum, Units.val_one, map_one]

end NeZero

/-- The unitary group `unitary (Cyclotomic e)` is finite for every conductor `e : ℕ`. -/
scoped instance instFiniteUnitary {e : ℕ} : Finite (unitary (Cyclotomic e)) := by
  rcases eq_or_ne e 0 with rfl | he
  · infer_instance
  · have : NeZero e := ⟨he⟩
    exact Finite.of_equiv _ (unitaryEquivTorsion (e := e)).symm

/-- For `e ≠ 0`, `unitary (Cyclotomic e)` has cardinality `e` when `e` is even and `2 * e` when `e`
is odd. -/
theorem natCard_unitary (e : ℕ) [NeZero e] :
    Nat.card (unitary (Cyclotomic e)) = if Even e then e else 2 * e := by
  let K := CyclotomicField e ℚ
  have : IsCyclotomicExtension {e} ℚ K := CyclotomicField.isCyclotomicExtension e ℚ
  rw [Nat.card_congr (unitaryEquivTorsion (e := e)), ← NumberField.Units.torsionOrder,
    IsCyclotomicExtension.Rat.torsionOrder_eq (n := e) (K := K)]

end CasselsAndKronecker

/-! ## 5. Gaussian prime witness in `Cyclotomic 4` -/

section GaussianPrimeWitness

/-- In `Cyclotomic 4` (`ℤ[i]`), the Gaussian prime `1 + zeta 4` has `ℤ`-norm `2`. -/
theorem norm_one_add_zeta_four : Algebra.norm ℤ (1 + zeta 4) = 2 := by
  have huniv : (Finset.univ : Finset (ZMod 4)ˣ) = {1, -1} := by decide
  have hne : (1 : (ZMod 4)ˣ) ≠ -1 := by decide
  have hval : ((-1 : (ZMod 4)ˣ) : ZMod 4).val = 3 := by decide
  have hmul : (1 + zeta 4) * (1 + zeta 4 ^ 3) = (2 : Cyclotomic 4) := by decide
  have hcast : ((Algebra.norm ℤ (1 + zeta 4) : ℤ) : Cyclotomic 4) = ((2 : ℤ) : Cyclotomic 4) := by
    rw [← prod_unitRingEquiv_eq_norm, huniv, Finset.prod_pair hne, unitRingEquiv_one,
      RingAut.one_apply, map_add, map_one, unitRingEquiv_zeta, hval, hmul, Int.cast_ofNat]
  exact Int.cast_injective hcast

/-- In `Cyclotomic 4` (`ℤ[i]`), `hermitianTrace (1 + zeta 4) = 4`. -/
theorem hermitianTrace_one_add_zeta_four : hermitianTrace (1 + zeta 4) = 4 := by
  have hmul : star (1 + zeta 4) * (1 + zeta 4) = algebraMap ℤ (Cyclotomic 4) 2 := by decide
  rw [hermitianTrace_def, hmul, Algebra.trace_algebraMap, finrank_int]
  decide

/-- Strictness witness in `Cyclotomic 4`:
`(Nat.totient 4 : ℤ) = 2 < 4 = hermitianTrace (1 + zeta 4)`. -/
theorem totient_four_lt_hermitianTrace_one_add_zeta_four :
    (Nat.totient 4 : ℤ) < hermitianTrace (1 + zeta 4) := by
  rw [hermitianTrace_one_add_zeta_four]
  decide

/-- `1 + zeta 4` does not belong to `unitary (Cyclotomic 4)`. -/
theorem one_add_zeta_four_notMem_unitary : 1 + zeta 4 ∉ unitary (Cyclotomic 4) := by
  rw [mem_unitary_iff_hermitianTrace_eq_totient, hermitianTrace_one_add_zeta_four]
  decide

/-- `1 + zeta 4` achieves equality in Cassels's norm--trace bound (`2 ^ 2 * 2 ^ 2 = 4 ^ 2`) while
strictly exceeding `Nat.totient 4`. -/
theorem cassels_eq_one_add_zeta_four :
    (Nat.totient 4 : ℤ) ^ Nat.totient 4 * (Algebra.norm ℤ (1 + zeta 4)) ^ 2 =
      hermitianTrace (1 + zeta 4) ^ Nat.totient 4 := by
  rw [norm_one_add_zeta_four, hermitianTrace_one_add_zeta_four]
  decide

end GaussianPrimeWitness

end PaperLib.Cyclotomic
