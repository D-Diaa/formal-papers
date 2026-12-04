module

public import PaperLib.InformationTheory.Coding.CyclicCode
public import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# Cyclic Evaluation Maps, Trace Codes, and Reciprocal Duality

Algebraic theory of cyclic evaluation linear codes over field extensions built on
`TauCeti.LinearCode`, `Submodule.euclideanDual`, `TauCeti.cyclicCodeOfGenPoly`, and
`TauCeti.recursiveCode`:

1. The `L`-linear cyclic evaluation map `TauCeti.cyclicEvalMap` sending `c : K` to
   `(φ (c * z ^ 0), …, φ (c * z ^ (n - 1)))`, its image code `TauCeti.cyclicEvalCode`, the
   cyclic-shift identity `TauCeti.cyclicShift_cyclicEvalMap`, and cyclicity
   `TauCeti.isCyclicCode_cyclicEvalCode`.
2. Polynomial evaluation orthogonality (`TauCeti.dotProduct_cyclicEvalMap_eq`,
   `TauCeti.polyToCodeword_dotProduct_cyclicEvalMap_eq_zero`,
   `TauCeti.cyclicCodeOfGenPoly_le_euclideanDual_cyclicEvalCode`), spanning of
   `{c, c z, …, c z ^ (n - 1)}` (`TauCeti.span_mul_pow_eq_top_of_ne_zero`), injectivity
   (`TauCeti.cyclicEvalMap_injective`), and the canonical isomorphism `TauCeti.cyclicEvalEquiv`.
3. Exact dimension, Euclidean dual `C^\perp = (h)_n`, recursive characterization
   `C = \mathcal{R}_n(h^{\mathrm{rev}})`, and generator-polynomial descriptions
   `C = ((X ^ n - 1) / h^{\mathrm{rev}})_n` for minimal and monic irreducible polynomials `h`,
   together with specialization to the field trace `Algebra.trace L K` on separable extensions.
4. Concrete `[Nontrivial]` witnesses on `CyclotomicField 3 ℚ` over `ℚ` with
   `h = X ^ 2 + X + 1` and `φ = Algebra.trace ℚ (CyclotomicField 3 ℚ)`, plus a zero-functional
   sharpness witness.

## Main declarations

* `TauCeti.cyclicEvalMap`, `TauCeti.cyclicEvalCode`, `TauCeti.cyclicShift_cyclicEvalMap`,
  `TauCeti.isCyclicCode_cyclicEvalCode`.
* `TauCeti.aeval_codewordToPoly`, `TauCeti.dotProduct_cyclicEvalMap_eq`,
  `TauCeti.cyclicEvalMap_dotProduct_eq`, `TauCeti.polyToCodeword_dotProduct_cyclicEvalMap_eq_zero`,
  `TauCeti.cyclicCodeOfGenPoly_le_euclideanDual_cyclicEvalCode`.
* `TauCeti.span_mul_pow_eq_top_of_ne_zero`, `TauCeti.cyclicEvalMap_eq_zero_iff`,
  `TauCeti.cyclicEvalMap_injective`, `TauCeti.cyclicEvalEquiv`.
* `TauCeti.finrank_cyclicEvalCode_eq_finrank`, `TauCeti.finrank_cyclicEvalCode`,
  `TauCeti.euclideanDual_cyclicEvalCode`, `TauCeti.cyclicEvalCode_eq_recursiveCode_reverse`,
  `TauCeti.cyclicEvalCode_eq_cyclicCodeOfGenPoly_div_reverse`.
* `TauCeti.finrank_cyclicEvalCode_of_irreducible`,
  `TauCeti.euclideanDual_cyclicEvalCode_of_irreducible`,
  `TauCeti.finrank_euclideanDual_cyclicEvalCode_of_irreducible`,
  `TauCeti.cyclicEvalCode_eq_recursiveCode_reverse_of_irreducible`,
  `TauCeti.cyclicEvalCode_eq_cyclicCodeOfGenPoly_div_reverse_of_irreducible`,
  `TauCeti.cyclicEvalCode_eq_cyclicCodeOfGenPoly_of_mul_reverse_eq`,
  `TauCeti.cyclicEvalCode_eq_cyclicCodeOfGenPoly_of_mul_reverse_eq_neg`,
  `TauCeti.cyclicEvalCode_eq_cyclicCodeOfGenPoly_of_mul_reverse_eq_C_mul_unit`,
  `TauCeti.cyclicEvalCode_eq_cyclicCodeOfGenPoly_reverse_of_mul_eq`.
* `TauCeti.cyclicEvalMap_trace_injective`, `TauCeti.finrank_cyclicEvalCode_trace_of_irreducible`,
  `TauCeti.euclideanDual_cyclicEvalCode_trace_of_irreducible`,
  `TauCeti.cyclicEvalCode_trace_eq_recursiveCode_reverse_of_irreducible`,
  `TauCeti.cyclicEvalCode_trace_eq_cyclicCodeOfGenPoly_div_reverse_of_irreducible`,
  `TauCeti.cyclicEvalCode_trace_eq_cyclicCodeOfGenPoly_of_mul_reverse_eq`,
  `TauCeti.cyclicEvalCode_trace_eq_cyclicCodeOfGenPoly_of_mul_reverse_eq_neg`.
* `TauCeti.exists_cyclicEvalCode_cyclotomic_three`,
  `TauCeti.not_injective_cyclicEvalMap_zero_rat`.
-/

@[expose] public section

open Finset Polynomial

namespace TauCeti

/-! ### Cyclic evaluation map and code -/

section CyclicEvalSemiring

variable {L K : Type*} [CommSemiring L] [Semiring K] [Algebra L K]

/-- Given an `L`-algebra `K`, block length `n`, element `z : K`, and `L`-linear functional
`φ : K →ₗ[L] L`, the **cyclic evaluation map** `K →ₗ[L] (Fin n → L)` sends `c` to
`fun i ↦ φ (c * z ^ (i : ℕ))`. -/
def cyclicEvalMap (n : ℕ) (z : K) (φ : K →ₗ[L] L) : K →ₗ[L] (Fin n → L) where
  toFun c i := φ (c * z ^ (i : ℕ))
  map_add' c₁ c₂ := funext fun i ↦ by rw [add_mul, map_add, Pi.add_apply]
  map_smul' a c := funext fun i ↦ by
    rw [Algebra.smul_mul_assoc, map_smul, Pi.smul_apply, RingHom.id_apply]

/-- Defining equation for `cyclicEvalMap` applied to `c : K`. -/
theorem cyclicEvalMap_def (n : ℕ) (z : K) (φ : K →ₗ[L] L) (c : K) :
    cyclicEvalMap n z φ c = fun i : Fin n ↦ φ (c * z ^ (i : ℕ)) := (rfl)

/-- Coordinate evaluation of `cyclicEvalMap`. -/
@[simp, grind =]
theorem cyclicEvalMap_apply (n : ℕ) (z : K) (φ : K →ₗ[L] L) (c : K) (i : Fin n) :
    cyclicEvalMap n z φ c i = φ (c * z ^ (i : ℕ)) := (rfl)

/-- The cyclic evaluation map associated to the zero functional vanishes identically. -/
@[simp]
theorem cyclicEvalMap_zero (n : ℕ) (z : K) :
    cyclicEvalMap n z (0 : K →ₗ[L] L) = 0 := by
  ext c i; simp

/-- The **cyclic evaluation code** `cyclicEvalCode n z φ : LinearCode L (Fin n)` is the range of
`cyclicEvalMap n z φ`. -/
def cyclicEvalCode (n : ℕ) (z : K) (φ : K →ₗ[L] L) : LinearCode L (Fin n) :=
  LinearMap.range (cyclicEvalMap n z φ)

/-- Defining equation for `cyclicEvalCode`. -/
theorem cyclicEvalCode_def (n : ℕ) (z : K) (φ : K →ₗ[L] L) :
    cyclicEvalCode n z φ = LinearMap.range (cyclicEvalMap n z φ) := (rfl)

/-- A word lies in `cyclicEvalCode n z φ` if and only if it is in the range of
`cyclicEvalMap n z φ`. -/
@[simp, grind =]
theorem mem_cyclicEvalCode_iff {n : ℕ} {z : K} {φ : K →ₗ[L] L} {v : Fin n → L} :
    v ∈ cyclicEvalCode n z φ ↔ ∃ c : K, cyclicEvalMap n z φ c = v :=
  LinearMap.mem_range

/-- Every value `cyclicEvalMap n z φ c` belongs to `cyclicEvalCode n z φ`. -/
theorem cyclicEvalMap_mem_cyclicEvalCode (n : ℕ) (z : K) (φ : K →ₗ[L] L) (c : K) :
    cyclicEvalMap n z φ c ∈ cyclicEvalCode n z φ :=
  LinearMap.mem_range_self (cyclicEvalMap n z φ) c

/-- The cyclic evaluation code associated to the zero functional is `⊥`. -/
@[simp]
theorem cyclicEvalCode_zero (n : ℕ) (z : K) :
    cyclicEvalCode n z (0 : K →ₗ[L] L) = ⊥ := by
  rw [cyclicEvalCode_def, cyclicEvalMap_zero, LinearMap.range_zero]

private lemma pow_mod_eq_pow_of_pow_eq_one {n : ℕ} {z : K} (hz : z ^ n = 1) (k : ℕ) :
    z ^ (k % n) = z ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, hz, one_pow, one_mul]

/-- When `z ^ n = 1` (`n ≠ 0`), applying `cyclicShift L n` to `cyclicEvalMap n z φ c` multiplies
the argument `c` by `z ^ (n - 1)`. -/
theorem cyclicShift_cyclicEvalMap {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1)
    (φ : K →ₗ[L] L) (c : K) :
    cyclicShift L n (cyclicEvalMap n z φ c) = cyclicEvalMap n z φ (c * z ^ (n - 1)) := by
  funext i
  rw [cyclicShift_apply, cyclicEvalMap_apply, cyclicEvalMap_apply, mul_assoc, ← pow_add,
    cyclicShiftPerm_symm_apply_val, pow_mod_eq_pow_of_pow_eq_one hz, Nat.add_comm]

/-- When `z ^ n = 1` (`n ≠ 0`), `cyclicEvalCode n z φ` is a cyclic linear code. -/
theorem isCyclicCode_cyclicEvalCode {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1)
    (φ : K →ₗ[L] L) :
    IsCyclicCode (cyclicEvalCode n z φ) := by
  intro v hv
  obtain ⟨c, rfl⟩ := mem_cyclicEvalCode_iff.mp hv
  rw [cyclicShift_cyclicEvalMap hz]
  exact cyclicEvalMap_mem_cyclicEvalCode n z φ (c * z ^ (n - 1))

end CyclicEvalSemiring

/-! ### Orthogonality against generator-polynomial codes -/

section CyclicEvalOrthogonality

variable {L K : Type*} [CommSemiring L] [CommSemiring K] [Algebra L K]

/-- Evaluating `codewordToPoly v` at `z : K` equals `∑ i : Fin n, algebraMap L K (v i) * z ^ i`. -/
theorem aeval_codewordToPoly {n : ℕ} (v : Fin n → L) (z : K) :
    aeval z (codewordToPoly v) = ∑ i : Fin n, algebraMap L K (v i) * z ^ (i : ℕ) := by
  cases n with
  | zero =>
    have hdeg : (codewordToPoly v).degree < (0 : WithBot ℕ) := degree_codewordToPoly_lt v
    have hv0 : codewordToPoly v = 0 := by
      by_contra hne
      have hnonneg : (0 : WithBot ℕ) ≤ (codewordToPoly v).degree := by
        rw [Polynomial.degree_eq_natDegree hne]
        exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
      exact not_lt_of_ge hnonneg hdeg
    simp [hv0]
  | succ m =>
    rw [Polynomial.aeval_eq_sum_range' (natDegree_codewordToPoly_lt v),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_codewordToPoly, Algebra.smul_def]

/-- Inner product of any word `v : Fin n → L` with `cyclicEvalMap n z φ c` equals
`φ (c * aeval z (codewordToPoly v))`. -/
theorem dotProduct_cyclicEvalMap_eq (n : ℕ) (z : K) (φ : K →ₗ[L] L) (v : Fin n → L) (c : K) :
    v ⬝ᵥ cyclicEvalMap n z φ c = φ (c * aeval z (codewordToPoly v)) := by
  calc
    v ⬝ᵥ cyclicEvalMap n z φ c
        = ∑ i : Fin n, v i • φ (c * z ^ (i : ℕ)) := by
          simp only [dotProduct, cyclicEvalMap_apply, smul_eq_mul]
    _ = ∑ i : Fin n, φ (v i • (c * z ^ (i : ℕ))) :=
          Finset.sum_congr rfl fun i _ ↦ (φ.map_smul (v i) _).symm
    _ = φ (∑ i : Fin n, c * (algebraMap L K (v i) * z ^ (i : ℕ))) := by
          rw [← map_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Algebra.smul_def]
          ring
    _ = φ (c * aeval z (codewordToPoly v)) := by
          rw [← Finset.mul_sum, aeval_codewordToPoly]

/-- Symmetric form of `dotProduct_cyclicEvalMap_eq`. -/
theorem cyclicEvalMap_dotProduct_eq (n : ℕ) (z : K) (φ : K →ₗ[L] L) (c : K) (v : Fin n → L) :
    cyclicEvalMap n z φ c ⬝ᵥ v = φ (c * aeval z (codewordToPoly v)) := by
  rw [dotProduct_comm, dotProduct_cyclicEvalMap_eq]

/-- If `h.degree < n` and `aeval z h = 0`, then `polyToCodeword n h` is orthogonal to every
codeword `cyclicEvalMap n z φ c`. -/
theorem polyToCodeword_dotProduct_cyclicEvalMap_eq_zero {n : ℕ} {z : K} {h : L[X]}
    (hh_deg : h.degree < (n : WithBot ℕ)) (hh_root : aeval z h = 0) (φ : K →ₗ[L] L) (c : K) :
    polyToCodeword n h ⬝ᵥ cyclicEvalMap n z φ c = 0 := by
  rw [dotProduct_cyclicEvalMap_eq, codewordToPoly_polyToCodeword_of_degree_lt hh_deg,
    hh_root, mul_zero, map_zero]

/-- Whenever `aeval z h = 0`, `cyclicCodeOfGenPoly n h` is contained in the Euclidean dual of
`cyclicEvalCode n z φ`. -/
theorem cyclicCodeOfGenPoly_le_euclideanDual_cyclicEvalCode {n : ℕ} {z : K} {h : L[X]}
    (hh_root : aeval z h = 0) (φ : K →ₗ[L] L) :
    cyclicCodeOfGenPoly n h ≤ Submodule.euclideanDual (cyclicEvalCode n z φ) := by
  intro v hv
  rw [Submodule.mem_euclideanDual]
  rintro _ ⟨c, rfl⟩
  rw [cyclicEvalMap_dotProduct_eq]
  obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hv
  rw [hq, aeval_mul, hh_root, zero_mul, mul_zero, map_zero]

end CyclicEvalOrthogonality

/-! ### Spanning, injectivity, dimension, Euclidean dual, and generator characterizations -/

section CyclicEvalField

variable {L K : Type*} [Field L] [Field K] [Algebra L K]

private lemma isIntegral_of_pow_eq_one {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1) :
    IsIntegral L z := by
  refine ⟨X ^ n - 1, monic_X_pow_sub_C 1 (NeZero.ne n), ?_⟩
  simp [hz]

private lemma minpoly_dvd_X_pow_sub_one {n : ℕ} {z : K} (hz : z ^ n = 1) :
    minpoly L z ∣ (X ^ n - 1 : L[X]) := by
  apply minpoly.dvd L z
  rw [map_sub, map_pow, aeval_X, map_one, hz, sub_self]

private lemma finiteDimensional_of_adjoin_eq_top {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1)
    (hK : IntermediateField.adjoin L ({z} : Set K) = ⊤) :
    FiniteDimensional L K := by
  have hint : IsIntegral L z := isIntegral_of_pow_eq_one hz
  have hfin : FiniteDimensional L (IntermediateField.adjoin L ({z} : Set K)) :=
    IntermediateField.adjoin.finiteDimensional hint
  rw [hK] at hfin
  exact Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv

/-- If `z ^ n = 1` (`n ≠ 0`) and `IntermediateField.adjoin L {z} = ⊤`, then for every nonzero
`c : K`, the powers `{c * z ^ i | i : Fin n}` span `K` over `L`. -/
theorem span_mul_pow_eq_top_of_ne_zero {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1)
    (hK : IntermediateField.adjoin L ({z} : Set K) = ⊤) {c : K} (hc : c ≠ 0) :
    Submodule.span L (Set.range fun i : Fin n ↦ c * z ^ (i : ℕ)) = ⊤ := by
  have hint : IsIntegral L z := isIntegral_of_pow_eq_one hz
  have hdn : (minpoly L z).natDegree ≤ n :=
    natDegree_le_of_dvd_X_pow_sub_one (minpoly_dvd_X_pow_sub_one hz)
  let pb := IntermediateField.adjoin.powerBasis hint
  rw [eq_top_iff]
  intro y _
  have hx_mem : c⁻¹ * y ∈ IntermediateField.adjoin L ({z} : Set K) := by
    rw [hK]; trivial
  let xsub : IntermediateField.adjoin L ({z} : Set K) := ⟨c⁻¹ * y, hx_mem⟩
  have hrepr : xsub ∈ Submodule.span L (Set.range pb.basis) := by
    rw [pb.basis.span_eq]; trivial
  have hy_span : (xsub : K) ∈ Submodule.span L (Set.range fun i : Fin n ↦ z ^ (i : ℕ)) := by
    refine Submodule.span_induction ?_
      (by rw [ZeroMemClass.coe_zero]; exact Submodule.zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [AddMemClass.coe_add]; exact Submodule.add_mem _ hu hv)
      (fun a u _ hu ↦ by rw [SetLike.val_smul]; exact Submodule.smul_mem _ a hu) hrepr
    rintro _ ⟨j, rfl⟩
    have hj_lt : (j : ℕ) < n := lt_of_lt_of_le j.isLt hdn
    rw [pb.basis_eq_pow j]
    exact Submodule.subset_span ⟨⟨(j : ℕ), hj_lt⟩, rfl⟩
  have hmul : y = c * (xsub : K) := by
    dsimp only [xsub]
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [hmul]
  refine Submodule.span_induction ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
    (fun u v _ _ hu hv ↦ by rw [mul_add]; exact Submodule.add_mem _ hu hv)
    (fun a u _ hu ↦ by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ a hu) hy_span
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨i, rfl⟩

/-- When `z ^ n = 1` (`n ≠ 0`), `IntermediateField.adjoin L {z} = ⊤`, and `φ ≠ 0`, an element `c`
lies in the kernel of `cyclicEvalMap n z φ` if and only if `c = 0`. -/
theorem cyclicEvalMap_eq_zero_iff {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1)
    (hK : IntermediateField.adjoin L ({z} : Set K) = ⊤) {φ : K →ₗ[L] L} (hφ : φ ≠ 0) (c : K) :
    cyclicEvalMap n z φ c = 0 ↔ c = 0 := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc ▸ map_zero (cyclicEvalMap n z φ)⟩
  by_contra hc0
  apply hφ
  ext x
  rw [LinearMap.zero_apply]
  have hx_top : x ∈ Submodule.span L (Set.range fun i : Fin n ↦ c * z ^ (i : ℕ)) := by
    rw [span_mul_pow_eq_top_of_ne_zero hz hK hc0]; trivial
  refine Submodule.span_induction ?_ (map_zero φ)
    (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
    (fun a _ _ hu ↦ by rw [map_smul, hu, smul_zero]) hx_top
  rintro _ ⟨i, rfl⟩
  exact congrFun hc i

/-- When `z ^ n = 1` (`n ≠ 0`), `IntermediateField.adjoin L {z} = ⊤`, and `φ ≠ 0`,
`cyclicEvalMap n z φ` is injective. -/
theorem cyclicEvalMap_injective {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1)
    (hK : IntermediateField.adjoin L ({z} : Set K) = ⊤) {φ : K →ₗ[L] L} (hφ : φ ≠ 0) :
    Function.Injective (cyclicEvalMap n z φ) :=
  (injective_iff_map_eq_zero (cyclicEvalMap n z φ)).mpr fun a ha ↦
    (cyclicEvalMap_eq_zero_iff hz hK hφ a).mp ha

/-- Canonical `L`-linear isomorphism `K ≃ₗ[L] cyclicEvalCode n z φ` induced by `cyclicEvalMap`
when `z ^ n = 1` (`n ≠ 0`), `IntermediateField.adjoin L {z} = ⊤`, and `φ ≠ 0`. -/
noncomputable def cyclicEvalEquiv {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1)
    (hK : IntermediateField.adjoin L ({z} : Set K) = ⊤) {φ : K →ₗ[L] L} (hφ : φ ≠ 0) :
    K ≃ₗ[L] cyclicEvalCode n z φ :=
  LinearEquiv.ofInjective (cyclicEvalMap n z φ) (cyclicEvalMap_injective hz hK hφ)

/-- Defining equation for `cyclicEvalEquiv`. -/
theorem cyclicEvalEquiv_def {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1)
    (hK : IntermediateField.adjoin L ({z} : Set K) = ⊤) {φ : K →ₗ[L] L} (hφ : φ ≠ 0) :
    cyclicEvalEquiv hz hK hφ =
      LinearEquiv.ofInjective (cyclicEvalMap n z φ) (cyclicEvalMap_injective hz hK hφ) := (rfl)

/-- Underlying word of `cyclicEvalEquiv hz hK hφ c` is `cyclicEvalMap n z φ c`. -/
@[simp, grind =]
theorem coe_cyclicEvalEquiv_apply {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1)
    (hK : IntermediateField.adjoin L ({z} : Set K) = ⊤) {φ : K →ₗ[L] L} (hφ : φ ≠ 0) (c : K) :
    (cyclicEvalEquiv hz hK hφ c : Fin n → L) = cyclicEvalMap n z φ c := (rfl)

/-- Applying `(cyclicEvalEquiv hz hK hφ).symm` to `cyclicEvalMap n z φ c` recovers `c`. -/
@[simp, grind =]
theorem cyclicEvalEquiv_symm_apply_cyclicEvalMap {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1)
    (hK : IntermediateField.adjoin L ({z} : Set K) = ⊤) {φ : K →ₗ[L] L} (hφ : φ ≠ 0) (c : K) :
    (cyclicEvalEquiv hz hK hφ).symm
      ⟨cyclicEvalMap n z φ c, cyclicEvalMap_mem_cyclicEvalCode n z φ c⟩ = c :=
  (cyclicEvalEquiv hz hK hφ).symm_apply_apply c

/-- When `z ^ n = 1` (`n ≠ 0`), `IntermediateField.adjoin L {z} = ⊤`, and `φ ≠ 0`, the dimension
of `cyclicEvalCode n z φ` equals `Module.finrank L K`. -/
theorem finrank_cyclicEvalCode_eq_finrank {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1)
    (hK : IntermediateField.adjoin L ({z} : Set K) = ⊤) {φ : K →ₗ[L] L} (hφ : φ ≠ 0) :
    Module.finrank L (cyclicEvalCode n z φ) = Module.finrank L K :=
  (cyclicEvalEquiv hz hK hφ).symm.finrank_eq

/-- For any field extension `K / L`, any `z : K`, and any nonzero `φ : K →ₗ[L] L`, the Euclidean
dual of `cyclicEvalCode n z φ` equals `cyclicCodeOfGenPoly n (minpoly L z)`. -/
theorem euclideanDual_cyclicEvalCode {n : ℕ} {z : K} {φ : K →ₗ[L] L} (hφ : φ ≠ 0) :
    Submodule.euclideanDual (cyclicEvalCode n z φ) = cyclicCodeOfGenPoly n (minpoly L z) := by
  refine le_antisymm ?_
    (cyclicCodeOfGenPoly_le_euclideanDual_cyclicEvalCode (minpoly.aeval L z) φ)
  intro v hv
  rw [Submodule.mem_euclideanDual] at hv
  rw [mem_cyclicCodeOfGenPoly]
  apply minpoly.dvd L z
  by_contra hw0
  have hex : ∃ c₀ : K, φ c₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hφ (LinearMap.ext hall)
  obtain ⟨c₀, hc₀⟩ := hex
  set w := aeval z (codewordToPoly v)
  have hdot := hv _ (cyclicEvalMap_mem_cyclicEvalCode n z φ (c₀ * w⁻¹))
  rw [cyclicEvalMap_dotProduct_eq, mul_assoc, inv_mul_cancel₀ hw0, mul_one] at hdot
  exact hc₀ hdot

/-- When `z ^ n = 1` (`n ≠ 0`) and `φ ≠ 0`, `cyclicEvalCode n z φ` equals the recursive code
`recursiveCode n (minpoly L z).reverse`. -/
theorem cyclicEvalCode_eq_recursiveCode_reverse {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1)
    {φ : K →ₗ[L] L} (hφ : φ ≠ 0) :
    cyclicEvalCode n z φ = recursiveCode n (minpoly L z).reverse := by
  rw [← Submodule.euclideanDual_euclideanDual (cyclicEvalCode n z φ),
    euclideanDual_cyclicEvalCode hφ,
    ← recursiveCode_reverse_eq_euclideanDual (minpoly_dvd_X_pow_sub_one hz)]

private lemma minpoly_reverse_dvd_X_pow_sub_one {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1) :
    (minpoly L z).reverse ∣ (X ^ n - 1 : L[X]) := by
  have hdvd : minpoly L z ∣ (X ^ n - 1 : L[X]) := minpoly_dvd_X_pow_sub_one hz
  exact reverse_dvd_X_pow_sub_one
    (EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_X_pow_sub_one hdvd) hdvd)

/-- When `z ^ n = 1` (`n ≠ 0`) and `φ ≠ 0`, `cyclicEvalCode n z φ` equals
`cyclicCodeOfGenPoly n ((X ^ n - 1) / (minpoly L z).reverse)`. -/
theorem cyclicEvalCode_eq_cyclicCodeOfGenPoly_div_reverse {n : ℕ} [NeZero n] {z : K}
    (hz : z ^ n = 1) {φ : K →ₗ[L] L} (hφ : φ ≠ 0) :
    cyclicEvalCode n z φ = cyclicCodeOfGenPoly n ((X ^ n - 1) / (minpoly L z).reverse) := by
  rw [cyclicEvalCode_eq_recursiveCode_reverse hz hφ,
    recursiveCode_eq_cyclicCodeOfGenPoly_div (minpoly_reverse_dvd_X_pow_sub_one hz)]

/-- When `z ^ n = 1` (`n ≠ 0`) and `φ ≠ 0`, `Module.finrank L (cyclicEvalCode n z φ)` equals
`(minpoly L z).natDegree`. -/
theorem finrank_cyclicEvalCode {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1)
    {φ : K →ₗ[L] L} (hφ : φ ≠ 0) :
    Module.finrank L (cyclicEvalCode n z φ) = (minpoly L z).natDegree := by
  rw [cyclicEvalCode_eq_recursiveCode_reverse hz hφ,
    finrank_recursiveCode (minpoly_reverse_dvd_X_pow_sub_one hz),
    natDegree_reverse_of_dvd_X_pow_sub_one (minpoly_dvd_X_pow_sub_one hz)]

/-! ### Irreducible polynomial characterizations -/

/-- When `z ^ n = 1` (`n ≠ 0`), `φ ≠ 0`, and `h ∈ L[X]` is monic and irreducible with
`aeval z h = 0`, `Module.finrank L (cyclicEvalCode n z φ) = h.natDegree`. -/
theorem finrank_cyclicEvalCode_of_irreducible {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1)
    {φ : K →ₗ[L] L} (hφ : φ ≠ 0) {h : L[X]} (hh_monic : h.Monic) (hh_irred : Irreducible h)
    (hh_root : aeval z h = 0) :
    Module.finrank L (cyclicEvalCode n z φ) = h.natDegree := by
  rw [minpoly.eq_of_irreducible_of_monic hh_irred hh_root hh_monic]
  exact finrank_cyclicEvalCode hz hφ

/-- When `φ ≠ 0` and `h ∈ L[X]` is monic and irreducible with `aeval z h = 0`, the Euclidean dual
of `cyclicEvalCode n z φ` equals `cyclicCodeOfGenPoly n h`. -/
theorem euclideanDual_cyclicEvalCode_of_irreducible {n : ℕ} {z : K} {φ : K →ₗ[L] L} (hφ : φ ≠ 0)
    {h : L[X]} (hh_monic : h.Monic) (hh_irred : Irreducible h) (hh_root : aeval z h = 0) :
    Submodule.euclideanDual (cyclicEvalCode n z φ) = cyclicCodeOfGenPoly n h := by
  rw [minpoly.eq_of_irreducible_of_monic hh_irred hh_root hh_monic]
  exact euclideanDual_cyclicEvalCode hφ

/-- When `z ^ n = 1` (`n ≠ 0`), `φ ≠ 0`, and `h ∈ L[X]` is monic and irreducible with
`aeval z h = 0`, the Euclidean dual of `cyclicEvalCode n z φ` has dimension `n - h.natDegree`. -/
theorem finrank_euclideanDual_cyclicEvalCode_of_irreducible {n : ℕ} [NeZero n] {z : K}
    (hz : z ^ n = 1) {φ : K →ₗ[L] L} (hφ : φ ≠ 0) {h : L[X]} (hh_monic : h.Monic)
    (hh_irred : Irreducible h) (hh_root : aeval z h = 0) :
    Module.finrank L (Submodule.euclideanDual (cyclicEvalCode n z φ)) = n - h.natDegree := by
  have heq : h = minpoly L z := minpoly.eq_of_irreducible_of_monic hh_irred hh_root hh_monic
  rw [euclideanDual_cyclicEvalCode_of_irreducible hφ hh_monic hh_irred hh_root, heq]
  exact finrank_cyclicCodeOfGenPoly (minpoly_dvd_X_pow_sub_one hz)

/-- When `z ^ n = 1` (`n ≠ 0`), `φ ≠ 0`, and `h ∈ L[X]` is monic and irreducible with
`aeval z h = 0`, `cyclicEvalCode n z φ = recursiveCode n h.reverse`. -/
theorem cyclicEvalCode_eq_recursiveCode_reverse_of_irreducible {n : ℕ} [NeZero n] {z : K}
    (hz : z ^ n = 1) {φ : K →ₗ[L] L} (hφ : φ ≠ 0) {h : L[X]} (hh_monic : h.Monic)
    (hh_irred : Irreducible h) (hh_root : aeval z h = 0) :
    cyclicEvalCode n z φ = recursiveCode n h.reverse := by
  rw [minpoly.eq_of_irreducible_of_monic hh_irred hh_root hh_monic]
  exact cyclicEvalCode_eq_recursiveCode_reverse hz hφ

/-- When `z ^ n = 1` (`n ≠ 0`), `φ ≠ 0`, and `h ∈ L[X]` is monic and irreducible with
`aeval z h = 0`, `cyclicEvalCode n z φ = cyclicCodeOfGenPoly n ((X ^ n - 1) / h.reverse)`. -/
theorem cyclicEvalCode_eq_cyclicCodeOfGenPoly_div_reverse_of_irreducible {n : ℕ} [NeZero n]
    {z : K} (hz : z ^ n = 1) {φ : K →ₗ[L] L} (hφ : φ ≠ 0) {h : L[X]} (hh_monic : h.Monic)
    (hh_irred : Irreducible h) (hh_root : aeval z h = 0) :
    cyclicEvalCode n z φ = cyclicCodeOfGenPoly n ((X ^ n - 1) / h.reverse) := by
  rw [minpoly.eq_of_irreducible_of_monic hh_irred hh_root hh_monic]
  exact cyclicEvalCode_eq_cyclicCodeOfGenPoly_div_reverse hz hφ

/-- When `z ^ n = 1` (`n ≠ 0`), `φ ≠ 0`, `h ∈ L[X]` is monic and irreducible with
`aeval z h = 0`, and `g * h.reverse = X ^ n - 1`, `cyclicEvalCode n z φ = cyclicCodeOfGenPoly n g`.
-/
theorem cyclicEvalCode_eq_cyclicCodeOfGenPoly_of_mul_reverse_eq {n : ℕ} [NeZero n] {z : K}
    (hz : z ^ n = 1) {φ : K →ₗ[L] L} (hφ : φ ≠ 0) {g h : L[X]} (hh_monic : h.Monic)
    (hh_irred : Irreducible h) (hh_root : aeval z h = 0) (hgh : g * h.reverse = X ^ n - 1) :
    cyclicEvalCode n z φ = cyclicCodeOfGenPoly n g := by
  rw [cyclicEvalCode_eq_recursiveCode_reverse_of_irreducible hz hφ hh_monic hh_irred hh_root]
  exact recursiveCode_eq_cyclicCodeOfGenPoly_of_mul_eq (by rw [mul_comm]; exact hgh)

/-- Unit-multiple variant of `cyclicEvalCode_eq_cyclicCodeOfGenPoly_of_mul_reverse_eq`: if
`g * h.reverse = C (u : L) * (X ^ n - 1)` for a unit `u : Lˣ`, then
`cyclicEvalCode n z φ = cyclicCodeOfGenPoly n g`. -/
theorem cyclicEvalCode_eq_cyclicCodeOfGenPoly_of_mul_reverse_eq_C_mul_unit {n : ℕ} [NeZero n]
    {z : K} (hz : z ^ n = 1) {φ : K →ₗ[L] L} (hφ : φ ≠ 0) {g h : L[X]} (u : Lˣ)
    (hh_monic : h.Monic) (hh_irred : Irreducible h) (hh_root : aeval z h = 0)
    (hgh : g * h.reverse = C (u : L) * (X ^ n - 1)) :
    cyclicEvalCode n z φ = cyclicCodeOfGenPoly n g := by
  have hmul : (C ((u⁻¹ : Lˣ) : L) * g) * h.reverse = X ^ n - 1 := by
    rw [mul_assoc, hgh, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  rw [cyclicEvalCode_eq_cyclicCodeOfGenPoly_of_mul_reverse_eq hz hφ hh_monic hh_irred hh_root hmul,
    cyclicCodeOfGenPoly_C_mul_unit]

/-- Negated-factorization variant of `cyclicEvalCode_eq_cyclicCodeOfGenPoly_of_mul_reverse_eq`: if
`g * h.reverse = -(X ^ n - 1)`, then `cyclicEvalCode n z φ = cyclicCodeOfGenPoly n g`. -/
theorem cyclicEvalCode_eq_cyclicCodeOfGenPoly_of_mul_reverse_eq_neg {n : ℕ} [NeZero n] {z : K}
    (hz : z ^ n = 1) {φ : K →ₗ[L] L} (hφ : φ ≠ 0) {g h : L[X]} (hh_monic : h.Monic)
    (hh_irred : Irreducible h) (hh_root : aeval z h = 0) (hgh : g * h.reverse = -(X ^ n - 1)) :
    cyclicEvalCode n z φ = cyclicCodeOfGenPoly n g := by
  have hneg : (-g) * h.reverse = X ^ n - 1 := by rw [neg_mul, hgh, neg_neg]
  rw [cyclicEvalCode_eq_cyclicCodeOfGenPoly_of_mul_reverse_eq hz hφ hh_monic hh_irred hh_root hneg,
    cyclicCodeOfGenPoly_neg]

/-- If `f * h = X ^ n - 1` for monic irreducible `h ∈ L[X]` with `aeval z h = 0`, `z ^ n = 1`
(`n ≠ 0`), and `φ ≠ 0`, then `cyclicEvalCode n z φ = cyclicCodeOfGenPoly n f.reverse`. -/
theorem cyclicEvalCode_eq_cyclicCodeOfGenPoly_reverse_of_mul_eq {n : ℕ} [NeZero n] {z : K}
    (hz : z ^ n = 1) {φ : K →ₗ[L] L} (hφ : φ ≠ 0) {f h : L[X]} (hh_monic : h.Monic)
    (hh_irred : Irreducible h) (hh_root : aeval z h = 0) (hfh : f * h = X ^ n - 1) :
    cyclicEvalCode n z φ = cyclicCodeOfGenPoly n f.reverse := by
  have hrev : f.reverse * h.reverse = -(X ^ n - 1) := by
    rw [← reverse_mul_of_domain, hfh, reverse_X_pow_sub_one]
  exact cyclicEvalCode_eq_cyclicCodeOfGenPoly_of_mul_reverse_eq_neg hz hφ hh_monic hh_irred
    hh_root hrev

/-! ### Separable trace specialization -/

/-- On a separable extension `K = L(z)` with `z ^ n = 1` (`n ≠ 0`), `cyclicEvalMap` specialized to
`Algebra.trace L K` is injective. -/
theorem cyclicEvalMap_trace_injective [Algebra.IsSeparable L K] {n : ℕ} [NeZero n] {z : K}
    (hz : z ^ n = 1) (hK : IntermediateField.adjoin L ({z} : Set K) = ⊤) :
    Function.Injective (cyclicEvalMap n z (Algebra.trace L K)) := by
  have : FiniteDimensional L K := finiteDimensional_of_adjoin_eq_top hz hK
  exact cyclicEvalMap_injective hz hK (Algebra.trace_ne_zero L K)

/-- On a finite separable extension `K / L`, if `z ^ n = 1` (`n ≠ 0`) and `h ∈ L[X]` is monic and
irreducible with `aeval z h = 0`, then the trace cyclic evaluation code has dimension `h.natDegree`.
-/
theorem finrank_cyclicEvalCode_trace_of_irreducible [FiniteDimensional L K]
    [Algebra.IsSeparable L K] {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1) {h : L[X]}
    (hh_monic : h.Monic) (hh_irred : Irreducible h) (hh_root : aeval z h = 0) :
    Module.finrank L (cyclicEvalCode n z (Algebra.trace L K)) = h.natDegree :=
  finrank_cyclicEvalCode_of_irreducible hz (Algebra.trace_ne_zero L K) hh_monic hh_irred hh_root

/-- On a finite separable extension `K / L`, if `h ∈ L[X]` is monic and irreducible with
`aeval z h = 0`, then the Euclidean dual of the trace cyclic evaluation code equals
`cyclicCodeOfGenPoly n h`. -/
theorem euclideanDual_cyclicEvalCode_trace_of_irreducible [FiniteDimensional L K]
    [Algebra.IsSeparable L K] {n : ℕ} {z : K} {h : L[X]} (hh_monic : h.Monic)
    (hh_irred : Irreducible h) (hh_root : aeval z h = 0) :
    Submodule.euclideanDual (cyclicEvalCode n z (Algebra.trace L K)) =
      cyclicCodeOfGenPoly n h :=
  euclideanDual_cyclicEvalCode_of_irreducible (Algebra.trace_ne_zero L K) hh_monic hh_irred hh_root

/-- On a finite separable extension `K / L`, if `z ^ n = 1` (`n ≠ 0`) and `h ∈ L[X]` is monic and
irreducible with `aeval z h = 0`, then the trace cyclic evaluation code equals
`recursiveCode n h.reverse`. -/
theorem cyclicEvalCode_trace_eq_recursiveCode_reverse_of_irreducible [FiniteDimensional L K]
    [Algebra.IsSeparable L K] {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1) {h : L[X]}
    (hh_monic : h.Monic) (hh_irred : Irreducible h) (hh_root : aeval z h = 0) :
    cyclicEvalCode n z (Algebra.trace L K) = recursiveCode n h.reverse :=
  cyclicEvalCode_eq_recursiveCode_reverse_of_irreducible hz (Algebra.trace_ne_zero L K)
    hh_monic hh_irred hh_root

/-- On a finite separable extension `K / L`, if `z ^ n = 1` (`n ≠ 0`) and `h ∈ L[X]` is monic and
irreducible with `aeval z h = 0`, then the trace cyclic evaluation code equals
`cyclicCodeOfGenPoly n ((X ^ n - 1) / h.reverse)`. -/
theorem cyclicEvalCode_trace_eq_cyclicCodeOfGenPoly_div_reverse_of_irreducible
    [FiniteDimensional L K] [Algebra.IsSeparable L K] {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1)
    {h : L[X]} (hh_monic : h.Monic) (hh_irred : Irreducible h) (hh_root : aeval z h = 0) :
    cyclicEvalCode n z (Algebra.trace L K) = cyclicCodeOfGenPoly n ((X ^ n - 1) / h.reverse) :=
  cyclicEvalCode_eq_cyclicCodeOfGenPoly_div_reverse_of_irreducible hz (Algebra.trace_ne_zero L K)
    hh_monic hh_irred hh_root

/-- On a finite separable extension `K / L`, if `z ^ n = 1` (`n ≠ 0`), `h ∈ L[X]` is monic and
irreducible with `aeval z h = 0`, and `g * h.reverse = X ^ n - 1`, then the trace cyclic
evaluation code equals `cyclicCodeOfGenPoly n g`. -/
theorem cyclicEvalCode_trace_eq_cyclicCodeOfGenPoly_of_mul_reverse_eq [FiniteDimensional L K]
    [Algebra.IsSeparable L K] {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1) {g h : L[X]}
    (hh_monic : h.Monic) (hh_irred : Irreducible h) (hh_root : aeval z h = 0)
    (hgh : g * h.reverse = X ^ n - 1) :
    cyclicEvalCode n z (Algebra.trace L K) = cyclicCodeOfGenPoly n g :=
  cyclicEvalCode_eq_cyclicCodeOfGenPoly_of_mul_reverse_eq hz (Algebra.trace_ne_zero L K)
    hh_monic hh_irred hh_root hgh

/-- Negated-factorization variant of
`cyclicEvalCode_trace_eq_cyclicCodeOfGenPoly_of_mul_reverse_eq`. -/
theorem cyclicEvalCode_trace_eq_cyclicCodeOfGenPoly_of_mul_reverse_eq_neg [FiniteDimensional L K]
    [Algebra.IsSeparable L K] {n : ℕ} [NeZero n] {z : K} (hz : z ^ n = 1) {g h : L[X]}
    (hh_monic : h.Monic) (hh_irred : Irreducible h) (hh_root : aeval z h = 0)
    (hgh : g * h.reverse = -(X ^ n - 1)) :
    cyclicEvalCode n z (Algebra.trace L K) = cyclicCodeOfGenPoly n g :=
  cyclicEvalCode_eq_cyclicCodeOfGenPoly_of_mul_reverse_eq_neg hz (Algebra.trace_ne_zero L K)
    hh_monic hh_irred hh_root hgh

end CyclicEvalField

/-! ### Concrete `[Nontrivial]` witnesses -/

section ConcreteWitnesses

/-- Concrete `[Nontrivial]` witness over `ℚ`: on `CyclotomicField 3 ℚ` with primitive cube root
of unity `ζ` and `φ = Algebra.trace ℚ (CyclotomicField 3 ℚ)`, the trace cyclic evaluation map at
length `3` is injective, its image code is cyclic of dimension `2`, equals
`cyclicCodeOfGenPoly 3 (X - 1)`, and has Euclidean dual `cyclicCodeOfGenPoly 3 (X ^ 2 + X + 1)`. -/
theorem exists_cyclicEvalCode_cyclotomic_three :
    ∃ ζ : CyclotomicField 3 ℚ,
      ζ ^ 3 = 1 ∧
      Function.Injective (cyclicEvalMap 3 ζ (Algebra.trace ℚ (CyclotomicField 3 ℚ))) ∧
      IsCyclicCode (cyclicEvalCode 3 ζ (Algebra.trace ℚ (CyclotomicField 3 ℚ))) ∧
      Module.finrank ℚ (cyclicEvalCode 3 ζ (Algebra.trace ℚ (CyclotomicField 3 ℚ))) = 2 ∧
      cyclicEvalCode 3 ζ (Algebra.trace ℚ (CyclotomicField 3 ℚ)) =
        cyclicCodeOfGenPoly 3 (X - 1) ∧
      Submodule.euclideanDual (cyclicEvalCode 3 ζ (Algebra.trace ℚ (CyclotomicField 3 ℚ))) =
        cyclicCodeOfGenPoly 3 (X ^ 2 + X + 1) := by
  have hcyc : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  obtain ⟨ζ, hζ⟩ := hcyc.exists_isPrimitiveRoot (Set.mem_singleton 3) (by decide)
  have hpow : ζ ^ 3 = 1 := hζ.pow_eq_one
  have hadj_alg : Algebra.adjoin ℚ ({ζ} : Set (CyclotomicField 3 ℚ)) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hadj : IntermediateField.adjoin ℚ ({ζ} : Set (CyclotomicField 3 ℚ)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hle : Algebra.adjoin ℚ ({ζ} : Set (CyclotomicField 3 ℚ)) ≤
        (IntermediateField.adjoin ℚ ({ζ} : Set (CyclotomicField 3 ℚ))).toSubalgebra :=
      Algebra.adjoin_le (IntermediateField.subset_adjoin ℚ ({ζ} : Set (CyclotomicField 3 ℚ)))
    exact hle (hadj_alg ▸ Algebra.mem_top)
  have hpoly : cyclotomic 3 ℚ = (X ^ 2 + X + 1 : ℚ[X]) := cyclotomic_three ℚ
  have hh_monic : (X ^ 2 + X + 1 : ℚ[X]).Monic := hpoly ▸ cyclotomic.monic 3 ℚ
  have hh_irred : Irreducible (X ^ 2 + X + 1 : ℚ[X]) :=
    hpoly ▸ cyclotomic.irreducible_rat (by decide)
  have hh_root : aeval ζ (X ^ 2 + X + 1 : ℚ[X]) = 0 := by
    have hroot : (cyclotomic 3 (CyclotomicField 3 ℚ)).IsRoot ζ :=
      hζ.isRoot_cyclotomic (by decide)
    rw [← hpoly, aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact hroot
  have hh_deg : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by
    rw [← hpoly, Polynomial.natDegree_cyclotomic]
    decide
  have hfac : (X - 1 : ℚ[X]) * (X ^ 2 + X + 1) = X ^ 3 - 1 := by ring
  have hrev : (X - 1 : ℚ[X]).reverse = -(X - 1) := by
    simpa only [pow_one] using reverse_X_pow_sub_one (R := ℚ) 1
  have : FiniteDimensional ℚ (CyclotomicField 3 ℚ) :=
    finiteDimensional_of_adjoin_eq_top hpow hadj
  refine ⟨ζ, hpow, cyclicEvalMap_trace_injective hpow hadj,
    isCyclicCode_cyclicEvalCode hpow _, ?_, ?_,
    euclideanDual_cyclicEvalCode_trace_of_irreducible hh_monic hh_irred hh_root⟩
  · rw [finrank_cyclicEvalCode_trace_of_irreducible hpow hh_monic hh_irred hh_root, hh_deg]
  · rw [cyclicEvalCode_eq_cyclicCodeOfGenPoly_reverse_of_mul_eq hpow
      (Algebra.trace_ne_zero ℚ (CyclotomicField 3 ℚ)) hh_monic hh_irred hh_root hfac,
      hrev, cyclicCodeOfGenPoly_neg]

/-- Sharpness witness: dropping `φ ≠ 0` breaks injectivity of `cyclicEvalMap` even over the
nontrivial field `ℚ` with `z = 1` (`z ^ 3 = 1`). -/
theorem not_injective_cyclicEvalMap_zero_rat :
    ¬ Function.Injective (cyclicEvalMap 3 (1 : ℚ) (0 : ℚ →ₗ[ℚ] ℚ)) := by
  intro hinj
  have h01 : cyclicEvalMap 3 (1 : ℚ) (0 : ℚ →ₗ[ℚ] ℚ) 0 =
      cyclicEvalMap 3 (1 : ℚ) (0 : ℚ →ₗ[ℚ] ℚ) 1 := by
    simp
  exact zero_ne_one (hinj h01)

end ConcreteWitnesses

end TauCeti
