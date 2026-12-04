module

public import PaperLib.InformationTheory.Coding.DelsarteGoethals.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Trace.Basic
import TauCeti.InformationTheory.Hamming

/-!
# Binary Delsarte–Goethals and Kerdock Codes: Minimum Distance

This module establishes the pairwise Hamming distance spectrum, exact minimum Hamming distance
$d_{\mathrm{H}}(\mathcal{DG}(m, s)) = 2^{m-1} - 2^{m/2 - 1 + s}$ (and the $s = 0$ Kerdock
specialization $2^{m-1} - 2^{m/2 - 1}$), and concrete parameter witnesses for the binary
Delsarte–Goethals codes constructed in `PaperLib.InformationTheory.Coding.DelsarteGoethals.Basic`
under standard Lean axioms:

1. **Character-sum squaring and pairwise distance bounds**:
   `InformationTheory.hammingDist_mem_Icc_of_mem_delsarteGoethalsCode`,
   `InformationTheory.le_hammingDist_of_mem_delsarteGoethalsCode`, and
   `InformationTheory.le_hammingMinDist_delsarteGoethalsCode` prove that every pair of distinct,
   non-complementary codewords lies at distance within
   $[2^{m-1} - 2^{m/2 - 1 + s}, 2^{m-1} + 2^{m/2 - 1 + s}]$.
2. **Isotropic annihilator realization and exact minimum distance**:
   Constructing an $(s - 1)$-dimensional isotropic subspace for the skew-Frobenius pairing and
   inverting its annihilator via linearized polynomials yields a difference bilinear form whose
   radical has cardinality $2^{2s}$, establishing
   `InformationTheory.hammingMinDist_delsarteGoethalsCode` and
   `InformationTheory.hammingMinDist_kerdockCode`.
3. **Concrete parameter witnesses**: $(16, 256, 6)$ for $\mathcal{K}(4)$, $(16, 2048, 4)$ for
   $\mathcal{DG}(4, 1)$, and $(64, 2^{17}, 24)$ for $\mathcal{DG}(6, 1)$.

## Main declarations

* `InformationTheory.hammingDist_mem_Icc_of_mem_delsarteGoethalsCode`,
  `InformationTheory.le_hammingDist_of_mem_delsarteGoethalsCode`,
  `InformationTheory.le_hammingMinDist_delsarteGoethalsCode`,
  `InformationTheory.hammingMinDist_delsarteGoethalsCode`,
  `InformationTheory.hammingMinDist_kerdockCode`.
* `InformationTheory.parameters_kerdockCode_four`,
  `InformationTheory.parameters_delsarteGoethalsCode_four_one`,
  `InformationTheory.parameters_delsarteGoethalsCode_six_one`.
-/

public section

open Finset Function Polynomial

namespace InformationTheory

open scoped InformationTheory

/-! ### Characteristic-Two Field Trace and Character-Sum Helpers -/

private lemma zmod2_cases (r : ZMod 2) : r = 0 ∨ r = 1 := by
  rcases r with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hn)))

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

private lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> decide

private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  revert h
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> decide

private lemma gf_add_self {n : ℕ} (x : GaloisField 2 n) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

private lemma gf_eq_of_add_eq_zero {n : ℕ} {x y : GaloisField 2 n} (h : x + y = 0) : x = y := by
  simpa [add_assoc, gf_add_self] using congrArg (· + y) h

private lemma gf_add_pow_two_pow {n : ℕ} (x y : GaloisField 2 n) (k : ℕ) :
    (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) :=
  add_pow_char_pow x y 2 k

private lemma gf_add_sq {n : ℕ} (x y : GaloisField 2 n) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  simpa only [pow_one] using gf_add_pow_two_pow x y 1

private lemma gf_sum_pow_two_pow {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → GaloisField 2 n) (k : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ k) = ∑ i ∈ s, (f i) ^ (2 ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow (by positivity)]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gf_add_pow_two_pow, ih]

private lemma gf_sum_sq {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → GaloisField 2 n) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  simpa only [pow_one] using gf_sum_pow_two_pow s f 1

private lemma pow_two_pow_pow_two_pow {R : Type*} [Monoid R] (x : R) (u v : ℕ) :
    (x ^ (2 ^ u)) ^ (2 ^ v) = x ^ (2 ^ (u + v)) := by
  rw [← pow_mul, ← pow_add]

private lemma poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

private lemma poly_eval_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]

private lemma disjoint_span_singleton_zmod2 {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {Y : Submodule (ZMod 2) V} {v : V} (hv : v ∉ Y) :
    Disjoint Y (ZMod 2 ∙ v) := by
  rw [Submodule.disjoint_def]
  intro x hxY hxv
  rcases Submodule.mem_span_singleton.mp hxv with ⟨c, rfl⟩
  rcases zmod2_cases c with rfl | rfl
  · simp
  · rw [one_smul] at hxY; exact absurd hxY hv

private lemma pow_two_pow_card {n : ℕ} (hn : n ≠ 0) (x : GaloisField 2 n) :
    x ^ (2 ^ n) = x := by
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 n hn]
  rw [← hcard]
  exact FiniteField.pow_card x

private lemma pow_two_pow_add_card {n : ℕ} (hn : n ≠ 0) (x : GaloisField 2 n) (k : ℕ) :
    x ^ (2 ^ (n + k)) = x ^ (2 ^ k) := by
  rw [pow_add, pow_mul, pow_two_pow_card hn]

private lemma algebraMap_trace_eq_sum_pow {n : ℕ} (hn : n ≠ 0) (x : GaloisField 2 n) :
    algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) x) =
      ∑ i ∈ Finset.range n, x ^ (2 ^ i) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) (GaloisField 2 n) x,
    GaloisField.finrank 2 hn, Nat.card_zmod]

private lemma trace_sq {n : ℕ} (hn : n ≠ 0) (x : GaloisField 2 n) :
    Algebra.trace (ZMod 2) (GaloisField 2 n) (x ^ 2) =
      Algebra.trace (ZMod 2) (GaloisField 2 n) x := by
  apply (algebraMap (ZMod 2) (GaloisField 2 n)).injective
  rw [algebraMap_trace_eq_sum_pow hn, algebraMap_trace_eq_sum_pow hn]
  have hpow : ∑ i ∈ Finset.range n, (x ^ 2) ^ (2 ^ i) =
      ∑ i ∈ Finset.range n, x ^ (2 ^ (i + 1)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, ← pow_succ']
  rw [hpow]
  have h1 := Finset.sum_range_succ' (fun i ↦ x ^ (2 ^ i)) n
  have h2 := Finset.sum_range_succ (fun i ↦ x ^ (2 ^ i)) n
  rw [pow_zero, pow_one] at h1
  rw [pow_two_pow_card hn] at h2
  exact add_right_cancel (h1.symm.trans h2)

private lemma trace_pow_two_pow {n : ℕ} (hn : n ≠ 0) (x : GaloisField 2 n) (k : ℕ) :
    Algebra.trace (ZMod 2) (GaloisField 2 n) (x ^ (2 ^ k)) =
      Algebra.trace (ZMod 2) (GaloisField 2 n) x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, trace_sq hn, ih]

private lemma trace_one_of_odd {n : ℕ} (hn_odd : Odd n) :
    Algebra.trace (ZMod 2) (GaloisField 2 n) 1 = 1 := by
  obtain ⟨k, rfl⟩ := hn_odd
  have hn : 2 * k + 1 ≠ 0 := by omega
  apply (algebraMap (ZMod 2) (GaloisField 2 (2 * k + 1))).injective
  rw [algebraMap_trace_eq_sum_pow hn, map_one]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [CharTwo.two_eq_zero (R := GaloisField 2 (2 * k + 1)), zero_mul, zero_add]

private lemma eq_zero_of_forall_trace_mul_eq_zero {n : ℕ} (hn : n ≠ 0) {u : GaloisField 2 n}
    (h : ∀ x : GaloisField 2 n, Algebra.trace (ZMod 2) (GaloisField 2 n) (u * x) = 0) :
    u = 0 := by
  classical
  by_contra hu
  let K := GaloisField 2 n
  have htr0 : ∀ y : K, Algebra.trace (ZMod 2) K y = 0 := fun y ↦ by
    have := h (u⁻¹ * y)
    rwa [← mul_assoc, mul_inv_cancel₀ hu, one_mul] at this
  let P : K[X] := ∑ i ∈ Finset.range n, (Polynomial.X : K[X]) ^ (2 ^ i)
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun Q : K[X] ↦ Q.coeff 1) h0
    simp only [P, poly_coeff_sum, coeff_X_pow, coeff_zero] at hc
    rw [Finset.sum_eq_single 0] at hc
    · simp at hc
    · intro i _ hi0
      exact ite_eq_right_iff.mpr fun heq ↦ absurd (by
        have := Nat.pow_right_injective (by omega : 1 < 2) (heq.symm.trans (pow_zero 2).symm)
        omega) hi0
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn)) hmem
  have hP_deg : P.natDegree ≤ 2 ^ (n - 1) := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.pow_le_pow_right (by omega) (by simp only [Finset.mem_range] at hi; omega)
  have hsub : (Finset.univ : Finset K) ⊆ P.roots.toFinset := fun y _ ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, poly_eval_sum, eval_pow, eval_X]
    rw [← algebraMap_trace_eq_sum_pow hn y, htr0 y, map_zero]
  have hcard_le : Fintype.card K ≤ 2 ^ (n - 1) :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg))
  have hcard : Fintype.card K = 2 ^ n :=
    (Fintype.card_eq_nat_card).trans (GaloisField.card 2 n hn)
  rw [hcard] at hcard_le
  exact absurd hcard_le (not_le_of_gt (Nat.pow_lt_pow_right (by omega) (by omega)))

private lemma exists_trace_mul_eq {n : ℕ} (hn : n ≠ 0)
    (f : GaloisField 2 n →ₗ[ZMod 2] ZMod 2) :
    ∃ a : GaloisField 2 n, ∀ x : GaloisField 2 n,
      Algebra.trace (ZMod 2) (GaloisField 2 n) (a * x) = f x := by
  let Φ : GaloisField 2 n →ₗ[ZMod 2] Module.Dual (ZMod 2) (GaloisField 2 n) :=
    { toFun := fun u ↦
        { toFun := fun x ↦ Algebra.trace (ZMod 2) (GaloisField 2 n) (u * x)
          map_add' := fun x₁ x₂ ↦ by simp [mul_add, map_add]
          map_smul' := fun r x ↦ by rcases zmod2_cases r with rfl | rfl <;> simp }
      map_add' := fun u₁ u₂ ↦ by ext x; simp [add_mul, map_add]
      map_smul' := fun r u ↦ by ext x; rcases zmod2_cases r with rfl | rfl <;> simp }
  have hinj : Function.Injective Φ := fun u₁ u₂ h ↦ sub_eq_zero.mp <|
    eq_zero_of_forall_trace_mul_eq_zero hn fun x ↦ by
      have hx := LinearMap.congr_fun h x
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at hx
      simpa [sub_mul] using sub_eq_zero.mpr hx
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hinj
  obtain ⟨a, ha⟩ := hsurj f
  exact ⟨a, fun x ↦ LinearMap.congr_fun ha x⟩

private def traceAnnihilator (n : ℕ) (Z : Submodule (ZMod 2) (GaloisField 2 n)) :
    Submodule (ZMod 2) (GaloisField 2 n) where
  carrier := {x : GaloisField 2 n | ∀ z ∈ Z,
    Algebra.trace (ZMod 2) (GaloisField 2 n) (x * z) = 0}
  add_mem' hx hy z hz := by rw [add_mul, map_add, hx z hz, hy z hz, add_zero]
  zero_mem' z _ := by simp
  smul_mem' r x hx z hz := by
    rcases zmod2_cases r with rfl | rfl
    · simp
    · simpa using hx z hz

private lemma finrank_traceAnnihilator_add_finrank {n : ℕ} (hn : n ≠ 0)
    (Z : Submodule (ZMod 2) (GaloisField 2 n)) :
    Module.finrank (ZMod 2) (traceAnnihilator n Z) + Module.finrank (ZMod 2) Z = n := by
  let Ψ : GaloisField 2 n →ₗ[ZMod 2] Module.Dual (ZMod 2) Z :=
    { toFun := fun x ↦
        { toFun := fun z ↦ Algebra.trace (ZMod 2) (GaloisField 2 n) (x * z.1)
          map_add' := fun z₁ z₂ ↦ by simp [mul_add, map_add]
          map_smul' := fun r z ↦ by rcases zmod2_cases r with rfl | rfl <;> simp }
      map_add' := fun x₁ x₂ ↦ by ext z; simp [add_mul, map_add]
      map_smul' := fun r x ↦ by
        ext z; rcases zmod2_cases r with rfl | rfl <;> simp }
  have hsurj : Function.Surjective Ψ := fun φ ↦ by
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl Z
    let eCompl := Submodule.prodEquivOfIsCompl Z W hW
    let φ_ext : GaloisField 2 n →ₗ[ZMod 2] ZMod 2 :=
      (φ.comp (LinearMap.fst (ZMod 2) Z W)).comp eCompl.symm.toLinearMap
    obtain ⟨a, ha⟩ := exists_trace_mul_eq hn φ_ext
    refine ⟨a, LinearMap.ext fun z ↦ (ha z.1).trans ?_⟩
    have he : eCompl (z, 0) = z.1 := by simp [eCompl]
    have hsymm_z : eCompl.symm z.1 = (z, 0) := eCompl.symm_apply_eq.mpr he.symm
    simp [φ_ext, hsymm_z]
  have hker : LinearMap.ker Ψ = traceAnnihilator n Z := by
    ext x
    simp [Ψ, traceAnnihilator, LinearMap.mem_ker, LinearMap.ext_iff]
  have hfr := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq,
    GaloisField.finrank 2 hn, hker] at hfr
  omega

private def zmod2Sign (x : ZMod 2) : ℤ :=
  if x = 0 then 1 else -1

private lemma zmod2Sign_add (x y : ZMod 2) :
    zmod2Sign (x + y) = zmod2Sign x * zmod2Sign y := by
  fin_cases x <;> fin_cases y <;> decide

private lemma sum_zmod2Sign_eq_card_sub_two_mul_hammingNorm {ι : Type*} [Fintype ι]
    (f : ι → ZMod 2) :
    (∑ i : ι, zmod2Sign (f i)) = (Fintype.card ι : ℤ) - 2 * (hammingNorm f : ℤ) := by
  classical
  have hpt : ∀ x : ZMod 2, zmod2Sign x = 1 - 2 * (if x ≠ 0 then (1 : ℤ) else 0) := fun x ↦ by
    fin_cases x <;> decide
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, Finset.sum_boole, hammingNorm]

private lemma sum_zmod2Sign_linearMap_eq_zero {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] {φ : W →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) :
    (∑ w : W, zmod2Sign (φ w)) = 0 := by
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : W, φ w₀ ≠ 0 := by
    by_contra! h
    exact hφ (LinearMap.ext h)
  have hsign₀ : zmod2Sign (φ w₀) = -1 := by
    rcases zmod2_cases (φ w₀) with h0 | h1
    · exact absurd h0 hw₀
    · rw [h1]; rfl
  have hshift : (∑ w : W, zmod2Sign (φ w)) = -(∑ w : W, zmod2Sign (φ w)) := by
    calc
      (∑ w : W, zmod2Sign (φ w)) = ∑ w : W, zmod2Sign (φ (w + w₀)) :=
        (Fintype.sum_equiv (Equiv.addRight w₀) _ _ fun _ ↦ rfl).symm
      _ = ∑ w : W, zmod2Sign (φ w) * (-1) :=
        Finset.sum_congr rfl fun w _ ↦ by rw [map_add, zmod2Sign_add, hsign₀]
      _ = -(∑ w : W, zmod2Sign (φ w)) := by rw [← Finset.sum_mul, mul_neg_one]
  omega

private lemma isAlt_of_polarization {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {f : V → ZMod 2} {B : LinearMap.BilinForm (ZMod 2) V}
    (hpol : ∀ v w : V, f (v + w) + f v + f w + f 0 = B v w) :
    B.IsAlt := by
  intro v
  have hv2 : v + v = 0 := by
    calc
      v + v = (1 : ZMod 2) • v + (1 : ZMod 2) • v := by simp
      _ = ((1 : ZMod 2) + 1) • v := (add_smul 1 1 v).symm
      _ = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  have h := hpol v v
  rw [hv2] at h
  calc
    B v v = f 0 + f v + f v + f 0 := h.symm
    _ = (f 0 + f 0) + (f v + f v) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

private lemma sq_sum_zmod2Sign_filter_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {f : V → ZMod 2} {B : LinearMap.BilinForm (ZMod 2) V}
    (hpol : ∀ v w : V, f (v + w) + f v + f w + f 0 = B v w)
    [DecidablePred (· ∈ LinearMap.ker B)] :
    (∑ v : V, zmod2Sign (f v)) ^ 2 =
      (Fintype.card V : ℤ) * ∑ h ∈ (Finset.univ : Finset V).filter (· ∈ LinearMap.ker B),
        zmod2Sign (f h + f 0) := by
  classical
  have hAlt : B.IsAlt := isAlt_of_polarization hpol
  have hsymm : ∀ u h : V, B u h = B h u := fun u h ↦ by
    have := hAlt (u + h)
    simp only [map_add, LinearMap.add_apply, hAlt u, hAlt h, zero_add, add_zero] at this
    exact (zmod2_eq_of_add_eq_zero this).symm
  rw [sq, Finset.sum_mul_sum]
  have hstep1 : (∑ u : V, ∑ v : V, zmod2Sign (f u) * zmod2Sign (f v)) =
      ∑ u : V, ∑ h : V, zmod2Sign (f (u + h) + f u) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Fintype.sum_equiv (Equiv.addLeft u) (fun h ↦ zmod2Sign (f (u + h) + f u))
      (fun v ↦ zmod2Sign (f u) * zmod2Sign (f v))]
    intro h
    change zmod2Sign (f (u + h) + f u) = zmod2Sign (f u) * zmod2Sign (f (u + h))
    rw [zmod2Sign_add, mul_comm]
  rw [hstep1, Finset.sum_comm]
  have hstep2 : ∀ h : V, (∑ u : V, zmod2Sign (f (u + h) + f u)) =
      zmod2Sign (f h + f 0) * (if h ∈ LinearMap.ker B then (Fintype.card V : ℤ) else 0) := by
    intro h
    have hfuh : ∀ u : V, f (u + h) + f u = (f h + f 0) + B h u := fun u ↦ by
      calc
        f (u + h) + f u =
            (f (u + h) + f u) + (f h + f h) + (f 0 + f 0) := by
          rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
        _ = (f h + f 0) + (f (u + h) + f u + f h + f 0) := by ring
        _ = (f h + f 0) + B h u := by rw [hpol u h, hsymm u h]
    simp_rw [hfuh, zmod2Sign_add, ← Finset.mul_sum]
    congr 1
    by_cases hh : h ∈ LinearMap.ker B
    · rw [ite_eq_left hh, LinearMap.mem_ker.mp hh]
      simp [zmod2Sign]
    · rw [ite_eq_right hh]
      exact sum_zmod2Sign_linearMap_eq_zero (mt LinearMap.mem_ker.mpr hh)
  have hstep2' : (∑ x : V, ∑ y : V, zmod2Sign (f (y + x) + f y)) =
      ∑ x : V, zmod2Sign (f x + f 0) *
        (if x ∈ LinearMap.ker B then (Fintype.card V : ℤ) else 0) :=
    Finset.sum_congr rfl fun x _ ↦ hstep2 x
  rw [hstep2']
  simp_rw [mul_ite, mul_zero, ← Finset.sum_filter, mul_comm _ (Fintype.card V : ℤ),
    ← Finset.mul_sum]

private lemma sq_sum_zmod2Sign_eq_of_ker {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {f : V → ZMod 2} {B : LinearMap.BilinForm (ZMod 2) V}
    (hpol : ∀ v w : V, f (v + w) + f v + f w + f 0 = B v w)
    (hker : ∀ h ∈ LinearMap.ker B, f h = f 0) :
    (∑ v : V, zmod2Sign (f v)) ^ 2 =
      (Fintype.card V : ℤ) * (Nat.card (LinearMap.ker B) : ℤ) := by
  classical
  rw [sq_sum_zmod2Sign_filter_eq hpol]
  congr 1
  have hones : (∑ h ∈ (Finset.univ : Finset V).filter (· ∈ LinearMap.ker B),
      zmod2Sign (f h + f 0)) =
      (((Finset.univ : Finset V).filter (· ∈ LinearMap.ker B)).card : ℤ) := by
    trans (∑ _h ∈ (Finset.univ : Finset V).filter (· ∈ LinearMap.ker B), (1 : ℤ))
    · refine Finset.sum_congr rfl fun h hh ↦ ?_
      rw [hker h (Finset.mem_filter.mp hh).2, zmod2_add_self]
      rfl
    · simp
  rw [hones]
  let _ : Fintype (LinearMap.ker B) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma sq_sum_zmod2Sign_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {f : V → ZMod 2} {B : LinearMap.BilinForm (ZMod 2) V}
    (hpol : ∀ v w : V, f (v + w) + f v + f w + f 0 = B v w) :
    (∑ v : V, zmod2Sign (f v)) ^ 2 ≤
      (Fintype.card V : ℤ) * (Nat.card (LinearMap.ker B) : ℤ) := by
  classical
  by_cases hcond : ∀ h ∈ LinearMap.ker B, f h = f 0
  · exact (sq_sum_zmod2Sign_eq_of_ker hpol hcond).le
  · rw [sq_sum_zmod2Sign_filter_eq hpol]
    let _ : Fintype (LinearMap.ker B) := Fintype.ofFinite _
    let ψ : LinearMap.ker B →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun h ↦ f h.1 + f 0
        map_add' := fun h₁ h₂ ↦ by
          have hp := hpol h₁.1 h₂.1
          have hB0 : B h₁.1 h₂.1 = 0 := LinearMap.congr_fun h₁.2 h₂.1
          rw [hB0] at hp
          have hsum : (f (h₁.1 + h₂.1) + f 0) + ((f h₁.1 + f 0) + (f h₂.1 + f 0)) =
              f (h₁.1 + h₂.1) + f h₁.1 + f h₂.1 + f 0 := by
            calc
              (f (h₁.1 + h₂.1) + f 0) + ((f h₁.1 + f 0) + (f h₂.1 + f 0)) =
                  (f (h₁.1 + h₂.1) + f h₁.1 + f h₂.1 + f 0) + (f 0 + f 0) := by ring
              _ = f (h₁.1 + h₂.1) + f h₁.1 + f h₂.1 + f 0 := by rw [zmod2_add_self, add_zero]
          rw [hp] at hsum
          exact zmod2_eq_of_add_eq_zero hsum
        map_smul' := fun c h ↦ by
          rcases zmod2_cases c with rfl | rfl
          · simp [zmod2_add_self]
          · simp }
    have hψ_ne : ψ ≠ 0 := fun hψ0 ↦ hcond fun h hh ↦
      zmod2_eq_of_add_eq_zero (LinearMap.congr_fun hψ0 ⟨h, hh⟩)
    have hsub : (∑ h ∈ (Finset.univ : Finset V).filter (· ∈ LinearMap.ker B),
        zmod2Sign (f h + f 0)) = ∑ h : LinearMap.ker B, zmod2Sign (ψ h) := by
      refine (Finset.sum_bij (fun h hh ↦ (⟨h, (Finset.mem_filter.mp hh).2⟩ : LinearMap.ker B))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨h, hh⟩ _ ↦ ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩, rfl⟩)
        fun _ _ ↦ rfl)
    rw [hsub, sum_zmod2Sign_linearMap_eq_zero hψ_ne, mul_zero]
    positivity

/-! ### Pairwise Distance Bounds and Exact Minimum Distance -/

/-- Every pair of distinct codewords $w_1, w_2 \in \mathcal{DG}(m, s)$ ($m \ge 4$ even,
$s \le m / 2 - 1$) satisfies either $w_1 + w_2 = 1$ (Hamming distance $2^m$) or
$2^{m-1} - 2^{m/2 - 1 + s} \le d_{\mathrm{H}}(w_1, w_2) \le 2^{m-1} + 2^{m/2 - 1 + s}$. -/
theorem hammingDist_mem_Icc_of_mem_delsarteGoethalsCode {m s : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hs : s ≤ m / 2 - 1) {w₁ w₂ : GaloisField 2 (m - 1) × ZMod 2 → ZMod 2}
    (hw₁ : w₁ ∈ delsarteGoethalsCode m s) (hw₂ : w₂ ∈ delsarteGoethalsCode m s)
    (hne : w₁ ≠ w₂) (hcomp : w₁ + w₂ ≠ 1) :
    hammingDist w₁ w₂ ∈
      Set.Icc (2 ^ (m - 1) - 2 ^ (m / 2 - 1 + s)) (2 ^ (m - 1) + 2 ^ (m / 2 - 1 + s)) := by
  classical
  rcases mem_delsarteGoethalsCode_iff.mp hw₁ with ⟨u₁, c₁, a₁, d₁, b₁, rfl⟩
  rcases mem_delsarteGoethalsCode_iff.mp hw₂ with ⟨u₂, c₂, a₂, d₂, b₂, rfl⟩
  let V := GaloisField 2 (m - 1) × ZMod 2
  let f := delsarteGoethalsCodeword m s u₁ c₁ a₁ d₁ b₁ +
    delsarteGoethalsCodeword m s u₂ c₂ a₂ d₂ b₂
  have hcardV : Fintype.card V = 2 ^ m :=
    (Fintype.card_eq_nat_card).trans (natCard_delsarteGoethalsCoord (by omega))
  have hdist_norm : hammingDist (delsarteGoethalsCodeword m s u₁ c₁ a₁ d₁ b₁)
      (delsarteGoethalsCodeword m s u₂ c₂ a₂ d₂ b₂) = hammingNorm f := by
    rw [TauCeti.hammingDist_eq_hammingNorm_sub]
    congr 1; ext p
    simp only [f, Pi.sub_apply, Pi.add_apply, zmod2_sub_eq_add]
  rw [hdist_norm]
  have hsum_rel := sum_zmod2Sign_eq_card_sub_two_mul_hammingNorm f
  rw [hcardV] at hsum_rel
  obtain ⟨t, ht_eq⟩ := hm
  have ht : 2 ≤ t := by omega
  have hdiv : m / 2 = t := by omega
  rw [hdiv]
  have hpow1 : (2 ^ m : ℤ) = 2 * (2 ^ (m - 1) : ℤ) := by
    rw [← pow_succ']; congr 1; omega
  by_cases huc : u₁ + u₂ ≠ 0 ∨ c₁ + c₂ ≠ 0
  · let B := delsarteGoethalsDiffBilinForm m s u₁ u₂ (c₁ + c₂)
    have hsq_le : (∑ v : V, zmod2Sign (f v)) ^ 2 ≤ (2 ^ (t + s) : ℤ) ^ 2 := by
      have h1 := sq_sum_zmod2Sign_le (f := f) (B := B) fun p q ↦
        delsarteGoethalsCodeword_add_polarize ⟨t, ht_eq⟩ hm4 u₁ u₂ c₁ c₂ a₁ a₂ d₁ d₂ b₁ b₂ p q
      rw [hcardV] at h1
      have hker_int : (Nat.card (LinearMap.ker B) : ℤ) ≤ (2 ^ (2 * s) : ℤ) := by
        exact_mod_cast natCard_ker_delsarteGoethalsDiffBilinForm_le ⟨t, ht_eq⟩ hm4 hs huc
      refine h1.trans ?_
      calc
        ((2 ^ m : ℕ) : ℤ) * (Nat.card (LinearMap.ker B) : ℤ) ≤
            ((2 ^ m : ℕ) : ℤ) * (2 ^ (2 * s) : ℤ) :=
          mul_le_mul_of_nonneg_left hker_int (by positivity)
        _ = (2 ^ (t + s) : ℤ) ^ 2 := by
          push_cast; rw [← pow_add, ← pow_mul]; congr 1; omega
    have habs : |∑ v : V, zmod2Sign (f v)| ≤ (2 ^ (t + s) : ℤ) := by
      have habs_sq : |∑ v : V, zmod2Sign (f v)| ^ 2 ≤ (2 ^ (t + s) : ℤ) ^ 2 := by
        simpa [sq_abs] using hsq_le
      nlinarith [abs_nonneg (∑ v : V, zmod2Sign (f v)),
        pow_pos (by omega : (0 : ℤ) < 2) (t + s)]
    rw [abs_le, hsum_rel] at habs
    push_cast at habs
    have hpow2 : (2 ^ (t + s) : ℤ) = 2 * (2 ^ (t - 1 + s) : ℤ) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow1, hpow2] at habs
    refine ⟨?_, ?_⟩
    · zify [Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : t - 1 + s ≤ m - 1)]
      linarith
    · exact_mod_cast (by linarith : (hammingNorm f : ℤ) ≤ 2 ^ (m - 1) + 2 ^ (t - 1 + s))
  · push Not at huc
    obtain ⟨hu0, hc0⟩ := huc
    have hu : u₁ = u₂ := gf_eq_of_add_eq_zero hu0
    have hc : c₁ = c₂ := funext fun j ↦ gf_eq_of_add_eq_zero (congrFun hc0 j)
    subst hu hc
    let φ : V →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun p ↦
          Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) ((a₁ + a₂) * p.1) +
            (d₁ + d₂) * p.2
        map_add' := fun p q ↦ by
          change Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) ((a₁ + a₂) * (p.1 + q.1)) +
              (d₁ + d₂) * (p.2 + q.2) =
            (Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) ((a₁ + a₂) * p.1) + (d₁ + d₂) * p.2) +
              (Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) ((a₁ + a₂) * q.1) + (d₁ + d₂) * q.2)
          rw [mul_add, mul_add, map_add]
          ring
        map_smul' := fun r p ↦ by rcases zmod2_cases r with rfl | rfl <;> simp }
    have hf_eq : ∀ p : V, f p = φ p + (b₁ + b₂) := fun p ↦ by
      dsimp only [f, φ, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [delsarteGoethalsCodeword_apply, add_mul, map_add]
      calc
        _ = (Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (a₁ * p.1) +
              Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (a₂ * p.1) +
              (d₁ * p.2 + d₂ * p.2)) + (b₁ + b₂) +
            ((delsarteGoethalsQuadForm m u₁ p.1 + delsarteGoethalsQuadForm m u₁ p.1) +
              (Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (u₁ * p.1) * p.2 +
                Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (u₁ * p.1) * p.2) +
              ((∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
                  (c₁ j * p.1 ^ (2 ^ (j.1 + 1) + 1))) +
                (∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
                  (c₁ j * p.1 ^ (2 ^ (j.1 + 1) + 1))))) := by ring
        _ = _ := by simp only [zmod2_add_self, add_zero]
    have hφ_ne : φ ≠ 0 := by
      intro hφ0
      have hb_ne : b₁ + b₂ ≠ 0 := fun hb0 ↦ hne <| by
        ext p
        exact zmod2_eq_of_add_eq_zero (by
          change f p = 0
          rw [hf_eq p, hφ0, LinearMap.zero_apply, hb0, add_zero])
      have hb1 : b₁ + b₂ = 1 := by
        rcases zmod2_cases (b₁ + b₂) with h0 | h1
        · exact absurd h0 hb_ne
        · exact h1
      apply hcomp; ext p
      change f p = 1
      rw [hf_eq p, hφ0, LinearMap.zero_apply, zero_add, hb1]
    have hsum_φ : (∑ v : V, zmod2Sign (f v)) = 0 := by
      have hconst : (∑ v : V, zmod2Sign (f v)) =
          zmod2Sign (b₁ + b₂) * (∑ v : V, zmod2Sign (φ v)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by rw [hf_eq v, zmod2Sign_add, mul_comm]
      rw [hconst, sum_zmod2Sign_linearMap_eq_zero hφ_ne, mul_zero]
    rw [hsum_φ] at hsum_rel
    push_cast at hsum_rel
    rw [hpow1] at hsum_rel
    have hnorm_int : (hammingNorm f : ℤ) = 2 ^ (m - 1) := by linarith
    have hnorm_eq : hammingNorm f = 2 ^ (m - 1) := by exact_mod_cast hnorm_int
    rw [hnorm_eq]
    exact ⟨Nat.sub_le _ _, Nat.le_add_right _ _⟩

/-- Every pair of distinct codewords in $\mathcal{DG}(m, s)$ ($m \ge 4$ even, $s \le m / 2 - 1$)
has Hamming distance at least $2^{m-1} - 2^{m/2 - 1 + s}$. -/
theorem le_hammingDist_of_mem_delsarteGoethalsCode {m s : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hs : s ≤ m / 2 - 1) {w₁ w₂ : GaloisField 2 (m - 1) × ZMod 2 → ZMod 2}
    (hw₁ : w₁ ∈ delsarteGoethalsCode m s) (hw₂ : w₂ ∈ delsarteGoethalsCode m s)
    (hne : w₁ ≠ w₂) :
    2 ^ (m - 1) - 2 ^ (m / 2 - 1 + s) ≤ hammingDist w₁ w₂ := by
  classical
  by_cases hcomp : w₁ + w₂ = 1
  · let V := GaloisField 2 (m - 1) × ZMod 2
    have hdist_full : hammingDist w₁ w₂ = 2 ^ m := by
      rw [TauCeti.hammingDist_eq_hammingNorm_sub]
      have hsub : w₁ - w₂ = 1 := by
        rw [← hcomp]; ext p
        simp only [Pi.sub_apply, Pi.add_apply, zmod2_sub_eq_add]
      rw [hsub, hammingNorm]
      have hfilt : (Finset.univ.filter fun i : V ↦ (1 : V → ZMod 2) i ≠ 0) = Finset.univ := by
        ext i; simp
      rw [hfilt, Finset.card_univ, Fintype.card_eq_nat_card]
      exact natCard_delsarteGoethalsCoord (by omega)
    rw [hdist_full]
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact (hammingDist_mem_Icc_of_mem_delsarteGoethalsCode hm hm4 hs hw₁ hw₂ hne hcomp).1

/-- Lower bound $2^{m-1} - 2^{m/2 - 1 + s} \le d_{\mathrm{H}}(\mathcal{DG}(m, s))$ on the minimum
Hamming distance of the binary Delsarte–Goethals code for even $m \ge 4$ and
$s \le m / 2 - 1$. -/
theorem le_hammingMinDist_delsarteGoethalsCode {m s : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hs : s ≤ m / 2 - 1) :
    2 ^ (m - 1) - 2 ^ (m / 2 - 1 + s) ≤ (delsarteGoethalsCode m s).hammingMinDist := by
  have hnt : (delsarteGoethalsCode m s).Nontrivial :=
    ⟨0, zero_mem_delsarteGoethalsCode m s, 1, one_mem_delsarteGoethalsCode m s, fun h ↦ by
      have := congrFun h (0, 0); simp at this⟩
  rw [Set.le_hammingMinDist_iff hnt]
  intro w₁ hw₁ w₂ hw₂ hne
  exact le_hammingDist_of_mem_delsarteGoethalsCode hm hm4 hs hw₁ hw₂ hne

/-! ### Isotropic Annihilator Construction Attaining Minimum Distance -/

private lemma ker_frobeniusSkew_eq_span_one {n : ℕ} (hn_odd : Odd n) :
    let K := GaloisField 2 n
    let S₁ : K →ₗ[ZMod 2] K :=
      { toFun := fun y ↦ y ^ 2 + y ^ (2 ^ (n - 1))
        map_add' := fun x y ↦ by
          rw [gf_add_sq x y, gf_add_pow_two_pow x y (n - 1)]
          ring
        map_smul' := fun r x ↦ by rcases zmod2_cases r with rfl | rfl <;> simp }
    LinearMap.ker S₁ = ZMod 2 ∙ (1 : K) := by
  intro K S₁
  obtain ⟨k, rfl⟩ := hn_odd
  have hn : 2 * k + 1 ≠ 0 := by omega
  ext y
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hy
    simp only [S₁, LinearMap.coe_mk, AddHom.coe_mk, Nat.add_sub_cancel] at hy
    have heq2 : y ^ 2 = y ^ (2 ^ (2 * k)) := gf_eq_of_add_eq_zero hy
    have heq4 : y ^ 4 = y := by
      have hsq := congrArg (· ^ 2) heq2
      rw [← pow_mul, ← pow_mul] at hsq
      have hexp : 2 ^ (2 * k) * 2 = 2 ^ (2 * k + 1) := by rw [pow_succ]
      rw [hexp, pow_two_pow_card hn y] at hsq
      simpa using hsq
    have hiter : ∀ r : ℕ, y ^ (2 ^ (2 * r)) = y := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        have hexp : 2 ^ (2 * (r + 1)) = 2 ^ (2 * r) * 4 := by
          rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]; norm_num
        rw [hexp, pow_mul, ih, heq4]
    rw [hiter k] at heq2
    have hfac : y * (y - 1) = 0 := by
      have : y ^ 2 - y = 0 := sub_eq_zero.mpr heq2
      linear_combination this
    rcases mul_eq_zero.mp hfac with rfl | hy1
    · exact ⟨0, by simp⟩
    · exact ⟨1, by rw [one_smul, sub_eq_zero.mp hy1]⟩
  · rintro ⟨r, rfl⟩
    rcases zmod2_cases r with rfl | rfl
    · simp
    · simp only [one_smul, S₁, LinearMap.coe_mk, AddHom.coe_mk, one_pow]
      exact gf_add_self 1

private lemma exists_subspace_annihilator_coeff {n : ℕ} :
    ∀ {k : ℕ} (Z : Submodule (ZMod 2) (GaloisField 2 n)),
      Module.finrank (ZMod 2) Z = k →
      ∃ m : Fin (k + 1) → GaloisField 2 n,
        LinearMap.ker
          ({ toFun := fun z ↦ ∑ i : Fin (k + 1), m i * z ^ (2 ^ i.1)
             map_add' := fun x y ↦ by
               simp_rw [gf_add_pow_two_pow x y, mul_add, Finset.sum_add_distrib]
             map_smul' := fun r x ↦ by
               rcases zmod2_cases r with rfl | rfl
               · have h0 : ∀ j : ℕ, (0 : GaloisField 2 n) ^ (2 ^ j) = 0 :=
                   fun _ ↦ zero_pow (by positivity)
                 simp [h0]
               · simp } :
            GaloisField 2 n →ₗ[ZMod 2] GaloisField 2 n) = Z := by
  intro k
  induction k with
  | zero =>
    intro Z hZ
    refine ⟨fun _ ↦ 1, ?_⟩
    rw [Submodule.finrank_eq_zero.mp hZ]
    ext z; simp
  | succ k ih =>
    intro Z hZ
    let b := Module.finBasis (ZMod 2) Z
    rw [hZ] at b
    let Z₀ : Submodule (ZMod 2) (GaloisField 2 n) :=
      Submodule.span (ZMod 2) (Set.range fun j : Fin k ↦ (b j.castSucc : GaloisField 2 n))
    have hli : LinearIndependent (ZMod 2)
        (fun j : Fin k ↦ (b j.castSucc : GaloisField 2 n)) :=
      (b.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective k)).map'
        Z.subtype (Submodule.ker_subtype Z)
    have hZ₀_rank : Module.finrank (ZMod 2) Z₀ = k := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hZ_eq : Z = Z₀ ⊔ (ZMod 2 ∙ (b (Fin.last k) : GaloisField 2 n)) := by
      apply le_antisymm
      · intro x hx
        have hdecomp := b.sum_repr ⟨x, hx⟩
        rw [Fin.sum_univ_castSucc] at hdecomp
        have hcoe : x =
            (∑ i : Fin k, b.repr ⟨x, hx⟩ i.castSucc • (b i.castSucc : GaloisField 2 n)) +
              b.repr ⟨x, hx⟩ (Fin.last k) • (b (Fin.last k) : GaloisField 2 n) := by
          simpa using congrArg Subtype.val hdecomp.symm
        rw [hcoe]
        exact Submodule.add_mem_sup
          (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
          (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
      · exact sup_le (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (b j.castSucc).2))
          ((Submodule.span_singleton_le_iff_mem _ _).mpr (b (Fin.last k)).2)
    obtain ⟨m₀, hker₀⟩ := ih Z₀ hZ₀_rank
    let M₀ : GaloisField 2 n →ₗ[ZMod 2] GaloisField 2 n :=
      { toFun := fun z ↦ ∑ i : Fin (k + 1), m₀ i * z ^ (2 ^ i.1)
        map_add' := fun x y ↦ by simp_rw [gf_add_pow_two_pow x y, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          rcases zmod2_cases r with rfl | rfl
          · have h0 : ∀ j : ℕ, (0 : GaloisField 2 n) ^ (2 ^ j) = 0 :=
              fun _ ↦ zero_pow (by positivity)
            simp [h0]
          · simp }
    let α : GaloisField 2 n := M₀ (b (Fin.last k))
    let m : Fin (k + 2) → GaloisField 2 n :=
      Fin.cases (α * m₀ 0)
        (Fin.lastCases ((m₀ (Fin.last k)) ^ 2)
          (fun j : Fin k ↦ α * m₀ j.succ + (m₀ j.castSucc) ^ 2))
    refine ⟨m, ?_⟩
    let M : GaloisField 2 n →ₗ[ZMod 2] GaloisField 2 n :=
      { toFun := fun z ↦ ∑ i : Fin (k + 2), m i * z ^ (2 ^ i.1)
        map_add' := fun x y ↦ by simp_rw [gf_add_pow_two_pow x y, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          rcases zmod2_cases r with rfl | rfl
          · have h0 : ∀ j : ℕ, (0 : GaloisField 2 n) ^ (2 ^ j) = 0 :=
              fun _ ↦ zero_pow (by positivity)
            simp [h0]
          · simp }
    have hM_eq : ∀ z : GaloisField 2 n, M z = (M₀ z) ^ 2 + α * M₀ z := fun z ↦ by
      have hM0_sq : (M₀ z) ^ 2 = ∑ i : Fin (k + 1), (m₀ i) ^ 2 * z ^ (2 ^ (i.1 + 1)) := by
        dsimp only [M₀, LinearMap.coe_mk, AddHom.coe_mk]
        rw [gf_sum_sq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, ← pow_mul, ← pow_succ]
      rw [hM0_sq]
      dsimp only [M, M₀, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Finset.mul_sum, Fin.sum_univ_succ]
      simp only [m, Fin.cases_zero, Fin.val_zero, pow_zero, pow_one, Fin.cases_succ,
        Fin.val_succ, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_castSucc,
        Fin.val_last, add_mul, mul_assoc, Finset.sum_add_distrib]
      ring
    ext z
    rw [LinearMap.mem_ker, hM_eq]
    have hfac : (M₀ z) ^ 2 + α * M₀ z = M₀ z * (M₀ z - α) := by
      calc
        (M₀ z) ^ 2 + α * M₀ z = M₀ z * (M₀ z + α) := by ring
        _ = M₀ z * (M₀ z - α) := by congr 1; rw [sub_eq_add_neg, CharTwo.neg_eq]
    rw [hfac, mul_eq_zero]
    constructor
    · rintro (hz0 | hzα)
      · rw [hZ_eq]
        exact Submodule.mem_sup_left (by rw [← hker₀]; exact hz0)
      · have hdiff_mem : z - (b (Fin.last k) : GaloisField 2 n) ∈ Z₀ := by
          rw [← hker₀]
          change M₀ (z - (b (Fin.last k) : GaloisField 2 n)) = 0
          rw [map_sub, sub_eq_zero.mp hzα]
          simp [α]
        rw [hZ_eq, show z = (z - (b (Fin.last k) : GaloisField 2 n)) +
          (b (Fin.last k) : GaloisField 2 n) by ring]
        exact Submodule.add_mem_sup hdiff_mem (Submodule.mem_span_singleton_self _)
    · intro hz
      rw [hZ_eq, Submodule.mem_sup] at hz
      rcases hz with ⟨z₀, hz₀, w, hw, rfl⟩
      rcases Submodule.mem_span_singleton.mp hw with ⟨r, rfl⟩
      have hz₀_0 : M₀ z₀ = 0 := by rw [← hker₀] at hz₀; exact hz₀
      rw [map_add, hz₀_0, zero_add]
      rcases zmod2_cases r with rfl | rfl
      · left; simp
      · right; simp [α]

private lemma trace_monomial_skew {n : ℕ} (hn : n ≠ 0) (γ x₁ x₂ : GaloisField 2 n)
    {a b : ℕ} (ha : a < n) (hb : b < n) :
    Algebra.trace (ZMod 2) (GaloisField 2 n)
        (γ * (x₁ ^ (2 ^ a) * x₂ ^ (2 ^ b) + x₁ ^ (2 ^ b) * x₂ ^ (2 ^ a))) =
      if _h : a < b then
        Algebra.trace (ZMod 2) (GaloisField 2 n)
          (γ ^ (2 ^ (n - a)) * (x₁ * x₂ ^ (2 ^ (b - a)) + x₁ ^ (2 ^ (b - a)) * x₂))
      else if _h' : b < a then
        Algebra.trace (ZMod 2) (GaloisField 2 n)
          (γ ^ (2 ^ (n - b)) * (x₁ ^ (2 ^ (a - b)) * x₂ + x₁ * x₂ ^ (2 ^ (a - b))))
      else 0 := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [dite_eq_left hlt, ← trace_pow_two_pow hn _ (n - a)]
    congr 1
    rw [mul_pow, gf_add_pow_two_pow, mul_pow, mul_pow, pow_two_pow_pow_two_pow,
      pow_two_pow_pow_two_pow, pow_two_pow_pow_two_pow, pow_two_pow_pow_two_pow]
    rw [show a + (n - a) = n by omega, show b + (n - a) = n + (b - a) by omega,
      pow_two_pow_card hn x₁, pow_two_pow_card hn x₂,
      pow_two_pow_add_card hn x₁, pow_two_pow_add_card hn x₂]
  · rw [dite_eq_right (lt_irrefl a), dite_eq_right (lt_irrefl a), gf_add_self, mul_zero, map_zero]
  · rw [dite_eq_right (by omega), dite_eq_left hgt, ← trace_pow_two_pow hn _ (n - b)]
    congr 1
    rw [mul_pow, gf_add_pow_two_pow, mul_pow, mul_pow, pow_two_pow_pow_two_pow,
      pow_two_pow_pow_two_pow, pow_two_pow_pow_two_pow, pow_two_pow_pow_two_pow]
    rw [show b + (n - b) = n by omega, show a + (n - b) = n + (a - b) by omega,
      pow_two_pow_card hn x₁, pow_two_pow_card hn x₂,
      pow_two_pow_add_card hn x₁, pow_two_pow_add_card hn x₂, add_comm]

private lemma exists_ker_dgDiffBilinForm_natCard_eq {m s : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hs : s ≤ m / 2 - 1) :
    ∃ (u : GaloisField 2 (m - 1)) (c : Fin s → GaloisField 2 (m - 1)),
      Nat.card (LinearMap.ker (delsarteGoethalsDiffBilinForm m s u 0 c)) = 2 ^ (2 * s) := by
  classical
  obtain ⟨t, ht_eq⟩ := hm
  have hn : m - 1 ≠ 0 := by omega
  have hn_odd : Odd (m - 1) := ⟨t - 1, by omega⟩
  let K := GaloisField 2 (m - 1)
  let tr := Algebra.trace (ZMod 2) K
  by_cases hs0 : s = 0
  · subst hs0
    refine ⟨1, 0, ?_⟩
    have hker_bot : LinearMap.ker (delsarteGoethalsDiffBilinForm m 0 1 0 0) = ⊥ := by
      ext p
      simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, Submodule.mem_bot,
        delsarteGoethalsDiffBilinForm_apply, one_mul, zero_mul, map_zero, add_zero,
        Finset.univ_eq_empty, Finset.sum_empty]
      constructor
      · intro hp
        have hw1 := hp (0, 1)
        simp only [mul_zero, map_zero, zero_mul, add_zero, zero_add, mul_one] at hw1
        have hp2 : p.2 = 0 := by
          have hy0 := hp (1, 0)
          simp only [mul_one, mul_zero, add_zero] at hy0
          rw [hw1, zero_mul, zero_add, trace_one_of_odd hn_odd, one_mul] at hy0
          simpa using hy0
        have hp1 : p.1 = 0 := eq_zero_of_forall_trace_mul_eq_zero hn fun y ↦ by
          have hy0 := hp (y, 0)
          simp only [mul_zero, add_zero, hw1, zero_mul, hp2] at hy0
          simpa using hy0
        exact Prod.ext hp1 hp2
      · rintro rfl; intro q; simp
    rw [hker_bot, Nat.card_unique, mul_zero, pow_zero]
  · have ht : 2 ≤ t := by omega
    let S₁ : K →ₗ[ZMod 2] K :=
      { toFun := fun y ↦ y ^ 2 + y ^ (2 ^ (m - 1 - 1))
        map_add' := fun x y ↦ by
          rw [gf_add_sq x y, gf_add_pow_two_pow x y (m - 1 - 1)]
          ring
        map_smul' := fun r x ↦ by rcases zmod2_cases r with rfl | rfl <;> simp }
    have hkerS₁ : LinearMap.ker S₁ = ZMod 2 ∙ (1 : K) := ker_frobeniusSkew_eq_span_one hn_odd
    have htrS₁ : ∀ y : K, tr (S₁ y) = 0 := fun y ↦ by
      simp only [S₁, LinearMap.coe_mk, AddHom.coe_mk, map_add]
      rw [trace_sq hn, trace_pow_two_pow hn, zmod2_add_self]
    let B₁ : LinearMap.BilinForm (ZMod 2) K :=
      LinearMap.mk₂ (ZMod 2) (fun x y ↦ tr (x * S₁ y))
        (fun x₁ x₂ y ↦ by simp [add_mul, map_add])
        (fun r x y ↦ by rcases zmod2_cases r with rfl | rfl <;> simp)
        (fun x y₁ y₂ ↦ by simp [map_add, mul_add])
        (fun r x y ↦ by rcases zmod2_cases r with rfl | rfl <;> simp)
    have hB₁_alt : B₁.IsAlt := fun x ↦ by
      simp only [B₁, S₁, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, mul_add, map_add]
      have hsq_eq : tr (x * x ^ (2 ^ (m - 1 - 1))) = tr (x * x ^ 2) := by
        dsimp only [tr]
        rw [← trace_sq hn (x * x ^ (2 ^ (m - 1 - 1)))]
        congr 1
        rw [mul_pow, ← pow_mul, ← pow_succ,
          show m - 1 - 1 + 1 = m - 1 by omega, pow_two_pow_card hn x, mul_comm]
      rw [hsq_eq, zmod2_add_self]
    have hB₁_symm : ∀ x y : K, B₁ x y = B₁ y x := fun x y ↦ by
      have := hB₁_alt (x + y)
      simp only [map_add, LinearMap.add_apply, hB₁_alt x, hB₁_alt y, zero_add, add_zero] at this
      exact (zmod2_eq_of_add_eq_zero this).symm
    have h1_orth : ∀ (Y : Submodule (ZMod 2) K), (1 : K) ∈ B₁.orthogonal Y := fun Y y _ ↦ by
      change B₁ y 1 = 0
      rw [hB₁_symm y 1]
      simp [B₁, htrS₁ y]
    have hex_Y : ∀ r ≤ s - 1, ∃ Y : Submodule (ZMod 2) K,
        Module.finrank (ZMod 2) Y = r ∧ Y ≤ B₁.orthogonal Y ∧ (1 : K) ∉ Y := by
      intro r
      induction r with
      | zero => intro _; exact ⟨⊥, finrank_bot _ _, bot_le, by simp⟩
      | succ r ih =>
        intro hr
        obtain ⟨Y, hY_rank, hY_iso, h1Y⟩ := ih (by omega)
        let res : K →ₗ[ZMod 2] Module.Dual (ZMod 2) Y :=
          { toFun := fun x ↦
              { toFun := fun y ↦ B₁ y.1 x
                map_add' := fun y₁ y₂ ↦ by simp [map_add]
                map_smul' := fun c y ↦ by rcases zmod2_cases c with rfl | rfl <;> simp }
            map_add' := fun x₁ x₂ ↦ by ext y; simp [map_add]
            map_smul' := fun c x ↦ by
              ext y; rcases zmod2_cases c with rfl | rfl <;> simp }
        have hker_res : LinearMap.ker res = B₁.orthogonal Y := by
          ext x
          simp [res, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.BilinForm.mem_orthogonal_iff]
        have hfr_res := LinearMap.finrank_range_add_finrank_ker res
        have hrange_le : Module.finrank (ZMod 2) (LinearMap.range res) ≤ r := by
          refine (Submodule.finrank_le (LinearMap.range res)).trans ?_
          rw [Subspace.dual_finrank_eq, hY_rank]
        dsimp only [K] at hfr_res
        rw [GaloisField.finrank 2 hn, hker_res] at hfr_res
        let Y1 : Submodule (ZMod 2) K := Y ⊔ (ZMod 2 ∙ (1 : K))
        have hY1_rank : Module.finrank (ZMod 2) Y1 ≤ r + 1 := by
          have hsub := Submodule.finrank_sup_add_finrank_inf_eq Y (ZMod 2 ∙ (1 : K))
          have h1_rank : Module.finrank (ZMod 2) (ZMod 2 ∙ (1 : K)) = 1 :=
            finrank_span_singleton (one_ne_zero : (1 : K) ≠ 0)
          dsimp only [Y1]
          omega
        obtain ⟨v, hv_orth, hv_not_Y1⟩ : ∃ v ∈ B₁.orthogonal Y, v ∉ Y1 := by
          by_contra! hsub
          have := Submodule.finrank_mono (fun x hx ↦ hsub x hx : B₁.orthogonal Y ≤ Y1)
          dsimp only [K, Y1] at *
          omega
        have hv_not_Y : v ∉ Y := fun hvY ↦ hv_not_Y1 (Submodule.mem_sup_left hvY)
        refine ⟨Y ⊔ (ZMod 2 ∙ v), ?_, ?_, ?_⟩
        · have hdisj : Disjoint Y (ZMod 2 ∙ v) := disjoint_span_singleton_zmod2 hv_not_Y
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq Y (ZMod 2 ∙ v)
          rw [hdisj.eq_bot, finrank_bot, add_zero, hY_rank,
            finrank_span_singleton (fun hv0 : v = 0 ↦ hv_not_Y (hv0 ▸ Y.zero_mem))] at hsum
          exact hsum
        · intro x hx y hy
          rw [Submodule.mem_sup] at hx hy
          rcases hx with ⟨x₀, hx₀, x₁, hx₁, rfl⟩
          rcases hy with ⟨y₀, hy₀, y₁, hy₁, rfl⟩
          rcases Submodule.mem_span_singleton.mp hx₁ with ⟨cx, rfl⟩
          rcases Submodule.mem_span_singleton.mp hy₁ with ⟨cy, rfl⟩
          change B₁ (y₀ + cy • v) (x₀ + cx • v) = 0
          simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
          rw [hY_iso hx₀ y₀ hy₀, hB₁_symm v x₀, hv_orth y₀ hy₀, hv_orth x₀ hx₀, hB₁_alt v]
          ring
        · intro h1_in
          rw [Submodule.mem_sup] at h1_in
          rcases h1_in with ⟨y₀, hy₀, w, hw, heq1⟩
          rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
          rcases zmod2_cases c with rfl | rfl
          · simp only [zero_smul, add_zero] at heq1; exact h1Y (heq1 ▸ hy₀)
          · simp only [one_smul] at heq1
            apply hv_not_Y1
            rw [eq_sub_of_add_eq' heq1]
            exact Submodule.sub_mem _
              (Submodule.mem_sup_right (Submodule.mem_span_singleton_self 1))
              (Submodule.mem_sup_left hy₀)
    obtain ⟨Y, hY_rank, hY_iso, h1Y⟩ := hex_Y (s - 1) (le_refl _)
    let Z : Submodule (ZMod 2) K := Y.map S₁
    have hdisj_Y_ker : Disjoint Y (LinearMap.ker S₁) := by
      rw [hkerS₁]; exact disjoint_span_singleton_zmod2 h1Y
    have hZ_rank : Module.finrank (ZMod 2) Z = s - 1 := by
      have hker_dom : LinearMap.ker (S₁.domRestrict Y) = ⊥ := by
        ext ⟨y, hy⟩
        simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_bot]
        exact ⟨fun hy0 ↦ by
          have hm' : y ∈ Y ⊓ LinearMap.ker S₁ := ⟨hy, hy0⟩
          rw [hdisj_Y_ker.eq_bot, Submodule.mem_bot] at hm'
          exact Subtype.ext hm', fun h ↦ by cases h; simp⟩
      have hfr := LinearMap.finrank_range_add_finrank_ker (S₁.domRestrict Y)
      rw [hker_dom, finrank_bot, add_zero, LinearMap.range_domRestrict] at hfr
      exact hfr.trans hY_rank
    obtain ⟨m_coeff, hker_M⟩ := exists_subspace_annihilator_coeff Z hZ_rank
    have hms : s - 1 + 1 = s := Nat.sub_add_cancel (Nat.pos_of_ne_zero hs0)
    let m_coeff' : Fin s → K := fun i ↦ m_coeff (Fin.cast hms.symm i)
    let d_coeff : Fin s → K := fun j ↦
      (m_coeff' ⟨s - 1 - j.1, by omega⟩) ^ (2 ^ (m - 1 - (s - 1 - j.1)))
    let D : K →ₗ[ZMod 2] K :=
      { toFun := fun x ↦ ∑ j : Fin s, d_coeff j * x ^ (2 ^ j.1)
        map_add' := fun x y ↦ by simp_rw [gf_add_pow_two_pow x y, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          rcases zmod2_cases r with rfl | rfl
          · have h0 : ∀ k : ℕ, (0 : K) ^ (2 ^ k) = 0 := fun _ ↦ zero_pow (by positivity)
            simp [h0]
          · simp }
    let D_adj : K →ₗ[ZMod 2] K :=
      { toFun := fun z ↦ ∑ j : Fin s, (d_coeff j * z) ^ (2 ^ (m - 1 - j.1))
        map_add' := fun x y ↦ by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [mul_add, gf_add_pow_two_pow (d_coeff j * x) (d_coeff j * y)]
        map_smul' := fun r x ↦ by
          rcases zmod2_cases r with rfl | rfl
          · have h0 : ∀ k : ℕ, (0 : K) ^ (2 ^ k) = 0 := fun _ ↦ zero_pow (by positivity)
            simp [h0]
          · simp }
    have hadj : ∀ x z : K, tr (D x * z) = tr (x * D_adj z) := fun x z ↦ by
      dsimp only [D, D_adj, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_mul, Finset.mul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← trace_pow_two_pow hn (d_coeff j * x ^ (2 ^ j.1) * z) (m - 1 - j.1)]
      congr 1
      rw [mul_right_comm (d_coeff j) (x ^ (2 ^ j.1)) z, mul_pow, ← pow_mul, ← pow_add,
        show j.1 + (m - 1 - j.1) = m - 1 by have := j.2; omega, pow_two_pow_card hn x, mul_comm]
    have hker_Dadj : LinearMap.ker D_adj = Z := by
      ext z
      rw [LinearMap.mem_ker, ← hker_M, LinearMap.mem_ker]
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hpow_eq : (D_adj z) ^ (2 ^ (s - 1)) =
          ∑ i : Fin (s - 1 + 1), m_coeff i * z ^ (2 ^ i.1) := by
        dsimp only [D_adj, LinearMap.coe_mk, AddHom.coe_mk]
        rw [gf_sum_pow_two_pow]
        have hreindex : (∑ j : Fin s, ((d_coeff j * z) ^ (2 ^ (m - 1 - j.1))) ^ (2 ^ (s - 1))) =
            ∑ i : Fin s, m_coeff' i * z ^ (2 ^ i.1) :=
          Finset.sum_nbij (fun j : Fin s ↦ (⟨s - 1 - j.1, by omega⟩ : Fin s))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun i _ ↦ ⟨⟨s - 1 - i.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
            fun j _ ↦ by
              rw [← pow_mul, ← pow_add, mul_pow]
              dsimp only [d_coeff]
              rw [← pow_mul, ← pow_add,
                show m - 1 - (s - 1 - j.1) + (m - 1 - j.1 + (s - 1)) = (m - 1) + (m - 1) by
                  have := j.2; omega,
                show m - 1 - j.1 + (s - 1) = (m - 1) + (s - 1 - j.1) by have := j.2; omega,
                pow_two_pow_add_card hn, pow_two_pow_card hn, pow_two_pow_add_card hn]
        rw [hreindex]
        exact Finset.sum_nbij (Fin.cast hms.symm) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.cast_injective hms.symm h)
          (fun i _ ↦ ⟨Fin.cast hms i, Finset.mem_univ _, by simp⟩) fun _ _ ↦ rfl
      exact ⟨fun h0 ↦ by rw [← hpow_eq, h0, zero_pow (by positivity)],
        fun h0 ↦ by by_contra hne; exact pow_ne_zero _ hne (hpow_eq.trans h0)⟩
    have hrange_D : LinearMap.range D = traceAnnihilator (m - 1) Z := by
      have hle : LinearMap.range D ≤ traceAnnihilator (m - 1) Z := by
        rintro _ ⟨w, rfl⟩ z hz
        have hz0 : D_adj z = 0 := by rwa [← LinearMap.mem_ker, hker_Dadj]
        rw [hadj, hz0, mul_zero, map_zero]
      have hkerD_le : LinearMap.ker D ≤ traceAnnihilator (m - 1) (LinearMap.range D_adj) := by
        rintro w hw _ ⟨z, rfl⟩
        rw [← hadj, show D w = 0 from hw, zero_mul, map_zero]
      have hfr_Dadj := LinearMap.finrank_range_add_finrank_ker D_adj
      dsimp only [K] at hfr_Dadj
      rw [GaloisField.finrank 2 hn, hker_Dadj, hZ_rank] at hfr_Dadj
      have hfr_ann1 := finrank_traceAnnihilator_add_finrank hn (LinearMap.range D_adj)
      have hfr_kerD : Module.finrank (ZMod 2) (LinearMap.ker D) ≤ s - 1 := by
        have := Submodule.finrank_mono hkerD_le
        dsimp only [K] at *
        omega
      have hfr_D := LinearMap.finrank_range_add_finrank_ker D
      dsimp only [K] at hfr_D
      rw [GaloisField.finrank 2 hn] at hfr_D
      have hfr_annZ := finrank_traceAnnihilator_add_finrank hn Z
      rw [hZ_rank] at hfr_annZ
      have hle_fr := Submodule.finrank_mono hle
      exact Submodule.eq_of_le_of_finrank_eq hle (by dsimp only [K] at *; omega)
    let c : Fin s → K := fun j ↦
      (∑ k : Fin s, ∑ l : Fin s,
        if l.1 + 1 < k.1 ∧ k.1 - l.1 - 2 = j.1 then
          (d_coeff k * (d_coeff l) ^ 2) ^ (2 ^ (m - 1 - (l.1 + 1)))
        else 0) +
      (∑ k : Fin s, ∑ l : Fin s,
        if k.1 < l.1 + 1 ∧ l.1 - k.1 = j.1 then
          (d_coeff k * (d_coeff l) ^ 2) ^ (2 ^ (m - 1 - k.1))
        else 0)
    have hB_eq : ∀ x₁ x₂ : K,
        delsarteGoethalsDiffBilinForm m s 0 0 c (x₁, 0) (x₂, 0) = tr (D x₁ * S₁ (D x₂)) := by
      intro x₁ x₂
      simp only [delsarteGoethalsDiffBilinForm_apply, zero_mul, map_zero, add_zero, zero_add,
        mul_zero]
      have hS₁_D : tr (D x₁ * S₁ (D x₂)) = tr (D x₁ * (D x₂) ^ 2 + (D x₁) ^ 2 * D x₂) := by
        simp only [S₁, LinearMap.coe_mk, AddHom.coe_mk, mul_add, map_add]
        congr 1; dsimp only [tr]
        rw [← trace_sq hn (D x₁ * (D x₂) ^ (2 ^ (m - 1 - 1)))]
        congr 1
        rw [mul_pow, ← pow_mul, ← pow_succ,
          show m - 1 - 1 + 1 = m - 1 by omega, pow_two_pow_card hn (D x₂)]
      rw [hS₁_D]
      have hexpand : tr (D x₁ * (D x₂) ^ 2 + (D x₁) ^ 2 * D x₂) =
          ∑ k : Fin s, ∑ l : Fin s,
            tr (d_coeff k * (d_coeff l) ^ 2 *
              (x₁ ^ (2 ^ k.1) * x₂ ^ (2 ^ (l.1 + 1)) +
                x₁ ^ (2 ^ (l.1 + 1)) * x₂ ^ (2 ^ k.1))) := by
        dsimp only [D, LinearMap.coe_mk, AddHom.coe_mk]
        rw [gf_sum_sq, gf_sum_sq]
        have h1 : (∑ k : Fin s, d_coeff k * x₁ ^ (2 ^ k.1)) *
            (∑ l : Fin s, (d_coeff l * x₂ ^ (2 ^ l.1)) ^ 2) =
            ∑ k : Fin s, ∑ l : Fin s,
              d_coeff k * (d_coeff l) ^ 2 * (x₁ ^ (2 ^ k.1) * x₂ ^ (2 ^ (l.1 + 1))) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [mul_pow, ← pow_mul, ← pow_succ]; ring
        have h2 : (∑ l : Fin s, (d_coeff l * x₁ ^ (2 ^ l.1)) ^ 2) *
            (∑ k : Fin s, d_coeff k * x₂ ^ (2 ^ k.1)) =
            ∑ k : Fin s, ∑ l : Fin s,
              d_coeff k * (d_coeff l) ^ 2 * (x₁ ^ (2 ^ (l.1 + 1)) * x₂ ^ (2 ^ k.1)) := by
          rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [mul_pow, ← pow_mul, ← pow_succ]; ring
        rw [h1, h2, ← Finset.sum_add_distrib, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_add_distrib, map_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by congr 1; ring
      rw [hexpand]
      have hswap2 : ∀ (F : Fin s → Fin s → Fin s → ZMod 2),
          (∑ j : Fin s, ∑ k : Fin s, ∑ l : Fin s, F j k l) =
            ∑ k : Fin s, ∑ l : Fin s, ∑ j : Fin s, F j k l := fun F ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      simp_rw [c, add_mul, map_add, Finset.sum_add_distrib, Finset.sum_mul, map_sum]
      rw [hswap2 (fun j k l ↦ tr ((if l.1 + 1 < k.1 ∧ k.1 - l.1 - 2 = j.1 then
            (d_coeff k * (d_coeff l) ^ 2) ^ (2 ^ (m - 1 - (l.1 + 1))) else 0) *
            (x₁ ^ (2 ^ (j.1 + 1)) * x₂ + x₁ * x₂ ^ (2 ^ (j.1 + 1))))),
        hswap2 (fun j k l ↦ tr ((if k.1 < l.1 + 1 ∧ l.1 - k.1 = j.1 then
            (d_coeff k * (d_coeff l) ^ 2) ^ (2 ^ (m - 1 - k.1)) else 0) *
            (x₁ ^ (2 ^ (j.1 + 1)) * x₂ + x₁ * x₂ ^ (2 ^ (j.1 + 1))))),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hmon := trace_monomial_skew hn (d_coeff k * (d_coeff l) ^ 2) x₁ x₂
        (a := k.1) (b := l.1 + 1) (by have := k.2; omega) (by have := l.2; omega)
      rw [hmon]
      rcases lt_trichotomy k.1 (l.1 + 1) with hlt | heq | hgt
      · rw [dite_eq_left hlt]
        have hs1 : (∑ j : Fin s, tr ((if l.1 + 1 < k.1 ∧ k.1 - l.1 - 2 = j.1 then
            (d_coeff k * (d_coeff l) ^ 2) ^ (2 ^ (m - 1 - (l.1 + 1))) else 0) *
            (x₁ ^ (2 ^ (j.1 + 1)) * x₂ + x₁ * x₂ ^ (2 ^ (j.1 + 1))))) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right (by omega), zero_mul, map_zero]
        have hs2 : (∑ j : Fin s, tr ((if k.1 < l.1 + 1 ∧ l.1 - k.1 = j.1 then
            (d_coeff k * (d_coeff l) ^ 2) ^ (2 ^ (m - 1 - k.1)) else 0) *
            (x₁ ^ (2 ^ (j.1 + 1)) * x₂ + x₁ * x₂ ^ (2 ^ (j.1 + 1))))) =
            tr ((d_coeff k * (d_coeff l) ^ 2) ^ (2 ^ (m - 1 - k.1)) *
              (x₁ * x₂ ^ (2 ^ (l.1 + 1 - k.1)) + x₁ ^ (2 ^ (l.1 + 1 - k.1)) * x₂)) := by
          rw [Finset.sum_eq_single (⟨l.1 - k.1, by omega⟩ : Fin s)]
          · dsimp only
            simp only [hlt, true_and, ↓reduceIte, show l.1 - k.1 + 1 = l.1 + 1 - k.1 by omega]
            congr 2; ring
          · intro j _ hjne; rw [ite_eq_right (fun h ↦ hjne (Fin.ext h.2.symm)), zero_mul, map_zero]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        dsimp only [tr] at hs1 hs2
        rw [hs1, hs2, zero_add]
      · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        have hs1 : (∑ j : Fin s, tr ((if l.1 + 1 < k.1 ∧ k.1 - l.1 - 2 = j.1 then
            (d_coeff k * (d_coeff l) ^ 2) ^ (2 ^ (m - 1 - (l.1 + 1))) else 0) *
            (x₁ ^ (2 ^ (j.1 + 1)) * x₂ + x₁ * x₂ ^ (2 ^ (j.1 + 1))))) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right (by omega), zero_mul, map_zero]
        have hs2 : (∑ j : Fin s, tr ((if k.1 < l.1 + 1 ∧ l.1 - k.1 = j.1 then
            (d_coeff k * (d_coeff l) ^ 2) ^ (2 ^ (m - 1 - k.1)) else 0) *
            (x₁ ^ (2 ^ (j.1 + 1)) * x₂ + x₁ * x₂ ^ (2 ^ (j.1 + 1))))) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right (by omega), zero_mul, map_zero]
        dsimp only [tr] at hs1 hs2
        rw [hs1, hs2, add_zero]
      · rw [dite_eq_right (by omega), dite_eq_left hgt]
        have hs1 : (∑ j : Fin s, tr ((if l.1 + 1 < k.1 ∧ k.1 - l.1 - 2 = j.1 then
            (d_coeff k * (d_coeff l) ^ 2) ^ (2 ^ (m - 1 - (l.1 + 1))) else 0) *
            (x₁ ^ (2 ^ (j.1 + 1)) * x₂ + x₁ * x₂ ^ (2 ^ (j.1 + 1))))) =
            tr ((d_coeff k * (d_coeff l) ^ 2) ^ (2 ^ (m - 1 - (l.1 + 1))) *
              (x₁ ^ (2 ^ (k.1 - (l.1 + 1))) * x₂ + x₁ * x₂ ^ (2 ^ (k.1 - (l.1 + 1))))) := by
          rw [Finset.sum_eq_single (⟨k.1 - l.1 - 2, by omega⟩ : Fin s)]
          · dsimp only
            simp only [hgt, true_and, ↓reduceIte,
              show k.1 - l.1 - 2 + 1 = k.1 - (l.1 + 1) by omega]
          · intro j _ hjne; rw [ite_eq_right (fun h ↦ hjne (Fin.ext h.2.symm)), zero_mul, map_zero]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hs2 : (∑ j : Fin s, tr ((if k.1 < l.1 + 1 ∧ l.1 - k.1 = j.1 then
            (d_coeff k * (d_coeff l) ^ 2) ^ (2 ^ (m - 1 - k.1)) else 0) *
            (x₁ ^ (2 ^ (j.1 + 1)) * x₂ + x₁ * x₂ ^ (2 ^ (j.1 + 1))))) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right (by omega), zero_mul, map_zero]
        dsimp only [tr] at hs1 hs2
        rw [hs1, hs2, add_zero]
    let Y1 : Submodule (ZMod 2) K := Y ⊔ (ZMod 2 ∙ (1 : K))
    have hY1_le_range : Y1 ≤ LinearMap.range D := by
      rw [hrange_D]
      rintro x hx _ ⟨y, hy, rfl⟩
      change B₁ x y = 0
      rw [hB₁_symm]
      exact sup_le hY_iso ((Submodule.span_singleton_le_iff_mem _ _).mpr (h1_orth Y)) hx y hy
    have hY1_rank : Module.finrank (ZMod 2) Y1 = s := by
      have hdisj : Disjoint Y (ZMod 2 ∙ (1 : K)) := disjoint_span_singleton_zmod2 h1Y
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq Y (ZMod 2 ∙ (1 : K))
      rw [hdisj.eq_bot, finrank_bot, add_zero, hY_rank, finrank_span_singleton one_ne_zero] at hsum
      dsimp only [Y1]
      omega
    let K₀ : Submodule (ZMod 2) K := Y1.comap D
    have hK₀_rank : Module.finrank (ZMod 2) K₀ = 2 * s - 1 := by
      have hfr := LinearMap.finrank_range_add_finrank_ker (D.domRestrict K₀)
      have hrange_dom : LinearMap.range (D.domRestrict K₀) = Y1 := by
        ext x
        simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists, K₀,
          Submodule.mem_comap]
        exact ⟨fun ⟨_, hw, hwx⟩ ↦ hwx ▸ hw, fun hx ↦ by
          obtain ⟨w, rfl⟩ := hY1_le_range hx; exact ⟨w, hx, rfl⟩⟩
      have hker_le_K₀ : LinearMap.ker D ≤ K₀.subtype.range := by
        rw [Submodule.range_subtype]
        exact fun w hw ↦ by simp [K₀, Submodule.mem_comap, show D w = 0 from hw]
      have hker_dom_rank : Module.finrank (ZMod 2) (LinearMap.ker (D.domRestrict K₀)) = s - 1 := by
        have hker_dom : LinearMap.ker (D.domRestrict K₀) = (LinearMap.ker D).comap K₀.subtype := by
          ext ⟨_, _⟩; rfl
        rw [hker_dom, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_eq_of_le hker_le_K₀]
        have hfrD := LinearMap.finrank_range_add_finrank_ker D
        have hfrAnn := finrank_traceAnnihilator_add_finrank hn Z
        dsimp only [K] at *
        rw [GaloisField.finrank 2 hn, hrange_D] at hfrD
        rw [hZ_rank] at hfrAnn
        omega
      rw [hrange_dom, hY1_rank, hker_dom_rank] at hfr
      omega
    have hker_eq : LinearMap.ker (delsarteGoethalsDiffBilinForm m s 0 0 c) = K₀.prod ⊤ := by
      ext p
      simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, Submodule.mem_prod,
        Submodule.mem_top, and_true, K₀, Submodule.mem_comap]
      have hB_simp : ∀ q : K × ZMod 2,
          delsarteGoethalsDiffBilinForm m s 0 0 c p q = tr (D_adj (S₁ (D p.1)) * q.1) := fun q ↦ by
        have h1 : delsarteGoethalsDiffBilinForm m s 0 0 c p q =
            delsarteGoethalsDiffBilinForm m s 0 0 c (p.1, 0) (q.1, 0) := by
          simp [delsarteGoethalsDiffBilinForm_apply]
        rw [h1, hB_eq p.1 q.1]
        change B₁ (D p.1) (D q.1) = tr (D_adj (S₁ (D p.1)) * q.1)
        rw [hB₁_symm]
        simp only [B₁, LinearMap.mk₂_apply]
        rw [hadj q.1 (S₁ (D p.1)), mul_comm q.1]
      simp_rw [hB_simp]
      constructor
      · intro hp
        have hmemZ : S₁ (D p.1) ∈ Z := by
          rw [← hker_Dadj, LinearMap.mem_ker]
          exact eq_zero_of_forall_trace_mul_eq_zero hn fun y ↦ hp (y, 0)
        rcases hmemZ with ⟨y, hy, hy_eq⟩
        have hdiff_ker : D p.1 - y ∈ LinearMap.ker S₁ := by
          rw [LinearMap.mem_ker, map_sub, hy_eq, sub_self]
        rw [hkerS₁, Submodule.mem_span_singleton] at hdiff_ker
        rcases hdiff_ker with ⟨r, hr⟩
        rw [eq_add_of_sub_eq hr.symm, add_comm]
        exact Submodule.add_mem_sup hy (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)
      · intro hp y
        rw [Submodule.mem_sup] at hp
        rcases hp with ⟨y₀, hy₀, w, hw, hDp⟩
        rcases Submodule.mem_span_singleton.mp hw with ⟨r, rfl⟩
        have hS₁_Dp : S₁ (D p.1) = S₁ y₀ := by
          rw [← hDp, map_add, map_smul]
          have h1_ker : S₁ 1 = 0 := by
            rw [← LinearMap.mem_ker, hkerS₁]; exact Submodule.mem_span_singleton_self 1
          rw [h1_ker, smul_zero, add_zero]
        have hDadj_0 : D_adj (S₁ (D p.1)) = 0 := by
          rw [hS₁_Dp, ← LinearMap.mem_ker, hker_Dadj]; exact ⟨y₀, hy₀, rfl⟩
        rw [hDadj_0, zero_mul, map_zero]
    refine ⟨0, c, ?_⟩
    have hprod_fr : Module.finrank (ZMod 2) (K₀.prod (⊤ : Submodule (ZMod 2) (ZMod 2))) =
        Module.finrank (ZMod 2) K₀ +
          Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (ZMod 2)) :=
      (Submodule.prodEquiv K₀ (⊤ : Submodule (ZMod 2) (ZMod 2))).finrank_eq.trans
        (Module.finrank_prod (R := ZMod 2) (M := K₀)
          (M' := (⊤ : Submodule (ZMod 2) (ZMod 2))))
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hker_eq, hprod_fr,
      finrank_top, Module.finrank_self, hK₀_rank]
    congr 1; omega

/-- The binary Delsarte–Goethals code $\mathcal{DG}(m, s)$ has exact minimum Hamming distance
$d_{\mathrm{H}}(\mathcal{DG}(m, s)) = 2^{m-1} - 2^{m/2 - 1 + s}$ whenever $m \ge 4$ is even and
$s \le m / 2 - 1$. -/
theorem hammingMinDist_delsarteGoethalsCode {m s : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hs : s ≤ m / 2 - 1) :
    (delsarteGoethalsCode m s).hammingMinDist = 2 ^ (m - 1) - 2 ^ (m / 2 - 1 + s) := by
  classical
  refine le_antisymm ?_ (le_hammingMinDist_delsarteGoethalsCode hm hm4 hs)
  have hn : m - 1 ≠ 0 := by omega
  obtain ⟨u, c, hker⟩ := exists_ker_dgDiffBilinForm_natCard_eq hm hm4 hs
  let V := GaloisField 2 (m - 1) × ZMod 2
  let B := delsarteGoethalsDiffBilinForm m s u 0 c
  have hcardV : Fintype.card V = 2 ^ m :=
    (Fintype.card_eq_nat_card).trans (natCard_delsarteGoethalsCoord (by omega))
  have h0cw : ∀ q : V, delsarteGoethalsCodeword m s 0 0 0 0 0 q = 0 := fun q ↦ by
    simp [delsarteGoethalsCodeword_apply]
  let ψ : LinearMap.ker B →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun h ↦ delsarteGoethalsCodeword m s u c 0 0 0 h.1
      map_add' := fun h₁ h₂ ↦ by
        have hp := delsarteGoethalsCodeword_add_polarize hm hm4 u 0 c 0 0 0 0 0 0 0 h₁.1 h₂.1
        have hB0 : B h₁.1 h₂.1 = 0 := LinearMap.congr_fun h₁.2 h₂.1
        have hw0 : delsarteGoethalsCodeword m s u c 0 0 0 0 = 0 := by
          simp [delsarteGoethalsCodeword_apply]
        simp only [Pi.add_apply, h0cw, add_zero, hw0] at hp
        rw [hB0, add_assoc] at hp
        exact zmod2_eq_of_add_eq_zero hp
      map_smul' := fun r h ↦ by
        rcases zmod2_cases r with rfl | rfl
        · simp [delsarteGoethalsCodeword_apply]
        · simp }
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker B)
  let eCompl := Submodule.prodEquivOfIsCompl (LinearMap.ker B) W hW
  let φ : V →ₗ[ZMod 2] ZMod 2 :=
    (ψ.comp (LinearMap.fst (ZMod 2) (LinearMap.ker B) W)).comp eCompl.symm.toLinearMap
  obtain ⟨a, ha⟩ := exists_trace_mul_eq hn
    (φ.comp (LinearMap.inl (ZMod 2) (GaloisField 2 (m - 1)) (ZMod 2)))
  let d : ZMod 2 := φ (0, 1)
  have hφ_eq : ∀ p : V, φ p =
      Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (a * p.1) + d * p.2 := by
    rintro ⟨x, z⟩
    change φ (x, z) = Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (a * x) + d * z
    have hdecomp : ((x, z) : GaloisField 2 (m - 1) × ZMod 2) =
        (x, 0) + z • ((0 : GaloisField 2 (m - 1)), (1 : ZMod 2)) := by
      ext <;> simp
    have hx : φ (x, 0) = Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (a * x) := (ha x).symm
    rw [hdecomp, map_add, hx, map_smul, smul_eq_mul, mul_comm z]
  have hker_vanish : ∀ h ∈ LinearMap.ker B,
      delsarteGoethalsCodeword m s u c a d 0 h = 0 := by
    intro h hh
    have he : eCompl (⟨h, hh⟩, 0) = h := by simp [eCompl]
    have hsymm_h : eCompl.symm h = (⟨h, hh⟩, 0) := eCompl.symm_apply_eq.mpr he.symm
    have hψ_eq : φ h = ψ ⟨h, hh⟩ := by simp [φ, hsymm_h]
    simp only [delsarteGoethalsCodeword_apply, add_zero]
    have hlin_h := hφ_eq h
    rw [hψ_eq] at hlin_h
    dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk] at hlin_h
    simp only [delsarteGoethalsCodeword_apply, zero_mul, map_zero, add_zero] at hlin_h
    have hsum : (delsarteGoethalsQuadForm m u h.1 +
        Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (u * h.1) * h.2 +
        ∑ j : Fin s, Algebra.trace (ZMod 2) (GaloisField 2 (m - 1))
          (c j * h.1 ^ (2 ^ (j.1 + 1) + 1))) +
        (Algebra.trace (ZMod 2) (GaloisField 2 (m - 1)) (a * h.1) + d * h.2) = 0 := by
      rw [hlin_h, zmod2_add_self]
    convert hsum using 1; ring
  have hsq : (∑ v : V, zmod2Sign (delsarteGoethalsCodeword m s u c a d 0 v)) ^ 2 =
      (2 ^ (m / 2 + s) : ℤ) ^ 2 := by
    have hw0 : delsarteGoethalsCodeword m s u c a d 0 0 = 0 := by
      simp [delsarteGoethalsCodeword_apply]
    have hcond : ∀ h ∈ LinearMap.ker B,
        delsarteGoethalsCodeword m s u c a d 0 h = delsarteGoethalsCodeword m s u c a d 0 0 :=
      fun h hh ↦ (hker_vanish h hh).trans hw0.symm
    have hpol := sq_sum_zmod2Sign_eq_of_ker
      (f := delsarteGoethalsCodeword m s u c a d 0) (B := B)
      (fun p q ↦ by
        have hp := delsarteGoethalsCodeword_add_polarize hm hm4 u 0 c 0 a 0 d 0 0 0 p q
        simp only [Pi.add_apply, h0cw, add_zero] at hp
        exact hp)
      hcond
    rw [hpol, hcardV, hker]
    push_cast; rw [← pow_add, ← pow_mul]; congr 1
    obtain ⟨t, ht_eq⟩ := hm; omega
  have habs : |∑ v : V, zmod2Sign (delsarteGoethalsCodeword m s u c a d 0 v)| =
      (2 ^ (m / 2 + s) : ℤ) := by
    have habs_sq : |∑ v : V, zmod2Sign (delsarteGoethalsCodeword m s u c a d 0 v)| ^ 2 =
        (2 ^ (m / 2 + s) : ℤ) ^ 2 := by
      simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (∑ v : V, zmod2Sign (delsarteGoethalsCodeword m s u c a d 0 v)),
      pow_pos (by omega : (0 : ℤ) < 2) (m / 2 + s)]
  obtain ⟨b, hb_sign⟩ : ∃ b : ZMod 2,
      (∑ v : V, zmod2Sign (delsarteGoethalsCodeword m s u c a d b v)) =
        (2 ^ (m / 2 + s) : ℤ) := by
    rcases abs_cases (∑ v : V, zmod2Sign (delsarteGoethalsCodeword m s u c a d 0 v)) with
      ⟨hpos, _⟩ | ⟨hneg, _⟩
    · exact ⟨0, by linarith⟩
    · refine ⟨1, ?_⟩
      have hsum1 : (∑ v : V, zmod2Sign (delsarteGoethalsCodeword m s u c a d 1 v)) =
          -(∑ v : V, zmod2Sign (delsarteGoethalsCodeword m s u c a d 0 v)) := by
        calc
          (∑ v : V, zmod2Sign (delsarteGoethalsCodeword m s u c a d 1 v)) =
              ∑ v : V, zmod2Sign (delsarteGoethalsCodeword m s u c a d 0 v) * (-1) :=
            Finset.sum_congr rfl fun v _ ↦ by
              have h1v : delsarteGoethalsCodeword m s u c a d 1 v =
                  delsarteGoethalsCodeword m s u c a d 0 v + 1 := by
                simp [delsarteGoethalsCodeword_apply]
              rw [h1v, zmod2Sign_add]
              rfl
          _ = -(∑ v : V, zmod2Sign (delsarteGoethalsCodeword m s u c a d 0 v)) := by
            rw [← Finset.sum_mul, mul_neg_one]
      linarith
  have hrel := sum_zmod2Sign_eq_card_sub_two_mul_hammingNorm
    (delsarteGoethalsCodeword m s u c a d b)
  rw [hcardV, hb_sign] at hrel
  obtain ⟨t, ht_eq⟩ := hm
  have ht : 2 ≤ t := by omega
  have hdiv : m / 2 = t := by omega
  rw [hdiv] at hrel
  push_cast at hrel
  have hpow1 : (2 ^ m : ℤ) = 2 * (2 ^ (m - 1) : ℤ) := by rw [← pow_succ']; congr 1; omega
  have hpow2 : (2 ^ (t + s) : ℤ) = 2 * (2 ^ (t - 1 + s) : ℤ) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow1, hpow2] at hrel
  have hnorm_eq : hammingNorm (delsarteGoethalsCodeword m s u c a d b) =
      2 ^ (m - 1) - 2 ^ (t - 1 + s) := by
    zify [Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : t - 1 + s ≤ m - 1)]
    linarith
  have hne0 : delsarteGoethalsCodeword m s u c a d b ≠ 0 := fun hw ↦ by
    rw [hw, show hammingNorm (0 : V → ZMod 2) = 0 by simp [hammingNorm]] at hnorm_eq
    have hlt : 2 ^ (t - 1 + s) < 2 ^ (m - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hmin_le := Set.hammingMinDist_le_hammingNorm
    (zero_mem_delsarteGoethalsCode m s) (mem_delsarteGoethalsCode_iff.mpr ⟨u, c, a, d, b, rfl⟩) hne0
  rw [hnorm_eq] at hmin_le
  rw [hdiv]
  exact hmin_le

/-- The binary Kerdock code $\mathcal{K}(m)$ has exact minimum Hamming distance
$d_{\mathrm{H}}(\mathcal{K}(m)) = 2^{m-1} - 2^{m/2 - 1}$ for every even $m \ge 4$. -/
theorem hammingMinDist_kerdockCode {m : ℕ} (hm : Even m) (hm4 : 4 ≤ m) :
    (kerdockCode m).hammingMinDist = 2 ^ (m - 1) - 2 ^ (m / 2 - 1) := by
  rw [kerdockCode_def]
  exact hammingMinDist_delsarteGoethalsCode hm hm4 (Nat.zero_le _)

/-! ### Concrete Parameter Witnesses -/

/-- The Kerdock code $\mathcal{K}(4)$ (Nordstrom–Robinson parameters) has block length $16$,
cardinality $256$, and exact minimum Hamming distance $6$. -/
theorem parameters_kerdockCode_four :
    Nat.card (GaloisField 2 (4 - 1) × ZMod 2) = 16 ∧
      Nat.card (kerdockCode 4) = 256 ∧
      (kerdockCode 4).hammingMinDist = 6 :=
  ⟨by simpa using natCard_delsarteGoethalsCoord (m := 4) (by omega),
   by simpa using natCard_kerdockCode (m := 4) ⟨2, rfl⟩ (by omega),
   by simpa using hammingMinDist_kerdockCode (m := 4) ⟨2, rfl⟩ (by omega)⟩

/-- The Delsarte–Goethals code $\mathcal{DG}(4, 1)$ has block length $16$, cardinality $2048$,
and exact minimum Hamming distance $4$. -/
theorem parameters_delsarteGoethalsCode_four_one :
    Nat.card (GaloisField 2 (4 - 1) × ZMod 2) = 16 ∧
      Nat.card (delsarteGoethalsCode 4 1) = 2048 ∧
      (delsarteGoethalsCode 4 1).hammingMinDist = 4 :=
  ⟨by simpa using natCard_delsarteGoethalsCoord (m := 4) (by omega),
   by simpa using natCard_delsarteGoethalsCode (m := 4) (s := 1) ⟨2, rfl⟩ (by omega) (by omega),
   by
    simpa using
      hammingMinDist_delsarteGoethalsCode (m := 4) (s := 1) ⟨2, rfl⟩ (by omega) (by omega)⟩

/-- The Delsarte–Goethals code $\mathcal{DG}(6, 1)$ has block length $64$, cardinality $2^{17}$,
and exact minimum Hamming distance $24$. -/
theorem parameters_delsarteGoethalsCode_six_one :
    Nat.card (GaloisField 2 (6 - 1) × ZMod 2) = 64 ∧
      Nat.card (delsarteGoethalsCode 6 1) = 2 ^ 17 ∧
      (delsarteGoethalsCode 6 1).hammingMinDist = 24 :=
  ⟨by simpa using natCard_delsarteGoethalsCoord (m := 6) (by omega),
   by simpa using natCard_delsarteGoethalsCode (m := 6) (s := 1) ⟨3, rfl⟩ (by omega) (by omega),
   by
    simpa using
      hammingMinDist_delsarteGoethalsCode (m := 6) (s := 1) ⟨3, rfl⟩ (by omega) (by omega)⟩

end InformationTheory
