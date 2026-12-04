module

public import PaperLib.Combinatorics.MatroidHodge.TruncPolyTensor

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Tensor-Product Kähler Package

Decomposes any finite-piece Kähler algebra into an orthogonal direct sum of shifted
truncated-polynomial algebras via primitive Lefschetz strings and deduces
`SatisfiesKahlerPackage.tensorProduct` from `satisfiesKahlerPackage_truncPoly_tensor`.
-/

@[expose] public section

open Finset
open scoped DirectSum TensorProduct Polynomial

namespace GradedAlgebra

/-! ### 4. Lefschetz String Decomposition and General Tensor-Product Kähler Package -/

section GeneralTensorProduct

variable {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

/-- `ℝ`-linear map `TruncPoly ℝ m →ₗ[ℝ] A` sending `mk q ↦ Polynomial.aeval ℓ q * e`,
well-defined whenever `ℓ ^ (m + 1) * e = 0`. -/
private noncomputable def truncPolyActionMap (ℓ e : A) (m : ℕ) (hann : ℓ ^ (m + 1) * e = 0) :
    TruncPoly ℝ m →ₗ[ℝ] A where
  toFun := Quot.lift (fun q : ℝ[X] ↦ Polynomial.aeval ℓ q * e) (by
    intro q₁ q₂ hrel
    have hmem : q₁ - q₂ ∈ Ideal.span ({Polynomial.X ^ (m + 1)} : Set ℝ[X]) :=
      (Submodule.quotientRel_def _).mp hrel
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q', hq'⟩ := hmem
    have hsub : Polynomial.aeval ℓ (q₁ - q₂) * e = 0 := by
      rw [hq', map_mul, map_pow, Polynomial.aeval_X, mul_assoc,
        mul_comm (Polynomial.aeval (R := ℝ) ℓ q'), ← mul_assoc, hann, zero_mul]
    rw [map_sub, sub_mul, sub_eq_zero] at hsub
    exact hsub)
  map_add' := fun x y ↦ by
    obtain ⟨q₁, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q₂, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Polynomial.aeval ℓ (q₁ + q₂) * e =
      Polynomial.aeval ℓ q₁ * e + Polynomial.aeval ℓ q₂ * e
    rw [map_add, add_mul]
  map_smul' := fun c x ↦ by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Polynomial.aeval ℓ (c • q) * e = c • (Polynomial.aeval ℓ q * e)
    rw [map_smul, smul_mul_assoc]

private lemma truncPolyActionMap_mk (ℓ e : A) (m : ℕ) (hann : ℓ ^ (m + 1) * e = 0) (q : ℝ[X]) :
    truncPolyActionMap ℓ e m hann (Ideal.Quotient.mk (truncPolyIdeal ℝ m) q) =
      Polynomial.aeval ℓ q * e := rfl

private lemma truncPolyActionMap_monomial (ℓ e : A) (m : ℕ) (hann : ℓ ^ (m + 1) * e = 0)
    (k : ℕ) (a : ℝ) :
    truncPolyActionMap ℓ e m hann
        (Ideal.Quotient.mk (truncPolyIdeal ℝ m) (Polynomial.monomial k a)) =
      a • (ℓ ^ k * e) := by
  rw [truncPolyActionMap_mk, Polynomial.aeval_monomial, Algebra.smul_def, mul_assoc]

private lemma truncPolyActionMap_intertwine (ℓ e : A) (m : ℕ) (hann : ℓ ^ (m + 1) * e = 0)
    (x : TruncPoly ℝ m) :
    ℓ * truncPolyActionMap ℓ e m hann x =
      truncPolyActionMap ℓ e m hann (truncPolyClass ℝ m * x) := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  change ℓ * truncPolyActionMap ℓ e m hann (Ideal.Quotient.mk _ q) =
    truncPolyActionMap ℓ e m hann (Ideal.Quotient.mk _ (Polynomial.X * q))
  rw [truncPolyActionMap_mk, truncPolyActionMap_mk, map_mul, Polynomial.aeval_X, mul_assoc]

/-- **Orthonormal Primitive Basis Decomposition**: any finite-piece Kähler algebra `(A, 𝒜, d, deg,
ℓ)` vanishing above `d` admits a finite family of primitive homogeneous vectors `e_i ∈ P_ℓ^{s_i}`
(`2 * s_i ≤ d`) that are pairwise `Q_{ℓ, s_i}`-orthogonal, normalized to
`deg(ℓ^{d - 2 s_i} e_i^2) = (-1)^{s_i}`, and whose Lefschetz strings `ℓ^{k - s_i} e_i` span `𝒜 k`
for every `k ≤ d`. -/
private theorem exists_orthonormal_primitive_basis (𝒜 : ℕ → Submodule ℝ A)
    [SetLike.GradedMonoid 𝒜] [∀ k, FiniteDimensional ℝ (𝒜 k)] (d : ℕ)
    (hvan : ∀ k, d < k → 𝒜 k = ⊥) {deg : 𝒜 d →ₗ[ℝ] ℝ} {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hKP : SatisfiesKahlerPackage 𝒜 d deg hℓ) :
    ∃ (ι : Type) (_ : Fintype ι) (s : ι → ℕ) (e : ι → A)
      (he_le : ∀ i, 2 * s i ≤ d) (he_mem : ∀ i, e i ∈ 𝒜 (s i)),
      (∀ i, ℓ ^ (d - 2 * s i + 1) * e i = 0) ∧
      (∀ i j, i ≠ j → ∀ (k₁ k₂ : ℕ) (hk : (k₁ + s i) + (k₂ + s j) = d),
        deg ⟨(ℓ ^ k₁ * e i) * (ℓ ^ k₂ * e j), by
          have h1 := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ k₁) (he_mem i)
          have h2 := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ k₂) (he_mem j)
          have h3 := SetLike.GradedMul.mul_mem h1 h2
          rwa [hk] at h3⟩ = 0) ∧
      (∀ i, deg ⟨ℓ ^ (d - 2 * s i) * (e i * e i),
        pow_sub_two_mul_mul_mem_top 𝒜 d hℓ (he_le i) (he_mem i) (he_mem i)⟩ =
          (-1 : ℝ) ^ s i) ∧
      (∀ (k : ℕ), k ≤ d → ∀ z : 𝒜 k,
        ∃ c : ι → ℝ,
          (∀ i, (k < s i ∨ d - s i < k) → c i = 0) ∧
          z.1 = ∑ i, c i • (ℓ ^ (k - s i) * e i)) := by
  classical
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hb_ex : ∀ p : Fin (d / 2 + 1),
      ∃ b : Module.Basis (Fin (Module.finrank ℝ (kahlerPrimitive 𝒜 d ℓ p.1))) ℝ
          (kahlerPrimitive 𝒜 d ℓ p.1),
        ((lefschetzBilin 𝒜 d deg hℓ p.1 (by omega)).domRestrict₁₂
          (kahlerPrimitive 𝒜 d ℓ p.1) (kahlerPrimitive 𝒜 d ℓ p.1)).IsOrthoᵢ b := by
    intro p
    exact LinearMap.BilinForm.exists_orthogonal_basis
      ⟨fun x y ↦ (isSymm_lefschetzBilin 𝒜 d deg hℓ p.1 (by omega)).eq x.1 y.1⟩
  choose b hb_ortho using hb_ex
  let ι := Σ p : Fin (d / 2 + 1), Fin (Module.finrank ℝ (kahlerPrimitive 𝒜 d ℓ p.1))
  let s : ι → ℕ := fun i ↦ i.1.1
  have hs_le : ∀ i : ι, 2 * s i ≤ d := fun i ↦ by change 2 * i.1.1 ≤ d; have := i.1.2; omega
  let sc : ι → ℝ := fun i ↦
    (Real.sqrt ((-1 : ℝ) ^ i.1.1 *
      lefschetzBilin 𝒜 d deg hℓ i.1.1 (hs_le i) (b i.1 i.2).1 (b i.1 i.2).1))⁻¹
  let e : ι → A := fun i ↦ sc i • ((b i.1 i.2 : kahlerPrimitive 𝒜 d ℓ i.1.1) : 𝒜 i.1.1).1
  have he_mem : ∀ i : ι, e i ∈ 𝒜 (s i) := fun i ↦ Submodule.smul_mem _ _ (b i.1 i.2).1.2
  have he_ann : ∀ i : ι, ℓ ^ (d - 2 * s i + 1) * e i = 0 := fun i ↦ by
    have hp := (mem_kahlerPrimitive_iff 𝒜 d).mp (b i.1 i.2).2
    simp only [e, s, mul_smul_comm, hp, smul_zero]
  have hpos_b : ∀ i : ι,
      0 < (-1 : ℝ) ^ i.1.1 *
        lefschetzBilin 𝒜 d deg hℓ i.1.1 (hs_le i) (b i.1 i.2).1 (b i.1 i.2).1 := by
    intro i
    have hne : (b i.1 i.2).1 ≠ 0 := fun h0 ↦ (b i.1).ne_zero i.2 (Subtype.ext h0)
    exact hKP.2.2 i.1.1 (hs_le i) (b i.1 i.2).1 (b i.1 i.2).2 hne
  have he_norm : ∀ i : ι,
      deg ⟨ℓ ^ (d - 2 * s i) * (e i * e i),
        pow_sub_two_mul_mul_mem_top 𝒜 d hℓ (hs_le i) (he_mem i) (he_mem i)⟩ =
        (-1 : ℝ) ^ s i := by
    intro i
    have hpos := hpos_b i
    set val := lefschetzBilin 𝒜 d deg hℓ i.1.1 (hs_le i) (b i.1 i.2).1 (b i.1 i.2).1
    have hsq : sc i * sc i * ((-1 : ℝ) ^ i.1.1 * val) = 1 := by
      simp only [sc]
      rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hsign2 : (-1 : ℝ) ^ i.1.1 * (-1 : ℝ) ^ i.1.1 = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hvec : (⟨ℓ ^ (d - 2 * s i) * (e i * e i),
        pow_sub_two_mul_mul_mem_top 𝒜 d hℓ (hs_le i) (he_mem i) (he_mem i)⟩ : 𝒜 d) =
        (sc i * sc i) • ⟨ℓ ^ (d - 2 * i.1.1) * ((b i.1 i.2).1.1 * (b i.1 i.2).1.1),
          pow_sub_two_mul_mul_mem_top 𝒜 d hℓ (hs_le i) (b i.1 i.2).1.2 (b i.1 i.2).1.2⟩ := by
      ext
      change ℓ ^ (d - 2 * i.1.1) * ((sc i • (b i.1 i.2).1.1) * (sc i • (b i.1 i.2).1.1)) =
        (sc i * sc i) • (ℓ ^ (d - 2 * i.1.1) * ((b i.1 i.2).1.1 * (b i.1 i.2).1.1))
      rw [smul_mul_smul_comm, mul_smul_comm]
    rw [hvec, map_smul, smul_eq_mul]
    have hval_eq : deg ⟨ℓ ^ (d - 2 * i.1.1) * ((b i.1 i.2).1.1 * (b i.1 i.2).1.1),
        pow_sub_two_mul_mul_mem_top 𝒜 d hℓ (hs_le i) (b i.1 i.2).1.2 (b i.1 i.2).1.2⟩ = val :=
      (lefschetzBilin_apply 𝒜 d deg hℓ i.1.1 (hs_le i) (b i.1 i.2).1 (b i.1 i.2).1).symm
    rw [hval_eq]
    calc sc i * sc i * val
        = ((-1 : ℝ) ^ i.1.1 * (-1 : ℝ) ^ i.1.1) * (sc i * sc i * val) := by
          rw [hsign2, one_mul]
      _ = (-1 : ℝ) ^ i.1.1 * (sc i * sc i * ((-1 : ℝ) ^ i.1.1 * val)) := by ring
      _ = (-1 : ℝ) ^ s i := by rw [hsq, mul_one]
  have hortho : ∀ i j : ι, i ≠ j → ∀ (k₁ k₂ : ℕ) (hk : (k₁ + s i) + (k₂ + s j) = d),
      deg ⟨(ℓ ^ k₁ * e i) * (ℓ ^ k₂ * e j), by
        have h1 := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ k₁) (he_mem i)
        have h2 := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ k₂) (he_mem j)
        have h3 := SetLike.GradedMul.mul_mem h1 h2
        rwa [hk] at h3⟩ = 0 := by
    intro i j hij k₁ k₂ hk
    rcases lt_trichotomy (s i) (s j) with hlt | heq | hgt
    · convert map_zero deg
      have hge : d - 2 * s j + 1 ≤ k₁ + k₂ := by have := hs_le j; omega
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hge
      calc (ℓ ^ k₁ * e i) * (ℓ ^ k₂ * e j)
          = e i * (ℓ ^ (k₁ + k₂) * e j) := by rw [pow_add]; ring
        _ = e i * (ℓ ^ t * (ℓ ^ (d - 2 * s j + 1) * e j)) := by rw [ht, pow_add]; ring
        _ = 0 := by rw [he_ann j, mul_zero, mul_zero]
    · rcases i with ⟨p₁, r₁⟩
      rcases j with ⟨p₂, r₂⟩
      have hp : p₁ = p₂ := Fin.ext heq
      subst hp
      have hr : r₁ ≠ r₂ := fun h ↦ hij (by rw [h])
      have ho := hb_ortho p₁ hr
      simp only [LinearMap.domRestrict₁₂_apply, lefschetzBilin_apply] at ho
      have hvec : (⟨(ℓ ^ k₁ * e ⟨p₁, r₁⟩) * (ℓ ^ k₂ * e ⟨p₁, r₂⟩), by
          have h1 := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ k₁) (he_mem ⟨p₁, r₁⟩)
          have h2 := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ k₂) (he_mem ⟨p₁, r₂⟩)
          have h3 := SetLike.GradedMul.mul_mem h1 h2
          rwa [hk] at h3⟩ : 𝒜 d) =
          (sc ⟨p₁, r₁⟩ * sc ⟨p₁, r₂⟩) •
            ⟨ℓ ^ (d - 2 * p₁.1) * ((b p₁ r₁).1.1 * (b p₁ r₂).1.1),
              pow_sub_two_mul_mul_mem_top 𝒜 d hℓ (hs_le ⟨p₁, r₁⟩)
                (b p₁ r₁).1.2 (b p₁ r₂).1.2⟩ := by
        ext
        rw [SetLike.val_smul]
        simp only [e, mul_smul_comm, smul_mul_assoc, smul_smul]
        congr 1
        · exact mul_comm _ _
        · have hsum : d - 2 * p₁.1 = k₁ + k₂ := by
            change k₁ + p₁.1 + (k₂ + p₁.1) = d at hk; omega
          rw [hsum, pow_add]; ring
      rw [hvec, map_smul, ho, smul_zero]
    · convert map_zero deg
      have hge : d - 2 * s i + 1 ≤ k₁ + k₂ := by have := hs_le i; omega
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hge
      calc (ℓ ^ k₁ * e i) * (ℓ ^ k₂ * e j)
          = e j * (ℓ ^ (k₁ + k₂) * e i) := by rw [pow_add]; ring
        _ = e j * (ℓ ^ t * (ℓ ^ (d - 2 * s i + 1) * e i)) := by rw [ht, pow_add]; ring
        _ = 0 := by rw [he_ann i, mul_zero, mul_zero]
  have hspan_prim : ∀ (p : Fin (d / 2 + 1)) (v : kahlerPrimitive 𝒜 d ℓ p.1),
      ∃ c : ι → ℝ, (∀ i, i.1 ≠ p → c i = 0) ∧ v.1.1 = ∑ i, c i • e i := by
    intro p v
    let c : ι → ℝ := fun i ↦
      if hi : i.1 = p then ((b p).repr v (hi ▸ i.2)) * (sc i)⁻¹ else 0
    refine ⟨c, fun i hi ↦ by simp [c, hi], ?_⟩
    have hv_sum : v = ∑ r, ((b p).repr v r) • b p r := ((b p).sum_repr v).symm
    have hv_val : v.1.1 = ∑ r, ((b p).repr v r) • (b p r).1.1 := by
      have h1 := congrArg (fun u : kahlerPrimitive 𝒜 d ℓ p.1 ↦ u.1.1) hv_sum
      simp only [Submodule.coe_sum, SetLike.val_smul] at h1
      exact h1
    rw [hv_val, Fintype.sum_sigma]
    rw [Finset.sum_eq_single p]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [c, dite_eq_left rfl, e, smul_smul]
      have hsc_ne : sc ⟨p, r⟩ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (hpos_b ⟨p, r⟩))
      rw [mul_assoc, inv_mul_cancel₀ hsc_ne, mul_one]
    · intro p' _ hp'
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp [c, hp']
    · intro h; exact absurd (Finset.mem_univ p) h
  have hspan_le : ∀ (k : ℕ), 2 * k ≤ d → ∀ z : 𝒜 k,
      ∃ c : ι → ℝ, (∀ i, k < s i → c i = 0) ∧ z.1 = ∑ i, c i • (ℓ ^ (k - s i) * e i) := by
    intro k
    induction k with
    | zero =>
      intro hk z
      let p0 : Fin (d / 2 + 1) := ⟨0, by omega⟩
      have hzP : z ∈ kahlerPrimitive 𝒜 d ℓ 0 := by
        rw [kahlerPrimitive_zero_eq_top 𝒜 d (hvan (d + 1) (Nat.lt_succ_self d)) hℓ]; trivial
      obtain ⟨c, hc0, hcz⟩ := hspan_prim p0 ⟨z, hzP⟩
      refine ⟨c, fun i hi ↦ hc0 i (fun h ↦ by
        have : s i = 0 := congrArg Fin.val h; omega), ?_⟩
      rw [hcz]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.1 = p0
      · have hsi : s i = 0 := congrArg Fin.val hi
        simp [hsi]
      · simp [hc0 i hi]
    | succ k ih =>
      intro hk z
      obtain ⟨⟨u, v⟩, huv⟩ :=
        (lefschetzPrimitiveProdEquiv 𝒜 d hKP.2.1 (Nat.succ_pos k) hk).surjective z
      obtain ⟨c₁, hc₁0, hcu⟩ := ih (by omega) u
      let pk : Fin (d / 2 + 1) := ⟨k + 1, by omega⟩
      obtain ⟨c₂, hc₂0, hcv⟩ := hspan_prim pk v
      refine ⟨fun i ↦ c₁ i + c₂ i, fun i hi ↦ by
        dsimp only
        rw [hc₁0 i (by omega), hc₂0 i (fun h ↦ by
          have : s i = k + 1 := congrArg Fin.val h; omega), add_zero], ?_⟩
      have hz_eq : z.1 = ℓ * u.1 + v.1.1 := by
        have h := congrArg Subtype.val huv.symm
        simpa [lefschetzPrimitiveProdEquiv_apply] using h
      rw [hz_eq, hcu, hcv, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hsi : s i ≤ k
      · have hc2 : c₂ i = 0 := hc₂0 i (fun h ↦ by
          have : s i = k + 1 := congrArg Fin.val h; omega)
        dsimp only
        rw [hc2, add_zero, zero_smul, add_zero, mul_smul_comm, ← mul_assoc, ← pow_succ',
          show k - s i + 1 = k + 1 - s i by omega]
      · by_cases heq : s i = k + 1
        · have hc1 : c₁ i = 0 := hc₁0 i (by omega)
          dsimp only
          rw [hc1, zero_add, zero_smul, mul_zero, zero_add, heq, Nat.sub_self, pow_zero, one_mul]
        · have hc1 : c₁ i = 0 := hc₁0 i (by omega)
          have hc2 : c₂ i = 0 := hc₂0 i (fun h ↦ heq (congrArg Fin.val h))
          simp [hc1, hc2]
  have hspan : ∀ (k : ℕ), k ≤ d → ∀ z : 𝒜 k,
      ∃ c : ι → ℝ,
        (∀ i, (k < s i ∨ d - s i < k) → c i = 0) ∧
        z.1 = ∑ i, c i • (ℓ ^ (k - s i) * e i) := by
    intro k hk z
    by_cases h2k : 2 * k ≤ d
    · obtain ⟨c, hc0, hcz⟩ := hspan_le k h2k z
      refine ⟨c, fun i hi ↦ ?_, hcz⟩
      rcases hi with h1 | h2
      · exact hc0 i h1
      · exfalso; have := hs_le i; omega
    · have hk' : 2 * (d - k) ≤ d := by omega
      obtain ⟨w, hw⟩ := (hKP.2.1 (d - k) hk').2
        ⟨z.1, by convert z.2; omega⟩
      obtain ⟨c, hc0, hcw⟩ := hspan_le (d - k) hk' w
      have hz_eq : z.1 = ℓ ^ (d - 2 * (d - k)) * w.1 := by
        have h := congrArg Subtype.val hw.symm
        simpa [coe_lefschetzMap_apply] using h
      refine ⟨c, fun i hi ↦ ?_, ?_⟩
      · rcases hi with h1 | h2
        · exact hc0 i (by omega)
        · exact hc0 i (by omega)
      · rw [hz_eq, hcw, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hsi : s i ≤ d - k
        · rw [mul_smul_comm, ← mul_assoc, ← pow_add,
            show d - 2 * (d - k) + (d - k - s i) = k - s i by omega]
        · rw [hc0 i (by omega), zero_smul, zero_smul, mul_zero]
  exact ⟨ι, inferInstance, s, e, hs_le, he_mem, he_ann, hortho, he_norm, hspan⟩

private lemma truncPolyActionMap_mem_piece {𝒜 : ℕ → Submodule ℝ A} [SetLike.GradedMonoid 𝒜]
    {ℓ e : A} {s m k : ℕ} (hℓ : ℓ ∈ 𝒜 1) (he : e ∈ 𝒜 s) (hann : ℓ ^ (m + 1) * e = 0)
    {x : TruncPoly ℝ m} (hx : x ∈ truncPolyPiece ℝ m k) :
    truncPolyActionMap ℓ e m hann x ∈ 𝒜 (k + s) := by
  obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
  rw [truncPolyActionMap_monomial]
  exact Submodule.smul_mem _ _ (SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ k) he)

private lemma truncPolyActionMap_ortho {𝒜 : ℕ → Submodule ℝ A} [SetLike.GradedMonoid 𝒜]
    {d : ℕ} {deg : 𝒜 d →ₗ[ℝ] ℝ} {ℓ e₁ e₂ : A} {s₁ s₂ m₁ m₂ : ℕ}
    (hℓ : ℓ ∈ 𝒜 1) (he₁ : e₁ ∈ 𝒜 s₁) (he₂ : e₂ ∈ 𝒜 s₂)
    (hann₁ : ℓ ^ (m₁ + 1) * e₁ = 0) (hann₂ : ℓ ^ (m₂ + 1) * e₂ = 0)
    {k₁ k₂ : ℕ} (hk : (k₁ + s₁) + (k₂ + s₂) = d)
    (hortho : deg ⟨(ℓ ^ k₁ * e₁) * (ℓ ^ k₂ * e₂), by
      have h1 := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ k₁) he₁
      have h2 := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ k₂) he₂
      have h3 := SetLike.GradedMul.mul_mem h1 h2; rwa [hk] at h3⟩ = 0)
    {x₁ : TruncPoly ℝ m₁} {x₂ : TruncPoly ℝ m₂}
    (hx₁ : x₁ ∈ truncPolyPiece ℝ m₁ k₁) (hx₂ : x₂ ∈ truncPolyPiece ℝ m₂ k₂) :
    deg ⟨truncPolyActionMap ℓ e₁ m₁ hann₁ x₁ * truncPolyActionMap ℓ e₂ m₂ hann₂ x₂, by
      have h := SetLike.GradedMul.mul_mem (truncPolyActionMap_mem_piece hℓ he₁ hann₁ hx₁)
        (truncPolyActionMap_mem_piece hℓ he₂ hann₂ hx₂)
      rwa [hk] at h⟩ = 0 := by
  obtain ⟨_, ⟨a₁, rfl⟩, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx₁
  obtain ⟨_, ⟨a₂, rfl⟩, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx₂
  have hvec : (⟨truncPolyActionMap ℓ e₁ m₁ hann₁
        (Ideal.Quotient.mk _ (Polynomial.monomial k₁ a₁)) *
      truncPolyActionMap ℓ e₂ m₂ hann₂
        (Ideal.Quotient.mk _ (Polynomial.monomial k₂ a₂)), by
        have h := SetLike.GradedMul.mul_mem
          (truncPolyActionMap_mem_piece hℓ he₁ hann₁ hx₁)
          (truncPolyActionMap_mem_piece hℓ he₂ hann₂ hx₂)
        rwa [hk] at h⟩ : 𝒜 d) =
      (a₁ * a₂) • ⟨(ℓ ^ k₁ * e₁) * (ℓ ^ k₂ * e₂), by
        have h1 := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ k₁) he₁
        have h2 := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ k₂) he₂
        have h3 := SetLike.GradedMul.mul_mem h1 h2; rwa [hk] at h3⟩ := by
    ext
    rw [SetLike.val_smul]
    simp only [truncPolyActionMap_monomial, smul_mul_smul_comm]
  rw [hvec, map_smul, hortho, smul_zero]

private lemma truncPolyActionMap_diag {𝒜 : ℕ → Submodule ℝ A} [SetLike.GradedMonoid 𝒜]
    {d s : ℕ} (hs : 2 * s ≤ d) {deg : 𝒜 d →ₗ[ℝ] ℝ} {ℓ e : A}
    (hℓ : ℓ ∈ 𝒜 1) (he : e ∈ 𝒜 s) (hann : ℓ ^ (d - 2 * s + 1) * e = 0)
    (hnorm : deg ⟨ℓ ^ (d - 2 * s) * (e * e), pow_sub_two_mul_mul_mem_top 𝒜 d hℓ hs he he⟩ =
      (-1 : ℝ) ^ s)
    {k₁ k₂ : ℕ} (hk : k₁ + k₂ = d - 2 * s)
    {x₁ x₂ : TruncPoly ℝ (d - 2 * s)}
    (hx₁ : x₁ ∈ truncPolyPiece ℝ (d - 2 * s) k₁)
    (hx₂ : x₂ ∈ truncPolyPiece ℝ (d - 2 * s) k₂) :
    deg ⟨truncPolyActionMap ℓ e (d - 2 * s) hann x₁ *
        truncPolyActionMap ℓ e (d - 2 * s) hann x₂, by
      have h := SetLike.GradedMul.mul_mem (truncPolyActionMap_mem_piece hℓ he hann hx₁)
        (truncPolyActionMap_mem_piece hℓ he hann hx₂)
      rwa [show k₁ + s + (k₂ + s) = d by omega] at h⟩ =
    (-1 : ℝ) ^ s * truncPolyDeg ℝ (d - 2 * s) ⟨x₁ * x₂, by
      have h := SetLike.GradedMul.mul_mem hx₁ hx₂; rwa [hk] at h⟩ := by
  obtain ⟨_, ⟨a₁, rfl⟩, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx₁
  obtain ⟨_, ⟨a₂, rfl⟩, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx₂
  have hrhs : truncPolyDeg ℝ (d - 2 * s)
      ⟨Ideal.Quotient.mk (truncPolyIdeal ℝ (d - 2 * s)) (Polynomial.monomial k₁ a₁) *
        Ideal.Quotient.mk (truncPolyIdeal ℝ (d - 2 * s)) (Polynomial.monomial k₂ a₂), by
          have h := SetLike.GradedMul.mul_mem hx₁ hx₂; rwa [hk] at h⟩ = a₁ * a₂ := by
    change truncPolyCoeff ℝ _ _ le_rfl
      (Ideal.Quotient.mk _ (Polynomial.monomial k₁ a₁ * Polynomial.monomial k₂ a₂)) = a₁ * a₂
    rw [Polynomial.monomial_mul_monomial, hk, truncPolyCoeff_mk, Polynomial.coeff_monomial_same]
  rw [hrhs]
  have hvec : (⟨truncPolyActionMap ℓ e (d - 2 * s) hann
        (Ideal.Quotient.mk _ (Polynomial.monomial k₁ a₁)) *
      truncPolyActionMap ℓ e (d - 2 * s) hann
        (Ideal.Quotient.mk _ (Polynomial.monomial k₂ a₂)), by
        have h := SetLike.GradedMul.mul_mem (truncPolyActionMap_mem_piece hℓ he hann hx₁)
          (truncPolyActionMap_mem_piece hℓ he hann hx₂)
        rwa [show k₁ + s + (k₂ + s) = d by omega] at h⟩ : 𝒜 d) =
      (a₁ * a₂) • ⟨ℓ ^ (d - 2 * s) * (e * e), pow_sub_two_mul_mul_mem_top 𝒜 d hℓ hs he he⟩ := by
    ext
    rw [SetLike.val_smul]
    simp only [truncPolyActionMap_monomial, smul_mul_smul_comm]
    congr 1; rw [← hk, pow_add]; ring
  rw [hvec, map_smul, smul_eq_mul, hnorm, mul_comm]

private lemma tensorAction_deg {𝒜 : ℕ → Submodule ℝ A} {ℬ : ℕ → Submodule ℝ B}
    {m₁ m₂ s₁ s₂ : ℕ} (fA : TruncPoly ℝ m₁ →ₗ[ℝ] A) (fB : TruncPoly ℝ m₂ →ₗ[ℝ] B)
    (hfA : ∀ i x, x ∈ truncPolyPiece ℝ m₁ i → fA x ∈ 𝒜 (i + s₁))
    (hfB : ∀ j y, y ∈ truncPolyPiece ℝ m₂ j → fB y ∈ ℬ (j + s₂))
    (k : ℕ) (z : TruncPoly ℝ m₁ ⊗[ℝ] TruncPoly ℝ m₂)
    (hz : z ∈ tensorPiece (truncPolyPiece ℝ m₁) (truncPolyPiece ℝ m₂) k) :
    TensorProduct.map fA fB z ∈ tensorPiece 𝒜 ℬ (k + (s₁ + s₂)) := by
  refine Submodule.span_induction
    (p := fun u _ ↦ TensorProduct.map fA fB u ∈ tensorPiece 𝒜 ℬ (k + (s₁ + s₂)))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun c _ _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h1) hz
  rintro _ ⟨i, j, hij, a, ha, b, hb, rfl⟩
  rw [TensorProduct.map_tmul]
  exact tmul_mem_tensorPiece_of_eq (by omega) (hfA i a ha) (hfB j b hb)

private lemma tensorAction_inter {ℓA eA : A} {ℓB eB : B} {m₁ m₂ : ℕ}
    (hannA : ℓA ^ (m₁ + 1) * eA = 0) (hannB : ℓB ^ (m₂ + 1) * eB = 0)
    (z : TruncPoly ℝ m₁ ⊗[ℝ] TruncPoly ℝ m₂) :
    tensorClass ℓA ℓB *
        TensorProduct.map (truncPolyActionMap ℓA eA m₁ hannA)
          (truncPolyActionMap ℓB eB m₂ hannB) z =
      TensorProduct.map (truncPolyActionMap ℓA eA m₁ hannA)
        (truncPolyActionMap ℓB eB m₂ hannB)
        (tensorClass (truncPolyClass ℝ m₁) (truncPolyClass ℝ m₂) * z) := by
  refine TensorProduct.inductionOn z (fun x y ↦ ?_)
    (fun u v hu hv ↦ by rw [map_add, mul_add, mul_add, map_add, hu, hv])
  change (ℓA ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓB) *
      TensorProduct.map (truncPolyActionMap ℓA eA m₁ hannA)
        (truncPolyActionMap ℓB eB m₂ hannB) (x ⊗ₜ[ℝ] y) =
    TensorProduct.map (truncPolyActionMap ℓA eA m₁ hannA)
      (truncPolyActionMap ℓB eB m₂ hannB)
      (((truncPolyClass ℝ m₁) ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] (truncPolyClass ℝ m₂)) * (x ⊗ₜ[ℝ] y))
  simp only [add_mul, TensorProduct.map_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add]
  rw [truncPolyActionMap_intertwine, truncPolyActionMap_intertwine]

private lemma tensorAction_ortho
    {𝒜 : ℕ → Submodule ℝ A} [GradedAlgebra 𝒜]
    {ℬ : ℕ → Submodule ℝ B} [GradedAlgebra ℬ]
    {d₁ d₂ mA₁ mA₂ mB₁ mB₂ sA₁ sA₂ sB₁ sB₂ : ℕ}
    {degA : 𝒜 d₁ →ₗ[ℝ] ℝ} {degB : ℬ d₂ →ₗ[ℝ] ℝ}
    (fA₁ : TruncPoly ℝ mA₁ →ₗ[ℝ] A) (fA₂ : TruncPoly ℝ mA₂ →ₗ[ℝ] A)
    (fB₁ : TruncPoly ℝ mB₁ →ₗ[ℝ] B) (fB₂ : TruncPoly ℝ mB₂ →ₗ[ℝ] B)
    (hfA₁ : ∀ i x, x ∈ truncPolyPiece ℝ mA₁ i → fA₁ x ∈ 𝒜 (i + sA₁))
    (hfA₂ : ∀ i x, x ∈ truncPolyPiece ℝ mA₂ i → fA₂ x ∈ 𝒜 (i + sA₂))
    (hfB₁ : ∀ j y, y ∈ truncPolyPiece ℝ mB₁ j → fB₁ y ∈ ℬ (j + sB₁))
    (hfB₂ : ∀ j y, y ∈ truncPolyPiece ℝ mB₂ j → fB₂ y ∈ ℬ (j + sB₂))
    (hortho : (∀ (i₁ i₂ : ℕ) (hA : (i₁ + sA₁) + (i₂ + sA₂) = d₁)
        (x₁ : TruncPoly ℝ mA₁) (x₂ : TruncPoly ℝ mA₂)
        (hx₁ : x₁ ∈ truncPolyPiece ℝ mA₁ i₁) (hx₂ : x₂ ∈ truncPolyPiece ℝ mA₂ i₂),
        degA ⟨fA₁ x₁ * fA₂ x₂, by
          have h := SetLike.GradedMul.mul_mem (hfA₁ i₁ x₁ hx₁) (hfA₂ i₂ x₂ hx₂)
          rwa [hA] at h⟩ = 0) ∨
      (∀ (j₁ j₂ : ℕ) (hB : (j₁ + sB₁) + (j₂ + sB₂) = d₂)
        (y₁ : TruncPoly ℝ mB₁) (y₂ : TruncPoly ℝ mB₂)
        (hy₁ : y₁ ∈ truncPolyPiece ℝ mB₁ j₁) (hy₂ : y₂ ∈ truncPolyPiece ℝ mB₂ j₂),
        degB ⟨fB₁ y₁ * fB₂ y₂, by
          have h := SetLike.GradedMul.mul_mem (hfB₁ j₁ y₁ hy₁) (hfB₂ j₂ y₂ hy₂)
          rwa [hB] at h⟩ = 0))
    {k₁ k₂ : ℕ} (hk : (k₁ + (sA₁ + sB₁)) + (k₂ + (sA₂ + sB₂)) = d₁ + d₂)
    {z₁ : TruncPoly ℝ mA₁ ⊗[ℝ] TruncPoly ℝ mB₁}
    {z₂ : TruncPoly ℝ mA₂ ⊗[ℝ] TruncPoly ℝ mB₂}
    (hz₁ : z₁ ∈ tensorPiece (truncPolyPiece ℝ mA₁) (truncPolyPiece ℝ mB₁) k₁)
    (hz₂ : z₂ ∈ tensorPiece (truncPolyPiece ℝ mA₂) (truncPolyPiece ℝ mB₂) k₂) :
    tensorDeg 𝒜 ℬ degA degB
      ⟨TensorProduct.map fA₁ fB₁ z₁ * TensorProduct.map fA₂ fB₂ z₂, by
        have h := SetLike.GradedMul.mul_mem
          (tensorAction_deg fA₁ fB₁ hfA₁ hfB₁ k₁ z₁ hz₁)
          (tensorAction_deg fA₂ fB₂ hfA₂ hfB₂ k₂ z₂ hz₂)
        rwa [hk] at h⟩ = 0 := by
  change tensorDegFull 𝒜 ℬ degA degB
    (TensorProduct.map fA₁ fB₁ z₁ * TensorProduct.map fA₂ fB₂ z₂) = 0
  refine Submodule.span_induction
    (p := fun u _ ↦ tensorDegFull 𝒜 ℬ degA degB
      (TensorProduct.map fA₁ fB₁ u * TensorProduct.map fA₂ fB₂ z₂) = 0)
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [map_add, add_mul, h1, h2])
    (fun c _ _ h1 ↦ by simp [map_smul, h1]) hz₁
  rintro _ ⟨i₁, j₁, hij₁, x₁, hx₁, y₁, hy₁, rfl⟩
  rw [TensorProduct.map_tmul]
  refine Submodule.span_induction
    (p := fun v _ ↦ tensorDegFull 𝒜 ℬ degA degB
      ((fA₁ x₁ ⊗ₜ[ℝ] fB₁ y₁) * TensorProduct.map fA₂ fB₂ v) = 0)
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [map_add, mul_add, h1, h2])
    (fun c _ _ h1 ↦ by simp [map_smul, h1]) hz₂
  rintro _ ⟨i₂, j₂, hij₂, x₂, hx₂, y₂, hy₂, rfl⟩
  simp only [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, tensorDegFull_tmul]
  have hA_mem := SetLike.GradedMul.mul_mem (hfA₁ i₁ x₁ hx₁) (hfA₂ i₂ x₂ hx₂)
  have hB_mem := SetLike.GradedMul.mul_mem (hfB₁ j₁ y₁ hy₁) (hfB₂ j₂ y₂ hy₂)
  by_cases hAdeg : (i₁ + sA₁) + (i₂ + sA₂) = d₁
  · have hBdeg : (j₁ + sB₁) + (j₂ + sB₂) = d₂ := by omega
    rw [gradedProj_of_mem 𝒜 (hAdeg ▸ hA_mem), gradedProj_of_mem ℬ (hBdeg ▸ hB_mem)]
    rcases hortho with hA0 | hB0
    · rw [hA0 i₁ i₂ hAdeg x₁ x₂ hx₁ hx₂, zero_mul]
    · rw [hB0 j₁ j₂ hBdeg y₁ y₂ hy₁ hy₂, mul_zero]
  · rw [gradedProj_of_mem_ne 𝒜 hA_mem hAdeg, map_zero, zero_mul]

private lemma tensorAction_diag
    {𝒜 : ℕ → Submodule ℝ A} [GradedAlgebra 𝒜]
    {ℬ : ℕ → Submodule ℝ B} [GradedAlgebra ℬ]
    {d₁ d₂ s₁ s₂ : ℕ} (hs₁ : 2 * s₁ ≤ d₁) (hs₂ : 2 * s₂ ≤ d₂)
    {degA : 𝒜 d₁ →ₗ[ℝ] ℝ} {degB : ℬ d₂ →ₗ[ℝ] ℝ}
    (fA : TruncPoly ℝ (d₁ - 2 * s₁) →ₗ[ℝ] A)
    (fB : TruncPoly ℝ (d₂ - 2 * s₂) →ₗ[ℝ] B)
    (hfA : ∀ i x, x ∈ truncPolyPiece ℝ (d₁ - 2 * s₁) i → fA x ∈ 𝒜 (i + s₁))
    (hfB : ∀ j y, y ∈ truncPolyPiece ℝ (d₂ - 2 * s₂) j → fB y ∈ ℬ (j + s₂))
    (hfA_diag : ∀ (i₁ i₂ : ℕ) (hxi : i₁ + i₂ = d₁ - 2 * s₁)
      (x₁ x₂ : TruncPoly ℝ (d₁ - 2 * s₁))
      (hx₁ : x₁ ∈ truncPolyPiece ℝ (d₁ - 2 * s₁) i₁)
      (hx₂ : x₂ ∈ truncPolyPiece ℝ (d₁ - 2 * s₁) i₂),
      degA ⟨fA x₁ * fA x₂, by
        have h := SetLike.GradedMul.mul_mem (hfA i₁ x₁ hx₁) (hfA i₂ x₂ hx₂)
        rwa [show i₁ + s₁ + (i₂ + s₁) = d₁ by omega] at h⟩ =
      (-1 : ℝ) ^ s₁ * truncPolyDeg ℝ (d₁ - 2 * s₁) ⟨x₁ * x₂, by
        have h := SetLike.GradedMul.mul_mem hx₁ hx₂; rwa [hxi] at h⟩)
    (hfB_diag : ∀ (j₁ j₂ : ℕ) (hyj : j₁ + j₂ = d₂ - 2 * s₂)
      (y₁ y₂ : TruncPoly ℝ (d₂ - 2 * s₂))
      (hy₁ : y₁ ∈ truncPolyPiece ℝ (d₂ - 2 * s₂) j₁)
      (hy₂ : y₂ ∈ truncPolyPiece ℝ (d₂ - 2 * s₂) j₂),
      degB ⟨fB y₁ * fB y₂, by
        have h := SetLike.GradedMul.mul_mem (hfB j₁ y₁ hy₁) (hfB j₂ y₂ hy₂)
        rwa [show j₁ + s₂ + (j₂ + s₂) = d₂ by omega] at h⟩ =
      (-1 : ℝ) ^ s₂ * truncPolyDeg ℝ (d₂ - 2 * s₂) ⟨y₁ * y₂, by
        have h := SetLike.GradedMul.mul_mem hy₁ hy₂; rwa [hyj] at h⟩)
    {k₁ k₂ : ℕ} (hk : k₁ + k₂ = (d₁ - 2 * s₁) + (d₂ - 2 * s₂))
    {z₁ z₂ : TruncPoly ℝ (d₁ - 2 * s₁) ⊗[ℝ] TruncPoly ℝ (d₂ - 2 * s₂)}
    (hz₁ : z₁ ∈ tensorPiece (truncPolyPiece ℝ (d₁ - 2 * s₁))
      (truncPolyPiece ℝ (d₂ - 2 * s₂)) k₁)
    (hz₂ : z₂ ∈ tensorPiece (truncPolyPiece ℝ (d₁ - 2 * s₁))
      (truncPolyPiece ℝ (d₂ - 2 * s₂)) k₂) :
    let _ := truncPolyGradedAlgebra ℝ (d₁ - 2 * s₁)
    let _ := truncPolyGradedAlgebra ℝ (d₂ - 2 * s₂)
    tensorDeg 𝒜 ℬ degA degB
      ⟨TensorProduct.map fA fB z₁ * TensorProduct.map fA fB z₂, by
        have h := SetLike.GradedMul.mul_mem
          (tensorAction_deg fA fB hfA hfB k₁ z₁ hz₁)
          (tensorAction_deg fA fB hfA hfB k₂ z₂ hz₂)
        rwa [show k₁ + (s₁ + s₂) + (k₂ + (s₁ + s₂)) = d₁ + d₂ by omega] at h⟩ =
    (-1 : ℝ) ^ (s₁ + s₂) *
      tensorDeg (truncPolyPiece ℝ (d₁ - 2 * s₁)) (truncPolyPiece ℝ (d₂ - 2 * s₂))
        (truncPolyDeg ℝ (d₁ - 2 * s₁)) (truncPolyDeg ℝ (d₂ - 2 * s₂))
        ⟨z₁ * z₂, by have h := SetLike.GradedMul.mul_mem hz₁ hz₂; rwa [hk] at h⟩ := by
  let _ := truncPolyGradedAlgebra ℝ (d₁ - 2 * s₁)
  let _ := truncPolyGradedAlgebra ℝ (d₂ - 2 * s₂)
  change tensorDegFull 𝒜 ℬ degA degB
      (TensorProduct.map fA fB z₁ * TensorProduct.map fA fB z₂) =
    (-1 : ℝ) ^ (s₁ + s₂) *
      tensorDegFull (truncPolyPiece ℝ (d₁ - 2 * s₁)) (truncPolyPiece ℝ (d₂ - 2 * s₂))
        (truncPolyDeg ℝ (d₁ - 2 * s₁)) (truncPolyDeg ℝ (d₂ - 2 * s₂)) (z₁ * z₂)
  refine Submodule.span_induction
    (p := fun u _ ↦ tensorDegFull 𝒜 ℬ degA degB
        (TensorProduct.map fA fB u * TensorProduct.map fA fB z₂) =
      (-1 : ℝ) ^ (s₁ + s₂) * tensorDegFull _ _ _ _ (u * z₂))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [map_add, add_mul, h1, h2, mul_add])
    (fun c _ _ h1 ↦ by simp [map_smul, h1]; ring) hz₁
  rintro _ ⟨i₁, j₁, hij₁, x₁, hx₁, y₁, hy₁, rfl⟩
  rw [TensorProduct.map_tmul]
  refine Submodule.span_induction
    (p := fun v _ ↦ tensorDegFull 𝒜 ℬ degA degB
        ((fA x₁ ⊗ₜ[ℝ] fB y₁) * TensorProduct.map fA fB v) =
      (-1 : ℝ) ^ (s₁ + s₂) * tensorDegFull _ _ _ _ ((x₁ ⊗ₜ[ℝ] y₁) * v))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [map_add, mul_add, h1, h2])
    (fun c _ _ h1 ↦ by simp [map_smul, h1]; ring) hz₂
  rintro _ ⟨i₂, j₂, hij₂, x₂, hx₂, y₂, hy₂, rfl⟩
  simp only [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, tensorDegFull_tmul]
  have hA_mem := SetLike.GradedMul.mul_mem (hfA i₁ x₁ hx₁) (hfA i₂ x₂ hx₂)
  have hB_mem := SetLike.GradedMul.mul_mem (hfB j₁ y₁ hy₁) (hfB j₂ y₂ hy₂)
  have hx_mem := SetLike.GradedMul.mul_mem hx₁ hx₂
  have hy_mem := SetLike.GradedMul.mul_mem hy₁ hy₂
  by_cases hxi : i₁ + i₂ = d₁ - 2 * s₁
  · have hyj : j₁ + j₂ = d₂ - 2 * s₂ := by omega
    have hAdeg : (i₁ + s₁) + (i₂ + s₁) = d₁ := by omega
    have hBdeg : (j₁ + s₂) + (j₂ + s₂) = d₂ := by omega
    have hx_top : x₁ * x₂ ∈ truncPolyPiece ℝ (d₁ - 2 * s₁) (d₁ - 2 * s₁) := by rwa [hxi] at hx_mem
    have hy_top : y₁ * y₂ ∈ truncPolyPiece ℝ (d₂ - 2 * s₂) (d₂ - 2 * s₂) := by rwa [hyj] at hy_mem
    rw [gradedProj_of_mem 𝒜 (hAdeg ▸ hA_mem), gradedProj_of_mem ℬ (hBdeg ▸ hB_mem),
      gradedProj_of_mem (truncPolyPiece ℝ (d₁ - 2 * s₁)) hx_top,
      gradedProj_of_mem (truncPolyPiece ℝ (d₂ - 2 * s₂)) hy_top]
    rw [hfA_diag i₁ i₂ hxi x₁ x₂ hx₁ hx₂, hfB_diag j₁ j₂ hyj y₁ y₂ hy₁ hy₂, pow_add]
    ring
  · have hAdeg : (i₁ + s₁) + (i₂ + s₁) ≠ d₁ := by omega
    rw [gradedProj_of_mem_ne 𝒜 hA_mem hAdeg,
      gradedProj_of_mem_ne (truncPolyPiece ℝ (d₁ - 2 * s₁)) hx_mem hxi,
      map_zero, map_zero, zero_mul, zero_mul, mul_zero]

private lemma tensorAction_surj
    {𝒜 : ℕ → Submodule ℝ A} {ℬ : ℕ → Submodule ℝ B}
    {d₁ d₂ : ℕ} (hvanA : ∀ k, d₁ < k → 𝒜 k = ⊥) (hvanB : ∀ k, d₂ < k → ℬ k = ⊥)
    {ℓA : A} {ℓB : B}
    {ιA ιB : Type} [Fintype ιA] [Fintype ιB]
    {sA : ιA → ℕ} {eA : ιA → A} {sB : ιB → ℕ} {eB : ιB → B}
    (heA_ann : ∀ i, ℓA ^ (d₁ - 2 * sA i + 1) * eA i = 0)
    (heB_ann : ∀ j, ℓB ^ (d₂ - 2 * sB j + 1) * eB j = 0)
    (hspanA : ∀ (k : ℕ), k ≤ d₁ → ∀ z : 𝒜 k, ∃ c : ιA → ℝ,
      (∀ i, (k < sA i ∨ d₁ - sA i < k) → c i = 0) ∧
      z.1 = ∑ i, c i • (ℓA ^ (k - sA i) * eA i))
    (hspanB : ∀ (k : ℕ), k ≤ d₂ → ∀ z : ℬ k, ∃ c : ιB → ℝ,
      (∀ j, (k < sB j ∨ d₂ - sB j < k) → c j = 0) ∧
      z.1 = ∑ j, c j • (ℓB ^ (k - sB j) * eB j))
    (k : ℕ) (_hk : k ≤ d₁ + d₂) (z : tensorPiece 𝒜 ℬ k) :
    ∃ x : ∀ p : ιA × ιB, TruncPoly ℝ (d₁ - 2 * sA p.1) ⊗[ℝ] TruncPoly ℝ (d₂ - 2 * sB p.2),
      (∀ p, (sA p.1 + sB p.2 ≤ k → x p ∈ tensorPiece (truncPolyPiece ℝ (d₁ - 2 * sA p.1))
        (truncPolyPiece ℝ (d₂ - 2 * sB p.2)) (k - (sA p.1 + sB p.2))) ∧
        (k < sA p.1 + sB p.2 → x p = 0)) ∧
      z.1 = ∑ p : ιA × ιB,
        TensorProduct.map
          (truncPolyActionMap ℓA (eA p.1) (d₁ - 2 * sA p.1) (heA_ann p.1))
          (truncPolyActionMap ℓB (eB p.2) (d₂ - 2 * sB p.2) (heB_ann p.2)) (x p) := by
  classical
  let fProd : ∀ p : ιA × ιB,
      TruncPoly ℝ (d₁ - 2 * sA p.1) ⊗[ℝ] TruncPoly ℝ (d₂ - 2 * sB p.2) →ₗ[ℝ] A ⊗[ℝ] B :=
    fun p ↦ TensorProduct.map
      (truncPolyActionMap ℓA (eA p.1) (d₁ - 2 * sA p.1) (heA_ann p.1))
      (truncPolyActionMap ℓB (eB p.2) (d₂ - 2 * sB p.2) (heB_ann p.2))
  let S : Submodule ℝ (A ⊗[ℝ] B) :=
    { carrier := {w : A ⊗[ℝ] B |
        ∃ x : ∀ p : ιA × ιB, TruncPoly ℝ (d₁ - 2 * sA p.1) ⊗[ℝ] TruncPoly ℝ (d₂ - 2 * sB p.2),
          (∀ p, (sA p.1 + sB p.2 ≤ k → x p ∈ tensorPiece (truncPolyPiece ℝ (d₁ - 2 * sA p.1))
            (truncPolyPiece ℝ (d₂ - 2 * sB p.2)) (k - (sA p.1 + sB p.2))) ∧
            (k < sA p.1 + sB p.2 → x p = 0)) ∧
          w = ∑ p, fProd p (x p)}
      zero_mem' := ⟨0, fun _ ↦ ⟨fun _ ↦ Submodule.zero_mem _, fun _ ↦ rfl⟩, by simp⟩
      add_mem' := by
        rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
        refine ⟨fun p ↦ x₁ p + x₂ p, fun p ↦ ⟨fun h ↦ Submodule.add_mem _ ((hx₁ p).1 h)
          ((hx₂ p).1 h), fun h ↦ by simp [(hx₁ p).2 h, (hx₂ p).2 h]⟩, ?_⟩
        simp [map_add, Finset.sum_add_distrib]
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        refine ⟨fun p ↦ c • x p, fun p ↦ ⟨fun h ↦ Submodule.smul_mem _ c ((hx p).1 h),
          fun h ↦ by simp [(hx p).2 h]⟩, ?_⟩
        simp [map_smul, Finset.smul_sum] }
  have hle : tensorPiece 𝒜 ℬ k ≤ S := by
    intro w hw
    refine Submodule.span_induction (p := fun u _ ↦ u ∈ S) ?_ S.zero_mem
      (fun _ _ _ _ ↦ S.add_mem) (fun c _ _ ↦ S.smul_mem c) hw
    rintro _ ⟨k₁, k₂, hk₁₂, a, ha, b, hb, rfl⟩
    by_cases h1 : d₁ < k₁
    · rw [hvanA k₁ h1, Submodule.mem_bot] at ha
      rw [ha, TensorProduct.zero_tmul]; exact S.zero_mem
    · by_cases h2 : d₂ < k₂
      · rw [hvanB k₂ h2, Submodule.mem_bot] at hb
        rw [hb, TensorProduct.tmul_zero]; exact S.zero_mem
      · obtain ⟨cA, hcA0, hca⟩ := hspanA k₁ (by omega) ⟨a, ha⟩
        obtain ⟨cB, hcB0, hcb⟩ := hspanB k₂ (by omega) ⟨b, hb⟩
        let x : ∀ p : ιA × ιB,
            TruncPoly ℝ (d₁ - 2 * sA p.1) ⊗[ℝ] TruncPoly ℝ (d₂ - 2 * sB p.2) := fun p ↦
          if sA p.1 ≤ k₁ ∧ sB p.2 ≤ k₂ then
            Ideal.Quotient.mk (truncPolyIdeal ℝ (d₁ - 2 * sA p.1))
              (Polynomial.monomial (k₁ - sA p.1) (cA p.1)) ⊗ₜ[ℝ]
            Ideal.Quotient.mk (truncPolyIdeal ℝ (d₂ - 2 * sB p.2))
              (Polynomial.monomial (k₂ - sB p.2) (cB p.2))
          else 0
        refine ⟨x, fun p ↦ ⟨fun _hsk ↦ ?_, fun hlt ↦ ?_⟩, ?_⟩
        · by_cases hcond : sA p.1 ≤ k₁ ∧ sB p.2 ≤ k₂
          · rw [show x p = _ from ite_eq_left hcond]
            exact tmul_mem_tensorPiece_of_eq (by omega)
              (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ ⟨cA p.1, rfl⟩)
              (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ ⟨cB p.2, rfl⟩)
          · rw [show x p = 0 from ite_eq_right hcond]
            exact Submodule.zero_mem _
        · exact ite_eq_right (by omega)
        · change (⟨a, ha⟩ : 𝒜 k₁).1 ⊗ₜ[ℝ] (⟨b, hb⟩ : ℬ k₂).1 = _
          rw [hca, hcb, TensorProduct.sum_tmul, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hcond : sA i ≤ k₁ ∧ sB j ≤ k₂
          · have hxij : x (i, j) =
                Ideal.Quotient.mk (truncPolyIdeal ℝ (d₁ - 2 * sA i))
                  (Polynomial.monomial (k₁ - sA i) (cA i)) ⊗ₜ[ℝ]
                Ideal.Quotient.mk (truncPolyIdeal ℝ (d₂ - 2 * sB j))
                  (Polynomial.monomial (k₂ - sB j) (cB j)) := ite_eq_left hcond
            rw [hxij]
            dsimp only [fProd]
            rw [TensorProduct.map_tmul, truncPolyActionMap_monomial, truncPolyActionMap_monomial]
          · have hxij : x (i, j) = 0 := ite_eq_right hcond
            rw [hxij, map_zero]
            rcases not_and_or.mp hcond with hi | hj
            · rw [hcA0 i (Or.inl (by omega)), zero_smul, TensorProduct.zero_tmul]
            · rw [hcB0 j (Or.inl (by omega)), zero_smul, TensorProduct.tmul_zero]
  exact hle z.2

/-- **Tensor-Product Kähler Package**: if `(A, 𝒜, d₁, degA, ℓA)` and `(B, ℬ, d₂, degB, ℓB)` are
internally `ℕ`-graded finite-piece real algebras vanishing above `d₁`, `d₂` that both satisfy the
Kähler package, then `A ⊗[ℝ] B` satisfies the Kähler package of top degree `d₁ + d₂` with degree
map `tensorDeg` and hyperplane class `ℓA ⊗ₜ 1 + 1 ⊗ₜ ℓB`. -/
theorem SatisfiesKahlerPackage.tensorProduct
    {𝒜 : ℕ → Submodule ℝ A} [GradedAlgebra 𝒜] [∀ k, FiniteDimensional ℝ (𝒜 k)]
    {ℬ : ℕ → Submodule ℝ B} [GradedAlgebra ℬ] [∀ k, FiniteDimensional ℝ (ℬ k)]
    {d₁ d₂ : ℕ} (hvanA : ∀ k, d₁ < k → 𝒜 k = ⊥) (hvanB : ∀ k, d₂ < k → ℬ k = ⊥)
    {degA : 𝒜 d₁ →ₗ[ℝ] ℝ} {degB : ℬ d₂ →ₗ[ℝ] ℝ}
    {ℓA : A} {ℓB : B} {hℓA : ℓA ∈ 𝒜 1} {hℓB : ℓB ∈ ℬ 1}
    (hKPA : SatisfiesKahlerPackage 𝒜 d₁ degA hℓA)
    (hKPB : SatisfiesKahlerPackage ℬ d₂ degB hℓB) :
    SatisfiesKahlerPackage (tensorPiece 𝒜 ℬ) (d₁ + d₂)
      (tensorDeg 𝒜 ℬ degA degB) (tensorClass_mem_one hℓA hℓB) := by
  classical
  obtain ⟨ιA, hfinA, sA, eA, hsA_le, heA_mem, heA_ann, horthoA, heA_norm, hspanA⟩ :=
    exists_orthonormal_primitive_basis 𝒜 d₁ hvanA hKPA
  obtain ⟨ιB, hfinB, sB, eB, hsB_le, heB_mem, heB_ann, horthoB, heB_norm, hspanB⟩ :=
    exists_orthonormal_primitive_basis ℬ d₂ hvanB hKPB
  let fA : ∀ i : ιA, TruncPoly ℝ (d₁ - 2 * sA i) →ₗ[ℝ] A :=
    fun i ↦ truncPolyActionMap ℓA (eA i) (d₁ - 2 * sA i) (heA_ann i)
  let fB : ∀ j : ιB, TruncPoly ℝ (d₂ - 2 * sB j) →ₗ[ℝ] B :=
    fun j ↦ truncPolyActionMap ℓB (eB j) (d₂ - 2 * sB j) (heB_ann j)
  have hfA_deg : ∀ (i : ιA) (k : ℕ) (x : TruncPoly ℝ (d₁ - 2 * sA i)),
      x ∈ truncPolyPiece ℝ (d₁ - 2 * sA i) k → fA i x ∈ 𝒜 (k + sA i) :=
    fun i _ _ hx ↦ truncPolyActionMap_mem_piece hℓA (heA_mem i) (heA_ann i) hx
  have hfB_deg : ∀ (j : ιB) (k : ℕ) (y : TruncPoly ℝ (d₂ - 2 * sB j)),
      y ∈ truncPolyPiece ℝ (d₂ - 2 * sB j) k → fB j y ∈ ℬ (k + sB j) :=
    fun j _ _ hy ↦ truncPolyActionMap_mem_piece hℓB (heB_mem j) (heB_ann j) hy
  let fProd : ∀ p : ιA × ιB,
      TruncPoly ℝ (d₁ - 2 * sA p.1) ⊗[ℝ] TruncPoly ℝ (d₂ - 2 * sB p.2) →ₗ[ℝ] A ⊗[ℝ] B :=
    fun p ↦ TensorProduct.map (fA p.1) (fB p.2)
  let _ := fun p : ιA × ιB ↦ truncPolyGradedAlgebra ℝ (d₁ - 2 * sA p.1)
  let _ := fun p : ιA × ιB ↦ truncPolyGradedAlgebra ℝ (d₂ - 2 * sB p.2)
  exact satisfiesKahlerPackage_of_orthoDirectSum (tensorPiece 𝒜 ℬ) (d₁ + d₂)
    (fun p : ιA × ιB ↦
      tensorPiece (truncPolyPiece ℝ (d₁ - 2 * sA p.1)) (truncPolyPiece ℝ (d₂ - 2 * sB p.2)))
    (fun p : ιA × ιB ↦ (d₁ - 2 * sA p.1) + (d₂ - 2 * sB p.2))
    (fun p : ιA × ιB ↦ sA p.1 + sB p.2)
    (fun p ↦ by have := hsA_le p.1; have := hsB_le p.2; omega)
    (fun p k hk ↦ tensorPiece_eq_bot_of_gt
      (fun i hi ↦ truncPolyPiece_eq_bot_of_gt ℝ _ hi)
      (fun j hj ↦ truncPolyPiece_eq_bot_of_gt ℝ _ hj) hk)
    (tensorDeg 𝒜 ℬ degA degB) (tensorClass_mem_one hℓA hℓB)
    (fun p ↦ tensorDeg (truncPolyPiece ℝ (d₁ - 2 * sA p.1))
      (truncPolyPiece ℝ (d₂ - 2 * sB p.2))
      (truncPolyDeg ℝ (d₁ - 2 * sA p.1)) (truncPolyDeg ℝ (d₂ - 2 * sB p.2)))
    (fun p ↦ tensorClass (truncPolyClass ℝ (d₁ - 2 * sA p.1))
      (truncPolyClass ℝ (d₂ - 2 * sB p.2)))
    (fun p ↦ tensorClass_mem_one (truncPolyClass_mem_one ℝ _) (truncPolyClass_mem_one ℝ _))
    fProd
    (fun p k z hz ↦ tensorAction_deg (fA p.1) (fB p.2) (hfA_deg p.1) (hfB_deg p.2) k z hz)
    (fun p z ↦ tensorAction_inter (heA_ann p.1) (heB_ann p.2) z)
    (fun p₁ p₂ hne _ _ hk _ _ hz₁ hz₂ ↦
      tensorAction_ortho (fA p₁.1) (fA p₂.1) (fB p₁.2) (fB p₂.2)
        (hfA_deg p₁.1) (hfA_deg p₂.1) (hfB_deg p₁.2) (hfB_deg p₂.2)
        (if hp1 : p₁.1 = p₂.1 then
          Or.inr fun j₁ j₂ hB _ _ hy₁ hy₂ ↦
            truncPolyActionMap_ortho hℓB (heB_mem p₁.2) (heB_mem p₂.2)
              (heB_ann p₁.2) (heB_ann p₂.2) hB
              (horthoB p₁.2 p₂.2 (fun h ↦ hne (Prod.ext hp1 h)) j₁ j₂ hB) hy₁ hy₂
        else
          Or.inl fun i₁ i₂ hA _ _ hx₁ hx₂ ↦
            truncPolyActionMap_ortho hℓA (heA_mem p₁.1) (heA_mem p₂.1)
              (heA_ann p₁.1) (heA_ann p₂.1) hA
              (horthoA p₁.1 p₂.1 hp1 i₁ i₂ hA) hx₁ hx₂)
        hk hz₁ hz₂)
    (fun p _ _ hk _ _ hz₁ hz₂ ↦
      tensorAction_diag (hsA_le p.1) (hsB_le p.2) (fA p.1) (fB p.2)
        (hfA_deg p.1) (hfB_deg p.2)
        (fun _ _ hxi _ _ hx₁ hx₂ ↦
          truncPolyActionMap_diag (hsA_le p.1) hℓA (heA_mem p.1) (heA_ann p.1)
            (heA_norm p.1) hxi hx₁ hx₂)
        (fun _ _ hyj _ _ hy₁ hy₂ ↦
          truncPolyActionMap_diag (hsB_le p.2) hℓB (heB_mem p.2) (heB_ann p.2)
            (heB_norm p.2) hyj hy₁ hy₂)
        hk hz₁ hz₂)
    (tensorAction_surj hvanA hvanB heA_ann heB_ann hspanA hspanB)
    (fun p ↦ satisfiesKahlerPackage_truncPoly_tensor (d₁ - 2 * sA p.1) (d₂ - 2 * sB p.2))

end GeneralTensorProduct

end GradedAlgebra

