module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.MetricSpace.Basic

/-!
# Asano–Ruelle Contraction Lemma

This module proves the Asano–Ruelle contraction lemma for complex multi-affine polynomials under
standard Lean axioms: if a multi-affine polynomial
`P(z) = ∑ I ⊆ [m], F(I) * ∏ ℓ ∈ I, z ℓ` vanishes only when `z ℓ ∈ K ℓ` for some `ℓ`, where each
`K ℓ ⊆ ℂ` is closed and `0 ∉ K ℓ`, then contracting a disjoint family of subsets `I₁, …, Iₙ` of
`[m]` yields a multi-affine polynomial `Q(w) = ∑ J ⊆ [n], F(⋃ j ∈ J, I j) * ∏ j ∈ J, w j` that
vanishes only when `w j ∈ (-1) ^ (|I j| + 1) • ∏ ℓ ∈ I j, K ℓ` for some `j`.

## Main definitions

* `PaperLib.Analysis.Polynomial.setMul`: pointwise (Minkowski) product of two subsets of `ℂ`.
* `PaperLib.Analysis.Polynomial.setFinsetProd`: pointwise product of a family of subsets of `ℂ`
  indexed by a `Finset`.
* `PaperLib.Analysis.Polynomial.multiAffineEval`: evaluation of a multi-affine polynomial given by
  its subset-coefficient map `F : Finset ι → ℂ`.

## Main results

* `PaperLib.Analysis.Polynomial.asanoRuelle_twoVar`: the two-variable contraction step for
  `a₀ + a₁ z₁ + a₂ z₂ + a₃ z₁ z₂` on closed sets `K₁, K₂ ⊆ ℂ` not containing `0`.
* `PaperLib.Analysis.Polynomial.asanoRuelle_contraction`: the full Asano–Ruelle contraction lemma
  for an arbitrary finite partition of variables into disjoint `Finset` blocks.

## References

* T. Asano, *Theorems on the partition functions of the Heisenberg ferromagnets*,
  J. Phys. Soc. Jpn. **29** (1970), no. 2, 350–359.
* D. Ruelle, *Extension of the Lee–Yang circle theorem*,
  Phys. Rev. Lett. **26** (1971), no. 6, 303–304. doi:10.1103/PhysRevLett.26.303.
-/

public section

namespace PaperLib.Analysis.Polynomial

open Finset

/-! ### Pointwise (Minkowski) products of subsets of `ℂ` -/

/-- Pointwise (Minkowski) product of two subsets of `ℂ`. -/
@[expose]
def setMul (A B : Set ℂ) : Set ℂ :=
  {w | ∃ x ∈ A, ∃ y ∈ B, w = x * y}

/-- Pointwise product of a family of subsets of `ℂ` indexed by a `Finset`. -/
@[expose]
def setFinsetProd {ι : Type*} (s : Finset ι) (K : ι → Set ℂ) : Set ℂ :=
  {w | ∃ x : ι → ℂ, (∀ i ∈ s, x i ∈ K i) ∧ w = ∏ i ∈ s, x i}

/-- Pointwise negation/scaling by `(-1) ^ k` of a subset of `ℂ`. -/
@[expose]
def signedSet (k : ℕ) (A : Set ℂ) : Set ℂ :=
  {w | ∃ x ∈ A, w = (-1 : ℂ) ^ k * x}

theorem mem_setMul_iff {A B : Set ℂ} {w : ℂ} :
    w ∈ setMul A B ↔ ∃ x ∈ A, ∃ y ∈ B, w = x * y :=
  Iff.rfl

theorem mem_setFinsetProd_iff {ι : Type*} {s : Finset ι} {K : ι → Set ℂ} {w : ℂ} :
    w ∈ setFinsetProd s K ↔ ∃ x : ι → ℂ, (∀ i ∈ s, x i ∈ K i) ∧ w = ∏ i ∈ s, x i :=
  Iff.rfl

theorem mem_signedSet_iff {k : ℕ} {A : Set ℂ} {w : ℂ} :
    w ∈ signedSet k A ↔ ∃ x ∈ A, w = (-1 : ℂ) ^ k * x :=
  Iff.rfl

@[simp]
theorem setFinsetProd_empty {ι : Type*} (K : ι → Set ℂ) :
    setFinsetProd (∅ : Finset ι) K = {1} := by
  ext w
  simp only [mem_setFinsetProd_iff, notMem_empty, IsEmpty.forall_iff, implies_true,
    prod_empty, true_and, exists_const, Set.mem_singleton_iff]

@[simp]
theorem setFinsetProd_singleton {ι : Type*} (i : ι) (K : ι → Set ℂ) :
    setFinsetProd ({i} : Finset ι) K = K i := by
  ext w
  simp only [mem_setFinsetProd_iff, mem_singleton, forall_eq, prod_singleton]
  exact ⟨fun ⟨x, hx, hw⟩ => hw.symm ▸ hx, fun hw => ⟨fun _ => w, hw, rfl⟩⟩

theorem setFinsetProd_insert {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s)
    (K : ι → Set ℂ) :
    setFinsetProd (insert a s) K = setMul (K a) (setFinsetProd s K) := by
  ext w
  simp only [mem_setFinsetProd_iff, mem_setMul_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x a, hx a (mem_insert_self a s), ∏ i ∈ s, x i,
      ⟨x, fun i hi => hx i (mem_insert_of_mem hi), rfl⟩, prod_insert ha⟩
  · rintro ⟨y, hy, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨fun i => if i = a then y else x i, fun i hi => ?_, ?_⟩
    · rcases mem_insert.mp hi with rfl | his
      · simpa only [↓reduceIte] using hy
      · have hne : i ≠ a := fun h => ha (h ▸ his)
        simpa only [hne, ↓reduceIte] using hx i his
    · rw [prod_insert ha]
      simp only [↓reduceIte]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      simp only [hne, ↓reduceIte]

theorem signedSet_one_eq_neg {A : Set ℂ} :
    signedSet 1 A = {w | ∃ x ∈ A, w = -x} := by
  ext w
  simp [mem_signedSet_iff]

theorem signedSet_two_eq_self {A : Set ℂ} :
    signedSet 2 A = A := by
  ext w
  simp [mem_signedSet_iff]

theorem zero_notMem_setMul {A B : Set ℂ} (hA : (0 : ℂ) ∉ A) (hB : (0 : ℂ) ∉ B) :
    (0 : ℂ) ∉ setMul A B := by
  rintro ⟨x, hx, y, hy, h0⟩
  rcases mul_eq_zero.mp h0.symm with rfl | rfl
  · exact hA hx
  · exact hB hy

theorem zero_notMem_signedSet {k : ℕ} {A : Set ℂ} (hA : (0 : ℂ) ∉ A) :
    (0 : ℂ) ∉ signedSet k A := by
  rintro ⟨x, hx, h0⟩
  have hpow : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rcases mul_eq_zero.mp h0.symm with h | rfl
  · exact hpow h
  · exact hA hx

theorem zero_notMem_setFinsetProd {ι : Type*} {s : Finset ι} {K : ι → Set ℂ}
    (hK : ∀ i ∈ s, (0 : ℂ) ∉ K i) : (0 : ℂ) ∉ setFinsetProd s K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [setFinsetProd_empty]
    simp
  | insert a s ha ih =>
    rw [setFinsetProd_insert ha]
    exact zero_notMem_setMul (hK a (mem_insert_self a s))
      (ih fun i hi => hK i (mem_insert_of_mem hi))

/-- Every closed subset of `ℂ` not containing `0` is uniformly bounded away from `0`. -/
theorem exists_pos_norm_le_of_isClosed_zero_notMem {A : Set ℂ}
    (hA : IsClosed A) (h0 : (0 : ℂ) ∉ A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ A, ε ≤ ‖z‖ := by
  have hopen : IsOpen Aᶜ := hA.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  refine ⟨ε, hε, fun z hz => ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : z ∈ Metric.ball (0 : ℂ) ε := by
    simpa only [Metric.mem_ball, dist_zero_right] using hlt
  exact hball hmem hz

/-- Pointwise product of two closed subsets of `ℂ` not containing `0` is closed. -/
theorem isClosed_setMul {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B)
    (h0A : (0 : ℂ) ∉ A) (h0B : (0 : ℂ) ∉ B) : IsClosed (setMul A B) := by
  obtain ⟨εA, hεA, hA_lb⟩ := exists_pos_norm_le_of_isClosed_zero_notMem hA h0A
  obtain ⟨εB, hεB, hB_lb⟩ := exists_pos_norm_le_of_isClosed_zero_notMem hB h0B
  rw [← isSeqClosed_iff_isClosed]
  intro u w hu hlim
  choose x hx y hy hxy using hu
  have hxbdd : ∃ R, ∀ n, ‖x n‖ ≤ R := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
    let M : ℝ := max (‖w‖ + 1) ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun n => ‖u n‖)
    refine ⟨(M + 1) / εB, fun n => ?_⟩
    have hn : ‖u n‖ ≤ M := by
      by_cases hle : n ≤ N
      · refine le_trans ?_ (le_max_right _ _)
        exact Finset.le_sup' (f := fun k => ‖u k‖) (Finset.mem_range.mpr (by omega))
      · refine le_trans ?_ (le_max_left _ _)
        have hd : ‖u n - w‖ < 1 := by simpa only [dist_eq_norm] using hN n (by omega)
        have htri := norm_sub_le (u n - w) (-w)
        simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
        linarith
    have hypos : εB ≤ ‖y n‖ := hB_lb (y n) (hy n)
    have hynz : 0 < ‖y n‖ := lt_of_lt_of_le hεB hypos
    rw [le_div_iff₀ hεB]
    calc ‖x n‖ * εB ≤ ‖x n‖ * ‖y n‖ := by gcongr
      _ = ‖u n‖ := by rw [hxy n, norm_mul]
      _ ≤ M + 1 := by linarith
  obtain ⟨R, hR⟩ := hxbdd
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  have hxmem : ∀ n, x n ∈ Metric.closedBall (0 : ℂ) R := fun n => by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR n
  obtain ⟨x₀, -, φ, hφmono, hφlim⟩ := hcomp.tendsto_subseq hxmem
  have hx₀A : x₀ ∈ A := hA.mem_of_tendsto hφlim (Filter.Eventually.of_forall fun n => hx (φ n))
  have hx₀nz : x₀ ≠ 0 := fun h => h0A (h ▸ hx₀A)
  have huφ : Filter.Tendsto (u ∘ φ) Filter.atTop (nhds w) := hlim.comp hφmono.tendsto_atTop
  have hyφ : Filter.Tendsto (fun n => u (φ n) / x (φ n)) Filter.atTop (nhds (w / x₀)) :=
    huφ.div hφlim hx₀nz
  have hy_eq : (fun n => u (φ n) / x (φ n)) = y ∘ φ := by
    funext n
    have hxnz : x (φ n) ≠ 0 := fun h => h0A (h ▸ hx (φ n))
    simp only [Function.comp_apply, hxy (φ n), mul_div_cancel_left₀ _ hxnz]
  rw [hy_eq] at hyφ
  have hy₀B : w / x₀ ∈ B := hB.mem_of_tendsto hyφ (Filter.Eventually.of_forall fun n => hy (φ n))
  exact ⟨x₀, hx₀A, w / x₀, hy₀B, (mul_div_cancel₀ w hx₀nz).symm⟩

theorem isClosed_signedSet {k : ℕ} {A : Set ℂ} (hA : IsClosed A) : IsClosed (signedSet k A) := by
  have heq : signedSet k A = (fun z : ℂ => (-1 : ℂ) ^ k * z) ⁻¹' A := by
    ext w
    simp only [mem_signedSet_iff, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hsq : (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * x) = x := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      rwa [hsq]
    · intro hw
      refine ⟨(-1 : ℂ) ^ k * w, hw, ?_⟩
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [heq]
  exact hA.preimage (continuous_const.mul continuous_id)

theorem isClosed_setFinsetProd {ι : Type*} {s : Finset ι} {K : ι → Set ℂ}
    (hK_closed : ∀ i ∈ s, IsClosed (K i)) (hK_zero : ∀ i ∈ s, (0 : ℂ) ∉ K i) :
    IsClosed (setFinsetProd s K) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [setFinsetProd_empty]
    exact isClosed_singleton
  | insert a s ha ih =>
    rw [setFinsetProd_insert ha]
    exact isClosed_setMul (hK_closed a (mem_insert_self a s))
      (ih (fun i hi => hK_closed i (mem_insert_of_mem hi))
        (fun i hi => hK_zero i (mem_insert_of_mem hi)))
      (hK_zero a (mem_insert_self a s))
      (zero_notMem_setFinsetProd fun i hi => hK_zero i (mem_insert_of_mem hi))

/-! ### Connectedness of `ℂ \ {0}` -/

private theorem isConnected_compl_zero : IsConnected ({(0 : ℂ)}ᶜ : Set ℂ) := by
  have hseg : ∀ (z₁ z₂ : ℂ), (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂ ≠ 0) →
      JoinedIn ({(0 : ℂ)}ᶜ : Set ℂ) z₁ z₂ := by
    intro z₁ z₂ hne
    refine ⟨{ toFun := fun t => ((1 - (t : ℝ) : ℝ) : ℂ) * z₁ + ((t : ℝ) : ℂ) * z₂
              continuous_toFun := by fun_prop
              source' := by simp
              target' := by simp }, fun t => ?_⟩
    exact hne t t.2.1 t.2.2
  have hto1 : ∀ z : ℂ, z ≠ 0 → JoinedIn ({(0 : ℂ)}ᶜ : Set ℂ) z 1 := by
    intro z hz
    by_cases him : z.im ≠ 0
    · refine hseg z 1 fun t ht0 ht1 h0 => ?_
      by_cases ht : t = 1
      · subst ht; simp at h0
      · have him0 := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_im, Complex.zero_im, zero_mul, add_zero, mul_zero] at him0
        exact him ((mul_eq_zero.mp him0).resolve_left (fun h => ht (by linarith)))
    · push Not at him
      by_cases hre : 0 < z.re
      · refine hseg z 1 fun t ht0 ht1 h0 => ?_
        have hre0 := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_re, zero_mul, sub_zero, mul_one] at hre0
        by_cases ht : t = 1
        · subst ht; linarith
        · have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht)
          nlinarith
      · have hre_neg : z.re < 0 := by
          rcases lt_or_eq_of_le (le_of_not_gt hre) with h | h
          · exact h
          · exact absurd (Complex.ext h him) hz
        have hj1 : JoinedIn ({(0 : ℂ)}ᶜ : Set ℂ) z Complex.I := by
          refine hseg z Complex.I fun t ht0 ht1 h0 => ?_
          by_cases ht : t = 0
          · subst ht; simp [hz] at h0
          · have him0 := congrArg Complex.im h0
            simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, Complex.zero_im, him, mul_zero, zero_mul, add_zero,
              mul_one] at him0
            linarith [lt_of_le_of_ne ht0 (Ne.symm ht)]
        have hj2 : JoinedIn ({(0 : ℂ)}ᶜ : Set ℂ) Complex.I 1 := by
          refine hseg Complex.I 1 fun t ht0 ht1 h0 => ?_
          by_cases ht : t = 1
          · subst ht; simp at h0
          · have him0 := congrArg Complex.im h0
            simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_im, Complex.zero_im, mul_one, zero_mul, add_zero] at him0
            exact ht (by linarith)
        exact hj1.trans hj2
  have hpath : IsPathConnected ({(0 : ℂ)}ᶜ : Set ℂ) :=
    ⟨1, one_ne_zero, fun {y} hy => (hto1 y hy).symm⟩
  exact hpath.isConnected

/-! ### Two-variable Asano–Ruelle contraction step -/

/-- **Two-variable Asano–Ruelle contraction lemma**: if `K₁, K₂ ⊆ ℂ` are closed sets not
containing `0`, and `a₀ + a₁ z₁ + a₂ z₂ + a₃ z₁ z₂` vanishes only when `z₁ ∈ K₁` or `z₂ ∈ K₂`,
then `a₀ + a₃ w` vanishes only when `w ∈ -K₁ · K₂`. -/
theorem asanoRuelle_twoVar {K₁ K₂ : Set ℂ} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (h0₁ : (0 : ℂ) ∉ K₁) (h0₂ : (0 : ℂ) ∉ K₂) {a₀ a₁ a₂ a₃ : ℂ}
    (hP : ∀ z₁ z₂ : ℂ, a₀ + a₁ * z₁ + a₂ * z₂ + a₃ * z₁ * z₂ = 0 → z₁ ∈ K₁ ∨ z₂ ∈ K₂)
    {w : ℂ} (hw : a₀ + a₃ * w = 0) :
    w ∈ signedSet 1 (setMul K₁ K₂) := by
  have ha₀ : a₀ ≠ 0 := by
    intro h0
    have := hP 0 0 (by simp [h0])
    exact this.elim h0₁ h0₂
  have ha₃ : a₃ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at hw
    exact ha₀ hw
  have hw_eq : w = -(a₀ / a₃) := by
    field_simp [ha₃]
    linear_combination hw
  rw [signedSet_one_eq_neg, Set.mem_ofPred_eq]
  refine ⟨a₀ / a₃, ?_, hw_eq⟩
  set s : ℂ := a₀ / a₃
  have hs : s ≠ 0 := div_ne_zero ha₀ ha₃
  -- Case 1: Factorizable polynomial `a₁ * a₂ = a₀ * a₃`.
  by_cases hfac : a₁ * a₂ = a₀ * a₃
  · have h1 : -(a₂ / a₃) ∈ K₁ := by
      have hval : a₀ + a₁ * -(a₂ / a₃) + a₂ * 0 + a₃ * -(a₂ / a₃) * 0 = 0 := by
        field_simp [ha₃]
        linear_combination -hfac
      exact (hP (-(a₂ / a₃)) 0 hval).resolve_right h0₂
    have h2 : -(a₁ / a₃) ∈ K₂ := by
      have hval : a₀ + a₁ * 0 + a₂ * -(a₁ / a₃) + a₃ * 0 * -(a₁ / a₃) = 0 := by
        field_simp [ha₃]
        linear_combination -hfac
      exact (hP 0 (-(a₁ / a₃)) hval).resolve_left h0₁
    refine ⟨-(a₂ / a₃), h1, -(a₁ / a₃), h2, ?_⟩
    dsimp only [s]
    field_simp [ha₃]
    linear_combination -hfac
  -- Case 2: Non-factorizable (`a₁ * a₂ ≠ a₀ * a₃`).
  · by_contra hs_not
    set U₁ : Set ℂ := K₁ᶜ
    set U₂ : Set ℂ := K₂ᶜ
    have hU₁_open : IsOpen U₁ := hK₁.isOpen_compl
    have hU₂_open : IsOpen U₂ := hK₂.isOpen_compl
    have h0U₁ : (0 : ℂ) ∈ U₁ := h0₁
    have h0U₂ : (0 : ℂ) ∈ U₂ := h0₂
    -- `a₀ + a₁ z₁ ≠ 0` for all `z₁ ∈ U₁` (since `(z₁, 0)` cannot be a root).
    have hnum_ne : ∀ z₁ ∈ U₁, a₀ + a₁ * z₁ ≠ 0 := by
      intro z₁ hz₁ hzero
      have hroot : a₀ + a₁ * z₁ + a₂ * 0 + a₃ * z₁ * 0 = 0 := by
        simp [hzero]
      exact (hP z₁ 0 hroot).elim hz₁ h0₂
    -- Whenever `z₁ ∈ U₁` and `a₂ + a₃ z₁ ≠ 0`, `φ z₁ = -(a₀ + a₁ z₁) / (a₂ + a₃ z₁) ∈ K₂`.
    have hphi_mem : ∀ z₁ ∈ U₁, a₂ + a₃ * z₁ ≠ 0 →
        -(a₀ + a₁ * z₁) / (a₂ + a₃ * z₁) ∈ K₂ := by
      intro z₁ hz₁ hden
      have hroot : a₀ + a₁ * z₁ + a₂ * (-(a₀ + a₁ * z₁) / (a₂ + a₃ * z₁)) +
          a₃ * z₁ * (-(a₀ + a₁ * z₁) / (a₂ + a₃ * z₁)) = 0 := by
        have hcomb : a₂ * (-(a₀ + a₁ * z₁) / (a₂ + a₃ * z₁)) +
            a₃ * z₁ * (-(a₀ + a₁ * z₁) / (a₂ + a₃ * z₁)) =
            (a₂ + a₃ * z₁) * (-(a₀ + a₁ * z₁) / (a₂ + a₃ * z₁)) := by ring
        rw [add_assoc (a₀ + a₁ * z₁), hcomb, mul_div_cancel₀ _ hden]
        ring
      exact (hP z₁ _ hroot).resolve_left hz₁
    -- The Möbius involution `T(z) = -s * (a₂ + a₃ z) / (a₀ + a₁ z)` maps `U₁` into `U₁`.
    let T : ℂ → ℂ := fun z => -s * (a₂ + a₃ * z) / (a₀ + a₁ * z)
    have hT_mem : ∀ z ∈ U₁, T z ∈ U₁ := by
      intro z hz hTK₁
      by_cases hden : a₂ + a₃ * z = 0
      · have hTz0 : T z = 0 := by simp [T, hden]
        exact h0₁ (hTz0 ▸ hTK₁)
      · have hφ : -(a₀ + a₁ * z) / (a₂ + a₃ * z) ∈ K₂ := hphi_mem z hz hden
        have hmul : T z * (-(a₀ + a₁ * z) / (a₂ + a₃ * z)) = s := by
          have hn : a₀ + a₁ * z ≠ 0 := hnum_ne z hz
          dsimp only [T]
          calc (-s * (a₂ + a₃ * z) / (a₀ + a₁ * z)) * (-(a₀ + a₁ * z) / (a₂ + a₃ * z))
              = (-s * -(a₀ + a₁ * z) / (a₀ + a₁ * z)) * ((a₂ + a₃ * z) / (a₂ + a₃ * z)) := by ring
            _ = s * 1 := by
                rw [div_self hden, show -s * -(a₀ + a₁ * z) = s * (a₀ + a₁ * z) by ring,
                  mul_div_cancel_right₀ _ hn]
            _ = s := mul_one s
        exact hs_not ⟨T z, hTK₁, -(a₀ + a₁ * z) / (a₂ + a₃ * z), hφ, hmul.symm⟩
    have hT_invol : ∀ z ∈ U₁, T (T z) = z := by
      intro z hz
      have hn : a₀ + a₁ * z ≠ 0 := hnum_ne z hz
      have hT_num : a₀ + a₁ * T z ≠ 0 := hnum_ne (T z) (hT_mem z hz)
      have hcalc : a₀ + a₁ * T z = (a₀ * a₃ - a₁ * a₂) * a₀ / (a₃ * (a₀ + a₁ * z)) := by
        dsimp only [T, s]
        rw [show a₀ + a₁ * (-(a₀ / a₃) * (a₂ + a₃ * z) / (a₀ + a₁ * z)) =
            (a₀ * (a₃ * (a₀ + a₁ * z)) - a₁ * a₀ * (a₂ + a₃ * z)) / (a₃ * (a₀ + a₁ * z)) by
          field_simp [ha₃, hn]; ring]
        congr 1; ring
      have hcalc2 : -s * (a₂ + a₃ * T z) =
          (a₀ * a₃ - a₁ * a₂) * a₀ * z / (a₃ * (a₀ + a₁ * z)) := by
        dsimp only [T, s]
        have hstep : a₂ + a₃ * (-(a₀ / a₃) * (a₂ + a₃ * z) / (a₀ + a₁ * z)) =
            (a₂ * (a₀ + a₁ * z) - a₀ * (a₂ + a₃ * z)) / (a₀ + a₁ * z) := by
          have h1 : a₃ * (-(a₀ / a₃) * (a₂ + a₃ * z) / (a₀ + a₁ * z)) =
              -(a₀ * (a₂ + a₃ * z)) / (a₀ + a₁ * z) := by
            rw [mul_div_assoc', ← mul_assoc, mul_neg, mul_div_cancel₀ _ ha₃]; ring
          rw [h1, eq_div_iff hn, add_mul, div_mul_cancel₀ _ hn]; ring
        rw [hstep]
        have h2 : -(a₀ / a₃) * ((a₂ * (a₀ + a₁ * z) - a₀ * (a₂ + a₃ * z)) / (a₀ + a₁ * z)) =
            -(a₀ * (a₂ * (a₀ + a₁ * z) - a₀ * (a₂ + a₃ * z))) / (a₃ * (a₀ + a₁ * z)) := by
          rw [neg_mul, div_mul_div_comm, neg_div]
        rw [h2]
        congr 1; ring
      dsimp only [T]
      rw [hcalc2, hcalc]
      have hdet : a₀ * a₃ - a₁ * a₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hfac)
      rw [div_div_div_cancel_right₀ (mul_ne_zero ha₃ hn),
        show (a₀ * a₃ - a₁ * a₂) * a₀ * z / ((a₀ * a₃ - a₁ * a₂) * a₀) = z from
          mul_div_cancel_left₀ z (mul_ne_zero hdet ha₀)]
    -- Show `U₂ \ {0} = {w | ∃ x ∈ K₁, w = s / x}`.
    set S_set : Set ℂ := {z | z ≠ 0 ∧ z ∈ U₂}
    have hS_eq : S_set = (fun z : ℂ => s / z) ⁻¹' K₁ := by
      ext y
      simp only [S_set, Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro ⟨hy0, hyU₂⟩
        by_contra hsyU₁
        have hsy : s / y ∈ U₁ := hsyU₁
        have hTsy : T (s / y) ∈ U₁ := hT_mem (s / y) hsy
        have hden : a₂ + a₃ * (s / y) ≠ 0 := by
          intro h0
          have hPy : a₀ + a₁ * 0 + a₂ * y + a₃ * 0 * y = 0 := by
            have h0' : a₂ * y + a₃ * s = 0 := by
              have := congrArg (· * y) h0
              rw [zero_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hy0] at this
              exact this
            have h0'' : a₂ * y + a₀ = 0 := by
              rwa [show a₃ * s = a₀ from mul_div_cancel₀ a₀ ha₃] at h0'
            linear_combination h0''
          exact (hP 0 y hPy).elim h0₁ hyU₂
        have hT_den : a₂ + a₃ * T (s / y) ≠ 0 := by
          intro h0
          have hTT0 : T (T (s / y)) = 0 := by
            dsimp only [T]
            rw [h0, mul_zero, zero_div]
          rw [hT_invol (s / y) hsy] at hTT0
          exact div_ne_zero hs hy0 hTT0
        have hφT : -(a₀ + a₁ * T (s / y)) / (a₂ + a₃ * T (s / y)) ∈ K₂ :=
          hphi_mem (T (s / y)) hTsy hT_den
        have hφT_eq : -(a₀ + a₁ * T (s / y)) / (a₂ + a₃ * T (s / y)) = y := by
          have hmul : T (T (s / y)) * (-(a₀ + a₁ * T (s / y)) / (a₂ + a₃ * T (s / y))) = s := by
            have hn := hnum_ne (T (s / y)) hTsy
            have hT_eq : T (T (s / y)) = -s * (a₂ + a₃ * T (s / y)) / (a₀ + a₁ * T (s / y)) := rfl
            rw [hT_eq]
            have hmul_div :
                (-s * (a₂ + a₃ * T (s / y)) / (a₀ + a₁ * T (s / y))) *
                (-(a₀ + a₁ * T (s / y)) / (a₂ + a₃ * T (s / y))) = s := by
              have hnum_ne' : -(a₀ + a₁ * T (s / y)) ≠ 0 := neg_ne_zero.mpr hn
              calc (-s * (a₂ + a₃ * T (s / y)) / (a₀ + a₁ * T (s / y))) *
                    (-(a₀ + a₁ * T (s / y)) / (a₂ + a₃ * T (s / y)))
                  = (-s * -(a₀ + a₁ * T (s / y)) / (a₀ + a₁ * T (s / y))) *
                    ((a₂ + a₃ * T (s / y)) / (a₂ + a₃ * T (s / y))) := by ring
                _ = s * 1 := by
                    rw [div_self hT_den, show -s * -(a₀ + a₁ * T (s / y)) =
                      s * (a₀ + a₁ * T (s / y)) by ring,
                      mul_div_cancel_right₀ _ hn]
                _ = s := mul_one s
            exact hmul_div
          rw [hT_invol (s / y) hsy] at hmul
          have h1 : (s / y) * (-(a₀ + a₁ * T (s / y)) / (a₂ + a₃ * T (s / y))) = (s / y) * y := by
            rw [hmul, div_mul_cancel₀ _ hy0]
          exact mul_left_cancel₀ (div_ne_zero hs hy0) h1
        rw [hφT_eq] at hφT
        exact hyU₂ hφT
      · intro hsyK₁
        have hy0 : y ≠ 0 := by
          intro h0
          rw [h0, div_zero] at hsyK₁
          exact h0₁ hsyK₁
        refine ⟨hy0, fun hyK₂ => hs_not ⟨s / y, hsyK₁, y, hyK₂, ?_⟩⟩
        rw [div_mul_cancel₀ _ hy0]
    -- Now `S_set` is both open and closed in `{0}ᶜ`!
    have hS_open : IsOpen S_set := isOpen_ne.inter hU₂_open
    have hS_compl_open : IsOpen (({(0 : ℂ)}ᶜ : Set ℂ) \ S_set) := by
      have hdiff_eq : (({(0 : ℂ)}ᶜ : Set ℂ) \ S_set) =
          ({(0 : ℂ)}ᶜ : Set ℂ) ∩ (fun z : ℂ => s / z) ⁻¹' U₁ := by
        ext z
        simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, U₁, Set.mem_compl_iff]
        rw [hS_eq]
        rfl
      rw [hdiff_eq, isOpen_iff_mem_nhds]
      intro z ⟨hz0, hzU₁⟩
      have hcont_z : ContinuousAt (fun w : ℂ => s / w) z :=
        continuousAt_const.div continuousAt_id hz0
      exact Filter.inter_mem (isOpen_ne.mem_nhds hz0)
        (hcont_z.preimage_mem_nhds (hU₁_open.mem_nhds hzU₁))
    have hsub_UV : ({(0 : ℂ)}ᶜ : Set ℂ) ⊆ S_set ∪ (({(0 : ℂ)}ᶜ : Set ℂ) \ S_set) := fun z hz => by
      by_cases h : z ∈ S_set
      · exact Or.inl h
      · exact Or.inr ⟨hz, h⟩
    have hdisj_UV : (({(0 : ℂ)}ᶜ : Set ℂ) ∩ (S_set ∩ (({(0 : ℂ)}ᶜ : Set ℂ) \ S_set))).Nonempty →
      False := by
      rintro ⟨z, _, hz1, _, hz2⟩; exact hz2 hz1
    have hnot_both : ¬((({(0 : ℂ)}ᶜ : Set ℂ) ∩ S_set).Nonempty ∧
        (({(0 : ℂ)}ᶜ : Set ℂ) ∩ (({(0 : ℂ)}ᶜ : Set ℂ) \ S_set)).Nonempty) := by
      rintro ⟨h1, h2⟩
      exact hdisj_UV (isConnected_compl_zero.isPreconnected _ _ hS_open hS_compl_open hsub_UV h1 h2)
    apply hnot_both
    constructor
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU₂_open 0 h0U₂
      have hr2_mem : ((r / 2 : ℝ) : ℂ) ∈ U₂ := by
        apply hball
        simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hr)]
        linarith
      have hr2_ne : ((r / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (half_pos hr))
      exact ⟨((r / 2 : ℝ) : ℂ), hr2_ne, hr2_ne, hr2_mem⟩
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU₁_open 0 h0U₁
      have hr2_mem : ((r / 2 : ℝ) : ℂ) ∈ U₁ := by
        apply hball
        simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hr)]
        linarith
      have hr2_ne : ((r / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (half_pos hr))
      have hy0 : s / ((r / 2 : ℝ) : ℂ) ≠ 0 := div_ne_zero hs hr2_ne
      refine ⟨s / ((r / 2 : ℝ) : ℂ), hy0, hy0, fun hyS => ?_⟩
      rw [hS_eq, Set.mem_preimage, div_div_cancel₀ hs] at hyS
      exact hr2_mem hyS

/-! ### Multi-affine polynomials and full Asano–Ruelle contraction -/

/-- Evaluation of a complex multi-affine polynomial given by its subset-coefficient function
`F : Finset ι → ℂ`. -/
@[expose] def multiAffineEval {ι : Type*} (s : Finset ι) (F : Finset ι → ℂ)
    (z : ι → ℂ) : ℂ :=
  ∑ I ∈ s.powerset, F I * ∏ i ∈ I, z i

theorem multiAffineEval_eq_sum {ι : Type*} (s : Finset ι) (F : Finset ι → ℂ) (z : ι → ℂ) :
    multiAffineEval s F z = ∑ I ∈ s.powerset, F I * ∏ i ∈ I, z i :=
  rfl

private theorem disjoint_powerset_insert {α : Type*} [DecidableEq α] {c : α} {t : Finset α}
    (hc : c ∉ t) : Disjoint t.powerset (t.powerset.image (insert c)) := by
  rw [Finset.disjoint_left]
  intro I hI1 hI2
  obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hI2
  exact hc (Finset.mem_powerset.mp hI1 (Finset.mem_insert_self c J))

private theorem insert_inj_on_powerset {α : Type*} [DecidableEq α] {c : α} {t : Finset α}
    (hc : c ∉ t) : Set.InjOn (insert c) (t.powerset : Set (Finset α)) := by
  intro I hI J hJ hEq
  have hcI : c ∉ I := fun h => hc (Finset.mem_powerset.mp hI h)
  have hcJ : c ∉ J := fun h => hc (Finset.mem_powerset.mp hJ h)
  have h1 := congrArg (fun s => s.erase c) hEq
  simpa only [Finset.erase_insert hcI, Finset.erase_insert hcJ] using h1

/-- Two-variable evaluation splits `multiAffineEval (insert a (insert b s))` into
`a₀ + a₁ z a + a₂ z b + a₃ z a z b`. -/
private theorem multiAffineEval_insert_insert {ι : Type*} [DecidableEq ι]
    {a b : ι} {s : Finset ι} (hab : a ≠ b) (ha : a ∉ s) (hb : b ∉ s)
    (F : Finset ι → ℂ) (z : ι → ℂ) :
    multiAffineEval (insert a (insert b s)) F z =
      multiAffineEval s F z +
        multiAffineEval s (fun I => F (insert a I)) z * z a +
        multiAffineEval s (fun I => F (insert b I)) z * z b +
        multiAffineEval s (fun I => F (insert a (insert b I))) z * z a * z b := by
  have ha' : a ∉ insert b s := by
    simp only [mem_insert, not_or]
    exact ⟨hab, ha⟩
  have hstep (t : Finset ι) (c : ι) (hc : c ∉ t) (G : Finset ι → ℂ) :
      multiAffineEval (insert c t) G z =
        multiAffineEval t G z + multiAffineEval t (fun I => G (insert c I)) z * z c := by
    simp only [multiAffineEval, powerset_insert, sum_union (disjoint_powerset_insert hc),
      sum_image (insert_inj_on_powerset hc), sum_mul]
    congr 1
    refine sum_congr rfl fun I hI => ?_
    have hcI : c ∉ I := fun h => hc (mem_powerset.mp hI h)
    rw [prod_insert hcI]
    ring
  rw [hstep _ a ha', hstep _ b hb, hstep _ b hb]
  ring

/-- Contracting two variables `a, b` into a single variable `a` (identifying `z a` and `z b` as a
new variable `w`, keeping only subsets containing both or neither of `a, b`) preserves the
zero-freeness property, multiplying the forbidden sets by `-`. -/
theorem asanoRuelle_contract_pair {ι : Type*} [DecidableEq ι]
    {a b : ι} {s : Finset ι} (hab : a ≠ b) (ha : a ∉ s) (hb : b ∉ s)
    {K : ι → Set ℂ} (hK_closed : ∀ i ∈ insert a (insert b s), IsClosed (K i))
    (hK_zero : ∀ i ∈ insert a (insert b s), (0 : ℂ) ∉ K i)
    {F : Finset ι → ℂ}
    (hF : ∀ z : ι → ℂ, multiAffineEval (insert a (insert b s)) F z = 0 →
      ∃ i ∈ insert a (insert b s), z i ∈ K i) :
    let K' : ι → Set ℂ := Function.update K a (signedSet 1 (setMul (K a) (K b)))
    let F' : Finset ι → ℂ := fun I => if a ∈ I then F (insert b I) else F I
    ∀ z : ι → ℂ, multiAffineEval (insert a s) F' z = 0 →
      ∃ i ∈ insert a s, z i ∈ K' i := by
  intro K' F' z hz
  by_contra hnone
  push Not at hnone
  have hstep : multiAffineEval (insert a s) F' z =
      multiAffineEval s F z +
        multiAffineEval s (fun I => F (insert a (insert b I))) z * z a := by
    simp only [multiAffineEval, powerset_insert, sum_union (disjoint_powerset_insert ha),
      sum_image (insert_inj_on_powerset ha), sum_mul]
    congr 1
    · refine sum_congr rfl fun I hI => ?_
      have haI : a ∉ I := fun h => ha (mem_powerset.mp hI h)
      simp only [F', haI, ↓reduceIte]
    · refine sum_congr rfl fun I hI => ?_
      have haI : a ∉ I := fun h => ha (mem_powerset.mp hI h)
      simp only [F', mem_insert_self, ↓reduceIte, prod_insert haI, insert_comm a b]
      ring
  have hza : z a ∉ signedSet 1 (setMul (K a) (K b)) := by
    have := hnone a (mem_insert_self a s)
    simpa only [K', Function.update_self] using this
  have htwo := asanoRuelle_twoVar
    (hK_closed a (mem_insert_self a _))
    (hK_closed b (mem_insert_of_mem (mem_insert_self b _)))
    (hK_zero a (mem_insert_self a _))
    (hK_zero b (mem_insert_of_mem (mem_insert_self b _)))
    (a₀ := multiAffineEval s F z)
    (a₁ := multiAffineEval s (fun I => F (insert a I)) z)
    (a₂ := multiAffineEval s (fun I => F (insert b I)) z)
    (a₃ := multiAffineEval s (fun I => F (insert a (insert b I))) z)
    (fun z₁ z₂ hval => by
      let z' : ι → ℂ := Function.update (Function.update z a z₁) b z₂
      have hcongr : ∀ t : Finset ι, t ⊆ s → ∀ G : Finset ι → ℂ,
          multiAffineEval t G z' = multiAffineEval t G z := by
        intro t ht G
        refine sum_congr rfl fun I hI => ?_
        congr 1
        refine prod_congr rfl fun i hi => ?_
        have his : i ∈ s := ht (mem_powerset.mp hI hi)
        have hia : i ≠ a := fun h => ha (h ▸ his)
        have hib : i ≠ b := fun h => hb (h ▸ his)
        simp only [z', Function.update_of_ne hib, Function.update_of_ne hia]
      have heval : multiAffineEval (insert a (insert b s)) F z' = 0 := by
        rw [multiAffineEval_insert_insert hab ha hb,
          hcongr s Subset.rfl, hcongr s Subset.rfl, hcongr s Subset.rfl, hcongr s Subset.rfl]
        have hz'a : z' a = z₁ := by
          simp only [z', Function.update_of_ne hab, Function.update_self]
        have hz'b : z' b = z₂ := by
          simp only [z', Function.update_self]
        rw [hz'a, hz'b]
        exact hval
      obtain ⟨i, hi, hzi⟩ := hF z' heval
      rcases mem_insert.mp hi with rfl | hi'
      · left
        simpa only [z', Function.update_of_ne hab, Function.update_self] using hzi
      · rcases mem_insert.mp hi' with rfl | his
        · right
          simpa only [z', Function.update_self] using hzi
        · exfalso
          have hia : i ≠ a := fun h => ha (h ▸ his)
          have hib : i ≠ b := fun h => hb (h ▸ his)
          have hzi' : z i ∈ K i := by
            simpa only [z', Function.update_of_ne hib, Function.update_of_ne hia] using hzi
          have := hnone i (mem_insert_of_mem his)
          simp only [K', Function.update_of_ne hia] at this
          exact this hzi')
    (by rw [← hstep]; exact hz)
  exact hza htwo

/-- Contracting a nonempty `Finset` block `I₀` of variables into a representative `r ∈ I₀`. -/
private theorem asanoRuelle_contract_block {ι : Type*} [DecidableEq ι]
    {I₀ s : Finset ι} (hdisj : Disjoint I₀ s) {r : ι} (hr : r ∈ I₀)
    {K : ι → Set ℂ} (hK_closed : ∀ i ∈ I₀ ∪ s, IsClosed (K i))
    (hK_zero : ∀ i ∈ I₀ ∪ s, (0 : ℂ) ∉ K i)
    {F : Finset ι → ℂ}
    (hF : ∀ z : ι → ℂ, multiAffineEval (I₀ ∪ s) F z = 0 →
      ∃ i ∈ I₀ ∪ s, z i ∈ K i) :
    let K' : ι → Set ℂ :=
      Function.update K r (signedSet (I₀.card + 1) (setFinsetProd I₀ K))
    let F' : Finset ι → ℂ := fun J => if r ∈ J then F (I₀ ∪ J) else F J
    ∀ z : ι → ℂ, multiAffineEval (insert r s) F' z = 0 →
      ∃ i ∈ insert r s, z i ∈ K' i := by
  -- Induction on the cardinality of `I₀ \ {r}`.
  obtain ⟨t, ht_r, rfl⟩ : ∃ t : Finset ι, r ∉ t ∧ I₀ = insert r t :=
    ⟨I₀.erase r, notMem_erase r I₀, (insert_erase hr).symm⟩
  clear hr
  induction t using Finset.induction_on generalizing K F with
  | empty =>
    intro K' F' z hz
    have hcard : (insert r ∅ : Finset ι).card + 1 = 2 := by simp
    have hset : signedSet ((insert r ∅ : Finset ι).card + 1) (setFinsetProd (insert r ∅) K) =
      K r := by
      rw [hcard, signedSet_two_eq_self, insert_empty_eq, setFinsetProd_singleton]
    have hK' : K' = K := by
      dsimp only [K']
      rw [hset, Function.update_eq_self]
    have hF' : ∀ J ⊆ insert r s, F' J = F J := by
      intro J _
      dsimp only [F']
      split_ifs with h
      · rw [insert_empty_eq, singleton_union, insert_eq_of_mem h]
      · rfl
    have heq : multiAffineEval (insert r s) F' z = multiAffineEval (insert r ∅ ∪ s) F z := by
      rw [insert_empty_eq, singleton_union]
      refine sum_congr rfl fun J hJ => ?_
      rw [hF' J (mem_powerset.mp hJ)]
    rw [heq] at hz
    rw [hK']
    simpa only [insert_empty_eq, singleton_union] using hF z hz
  | insert b t hb ih =>
    intro K' F' z hz
    have hrb : r ≠ b := fun h => ht_r (h ▸ mem_insert_self b t)
    have hrt : r ∉ t := fun h => ht_r (mem_insert_of_mem h)
    have hdisj' : Disjoint (insert r t) s :=
      hdisj.mono_left (insert_subset_insert r (subset_insert b t))
    have hbs : b ∉ s := Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_insert_self b t))
    have hbt : b ∉ insert r t := by
      simp only [mem_insert, not_or]
      exact ⟨hrb.symm, hb⟩
    have hrs : r ∉ s := Finset.disjoint_left.mp hdisj (mem_insert_self r _)
    have hbus : b ∉ t ∪ s := by
      simp only [mem_union, not_or]
      exact ⟨hb, hbs⟩
    have hrus : r ∉ t ∪ s := by
      simp only [mem_union, not_or]
      exact ⟨hrt, hrs⟩
    have hU_eq : insert r (insert b t) ∪ s = insert r (insert b (t ∪ s)) := by
      ext x; simp
    -- Contract the pair `(r, b)` first.
    let K1 : ι → Set ℂ := Function.update K r (signedSet 1 (setMul (K r) (K b)))
    let F1 : Finset ι → ℂ := fun J => if r ∈ J then F (insert b J) else F J
    have h1 := asanoRuelle_contract_pair (a := r) (b := b) (s := t ∪ s) hrb hrus hbus
      (fun i hi => hK_closed i (hU_eq ▸ hi))
      (fun i hi => hK_zero i (hU_eq ▸ hi))
      (fun w hw => by
        rw [← hU_eq] at hw
        obtain ⟨i, hi, hwi⟩ := hF w hw
        exact ⟨i, hU_eq ▸ hi, hwi⟩)
    -- Now apply the induction hypothesis to `insert r t` with `K1`, `F1`.
    have hK1_closed : ∀ i ∈ insert r t ∪ s, IsClosed (K1 i) := by
      intro i hi
      by_cases hir : i = r
      · subst hir
        simp only [K1, Function.update_self]
        exact isClosed_signedSet (isClosed_setMul
          (hK_closed i (mem_union_left _ (mem_insert_self i _)))
          (hK_closed b (mem_union_left _ (mem_insert_of_mem (mem_insert_self b _))))
          (hK_zero i (mem_union_left _ (mem_insert_self i _)))
          (hK_zero b (mem_union_left _ (mem_insert_of_mem (mem_insert_self b _)))))
      · simp only [K1, Function.update_of_ne hir]
        exact hK_closed i (by
          rcases mem_union.mp hi with h | h
          · exact mem_union_left _ (insert_subset_insert r (subset_insert b t) h)
          · exact mem_union_right _ h)
    have hK1_zero : ∀ i ∈ insert r t ∪ s, (0 : ℂ) ∉ K1 i := by
      intro i hi
      by_cases hir : i = r
      · subst hir
        simp only [K1, Function.update_self]
        exact zero_notMem_signedSet (zero_notMem_setMul
          (hK_zero i (mem_union_left _ (mem_insert_self i _)))
          (hK_zero b (mem_union_left _ (mem_insert_of_mem (mem_insert_self b _)))))
      · simp only [K1, Function.update_of_ne hir]
        exact hK_zero i (by
          rcases mem_union.mp hi with h | h
          · exact mem_union_left _ (insert_subset_insert r (subset_insert b t) h)
          · exact mem_union_right _ h)
    have hU1_eq : insert r t ∪ s = insert r (t ∪ s) := by
      ext x; simp
    have hih := ih hrt hdisj' hK1_closed hK1_zero (fun w hw => by
      rw [hU1_eq] at hw
      obtain ⟨i, hi, hwi⟩ := h1 w hw
      exact ⟨i, hU1_eq ▸ hi, hwi⟩)
    -- Compare `(K1', F1')` with `(K', F')`!
    have hF_eq : ∀ J ⊆ insert r s,
        (if r ∈ J then F1 (insert r t ∪ J) else F1 J) = F' J := by
      intro J _
      dsimp only [F', F1]
      by_cases h : r ∈ J
      · simp only [h, ↓reduceIte, mem_union, mem_insert_self, true_or]
        congr 1
        ext x
        simp only [mem_insert, mem_union]
        tauto
      · simp only [h, ↓reduceIte]
    have hK_eq : Function.update K1 r
        (signedSet ((insert r t).card + 1) (setFinsetProd (insert r t) K1)) = K' := by
      funext i
      by_cases hir : i = r
      · have hprod1 : setFinsetProd (insert r t) K1 =
            setMul (signedSet 1 (setMul (K r) (K b))) (setFinsetProd t K) := by
          rw [setFinsetProd_insert hrt]
          simp only [K1, Function.update_self]
          congr 1
          ext w
          simp only [mem_setFinsetProd_iff]
          refine exists_congr fun x => ?_
          constructor
          · rintro ⟨hx, rfl⟩
            refine ⟨fun j hj => ?_, rfl⟩
            have hjr : j ≠ r := fun h => hrt (h ▸ hj)
            simpa only [Function.update_of_ne hjr] using hx j hj
          · rintro ⟨hx, rfl⟩
            refine ⟨fun j hj => ?_, rfl⟩
            have hjr : j ≠ r := fun h => hrt (h ▸ hj)
            simpa only [Function.update_of_ne hjr] using hx j hj
        have hprod2 : setFinsetProd (insert r (insert b t)) K =
            setMul (setMul (K r) (K b)) (setFinsetProd t K) := by
          rw [setFinsetProd_insert (by simp [hrb, hrt]), setFinsetProd_insert hb]
          ext w
          simp only [mem_setMul_iff]
          constructor
          · rintro ⟨xr, hxr, _, ⟨xb, hxb, xt, hxt, rfl⟩, rfl⟩
            exact ⟨xr * xb, ⟨xr, hxr, xb, hxb, rfl⟩, xt, hxt, (mul_assoc xr xb xt).symm⟩
          · rintro ⟨_, ⟨xr, hxr, xb, hxb, rfl⟩, xt, hxt, rfl⟩
            exact ⟨xr, hxr, xb * xt, ⟨xb, hxb, xt, hxt, rfl⟩, mul_assoc xr xb xt⟩
        subst hir
        simp only [K', Function.update_self]
        rw [hprod1, hprod2]
        ext w
        simp only [mem_signedSet_iff, mem_setMul_iff]
        have hcard_eq : (insert i (insert b t)).card + 1 = ((insert i t).card + 1) + 1 := by
          rw [card_insert_of_notMem (by simp [hrb, hrt]), card_insert_of_notMem hb,
            card_insert_of_notMem hrt]
        rw [hcard_eq]
        constructor
        · rintro ⟨_, ⟨_, ⟨_, ⟨xr, hxr, xb, hxb, rfl⟩, rfl⟩, xt, hxt, rfl⟩, rfl⟩
          refine ⟨(xr * xb) * xt, ⟨xr * xb, ⟨xr, hxr, xb, hxb, rfl⟩, xt, hxt, rfl⟩, ?_⟩
          rw [pow_succ, pow_one]
          ring
        · rintro ⟨_, ⟨_, ⟨xr, hxr, xb, hxb, rfl⟩, xt, hxt, rfl⟩, rfl⟩
          refine ⟨((-1 : ℂ) ^ 1 * (xr * xb)) * xt,
            ⟨(-1 : ℂ) ^ 1 * (xr * xb), ⟨xr * xb, ⟨xr, hxr, xb, hxb, rfl⟩, rfl⟩, xt, hxt, rfl⟩,
            ?_⟩
          rw [pow_succ, pow_one]
          ring
      · simp only [K', K1, Function.update_of_ne hir]
    have heval : multiAffineEval (insert r s)
      (fun J => if r ∈ J then F1 (insert r t ∪ J) else F1 J) z =
        multiAffineEval (insert r s) F' z :=
      sum_congr rfl fun J hJ => by dsimp only; rw [hF_eq J (mem_powerset.mp hJ)]
    rw [← heval] at hz
    rw [← hK_eq]
    exact hih z hz

/-- **Asano–Ruelle Contraction Lemma** (Asano 1970, Ruelle 1971):
Let `K ℓ ⊆ ℂ` be closed sets not containing `0` for each `ℓ ∈ S`, and suppose the multi-affine
polynomial `P(z) = ∑ I ⊆ S, F(I) * ∏ ℓ ∈ I, z ℓ` vanishes only when `z ℓ ∈ K ℓ` for some
`ℓ ∈ S`. For any pairwise-disjoint family of blocks `I j ⊆ S` (`j ∈ T`) whose union is `S`,
the contracted multi-affine polynomial
`Q(w) = ∑ J ⊆ T, F(⋃ j ∈ J, I j) * ∏ j ∈ J, w j` vanishes only when
`w j ∈ (-1) ^ (|I j| + 1) • ∏ ℓ ∈ I j, K ℓ` for some `j ∈ T`. -/
theorem asanoRuelle_contraction {ι κ : Type*} [DecidableEq ι]
    {S : Finset ι} {T : Finset κ} (I : κ → Finset ι)
    (hdisj : (T : Set κ).PairwiseDisjoint I) (hbiUnion : T.biUnion I = S)
    {K : ι → Set ℂ} (hK_closed : ∀ ℓ ∈ S, IsClosed (K ℓ)) (hK_zero : ∀ ℓ ∈ S, (0 : ℂ) ∉ K ℓ)
    {F : Finset ι → ℂ}
    (hF : ∀ z : ι → ℂ, multiAffineEval S F z = 0 → ∃ ℓ ∈ S, z ℓ ∈ K ℓ) :
    ∀ w : κ → ℂ,
      multiAffineEval T (fun J => F (J.biUnion I)) w = 0 →
        ∃ j ∈ T, w j ∈ signedSet ((I j).card + 1) (setFinsetProd (I j) K) := by
  classical
  induction T using Finset.induction_on generalizing S K F with
  | empty =>
    intro w hw
    simp only [multiAffineEval, powerset_empty, sum_singleton, biUnion_empty,
      prod_empty, mul_one] at hw
    have hS : S = ∅ := by simpa only [biUnion_empty] using hbiUnion.symm
    subst hS
    have hP0 := hF (fun _ => 0) (by
      simpa only [multiAffineEval, powerset_empty, sum_singleton, prod_empty, mul_one] using hw)
    simp at hP0
  | insert j₀ T hj₀ ih =>
    intro w hw
    have hI_disj : Disjoint (I j₀) (T.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj (mem_insert_self j₀ T) (mem_insert_of_mem hj) (fun h => hj₀ (h ▸ hj))
    have hS_eq : I j₀ ∪ T.biUnion I = S := by
      simpa only [biUnion_insert] using hbiUnion
    -- Case A: `I j₀ = ∅`. Then `Q` factors out `(1 + w j₀)`.
    by_cases hI0 : I j₀ = ∅
    · have hfactor : multiAffineEval (insert j₀ T) (fun J => F (J.biUnion I)) w =
          (1 + w j₀) * multiAffineEval T (fun J => F (J.biUnion I)) w := by
        simp only [multiAffineEval, powerset_insert, sum_union (disjoint_powerset_insert hj₀),
          sum_image (insert_inj_on_powerset hj₀), add_mul, one_mul, mul_sum, sum_add_distrib]
        congr 1
        refine sum_congr rfl fun J hJ => ?_
        have hj₀J : j₀ ∉ J := fun h => hj₀ (mem_powerset.mp hJ h)
        rw [biUnion_insert, hI0, empty_union, prod_insert hj₀J]
        ring
      rw [hfactor, mul_eq_zero] at hw
      rcases hw with h1w | hrest
      · refine ⟨j₀, mem_insert_self j₀ T, ?_⟩
        rw [hI0, card_empty, zero_add, setFinsetProd_empty, signedSet_one_eq_neg]
        refine ⟨1, Set.mem_singleton 1, ?_⟩
        linear_combination h1w
      · have hbiUnion' : T.biUnion I = S := by
          rw [← hS_eq, hI0, empty_union]
        obtain ⟨j, hj, hwj⟩ := ih (hdisj.subset (by simp)) hbiUnion' hK_closed hK_zero hF w hrest
        exact ⟨j, mem_insert_of_mem hj, hwj⟩
    -- Case B: `I j₀` is nonempty. Pick a representative `r ∈ I j₀` and contract `I j₀` into `r`.
    · obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hI0
      have hcontr := asanoRuelle_contract_block hI_disj hr
        (fun i hi => hK_closed i (hS_eq ▸ hi))
        (fun i hi => hK_zero i (hS_eq ▸ hi))
        (fun z hz => by
          rw [hS_eq] at hz
          obtain ⟨i, hi, hzi⟩ := hF z hz
          exact ⟨i, hS_eq ▸ hi, hzi⟩)
      -- Define a new block family `I'` replacing `I j₀` by `{r}` on `T' := insert j₀ T`?
      -- Even simpler: fix `w j₀` and apply `ih` to the remaining blocks `T` with `r` absorbed!
      by_cases hwj₀ : w j₀ ∈ signedSet ((I j₀).card + 1) (setFinsetProd (I j₀) K)
      · exact ⟨j₀, mem_insert_self j₀ T, hwj₀⟩
      · -- Since `w j₀` is NOT in the forbidden set for `I j₀`, plug `w j₀` into `r` and apply `ih`!
        let F_sub : Finset ι → ℂ := fun L => F L + F (I j₀ ∪ L) * w j₀
        have hr_not : r ∉ T.biUnion I := Finset.disjoint_left.mp hI_disj hr
        have hF_sub_eval : ∀ z : ι → ℂ,
            multiAffineEval (T.biUnion I) F_sub z = 0 →
              ∃ ℓ ∈ T.biUnion I, z ℓ ∈ K ℓ := by
          intro z hz
          let z' : ι → ℂ := Function.update z r (w j₀)
          have hStep : multiAffineEval (insert r (T.biUnion I))
              (fun J => if r ∈ J then F (I j₀ ∪ J) else F J) z' =
              multiAffineEval (T.biUnion I) F_sub z := by
            simp only [multiAffineEval, powerset_insert,
              sum_union (disjoint_powerset_insert hr_not),
              sum_image (insert_inj_on_powerset hr_not), F_sub, add_mul, sum_add_distrib]
            congr 1
            · refine sum_congr rfl fun L hL => ?_
              have hrL : r ∉ L := fun h => hr_not (mem_powerset.mp hL h)
              simp only [hrL, ↓reduceIte]
              congr 1
              refine prod_congr rfl fun i hi => ?_
              have hir : i ≠ r := fun h => hrL (h ▸ hi)
              simp only [z', Function.update_of_ne hir]
            · refine sum_congr rfl fun L hL => ?_
              have hrL : r ∉ L := fun h => hr_not (mem_powerset.mp hL h)
              simp only [mem_insert_self, ↓reduceIte, prod_insert hrL]
              have hU : I j₀ ∪ insert r L = I j₀ ∪ L := by
                ext x
                simp only [mem_union, mem_insert]
                constructor
                · rintro (h | rfl | h)
                  · exact Or.inl h
                  · exact Or.inl hr
                  · exact Or.inr h
                · rintro (h | h)
                  · exact Or.inl h
                  · exact Or.inr (Or.inr h)
              rw [hU]
              have hprod : ∏ i ∈ L, z' i = ∏ i ∈ L, z i := by
                refine prod_congr rfl fun i hi => ?_
                have hir : i ≠ r := fun h => hrL (h ▸ hi)
                simp only [z', Function.update_of_ne hir]
              rw [hprod, show z' r = w j₀ from Function.update_self ..]
              ring
          rw [← hStep] at hz
          obtain ⟨ℓ, hℓ, hz'ℓ⟩ := hcontr z' hz
          rcases mem_insert.mp hℓ with rfl | hℓT
          · simp only [Function.update_self, z'] at hz'ℓ
            exact absurd hz'ℓ hwj₀
          · have hℓr : ℓ ≠ r := fun h => hr_not (h ▸ hℓT)
            simp only [Function.update_of_ne hℓr, z'] at hz'ℓ
            exact ⟨ℓ, hℓT, hz'ℓ⟩
        have hQ_sub : multiAffineEval T (fun J => F_sub (J.biUnion I)) w = 0 := by
          have hsplit : multiAffineEval (insert j₀ T) (fun J => F (J.biUnion I)) w =
              multiAffineEval T (fun J => F_sub (J.biUnion I)) w := by
            simp only [multiAffineEval, powerset_insert, sum_union (disjoint_powerset_insert hj₀),
              sum_image (insert_inj_on_powerset hj₀), F_sub, add_mul, sum_add_distrib]
            congr 1
            refine sum_congr rfl fun J hJ => ?_
            have hj₀J : j₀ ∉ J := fun h => hj₀ (mem_powerset.mp hJ h)
            rw [biUnion_insert, prod_insert hj₀J]
            ring
          rw [← hsplit]
          exact hw
        obtain ⟨j, hj, hwj⟩ := ih (hdisj.subset (by simp)) rfl
          (fun i hi => hK_closed i (hS_eq ▸ mem_union_right _ hi))
          (fun i hi => hK_zero i (hS_eq ▸ mem_union_right _ hi))
          hF_sub_eval w hQ_sub
        exact ⟨j, mem_insert_of_mem hj, hwj⟩

end PaperLib.Analysis.Polynomial
