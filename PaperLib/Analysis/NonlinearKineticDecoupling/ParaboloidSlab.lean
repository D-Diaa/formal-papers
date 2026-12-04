module

public import PaperLib.Analysis.NonlinearKineticDecoupling.MultilinearDecoupling
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Greedy Simplex-vs-Slab Dichotomy and Slab Decoupling for the Paraboloid

Geometric and analytic ingredients for the Bourgain–Guth broad–narrow induction on the standard
elliptic paraboloid in $\mathbb{R}^{m+1}$: greedy simplex-vs-slab dichotomy with determinant
perturbation stability for `paraboloidNormalMatrix c`, and slab decoupling in $m = 1$ (via
cardinality) and $m = d + 1 \ge 2$ (via Householder rotation, parabolic shear/dilation, Schwartz
coordinate slicing, $(m - 1)$-dimensional `StdParabDecoupling`, and Minkowski's inequality).

## Main declarations

* `MeasureTheory.abs_det_paraboloidNormalMatrix_sub_le`: $\ell^\infty$ determinant perturbation
  bound for `paraboloidNormalMatrix c`.
* `MeasureTheory.greedy_simplex_or_slab`, `MeasureTheory.greedy_parabGrid_broad_or_slab`: greedy
  $(m + 1)$-simplex transversality vs. hyperplane slab dichotomy on $\mathbb{R}^m$ and on
  scale-$K$ paraboloid grid caps.
* `MeasureTheory.slab_decoupling_dim_one`, `MeasureTheory.slab_decoupling_dim_succ`: slab
  decoupling for scale-$M$ paraboloid caps in a $(C_{\mathrm{sl}} / M)$-slab in dimensions
  $m = 1$ and $m = d + 1 \ge 2$.
-/

open MeasureTheory Complex Real SchwartzMap
open scoped ENNReal NNReal BigOperators FourierTransform RealInnerProductSpace

namespace MeasureTheory

public section

/-! ### Section 1: Determinant Perturbation and Greedy Simplex-vs-Slab Dichotomy -/

section GreedySlab

private lemma abs_fin_prod_sub_le : ∀ (n : ℕ) (a b : Fin n → ℝ) {R δ : ℝ},
    1 ≤ R → 0 ≤ δ → (∀ i, |a i| ≤ R) → (∀ i, |b i| ≤ R) → (∀ i, |a i - b i| ≤ δ) →
    |∏ i : Fin n, a i - ∏ i : Fin n, b i| ≤ (n : ℝ) * R ^ (n - 1) * δ
  | 0, _, _, _, _, _, _, _, _, _ => by simp
  | n + 1, a, b, R, δ, hR, hδ, ha, hb, hab => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hsplit : a 0 * ∏ i : Fin n, a i.succ - b 0 * ∏ i : Fin n, b i.succ =
        (a 0 - b 0) * ∏ i : Fin n, a i.succ +
          b 0 * (∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ) := by ring
    rw [hsplit]
    have hR_pos : 0 ≤ R := by linarith
    have hpa : |∏ i : Fin n, a i.succ| ≤ R ^ n := by
      rw [Finset.abs_prod]
      calc ∏ i : Fin n, |a i.succ| ≤ ∏ _i : Fin n, R := by
            gcongr with i _; exact ha i.succ
        _ = R ^ n := by simp
    have hih := abs_fin_prod_sub_le n (fun i ↦ a i.succ) (fun i ↦ b i.succ) hR hδ
      (fun i ↦ ha i.succ) (fun i ↦ hb i.succ) (fun i ↦ hab i.succ)
    have h1 : |(a 0 - b 0) * ∏ i : Fin n, a i.succ| ≤ R ^ n * δ := by
      rw [abs_mul, mul_comm (R ^ n) δ]
      exact mul_le_mul (hab 0) hpa (abs_nonneg _) hδ
    have h2 : |b 0 * (∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ)| ≤
        (n : ℝ) * R ^ n * δ := by
      rw [abs_mul]
      calc |b 0| * |∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ|
          ≤ R * ((n : ℝ) * R ^ (n - 1) * δ) :=
            mul_le_mul (hb 0) hih (abs_nonneg _) hR_pos
        _ ≤ (n : ℝ) * R ^ n * δ := by
            cases n with
            | zero => simp
            | succ k =>
              simp only [add_tsub_cancel_right]
              have hpow : R * R ^ k = R ^ (k + 1) := by rw [pow_succ']
              rw [show R * (((k + 1 : ℕ) : ℝ) * R ^ k * δ) =
                ((k + 1 : ℕ) : ℝ) * (R * R ^ k) * δ by ring, hpow]
    calc |(a 0 - b 0) * ∏ i : Fin n, a i.succ +
            b 0 * (∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ)|
        ≤ |(a 0 - b 0) * ∏ i : Fin n, a i.succ| +
            |b 0 * (∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ)| := abs_add_le _ _
      _ ≤ R ^ n * δ + (n : ℝ) * R ^ n * δ := add_le_add h1 h2
      _ = ((n + 1 : ℕ) : ℝ) * R ^ (n + 1 - 1) * δ := by
          rw [add_tsub_cancel_right]; push_cast; ring

/-- Perturbation bound for `paraboloidNormalMatrix`: moving each center `c j ∈ [-1, 1]^m` by at
most `δ ≤ 1` in `ℓ^∞` changes the determinant by at most `(m + 1)! · (m + 1) · 2^m · δ`. -/
theorem abs_det_paraboloidNormalMatrix_sub_le {m : ℕ}
    (c c' : Fin (m + 1) → EuclideanSpace ℝ (Fin m)) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hc : ∀ j i, |c j i| ≤ 1) (hdiff : ∀ j i, |c' j i - c j i| ≤ δ) :
    |(paraboloidNormalMatrix c').det - (paraboloidNormalMatrix c).det| ≤
      (((m + 1).factorial : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m * δ := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  have hterm : ∀ σ : Equiv.Perm (Fin (m + 1)),
      |(Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (m + 1), paraboloidNormalMatrix c' (σ i) i -
        (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (m + 1), paraboloidNormalMatrix c (σ i) i| ≤
        ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m * δ := fun σ ↦ by
    rw [← smul_sub, zsmul_eq_mul, abs_mul]
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul]
    refine (abs_fin_prod_sub_le (m + 1)
      (fun i ↦ paraboloidNormalMatrix c' (σ i) i)
      (fun i ↦ paraboloidNormalMatrix c (σ i) i) (R := 2) (by norm_num) hδ ?_ ?_ ?_).trans_eq
      (by simp)
    · intro i
      refine Fin.lastCases ?_ (fun r ↦ ?_) (σ i)
      · simp [paraboloidNormalMatrix_apply]
      · simp only [paraboloidNormalMatrix_apply, paraboloidNormalDir_castSucc, abs_neg]
        have h1 := hdiff i r
        have h2 := hc i r
        linarith [abs_sub_abs_le_abs_sub (c' i r) (c i r)]
    · intro i
      refine Fin.lastCases ?_ (fun r ↦ ?_) (σ i)
      · simp [paraboloidNormalMatrix_apply]
      · simp only [paraboloidNormalMatrix_apply, paraboloidNormalDir_castSucc, abs_neg]
        linarith [hc i r]
    · intro i
      refine Fin.lastCases ?_ (fun r ↦ ?_) (σ i)
      · simp [paraboloidNormalMatrix_apply, hδ]
      · simp only [paraboloidNormalMatrix_apply, paraboloidNormalDir_castSucc]
        rw [show -c' i r - -c i r = -(c' i r - c i r) by ring, abs_neg]
        exact hdiff i r
  calc |∑ σ : Equiv.Perm (Fin (m + 1)),
          ((Equiv.Perm.sign σ : ℤ) • ∏ i, paraboloidNormalMatrix c' (σ i) i -
            (Equiv.Perm.sign σ : ℤ) • ∏ i, paraboloidNormalMatrix c (σ i) i)|
      ≤ ∑ σ : Equiv.Perm (Fin (m + 1)),
          |(Equiv.Perm.sign σ : ℤ) • ∏ i, paraboloidNormalMatrix c' (σ i) i -
            (Equiv.Perm.sign σ : ℤ) • ∏ i, paraboloidNormalMatrix c (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin (m + 1)), ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m * δ :=
        Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = (((m + 1).factorial : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
        ring

private lemma exists_unit_orthogonal_of_lt {m k : ℕ} (hkm : k < m)
    (e : Fin k → EuclideanSpace ℝ (Fin m)) :
    ∃ u : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 ∧ ∀ i : Fin k, ⟪u, e i⟫ = 0 := by
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x i ↦ ⟪x, e i⟫
      map_add' := fun x y ↦ by ext i; exact inner_add_left x y (e i)
      map_smul' := fun r x ↦ by ext i; exact real_inner_smul_left x (e i) r }
  have hnot_inj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_euclideanSpace_fin, Module.finrank_pi, Fintype.card_fin] at hle
    omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨x, y, hxy, hne⟩ := hnot_inj
  set w : EuclideanSpace ℝ (Fin m) := x - y
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  refine ⟨‖w‖⁻¹ • w, ?_, fun i ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_norm_pos),
      inv_mul_cancel₀ hw_norm_pos.ne']
  · rw [real_inner_smul_left]
    have hLw : L w i = 0 := by
      rw [map_sub, Pi.sub_apply, hxy, sub_self]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk] at hLw
    simp [hLw]

private lemma greedy_orthonormal_step {m : ℕ} (S : Finset (EuclideanSpace ℝ (Fin m)))
    (c₀ : EuclideanSpace ℝ (Fin m)) {H : ℝ} (hH : 0 < H) :
    ∀ k : ℕ, k ≤ m →
      (∃ (p : Fin k → EuclideanSpace ℝ (Fin m)) (e : Fin k → EuclideanSpace ℝ (Fin m)),
        (∀ i, p i ∈ S) ∧ Orthonormal ℝ e ∧
        (∀ j i : Fin k, j < i → ⟪p j - c₀, e i⟫ = 0) ∧
        (∀ i : Fin k, H ≤ ⟪p i - c₀, e i⟫) ∧
        (∀ j : Fin k, ∀ u, (∀ r : Fin k, ⟪u, e r⟫ = 0) → ⟪p j - c₀, u⟫ = 0)) ∨
      (∃ u : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 ∧ ∀ c ∈ S, |⟪c - c₀, u⟫| ≤ H)
  | 0, _ => Or.inl ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0,
      ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, fun j ↦ j.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0⟩
  | k + 1, hk => by
    rcases greedy_orthonormal_step S c₀ hH k (by omega) with
      ⟨p, e, hpS, he, htri, hdiag, hspan⟩ | hnarrow
    · let res : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
        fun w ↦ w - ∑ r : Fin k, ⟪w, e r⟫ • e r
      have hres_orth : ∀ w (r : Fin k), ⟪res w, e r⟫ = 0 := fun w r ↦ by
        simp only [res, inner_sub_left, sum_inner, real_inner_smul_left]
        rw [Finset.sum_eq_single r]
        · rw [real_inner_self_eq_norm_sq, he.1 r, one_pow, mul_one, sub_self]
        · intro s _ hsr; rw [he.2 hsr, mul_zero]
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      by_cases hex : ∃ q ∈ S, H < ‖res (q - c₀)‖
      · obtain ⟨q, hqS, hqH⟩ := hex
        have hnorm_pos : 0 < ‖res (q - c₀)‖ := lt_trans hH hqH
        set e_new : EuclideanSpace ℝ (Fin m) := ‖res (q - c₀)‖⁻¹ • res (q - c₀)
        have he_new_norm : ‖e_new‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
            inv_mul_cancel₀ hnorm_pos.ne']
        have he_new_orth : ∀ r : Fin k, ⟪e_new, e r⟫ = 0 := fun r ↦ by
          rw [real_inner_smul_left, hres_orth (q - c₀) r, mul_zero]
        left
        refine ⟨Fin.snoc p q, Fin.snoc e e_new, ?_, ?_, ?_, ?_, ?_⟩
        · intro i; induction i using Fin.lastCases with
          | last => simp [hqS]
          | cast j => simp [hpS j]
        · refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
          · induction i using Fin.lastCases with
            | last => simpa using he_new_norm
            | cast r => simpa using he.1 r
          · induction i using Fin.lastCases with
            | last =>
              induction j using Fin.lastCases with
              | last => exact (hij rfl).elim
              | cast j' => simpa using he_new_orth j'
            | cast i' =>
              induction j using Fin.lastCases with
              | last => simpa [real_inner_comm] using he_new_orth i'
              | cast j' =>
                have hne : i' ≠ j' := fun h ↦ hij (by rw [h])
                simpa using he.2 hne
        · intro j i hji
          induction i using Fin.lastCases with
          | last =>
            induction j using Fin.lastCases with
            | last => exact (lt_irrefl _ hji).elim
            | cast j' =>
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              exact hspan j' e_new he_new_orth
          | cast i' =>
            induction j using Fin.lastCases with
            | last => exact (not_lt.mpr (Fin.le_last i'.castSucc) hji).elim
            | cast j' =>
              simp only [Fin.snoc_castSucc]
              exact htri j' i' (Fin.castSucc_lt_castSucc_iff.mp hji)
        · intro i
          induction i using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last]
            have hdecomp : q - c₀ = res (q - c₀) + ∑ r : Fin k, ⟪q - c₀, e r⟫ • e r := by
              simp only [res, sub_add_cancel]
            rw [hdecomp, inner_add_left, sum_inner]
            have hzero : ∑ r : Fin k, ⟪⟪q - c₀, e r⟫ • e r, e_new⟫ = 0 :=
              Finset.sum_eq_zero fun r _ ↦ by
                rw [real_inner_smul_left, real_inner_comm e_new (e r), he_new_orth r, mul_zero]
            rw [hzero, add_zero]
            have hval : ⟪res (q - c₀), e_new⟫ = ‖res (q - c₀)‖ := by
              rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
                mul_div_cancel_left₀ _ hnorm_pos.ne']
            rw [hval]; exact hqH.le
          | cast i' => simpa using hdiag i'
        · intro j u hu
          have hu_k : ∀ r : Fin k, ⟪u, e r⟫ = 0 := fun r ↦ by simpa using hu r.castSucc
          have hu_last : ⟪u, e_new⟫ = 0 := by simpa using hu (Fin.last k)
          induction j using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last]
            have hdecomp : q - c₀ = ‖res (q - c₀)‖ • e_new +
                ∑ r : Fin k, ⟪q - c₀, e r⟫ • e r := by
              have hr : ‖res (q - c₀)‖ • e_new = res (q - c₀) := by
                simp only [e_new, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
              rw [hr]; simp only [res, sub_add_cancel]
            rw [hdecomp, inner_add_left, real_inner_smul_left, sum_inner,
              real_inner_comm u e_new, hu_last, mul_zero, zero_add]
            exact Finset.sum_eq_zero fun r _ ↦ by
              rw [real_inner_smul_left, real_inner_comm u (e r), hu_k r, mul_zero]
          | cast j' => simp only [Fin.snoc_castSucc]; exact hspan j' u hu_k
      · push Not at hex
        right
        obtain ⟨u, hu_norm, hu_orth⟩ := exists_unit_orthogonal_of_lt (by omega : k < m) e
        refine ⟨u, hu_norm, fun c hcS ↦ ?_⟩
        have hres_inner : ⟪c - c₀, u⟫ = ⟪res (c - c₀), u⟫ := by
          have hzero : ∑ r : Fin k, ⟪⟪c - c₀, e r⟫ • e r, u⟫ = 0 :=
            Finset.sum_eq_zero fun r _ ↦ by
              rw [real_inner_smul_left, real_inner_comm u (e r), hu_orth r, mul_zero]
          dsimp only [res]
          rw [inner_sub_left (c - c₀), sum_inner, hzero, sub_zero]
        rw [hres_inner]
        calc |⟪res (c - c₀), u⟫| ≤ ‖res (c - c₀)‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ = ‖res (c - c₀)‖ := by rw [hu_norm, mul_one]
          _ ≤ H := hex c hcS
    · exact Or.inr hnarrow

/-- **Greedy Simplex-vs-Slab Dichotomy**: any nonempty finite subset $S \subset \mathbb{R}^m$
either contains an $(m+1)$-tuple `c` with `H ^ m ≤ |(paraboloidNormalMatrix c).det|`, or is
contained in a slab $\{c : |\langle c - c_0, u \rangle| \le H\}$ of thickness $H > 0$. -/
theorem greedy_simplex_or_slab {m : ℕ} (S : Finset (EuclideanSpace ℝ (Fin m)))
    (hS : S.Nonempty) {H : ℝ} (hH : 0 < H) :
    (∃ c : Fin (m + 1) → EuclideanSpace ℝ (Fin m), (∀ j, c j ∈ S) ∧
      H ^ m ≤ |(paraboloidNormalMatrix c).det|) ∨
    (∃ (c₀ u : EuclideanSpace ℝ (Fin m)), c₀ ∈ S ∧ ‖u‖ = 1 ∧
      ∀ c ∈ S, |⟪c - c₀, u⟫| ≤ H) := by
  obtain ⟨c₀, hc₀⟩ := hS
  rcases greedy_orthonormal_step S c₀ hH m le_rfl with
    ⟨p, e, hpS, he, htri, hdiag, _⟩ | ⟨u, hu_norm, hu_le⟩
  · left
    let c : Fin (m + 1) → EuclideanSpace ℝ (Fin m) := Fin.snoc p c₀
    refine ⟨c, fun j ↦ Fin.lastCases (by simpa [c] using hc₀)
      (fun j' ↦ by simpa [c] using hpS j') j, ?_⟩
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := paraboloidNormalMatrix c
    let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j ↦
      Fin.lastCases (if j = Fin.last m then (1 : ℝ) else 0)
        (fun i' ↦ Fin.lastCases (0 : ℝ) (fun j' ↦ -(e i' j')) j) i
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j ↦
      if i = j then (1 : ℝ) else if i = Fin.last m then (-1 : ℝ) else 0
    have hD_orth : D * D.transpose = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [D]
        · simp [D, (Fin.castSucc_lt_last j').ne']
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [D, (Fin.castSucc_lt_last i').ne]
        · simp only [D, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_castSucc,
            Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero, neg_mul_neg,
            Fin.castSucc_inj]
          have hinner : ∑ x : Fin m, e i' x * e j' x = ⟪e i', e j'⟫ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
          rw [hinner]
          by_cases hij : i' = j'
          · subst hij; simp [he.1 i']
          · simp [hij, he.2 hij]
    have hD_det_abs : |D.det| = 1 := by
      have hsq : D.det ^ 2 = 1 := by
        have h1 := congrArg Matrix.det hD_orth
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h1
        exact h1
      nlinarith [sq_abs D.det, abs_nonneg D.det]
    have hU_det : U.det = 1 := by
      have hU_upper_t : U.transpose.BlockTriangular id := by
        intro i j hij
        change j < i at hij
        simp only [Matrix.transpose_apply, U, Matrix.of_apply, hij.ne, ↓reduceIte]
        have hj_ne : j ≠ Fin.last m := (lt_of_lt_of_le hij (Fin.le_last i)).ne
        simp [hj_ne]
      rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hU_upper_t]
      exact Finset.prod_eq_one fun i _ ↦ by simp [U]
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := D * (M * U)
    have hMU_cast : ∀ (k : Fin (m + 1)) (j' : Fin m),
        (M * U) k j'.castSucc = M k j'.castSucc - M k (Fin.last m) := fun k j' ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hsum : ∑ r : Fin m, M k r.castSucc * U r.castSucc j'.castSucc = M k j'.castSucc := by
        rw [Finset.sum_eq_single j']
        · simp [U]
        · intro r _ hr
          have hne : r.castSucc ≠ j'.castSucc := fun h ↦ hr (Fin.castSucc_injective m h)
          have hnl : r.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last r).ne
          simp [U, hne, hnl]
        · intro hj; exact (hj (Finset.mem_univ j')).elim
      rw [hsum]
      have hne : Fin.last m ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
      simp [U, hne, sub_eq_add_neg]
    have hMU_last : ∀ k : Fin (m + 1), (M * U) k (Fin.last m) = M k (Fin.last m) := fun k ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hsum : ∑ r : Fin m, M k r.castSucc * U r.castSucc (Fin.last m) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          have hnl : r.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last r).ne
          simp [U, hnl]
      rw [hsum, zero_add]; simp [U]
    have hB_cc : ∀ i' j' : Fin m, B i'.castSucc j'.castSucc = ⟪p j' - c₀, e i'⟫ := fun i' j' ↦ by
      rw [show B i'.castSucc j'.castSucc = (D * (M * U)) i'.castSucc j'.castSucc from rfl,
        Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hD_cast : ∀ r : Fin m, D i'.castSucc r.castSucc = -(e i' r) := fun r ↦ by
        simp [D]
      have hD_last : D i'.castSucc (Fin.last m) = 0 := by simp [D]
      simp_rw [hD_cast, hD_last, zero_mul, add_zero]
      have hterm : ∀ r : Fin m, -(e i' r) * (M * U) r.castSucc j'.castSucc =
          (p j' r - c₀ r) * e i' r := fun r ↦ by
        rw [hMU_cast]
        simp only [M, c, paraboloidNormalMatrix_apply, paraboloidNormalDir_castSucc,
          Fin.snoc_castSucc, Fin.snoc_last]
        ring
      simp_rw [hterm]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, WithLp.ofLp_sub, Pi.sub_apply, mul_comm]
    have hB_lc : ∀ j' : Fin m, B (Fin.last m) j'.castSucc = 0 := fun j' ↦ by
      rw [show B (Fin.last m) j'.castSucc = (D * (M * U)) (Fin.last m) j'.castSucc from rfl,
        Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hD_cast : ∀ r : Fin m, D (Fin.last m) r.castSucc = 0 := fun r ↦ by
        simp [D, (Fin.castSucc_lt_last r).ne]
      have hD_last : D (Fin.last m) (Fin.last m) = 1 := by simp [D]
      simp_rw [hD_cast, hD_last, zero_mul, Finset.sum_const_zero, zero_add, one_mul, hMU_cast]
      simp [M, paraboloidNormalMatrix_apply]
    have hB_ll : B (Fin.last m) (Fin.last m) = 1 := by
      rw [show B (Fin.last m) (Fin.last m) = (D * (M * U)) (Fin.last m) (Fin.last m) from rfl,
        Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hD_cast : ∀ r : Fin m, D (Fin.last m) r.castSucc = 0 := fun r ↦ by
        simp [D, (Fin.castSucc_lt_last r).ne]
      have hD_last : D (Fin.last m) (Fin.last m) = 1 := by simp [D]
      simp_rw [hD_cast, hD_last, zero_mul, Finset.sum_const_zero, zero_add, one_mul, hMU_last]
      simp [M, paraboloidNormalMatrix_apply]
    have hB_upper : B.BlockTriangular id := by
      intro i j hij
      change j < i at hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact (lt_irrefl _ hij).elim
        | cast j' => exact hB_lc j'
      | cast i' =>
        induction j using Fin.lastCases with
        | last => exact (not_lt.mpr (Fin.le_last i'.castSucc) hij).elim
        | cast j' => rw [hB_cc]; exact htri j' i' (Fin.castSucc_lt_castSucc_iff.mp hij)
    have hB_det : B.det = ∏ i' : Fin m, ⟪p i' - c₀, e i'⟫ := by
      rw [Matrix.det_of_isUpperTriangular hB_upper, Fin.prod_univ_castSucc, hB_ll, mul_one]
      exact Finset.prod_congr rfl fun i' _ ↦ hB_cc i' i'
    have hdet_eq : |M.det| = |B.det| := by
      simp only [B, Matrix.det_mul, abs_mul, hD_det_abs, hU_det, one_mul, mul_one]
    rw [hdet_eq, hB_det, Finset.abs_prod]
    calc H ^ m = ∏ _i : Fin m, H := by simp
      _ ≤ ∏ i : Fin m, |⟪p i - c₀, e i⟫| := by
          gcongr with i _
          exact (hdiag i).trans (le_abs_self _)
  · exact Or.inr ⟨c₀, u, hc₀, hu_norm, hu_le⟩

/-- Grid-cap version of `greedy_simplex_or_slab`: for a nonempty collection `U` of scale-`K`
paraboloid grid caps, whenever `K` is sufficiently large relative to `M ^ m`, either `U` contains
a `(1 / (2 M^m))`-transverse `(m + 1)`-tuple (stable under `K⁻¹` center perturbations) or all
cap centers of `U` lie in a `(1 / M)`-slab. -/
theorem greedy_parabGrid_broad_or_slab {m K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hKM : 2 * (((m + 1).factorial : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m *
      ((M : ℝ) ^ m) ≤ (K : ℝ))
    (U : Finset (ParabGridIdx m K)) (hU : U.Nonempty) :
    (∃ τ : Fin (m + 1) → ParabGridIdx m K, (∀ j, τ j ∈ U) ∧
      ∀ c : Fin (m + 1) → EuclideanSpace ℝ (Fin m),
        (∀ j i, |c j i - parabGridCenter m K (τ j) i| ≤ (K : ℝ)⁻¹) →
        (1 / 2 : ℝ) * ((M : ℝ)⁻¹) ^ m ≤ |(paraboloidNormalMatrix c).det|) ∨
    (∃ (c₀ u : EuclideanSpace ℝ (Fin m)), (∀ i, |c₀ i| ≤ 1) ∧ ‖u‖ = 1 ∧
      ∀ τ ∈ U, |⟪parabGridCenter m K τ - c₀, u⟫| ≤ (M : ℝ)⁻¹) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let S : Finset (EuclideanSpace ℝ (Fin m)) := U.image (parabGridCenter m K)
  have hS_ne : S.Nonempty := hU.image _
  rcases greedy_simplex_or_slab S hS_ne (inv_pos.mpr hM_pos) with
    ⟨c_pts, hcS, hdet⟩ | ⟨c₀, u, hc₀S, hu_norm, hu_le⟩
  · left
    have hpick : ∀ j : Fin (m + 1), ∃ τ ∈ U, parabGridCenter m K τ = c_pts j := fun j ↦
      Finset.mem_image.mp (hcS j)
    choose τ hτU hτeq using hpick
    refine ⟨τ, hτU, fun c hc_diff ↦ ?_⟩
    have hpert := abs_det_paraboloidNormalMatrix_sub_le
      (fun j ↦ parabGridCenter m K (τ j)) c (inv_nonneg.mpr hK_pos.le)
      (inv_le_one_of_one_le₀ (by exact_mod_cast hK))
      (fun j i ↦ abs_parabGridCenter_le_one hK (τ j) i) hc_diff
    have hdet' : ((M : ℝ)⁻¹) ^ m ≤
        |(paraboloidNormalMatrix (fun j ↦ parabGridCenter m K (τ j))).det| := by
      have heq : (fun j ↦ parabGridCenter m K (τ j)) = c_pts := funext hτeq
      rw [heq]; exact hdet
    have hsmall : (((m + 1).factorial : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m * (K : ℝ)⁻¹ ≤
        (1 / 2 : ℝ) * ((M : ℝ)⁻¹) ^ m := by
      rw [inv_pow]
      have hMm_pos : (0 : ℝ) < (M : ℝ) ^ m := pow_pos hM_pos m
      have h1 : (((m + 1).factorial : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m *
          (2 * (M : ℝ) ^ m) ≤ (K : ℝ) := by linarith
      have h2 := div_le_div_of_nonneg_right h1
        (by positivity : (0 : ℝ) ≤ (K : ℝ) * (2 * (M : ℝ) ^ m))
      have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
      have hMm_ne : (M : ℝ) ^ m ≠ 0 := hMm_pos.ne'
      calc (((m + 1).factorial : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m * (K : ℝ)⁻¹
          = (((m + 1).factorial : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m *
              (2 * (M : ℝ) ^ m) / ((K : ℝ) * (2 * (M : ℝ) ^ m)) := by
            field_simp [hK_ne, hMm_ne]
        _ ≤ (K : ℝ) / ((K : ℝ) * (2 * (M : ℝ) ^ m)) := h2
        _ = (1 / 2 : ℝ) * ((M : ℝ) ^ m)⁻¹ := by field_simp [hK_ne, hMm_ne]
    linarith [abs_sub_abs_le_abs_sub
      (paraboloidNormalMatrix (fun j ↦ parabGridCenter m K (τ j))).det
      (paraboloidNormalMatrix c).det,
      abs_sub_comm (paraboloidNormalMatrix c).det
        (paraboloidNormalMatrix (fun j ↦ parabGridCenter m K (τ j))).det]
  · right
    obtain ⟨τ₀, _, hτ₀eq⟩ := Finset.mem_image.mp hc₀S
    refine ⟨c₀, u, fun i ↦ by rw [← hτ₀eq]; exact abs_parabGridCenter_le_one hK τ₀ i, hu_norm,
      fun τ hτU ↦ hu_le _ (Finset.mem_image_of_mem _ hτU)⟩

end GreedySlab

/-! ### Section 2: Slab Decoupling in Dimension 1 and Dimension `d + 1` -/

section SlabDecoupling

/-- **1D Slab Decoupling**: in $m = 1$, a $(C_{\mathrm{sl}} / M)$-slab contains at most
$\lceil C_{\mathrm{sl}} \rceil + 1$ grid caps of scale $M$, giving direct Cauchy–Schwarz
decoupling with constant independent of $M$. -/
theorem slab_decoupling_dim_one {M : ℕ} (hM : 1 ≤ M) {p C_sl : ℝ} (hp : 1 ≤ p) (_hC : 0 ≤ C_sl)
    (c₀ u : EuclideanSpace ℝ (Fin 1)) (hu : ‖u‖ = 1)
    (U : Finset (ParabGridIdx 1 M))
    (hslab : ∀ α ∈ U, |⟪parabGridCenter 1 M α - c₀, u⟫| ≤ C_sl / (M : ℝ))
    (f : ParabGridIdx 1 M → EuclideanSpace ℝ (Fin 2) → ℂ) :
    eLpNorm (∑ α ∈ U, f α) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (((⌈C_sl⌉₊ + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
        (∑ α ∈ U, eLpNorm (f α) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hu0 : |u 0| = 1 := by
    have hsq : ‖u‖ ^ 2 = (u 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    rw [hu, one_pow] at hsq; nlinarith [sq_abs (u 0), abs_nonneg (u 0)]
  have hcard_le : U.card ≤ ⌈C_sl⌉₊ + 1 := by
    by_cases hU : U.Nonempty
    · obtain ⟨α₀, hα₀U, hα₀_min⟩ := U.exists_min_image (fun α : ParabGridIdx 1 M ↦ (α 0 : ℕ)) hU
      let I : Finset ℕ := Finset.Icc (α₀ 0 : ℕ) ((α₀ 0 : ℕ) + ⌈C_sl⌉₊)
      have hinj : Set.InjOn (fun α : ParabGridIdx 1 M ↦ (α 0 : ℕ)) U := fun _ _ _ _ h ↦ by
        ext i; fin_cases i; exact h
      have hmaps : Set.MapsTo (fun α : ParabGridIdx 1 M ↦ (α 0 : ℕ)) U I := fun α hαU ↦ by
        simp only [I, Finset.mem_coe, Finset.mem_Icc]
        refine ⟨hα₀_min α hαU, ?_⟩
        have hdiff_inner : |⟪parabGridCenter 1 M α - parabGridCenter 1 M α₀, u⟫| ≤
            2 * C_sl / (M : ℝ) := by
          have hsub : parabGridCenter 1 M α - parabGridCenter 1 M α₀ =
              (parabGridCenter 1 M α - c₀) - (parabGridCenter 1 M α₀ - c₀) := by abel
          rw [hsub, inner_sub_left]
          calc |⟪parabGridCenter 1 M α - c₀, u⟫ - ⟪parabGridCenter 1 M α₀ - c₀, u⟫|
              ≤ |⟪parabGridCenter 1 M α - c₀, u⟫| + |⟪parabGridCenter 1 M α₀ - c₀, u⟫| :=
                abs_sub _ _
            _ ≤ C_sl / (M : ℝ) + C_sl / (M : ℝ) := add_le_add (hslab α hαU) (hslab α₀ hα₀U)
            _ = 2 * C_sl / (M : ℝ) := by ring
        have hinner_eq : |⟪parabGridCenter 1 M α - parabGridCenter 1 M α₀, u⟫| =
            |parabGridCenter 1 M α 0 - parabGridCenter 1 M α₀ 0| := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, WithLp.ofLp_sub, Pi.sub_apply, abs_mul, hu0]
        rw [hinner_eq, parabGridCenter_apply, parabGridCenter_apply] at hdiff_inner
        have hnum : |(-1 + (2 * ((α 0 : ℕ) : ℝ) + 1) / (M : ℝ)) -
              (-1 + (2 * ((α₀ 0 : ℕ) : ℝ) + 1) / (M : ℝ))| =
            2 * (((α 0 : ℕ) : ℝ) - ((α₀ 0 : ℕ) : ℝ)) / (M : ℝ) := by
          have hge : ((α₀ 0 : ℕ) : ℝ) ≤ ((α 0 : ℕ) : ℝ) := by exact_mod_cast hα₀_min α hαU
          have hsimp : (-1 + (2 * ((α 0 : ℕ) : ℝ) + 1) / (M : ℝ)) -
              (-1 + (2 * ((α₀ 0 : ℕ) : ℝ) + 1) / (M : ℝ)) =
              2 * (((α 0 : ℕ) : ℝ) - ((α₀ 0 : ℕ) : ℝ)) / (M : ℝ) := by ring
          rw [hsimp, abs_of_nonneg (div_nonneg (by linarith) hM_pos.le)]
        rw [hnum] at hdiff_inner
        have hle_real : ((α 0 : ℕ) : ℝ) - ((α₀ 0 : ℕ) : ℝ) ≤ C_sl := by
          have hmul := (div_le_div_iff_of_pos_right hM_pos).mp hdiff_inner; linarith
        exact_mod_cast (by linarith [Nat.le_ceil C_sl] :
          ((α 0 : ℕ) : ℝ) ≤ ((α₀ 0 : ℕ) : ℝ) + (⌈C_sl⌉₊ : ℝ))
      calc U.card = (U.image (fun α : ParabGridIdx 1 M ↦ (α 0 : ℕ))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ I.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
        _ = ⌈C_sl⌉₊ + 1 := by simp only [I, Nat.card_Icc]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hU]; simp
  refine (eLpNorm_finset_sum_le_cs U f hp).trans (mul_le_mul_left ?_ _)
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (by exact_mod_cast hcard_le) (by positivity))

private noncomputable def householderIsometry {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1)))
    (_hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := by
  let e : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single (Fin.last d) (1 : ℝ)
  by_cases hue : u = e
  · exact LinearIsometryEquiv.refl ℝ _
  · let w : EuclideanSpace ℝ (Fin (d + 1)) := u - e
    have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hue)
    let Qlin : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
      { toFun := fun x ↦ x - ((2 * ⟪x, w⟫) / ‖w‖ ^ 2) • w
        map_add' := fun x y ↦ by rw [inner_add_left, mul_add, add_div, add_smul]; abel
        map_smul' := fun r x ↦ by
          change r • x - (2 * ⟪r • x, w⟫ / ‖w‖ ^ 2) • w = r • (x - (2 * ⟪x, w⟫ / ‖w‖ ^ 2) • w)
          rw [real_inner_smul_left, smul_sub r x, smul_smul]; congr 2; ring }
    have hinv : ∀ x, Qlin (Qlin x) = x := fun x ↦ by
      simp only [Qlin, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      have hcoeff : 2 * (⟪x, w⟫ - 2 * ⟪x, w⟫ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * ⟪x, w⟫ / ‖w‖ ^ 2) := by field_simp [hw_ne]; ring
      rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ x, ‖Qlin x‖ = ‖x‖ := fun x ↦ by
      have hsq : ‖Qlin x‖ ^ 2 = ‖x‖ ^ 2 := by
        simp only [Qlin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        field_simp [hw_ne]; ring
      nlinarith [norm_nonneg (Qlin x), norm_nonneg x]
    exact { toLinearEquiv := LinearEquiv.mk Qlin Qlin hinv hinv, norm_map' := hnorm }

private lemma householderIsometry_invol {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1)))
    (hu : ‖u‖ = 1) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    householderIsometry u hu (householderIsometry u hu x) = x := by
  dsimp only [householderIsometry]
  split_ifs with hue
  · rfl
  · set w : EuclideanSpace ℝ (Fin (d + 1)) := u - EuclideanSpace.single (Fin.last d) (1 : ℝ)
    have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hue)
    change (x - (2 * ⟪x, w⟫ / ‖w‖ ^ 2) • w) -
      (2 * ⟪x - (2 * ⟪x, w⟫ / ‖w‖ ^ 2) • w, w⟫ / ‖w‖ ^ 2) • w = x
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hcoeff : 2 * (⟪x, w⟫ - 2 * ⟪x, w⟫ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
        -(2 * ⟪x, w⟫ / ‖w‖ ^ 2) := by field_simp [hw_ne]; ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma householderIsometry_apply_u {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1)))
    (hu : ‖u‖ = 1) :
    householderIsometry u hu u = EuclideanSpace.single (Fin.last d) (1 : ℝ) := by
  dsimp only [householderIsometry]
  split_ifs with hue
  · exact hue
  · let e : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single (Fin.last d) (1 : ℝ)
    have hw_sq_eq : ‖u - e‖ ^ 2 = 2 * ⟪u, u - e⟫ := by
      rw [norm_sub_sq_real, hu, show ‖e‖ = 1 by simp [e], inner_sub_right,
        real_inner_self_eq_norm_sq, hu]; ring
    have hw_sq_ne : ‖u - e‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hue)) 2).ne'
    change u - (2 * ⟪u, u - e⟫ / ‖u - e‖ ^ 2) • (u - e) = e
    rw [← hw_sq_eq, div_self hw_sq_ne, one_smul, sub_sub_cancel]

private lemma householderIsometry_last_eq_inner {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1)))
    (hu : ‖u‖ = 1) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    householderIsometry u hu x (Fin.last d) = ⟪x, u⟫ := by
  let Q := householderIsometry u hu
  have h1 : Q x (Fin.last d) = ⟪Q x, EuclideanSpace.single (Fin.last d) (1 : ℝ)⟫ := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [h1, ← householderIsometry_apply_u u hu, Q.inner_map_map]

private noncomputable def splitSlabLIE (d : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 2)) := by
  let fwd : WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × ℝ) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (d + 2)) :=
    { toFun := fun p ↦ WithLp.toLp 2 (Fin.lastCases (p.ofLp.1 (Fin.last d))
        (Fin.lastCases p.ofLp.2 (fun i : Fin d ↦ p.ofLp.1 i.castSucc)))
      map_add' := fun p q ↦ by
        ext k; induction k using Fin.lastCases with
        | last => simp
        | cast k' => induction k' using Fin.lastCases <;> simp
      map_smul' := fun r p ↦ by
        ext k; induction k using Fin.lastCases with
        | last => simp
        | cast k' => induction k' using Fin.lastCases <;> simp }
  let bwd : EuclideanSpace ℝ (Fin (d + 2)) → WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × ℝ) :=
    fun ζ ↦ WithLp.toLp 2 (WithLp.toLp 2 (Fin.lastCases (ζ (Fin.last (d + 1)))
      (fun i : Fin d ↦ ζ i.castSucc.castSucc)), ζ (Fin.last d).castSucc)
  have hleft : Function.LeftInverse bwd fwd := fun p ↦ by
    apply WithLp.ofLp_injective 2; ext k
    · induction k using Fin.lastCases <;> simp [fwd, bwd]
    · simp [fwd, bwd]
  have hright : Function.RightInverse bwd fwd := fun ζ ↦ by
    ext k; induction k using Fin.lastCases with
    | last => simp [fwd, bwd]
    | cast k' => induction k' using Fin.lastCases <;> simp [fwd, bwd]
  refine { toLinearEquiv := LinearEquiv.mk fwd bwd hleft hright, norm_map' := fun p ↦ ?_ }
  change ‖fwd p‖ = ‖p‖
  have hsq : ‖fwd p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      ← real_inner_self_eq_norm_sq p, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Fin.lastCases_last,
      Fin.lastCases_castSucc, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg (fwd p), norm_nonneg p]

private lemma splitSlabLIE_castSucc_castSucc (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ)
    (i : Fin d) :
    splitSlabLIE d (WithLp.toLp 2 (y, t)) i.castSucc.castSucc = y i.castSucc := by
  simp [splitSlabLIE]

private lemma splitSlabLIE_last_castSucc (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    splitSlabLIE d (WithLp.toLp 2 (y, t)) (Fin.last d).castSucc = t := by
  simp [splitSlabLIE]

private lemma splitSlabLIE_last (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    splitSlabLIE d (WithLp.toLp 2 (y, t)) (Fin.last (d + 1)) = y (Fin.last d) := by
  simp [splitSlabLIE]

private lemma splitSlabLIE_inner (d : ℕ) (y η : EuclideanSpace ℝ (Fin (d + 1))) (t τ : ℝ) :
    ⟪splitSlabLIE d (WithLp.toLp 2 (η, τ)), splitSlabLIE d (WithLp.toLp 2 (y, t))⟫ =
      ⟪η, y⟫ + τ * t := by
  rw [(splitSlabLIE d).inner_map_map]; simp [WithLp.prod_inner_apply, mul_comm]

private noncomputable def splitSlabMap (d : ℕ)
    (p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ) : EuclideanSpace ℝ (Fin (d + 2)) :=
  splitSlabLIE d (WithLp.toLp 2 p)

private lemma continuous_splitSlabMap (d : ℕ) : Continuous (splitSlabMap d) :=
  (splitSlabLIE d).continuous.comp (WithLp.prod_continuous_toLp 2 _ _)

private lemma measurePreserving_splitSlabMap (d : ℕ) :
    MeasurePreserving (splitSlabMap d) volume volume :=
  (splitSlabLIE d).measurePreserving.comp
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin (d + 1))) ℝ)

private lemma prodWeight_splitSlabMap (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    prodWeight 2 0 1 (splitSlabMap d (y, t)) =
      prodWeight 2 0 1 y * (1 + |t|) ^ (-(2 : ℝ)) := by
  rw [prodWeight_def, prodWeight_def, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
    Fin.prod_univ_castSucc]
  simp only [splitSlabMap, splitSlabLIE_castSucc_castSucc, splitSlabLIE_last_castSucc,
    splitSlabLIE_last, PiLp.zero_apply, sub_zero, div_one]; ring

private noncomputable def sliceSchwartz (d : ℕ) (t : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) := by
  let g : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 2)) :=
    fun y ↦ splitSlabMap d (y, t)
  have hg_temp : g.HasTemperateGrowth := by
    let L₀ : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × ℝ) :=
      { toFun := fun y ↦ WithLp.toLp 2 (y, (0 : ℝ))
        map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; simp
        map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; simp }
    let L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
      ((splitSlabLIE d).toLinearEquiv.toLinearMap.comp L₀).toContinuousLinearMap
    have hfun : g = fun y ↦ L y + splitSlabMap d (0, t) := funext fun y ↦ by
      have hadd : WithLp.toLp 2 (y, t) = WithLp.toLp 2 (y, (0 : ℝ)) + WithLp.toLp 2 (0, t) := by
        apply WithLp.ofLp_injective 2; simp
      change splitSlabLIE d (WithLp.toLp 2 (y, t)) =
        splitSlabLIE d (WithLp.toLp 2 (y, (0 : ℝ))) + splitSlabLIE d (WithLp.toLp 2 (0, t))
      rw [hadd, map_add]
    rw [hfun]; exact L.hasTemperateGrowth.add (Function.HasTemperateGrowth.const _)
  have hg_iso : Isometry g := by
    rw [isometry_iff_dist_eq]; intro y₁ y₂
    simp only [g, splitSlabMap, dist_eq_norm]
    rw [← map_sub, (splitSlabLIE d).norm_map]
    have hsub : WithLp.toLp 2 (y₁, t) - WithLp.toLp 2 (y₂, t) =
        WithLp.toLp 2 (y₁ - y₂, (0 : ℝ)) := by apply WithLp.ofLp_injective 2; simp
    rw [hsub]
    have hsq : ‖WithLp.toLp 2 (y₁ - y₂, (0 : ℝ))‖ ^ 2 = ‖y₁ - y₂‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (y₁ - y₂, (0 : ℝ))), norm_nonneg (y₁ - y₂)]
  exact SchwartzMap.compCLMOfAntilipschitz ℂ hg_temp hg_iso.antilipschitzWith

private lemma integrable_one_add_abs_rpow_neg_two :
    Integrable (fun τ : ℝ ↦ (1 + |τ|) ^ (-(2 : ℝ))) volume := by
  have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ (1 + |τ|) ^ (-(2 : ℝ))) volume :=
    (Continuous.rpow_const (continuous_const.add continuous_abs) fun τ ↦
      Or.inl (by simp only [Pi.add_apply]; linarith [abs_nonneg τ])).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have hlin : ∫⁻ τ : ℝ, ‖(1 + |τ|) ^ (-(2 : ℝ))‖ₑ =
      ∫⁻ x : EuclideanSpace ℝ (Fin 1), ENNReal.ofReal (prodWeight 2 0 1 x) := by
    let e1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      { toLinearEquiv :=
          { toFun := fun τ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ τ
            map_add' := fun _ _ ↦ by ext; simp
            map_smul' := fun _ _ ↦ by ext; simp
            invFun := fun x ↦ x 0, left_inv := fun _ ↦ rfl
            right_inv := fun x ↦ by ext i; fin_cases i; rfl }
        norm_map' := fun τ ↦ by rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs] }
    rw [← e1.measurePreserving.lintegral_comp
      (measurable_prodWeight 2 0 zero_lt_one).ennreal_ofReal]
    refine lintegral_congr fun τ ↦ ?_
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (by linarith [abs_nonneg τ]) _)]
    congr 1; simp [prodWeight_def, e1]
  rw [HasFiniteIntegral, hlin]
  exact lt_of_le_of_lt (lintegral_prodWeight_le (by norm_num) zero_lt_one 0) ENNReal.ofReal_lt_top

private lemma integrable_prodWeight_two (n : ℕ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ prodWeight 2 0 1 y) volume := by
  refine ⟨(continuous_prodWeight 2 0 zero_lt_one).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr fun y ↦
    Real.eNorm_eq_ofReal (prodWeight_pos (E := 2) zero_lt_one 0 y).le]
  exact lt_of_le_of_lt (lintegral_prodWeight_le (by norm_num) zero_lt_one 0) ENNReal.ofReal_lt_top

private lemma support_fourier_sliceSchwartz_subset {d : ℕ} (t : ℝ)
    (h : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) (S : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hsupp : ∀ η τ, splitSlabMap d (η, τ) ∈
      Function.support ((𝓕 h : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) :
        EuclideanSpace ℝ (Fin (d + 2)) → ℂ) → η ∈ S) :
    Function.support ((𝓕 (sliceSchwartz d t h) : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
      EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⊆ S := by
  let h_t : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) := sliceSchwartz d t h
  let ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ := fun η ↦
    ∫ τ : ℝ, Real.fourierChar (τ * t) •
      (𝓕 h : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) (splitSlabMap d (η, τ))
  obtain ⟨C, hC_pos, hC_le⟩ :=
    exists_schwartz_norm_le_prodWeight (𝓕 h : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ))
      (by norm_num : (0 : ℝ) ≤ 2)
  have hdom : ∀ η τ, ‖Real.fourierChar (τ * t) •
        (𝓕 h : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) (splitSlabMap d (η, τ))‖ ≤
      C * prodWeight 2 0 1 η * (1 + |τ|) ^ (-(2 : ℝ)) := fun η τ ↦ by
    rw [Circle.norm_smul]
    calc ‖(𝓕 h : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) (splitSlabMap d (η, τ))‖
        ≤ C * prodWeight 2 0 1 (splitSlabMap d (η, τ)) := hC_le _
      _ = C * prodWeight 2 0 1 η * (1 + |τ|) ^ (-(2 : ℝ)) := by
          rw [prodWeight_splitSlabMap]; ring
  have hψ_cont : Continuous ψ := by
    refine continuous_of_dominated (bound := fun τ : ℝ ↦ C * (1 + |τ|) ^ (-(2 : ℝ))) ?_ ?_ ?_ ?_
    · intro η
      exact ((Real.continuous_fourierChar.comp (continuous_id.mul continuous_const)).smul
        ((𝓕 h).continuous.comp ((continuous_splitSlabMap d).comp
          (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
    · intro η
      refine Filter.Eventually.of_forall fun τ ↦ (hdom η τ).trans ?_
      have hpw_le : prodWeight 2 0 1 η ≤ 1 := prodWeight_le_one (by norm_num) zero_lt_one 0 η
      exact mul_le_mul_of_nonneg_right (by nlinarith)
        (Real.rpow_nonneg (by linarith [abs_nonneg τ]) _)
    · exact integrable_one_add_abs_rpow_neg_two.const_mul C
    · exact Filter.Eventually.of_forall fun τ ↦
        continuous_const.smul ((𝓕 h).continuous.comp ((continuous_splitSlabMap d).comp
          (continuous_id.prodMk continuous_const)))
  have hψ_int : Integrable ψ volume := by
    let I₁ : ℝ := ∫ τ : ℝ, (1 + |τ|) ^ (-(2 : ℝ))
    refine ((integrable_prodWeight_two (d + 1)).const_mul (C * I₁)).mono'
      hψ_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun η ↦ ?_)
    calc ‖ψ η‖ ≤ ∫ τ : ℝ, ‖Real.fourierChar (τ * t) •
            (𝓕 h : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) (splitSlabMap d (η, τ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ τ : ℝ, C * prodWeight 2 0 1 η * (1 + |τ|) ^ (-(2 : ℝ)) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_one_add_abs_rpow_neg_two.const_mul _)
            (Filter.Eventually.of_forall (hdom η))
      _ = C * I₁ * prodWeight 2 0 1 η := by rw [integral_const_mul]; dsimp only [I₁]; ring
  have hfInv_eq : 𝓕⁻ ψ = (h_t : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) := by
    ext y; rw [Real.fourierInv_eq]
    have hinv_h := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ) ↦
        g (splitSlabMap d (y, t)))
      (FourierPair.fourierInv_fourier_eq (F := 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) h)
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at hinv_h
    change ∫ η, Real.fourierChar ⟪η, y⟫ • ψ η = h (splitSlabMap d (y, t))
    rw [← hinv_h]
    have hmp := measurePreserving_splitSlabMap d
    have hme : MeasurableEmbedding (splitSlabMap d) :=
      (splitSlabLIE d).toHomeomorph.measurableEmbedding.comp
        (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × ℝ)).measurableEmbedding
    have hint_joint : Integrable (fun p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ ↦
        Real.fourierChar ⟪splitSlabMap d p, splitSlabMap d (y, t)⟫ •
          (𝓕 h : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) (splitSlabMap d p)) volume := by
      have hint_base : Integrable (fun ζ : EuclideanSpace ℝ (Fin (d + 2)) ↦
          Real.fourierChar ⟪ζ, splitSlabMap d (y, t)⟫ •
            (𝓕 h : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) ζ) volume := by
        refine (𝓕 h).integrable.norm.mono' ?_ (Filter.Eventually.of_forall fun ζ ↦ by
          rw [Circle.norm_smul])
        exact ((Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const)).smul (𝓕 h).continuous).aestronglyMeasurable
      exact hmp.integrable_comp_of_integrable hint_base
    rw [← hmp.integral_comp hme _, Measure.volume_eq_prod, integral_prod _ hint_joint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only [ψ]
    have hpull : ∀ (u : Circle) (F : ℝ → ℂ), ∫ τ : ℝ, u • F τ = u • ∫ τ : ℝ, F τ :=
      fun u F ↦ integral_const_mul (u : ℂ) F
    rw [← hpull]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
    dsimp only [splitSlabMap]; rw [splitSlabLIE_inner, AddChar.map_add_eq_mul, mul_smul]
  have hfourier_eq : ∀ η, (𝓕 h_t : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) η = ψ η := by
    have hψ_f_int : Integrable (𝓕 ψ) volume := by
      have heq_f : 𝓕 ψ = fun v ↦ (h_t : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (-v) := by
        ext v; rw [Real.fourier_eq, ← congrFun hfInv_eq (-v), Real.fourierInv_eq]
        exact integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by simp [inner_neg_right])
      rw [heq_f]; exact h_t.integrable.comp_neg
    have hinv_ψ := hψ_cont.fourier_fourierInv_eq hψ_int hψ_f_int
    intro η; rw [SchwartzMap.fourier_coe, ← hfInv_eq]; exact congrFun hinv_ψ η
  intro η hη
  rw [Function.mem_support, hfourier_eq η] at hη
  by_contra hnot; apply hη; dsimp only [ψ]
  exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun τ ↦ by
    have hzero : (𝓕 h : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) (splitSlabMap d (η, τ)) = 0 := by
      by_contra hne; exact hnot (hsupp η τ hne)
    simp [hzero])

private lemma lintegral_finset_sum_rpow_le {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : Finset ι) (a : ι → X → ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r)
    (hmeas : ∀ i ∈ S, AEMeasurable (a i) μ) :
    (∫⁻ x, (∑ i ∈ S, a i x) ^ r ∂μ) ^ (1 / r) ≤
      ∑ i ∈ S, (∫⁻ x, a i x ^ r ∂μ) ^ (1 / r) := by
  have hr_pos : 0 < r := by linarith
  by_cases htop : ∃ i ∈ S, ∫⁻ x, a i x ^ r ∂μ = ⊤
  · obtain ⟨i, hiS, hi_top⟩ := htop
    have hterm_top : (∫⁻ x, a i x ^ r ∂μ) ^ (1 / r) = ⊤ := by
      rw [hi_top, ENNReal.top_rpow_of_pos (by positivity)]
    have hsum_top : ∑ j ∈ S, (∫⁻ x, a j x ^ r ∂μ) ^ (1 / r) = ⊤ :=
      eq_top_iff.mpr (hterm_top ▸ Finset.single_le_sum
        (f := fun j ↦ (∫⁻ x, a j x ^ r ∂μ) ^ (1 / r)) (fun _ _ ↦ bot_le) hiS)
    rw [hsum_top]; exact le_top
  push Not at htop
  have hfin_ae : ∀ i ∈ S, ∀ᵐ x ∂μ, a i x ≠ ⊤ := fun i hiS ↦ by
    have h1 := ae_lt_top' ((hmeas i hiS).pow_const r) (htop i hiS)
    filter_upwards [h1] with x hx
    intro hax
    rw [hax, ENNReal.top_rpow_of_pos hr_pos] at hx
    exact lt_irrefl ⊤ hx
  have hall_ae : ∀ᵐ x ∂μ, ∀ i ∈ S, a i x ≠ ⊤ :=
    (ae_ball_iff S.countable_toSet).mpr hfin_ae
  let g : ι → X → ℝ := fun i x ↦ (a i x).toReal
  have hg_meas : ∀ i ∈ S, AEStronglyMeasurable (g i) μ :=
    fun i hiS ↦ (hmeas i hiS).ennreal_toReal.aestronglyMeasurable
  have hlp_eq : ∀ i ∈ S, eLpNorm (g i) (ENNReal.ofReal r) μ =
      (∫⁻ x, a i x ^ r ∂μ) ^ (1 / r) := fun i hiS ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
      ENNReal.ofReal_ne_top (hg_meas i hiS), ENNReal.toReal_ofReal hr_pos.le]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hfin_ae i hiS] with x hx
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
  have hsum_eq : eLpNorm (∑ i ∈ S, g i) (ENNReal.ofReal r) μ =
      (∫⁻ x, (∑ i ∈ S, a i x) ^ r ∂μ) ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
      ENNReal.ofReal_ne_top (Finset.aestronglyMeasurable_sum S hg_meas),
      ENNReal.toReal_ofReal hr_pos.le]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hall_ae] with x hx
    have hnn : 0 ≤ (∑ i ∈ S, g i) x := by
      rw [Finset.sum_apply]; exact Finset.sum_nonneg fun i _ ↦ ENNReal.toReal_nonneg
    rw [Real.eNorm_eq_ofReal hnn, Finset.sum_apply]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
    exact Finset.sum_congr rfl fun i hiS ↦ ENNReal.ofReal_toReal (hx i hiS)
  rw [← hsum_eq]
  have hr_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  refine (eLpNorm_sum_le hr_ge1).trans_eq ?_
  exact Finset.sum_congr rfl hlp_eq

/-- **Higher-Dimensional Slab Decoupling**: for $m = d + 1 \ge 2$, scale-$M$ paraboloid caps
whose centers lie in a $(C_{\mathrm{sl}}/M)$-slab decouple using $d$-dimensional paraboloid
decoupling at scale $M$ with aperture $A_d = A + 1 + ((d + 1) A + C_{\mathrm{sl}})^2 / 2$,
losing only a $(d, C_{\mathrm{sl}})$-dependent fiber-multiplicity factor independent of $M$. -/
theorem slab_decoupling_dim_succ {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    {p A C_sl D : ℝ} (hp : 2 ≤ p) (hA : 1 ≤ A) (_hC : 0 ≤ C_sl) (hD : 0 ≤ D)
    (hdec : StdParabDecoupling d p (A + 1 + (((d + 1 : ℕ) : ℝ) * A + C_sl) ^ 2 / 2) M D)
    (c₀ u : EuclideanSpace ℝ (Fin (d + 1))) (hu : ‖u‖ = 1)
    (U : Finset (ParabGridIdx (d + 1) M))
    (hslab : ∀ α ∈ U, |⟪parabGridCenter (d + 1) M α - c₀, u⟫| ≤ C_sl / (M : ℝ))
    (f : ParabGridIdx (d + 1) M → 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ))
    (hsupp : ∀ α ∈ U, Function.support
      ((𝓕 (f α) : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) :
        EuclideanSpace ℝ (Fin (d + 2)) → ℂ) ⊆ parabGridCap (d + 1) M A α) :
    let K_fib : ℕ := ⌈((d : ℝ) * ((d + 1 : ℕ) : ℝ) + C_sl)⌉₊
    eLpNorm (∑ α ∈ U, (f α : EuclideanSpace ℝ (Fin (d + 2)) → ℂ)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (D * (((2 * K_fib + 1) ^ (d + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
        (∑ α ∈ U, eLpNorm (f α : EuclideanSpace ℝ (Fin (d + 2)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  intro K_fib
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let ρ : ℝ := ((d + 1 : ℕ) : ℝ)
  have hρ_ge1 : (1 : ℝ) ≤ ρ := by dsimp only [ρ]; norm_cast; omega
  have hρ_pos : 0 < ρ := by linarith
  let Q := householderIsometry u hu
  let t₀ : ℝ := ⟪c₀, u⟫
  let A_d : ℝ := A + 1 + (ρ * A + C_sl) ^ 2 / 2
  -- Build the frequency affine equivalence `B` and shift `ξ₀`
  let B_fwd : EuclideanSpace ℝ (Fin (d + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
    { toFun := fun ζ ↦
        let η' : EuclideanSpace ℝ (Fin (d + 1)) :=
          WithLp.toLp 2 (Fin.lastCases (ζ (Fin.last d).castSucc)
            (fun i : Fin d ↦ ρ * ζ i.castSucc.castSucc))
        WithLp.toLp 2 (Fin.lastCases
          (ρ ^ 2 * ζ (Fin.last (d + 1)) + t₀ * ζ (Fin.last d).castSucc)
          (fun j : Fin (d + 1) ↦ Q η' j))
      map_add' := fun ζ₁ ζ₂ ↦ by
        have hη : (WithLp.toLp 2 (Fin.lastCases ((ζ₁ + ζ₂) (Fin.last d).castSucc)
              (fun i : Fin d ↦ ρ * (ζ₁ + ζ₂) i.castSucc.castSucc)) :
              EuclideanSpace ℝ (Fin (d + 1))) =
            WithLp.toLp 2 (Fin.lastCases (ζ₁ (Fin.last d).castSucc)
              (fun i : Fin d ↦ ρ * ζ₁ i.castSucc.castSucc)) +
            WithLp.toLp 2 (Fin.lastCases (ζ₂ (Fin.last d).castSucc)
              (fun i : Fin d ↦ ρ * ζ₂ i.castSucc.castSucc)) := by
          ext j; induction j using Fin.lastCases with
          | last => simp
          | cast i => simp [mul_add]
        ext k; induction k using Fin.lastCases with
        | last => simp; ring
        | cast j =>
          simp only [Fin.lastCases_castSucc, WithLp.ofLp_add, Pi.add_apply]
          rw [show (WithLp.toLp 2 (Fin.lastCases (ζ₁ (Fin.last d).castSucc +
                ζ₂ (Fin.last d).castSucc) (fun i : Fin d ↦
                ρ * (ζ₁ i.castSucc.castSucc + ζ₂ i.castSucc.castSucc))) :
                EuclideanSpace ℝ (Fin (d + 1))) = _ from hη, map_add]
          rfl
      map_smul' := fun r ζ ↦ by
        have hη : (WithLp.toLp 2 (Fin.lastCases ((r • ζ) (Fin.last d).castSucc)
              (fun i : Fin d ↦ ρ * (r • ζ) i.castSucc.castSucc)) :
              EuclideanSpace ℝ (Fin (d + 1))) =
            r • WithLp.toLp 2 (Fin.lastCases (ζ (Fin.last d).castSucc)
              (fun i : Fin d ↦ ρ * ζ i.castSucc.castSucc)) := by
          ext j; induction j using Fin.lastCases with
          | last => simp
          | cast i => simp [mul_left_comm]
        ext k; induction k using Fin.lastCases with
        | last => simp; ring
        | cast j =>
          simp only [Fin.lastCases_castSucc, RingHom.id_apply,
            WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          rw [show (WithLp.toLp 2 (Fin.lastCases (r * ζ (Fin.last d).castSucc)
                (fun i : Fin d ↦ ρ * (r * ζ i.castSucc.castSucc))) :
                EuclideanSpace ℝ (Fin (d + 1))) = _ from hη, map_smul]
          rfl }
  let B_bwd : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)) :=
    fun ξ ↦
      let w : EuclideanSpace ℝ (Fin (d + 1)) := Q (hypersurfaceHorizProj ξ)
      WithLp.toLp 2 (Fin.lastCases
        (ρ⁻¹ ^ 2 * (ξ (Fin.last (d + 1)) - t₀ * w (Fin.last d)))
        (Fin.lastCases (w (Fin.last d)) (fun i : Fin d ↦ ρ⁻¹ * w i.castSucc)))
  have hB_fwd_cast : ∀ ζ (j : Fin (d + 1)), B_fwd ζ j.castSucc =
      Q (WithLp.toLp 2 (Fin.lastCases (ζ (Fin.last d).castSucc)
        (fun i : Fin d ↦ ρ * ζ i.castSucc.castSucc))) j := fun _ _ ↦ by simp [B_fwd]
  have hB_fwd_last : ∀ ζ, B_fwd ζ (Fin.last (d + 1)) =
      ρ ^ 2 * ζ (Fin.last (d + 1)) + t₀ * ζ (Fin.last d).castSucc := fun _ ↦ by simp [B_fwd]
  have hB_bwd_last : ∀ ξ, B_bwd ξ (Fin.last (d + 1)) =
      ρ⁻¹ ^ 2 * (ξ (Fin.last (d + 1)) - t₀ * Q (hypersurfaceHorizProj ξ) (Fin.last d)) :=
    fun _ ↦ by simp [B_bwd]
  have hB_bwd_last_cast : ∀ ξ, B_bwd ξ (Fin.last d).castSucc =
      Q (hypersurfaceHorizProj ξ) (Fin.last d) := fun _ ↦ by simp [B_bwd]
  have hB_bwd_cast_cast : ∀ ξ (i : Fin d), B_bwd ξ i.castSucc.castSucc =
      ρ⁻¹ * Q (hypersurfaceHorizProj ξ) i.castSucc := fun _ _ ↦ by simp [B_bwd]
  have hB_left : Function.LeftInverse B_bwd B_fwd := fun ζ ↦ by
    have hproj : hypersurfaceHorizProj (B_fwd ζ) =
        Q (WithLp.toLp 2 (Fin.lastCases (ζ (Fin.last d).castSucc)
          (fun i : Fin d ↦ ρ * ζ i.castSucc.castSucc))) := by
      ext j; rw [hypersurfaceHorizProj_apply, hB_fwd_cast]
    have hw : Q (hypersurfaceHorizProj (B_fwd ζ)) =
        WithLp.toLp 2 (Fin.lastCases (ζ (Fin.last d).castSucc)
          (fun i : Fin d ↦ ρ * ζ i.castSucc.castSucc)) := by
      rw [hproj]; exact householderIsometry_invol u hu _
    ext k; induction k using Fin.lastCases with
    | last =>
      rw [hB_bwd_last, hB_fwd_last, hw]; simp only [Fin.lastCases_last]
      field_simp [hρ_pos.ne']; ring
    | cast k' =>
      induction k' using Fin.lastCases with
      | last => rw [hB_bwd_last_cast, hw]; simp
      | cast i =>
        rw [hB_bwd_cast_cast, hw]; simp only [Fin.lastCases_castSucc]
        field_simp [hρ_pos.ne']
  have hB_right : Function.RightInverse B_bwd B_fwd := fun ξ ↦ by
    let w := Q (hypersurfaceHorizProj ξ)
    have hη : (WithLp.toLp 2 (Fin.lastCases (B_bwd ξ (Fin.last d).castSucc)
          (fun i : Fin d ↦ ρ * B_bwd ξ i.castSucc.castSucc)) :
          EuclideanSpace ℝ (Fin (d + 1))) = w := by
      ext j; induction j using Fin.lastCases with
      | last => rw [WithLp.ofLp_toLp, Fin.lastCases_last, hB_bwd_last_cast]
      | cast i =>
        rw [WithLp.ofLp_toLp, Fin.lastCases_castSucc, hB_bwd_cast_cast]
        field_simp [hρ_pos.ne']; rfl
    ext k; induction k using Fin.lastCases with
    | last =>
      rw [hB_fwd_last, hB_bwd_last, hB_bwd_last_cast]; field_simp [hρ_pos.ne']; ring
    | cast j =>
      rw [hB_fwd_cast, hη]
      dsimp only [w]
      rw [householderIsometry_invol u hu (hypersurfaceHorizProj ξ), hypersurfaceHorizProj_apply]
  let B : EuclideanSpace ℝ (Fin (d + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
    (LinearEquiv.mk B_fwd B_bwd hB_left hB_right).toContinuousLinearEquiv
  let ξ₀ : EuclideanSpace ℝ (Fin (d + 2)) :=
    WithLp.toLp 2 (Fin.lastCases (-(1 / 2 : ℝ) * t₀ ^ 2) (fun _ : Fin (d + 1) ↦ (0 : ℝ)))
  let g : ParabGridIdx (d + 1) M → 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ) :=
    fun α ↦ freqAffineSchwartz B ξ₀ (f α)
  -- Snap each rotated cap center into `ParabGridIdx d M`
  let y_center : ParabGridIdx (d + 1) M → EuclideanSpace ℝ (Fin d) := fun α ↦
    WithLp.toLp 2 fun i : Fin d ↦ ρ⁻¹ * Q (parabGridCenter (d + 1) M α) i.castSucc
  have hy_abs : ∀ α (i : Fin d), |y_center α i| ≤ 1 := fun α i ↦ by
    simp only [y_center, abs_mul, abs_of_pos (inv_pos.mpr hρ_pos)]
    have h1 : |Q (parabGridCenter (d + 1) M α) i.castSucc| ≤
        ‖Q (parabGridCenter (d + 1) M α)‖ := by
      simpa using PiLp.norm_apply_le (Q (parabGridCenter (d + 1) M α)) i.castSucc
    have h2 : ‖parabGridCenter (d + 1) M α‖ ≤ ρ := by
      have hsq : ‖parabGridCenter (d + 1) M α‖ ^ 2 ≤ ρ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ j : Fin (d + 1), ‖parabGridCenter (d + 1) M α j‖ ^ 2
            ≤ ∑ _j : Fin (d + 1), (1 : ℝ) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [Real.norm_eq_abs, one_pow]
                nlinarith [abs_nonneg (parabGridCenter (d + 1) M α j),
                  abs_parabGridCenter_le_one hM α j]
          _ = ρ := by simp [ρ]
          _ ≤ ρ ^ 2 := by nlinarith
      nlinarith [norm_nonneg (parabGridCenter (d + 1) M α)]
    rw [Q.norm_map] at h1
    have h3 : |Q (parabGridCenter (d + 1) M α) i.castSucc| ≤ ρ := h1.trans h2
    calc ρ⁻¹ * |Q (parabGridCenter (d + 1) M α) i.castSucc| ≤ ρ⁻¹ * ρ :=
          mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hρ_pos.le)
      _ = 1 := inv_mul_cancel₀ hρ_pos.ne'
  let snap : ParabGridIdx (d + 1) M → ParabGridIdx d M := fun α i ↦
    ⟨min (M - 1) ⌊(y_center α i + 1) * (M : ℝ) / 2⌋₊, by omega⟩
  have hsnap_close : ∀ α (i : Fin d),
      |y_center α i - parabGridCenter d M (snap α) i| ≤ (M : ℝ)⁻¹ := fun α i ↦ by
    have hy1 := (abs_le.mp (hy_abs α i))
    set v : ℝ := (y_center α i + 1) * (M : ℝ) / 2
    have hv_nn : 0 ≤ v := by dsimp only [v]; nlinarith [hy1.1, hM_pos]
    have hv_le : v ≤ (M : ℝ) := by dsimp only [v]; nlinarith
    set k : ℕ := min (M - 1) ⌊v⌋₊
    have hk_lo : (k : ℝ) ≤ v :=
      le_trans (by exact_mod_cast Nat.min_le_right _ _) (Nat.floor_le hv_nn)
    have hk_hi : v ≤ (k : ℝ) + 1 := by
      by_cases hlt : ⌊v⌋₊ < M - 1
      · rw [show k = ⌊v⌋₊ from min_eq_right hlt.le]; exact (Nat.lt_floor_add_one v).le
      · rw [show k = M - 1 from min_eq_left (by omega)]
        have hM1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by rw [Nat.cast_sub hM, Nat.cast_one]; ring
        linarith
    have hdiff : y_center α i - parabGridCenter d M (snap α) i =
        (2 * v - (2 * (k : ℝ) + 1)) / (M : ℝ) := by
      rw [parabGridCenter_apply]
      change y_center α i - (-1 + (2 * (k : ℝ) + 1) / (M : ℝ)) = _
      dsimp only [v]; field_simp [hM_pos.ne']; ring
    rw [hdiff, abs_div, abs_of_pos hM_pos, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hM_pos.le
  -- Fourier support of `g α` after coordinate splitting lies in `parabGridCap d M A_d (snap α)`
  have hg_supp : ∀ α ∈ U, ∀ η τ,
      splitSlabMap d (η, τ) ∈ Function.support
        ((𝓕 (g α) : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) :
          EuclideanSpace ℝ (Fin (d + 2)) → ℂ) →
      η ∈ parabGridCap d M A_d (snap α) := fun α hαU η τ hmem ↦ by
    rw [mem_support_fourier_freqAffineSchwartz_iff] at hmem
    have hcap := hsupp α hαU hmem
    rw [mem_parabGridCap_iff] at hcap
    set ζ : EuclideanSpace ℝ (Fin (d + 2)) := splitSlabMap d (η, τ)
    set ξ : EuclideanSpace ℝ (Fin (d + 2)) := B ζ + ξ₀
    have hB_apply : B ζ = B_fwd ζ := rfl
    have hη_eq : Q (hypersurfaceHorizProj ξ) =
        WithLp.toLp 2 (Fin.lastCases τ (fun i : Fin d ↦ ρ * η i.castSucc)) := by
      have hproj : hypersurfaceHorizProj ξ =
          Q (WithLp.toLp 2 (Fin.lastCases τ (fun i : Fin d ↦ ρ * η i.castSucc))) := by
        ext j
        have h1 : hypersurfaceHorizProj ξ j = (B_fwd ζ) j.castSucc + ξ₀ j.castSucc := by
          simp [ξ, hB_apply, hypersurfaceHorizProj_apply]
        rw [h1, show ξ₀ j.castSucc = 0 by simp [ξ₀], add_zero, hB_fwd_cast]
        have hζ_eq : (WithLp.toLp 2 (Fin.lastCases (ζ (Fin.last d).castSucc)
              (fun i : Fin d ↦ ρ * ζ i.castSucc.castSucc)) :
              EuclideanSpace ℝ (Fin (d + 1))) =
            WithLp.toLp 2 (Fin.lastCases τ (fun i : Fin d ↦ ρ * η i.castSucc)) := by
          ext r; induction r using Fin.lastCases with
          | last => simp [ζ, splitSlabMap, splitSlabLIE_last_castSucc]
          | cast i => simp [ζ, splitSlabMap, splitSlabLIE_castSucc_castSucc]
        rw [hζ_eq]
      rw [hproj]; exact householderIsometry_invol u hu _
    have hξ_last : ξ (Fin.last (d + 1)) =
        ρ ^ 2 * η (Fin.last d) + t₀ * τ - (1 / 2 : ℝ) * t₀ ^ 2 := by
      have h1 : ξ (Fin.last (d + 1)) =
          (B_fwd ζ) (Fin.last (d + 1)) + ξ₀ (Fin.last (d + 1)) := by simp [ξ, hB_apply]
      rw [h1, hB_fwd_last, show ξ₀ (Fin.last (d + 1)) = -(1 / 2 : ℝ) * t₀ ^ 2 by simp [ξ₀]]
      simp only [ζ, splitSlabMap, splitSlabLIE_last, splitSlabLIE_last_castSucc]; ring
    have hnorm_diff : ‖hypersurfaceHorizProj ξ - parabGridCenter (d + 1) M α‖ ≤
        ρ * A / (M : ℝ) := by
      have hsq : ‖hypersurfaceHorizProj ξ - parabGridCenter (d + 1) M α‖ ^ 2 ≤
          (ρ * A / (M : ℝ)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ j : Fin (d + 1),
              ‖(hypersurfaceHorizProj ξ - parabGridCenter (d + 1) M α) j‖ ^ 2
            ≤ ∑ _j : Fin (d + 1), (A / (M : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply, hypersurfaceHorizProj_apply]
                nlinarith [abs_nonneg (ξ j.castSucc - parabGridCenter (d + 1) M α j), hcap.1 j]
          _ = ρ * (A / (M : ℝ)) ^ 2 := by simp [ρ]
          _ ≤ ρ ^ 2 * (A / (M : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
          _ = (ρ * A / (M : ℝ)) ^ 2 := by ring
      nlinarith [norm_nonneg (hypersurfaceHorizProj ξ - parabGridCenter (d + 1) M α),
        show (0 : ℝ) ≤ ρ * A / (M : ℝ) by positivity]
    rw [mem_parabGridCap_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · have h1 : |η i.castSucc - y_center α i| ≤ A / (M : ℝ) := by
        have hcomp : η i.castSucc - y_center α i =
            ρ⁻¹ * Q (hypersurfaceHorizProj ξ - parabGridCenter (d + 1) M α) i.castSucc := by
          rw [map_sub, WithLp.ofLp_sub, Pi.sub_apply, hη_eq]
          simp only [y_center, Fin.lastCases_castSucc]; field_simp [hρ_pos.ne']
        rw [hcomp, abs_mul, abs_of_pos (inv_pos.mpr hρ_pos)]
        have hle := PiLp.norm_apply_le (Q (hypersurfaceHorizProj ξ - parabGridCenter (d + 1) M α))
          i.castSucc
        rw [Real.norm_eq_abs, Q.norm_map] at hle
        calc ρ⁻¹ * |Q (hypersurfaceHorizProj ξ - parabGridCenter (d + 1) M α) i.castSucc|
            ≤ ρ⁻¹ * (ρ * A / (M : ℝ)) :=
              mul_le_mul_of_nonneg_left (hle.trans hnorm_diff) (inv_nonneg.mpr hρ_pos.le)
          _ = A / (M : ℝ) := by field_simp [hρ_pos.ne']
      calc |η i.castSucc - parabGridCenter d M (snap α) i|
          ≤ |η i.castSucc - y_center α i| + |y_center α i - parabGridCenter d M (snap α) i| :=
            abs_sub_le _ _ _
        _ ≤ A / (M : ℝ) + (M : ℝ)⁻¹ := add_le_add h1 (hsnap_close α i)
        _ = (A + 1) / (M : ℝ) := by rw [inv_eq_one_div, ← add_div]
        _ ≤ A_d / (M : ℝ) := div_le_div_of_nonneg_right
            (by dsimp only [A_d]; linarith [sq_nonneg (ρ * A + C_sl)]) hM_pos.le
    · have hτ_diff : |τ - t₀| ≤ (ρ * A + C_sl) / (M : ℝ) := by
        have hτ_eq : τ = ⟪hypersurfaceHorizProj ξ, u⟫ := by
          rw [← householderIsometry_last_eq_inner u hu, show householderIsometry u hu = Q from rfl,
            hη_eq]; simp
        rw [hτ_eq]
        have hsplit : ⟪hypersurfaceHorizProj ξ, u⟫ - t₀ =
            ⟪hypersurfaceHorizProj ξ - parabGridCenter (d + 1) M α, u⟫ +
              ⟪parabGridCenter (d + 1) M α - c₀, u⟫ := by
          simp only [t₀, inner_sub_left]; ring
        rw [hsplit]
        calc |⟪hypersurfaceHorizProj ξ - parabGridCenter (d + 1) M α, u⟫ +
                ⟪parabGridCenter (d + 1) M α - c₀, u⟫|
            ≤ |⟪hypersurfaceHorizProj ξ - parabGridCenter (d + 1) M α, u⟫| +
                |⟪parabGridCenter (d + 1) M α - c₀, u⟫| := abs_add_le _ _
          _ ≤ ‖hypersurfaceHorizProj ξ - parabGridCenter (d + 1) M α‖ * ‖u‖ +
                C_sl / (M : ℝ) := add_le_add (abs_real_inner_le_norm _ _) (hslab α hαU)
          _ ≤ ρ * A / (M : ℝ) + C_sl / (M : ℝ) := by rw [hu, mul_one]; linarith
          _ = (ρ * A + C_sl) / (M : ℝ) := by ring
      have hnorm_sq_eq : ‖hypersurfaceHorizProj ξ‖ ^ 2 =
          ρ ^ 2 * ‖hypersurfaceHorizProj η‖ ^ 2 + τ ^ 2 := by
        rw [← Q.norm_map, hη_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
          EuclideanSpace.norm_sq_eq]
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last,
          hypersurfaceHorizProj_apply, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
      have hvert_id : η (Fin.last d) - hypersurfaceStdParaboloid d (hypersurfaceHorizProj η) =
          ρ⁻¹ ^ 2 * ((ξ (Fin.last (d + 1)) -
            hypersurfaceStdParaboloid (d + 1) (hypersurfaceHorizProj ξ)) +
            (1 / 2 : ℝ) * (τ - t₀) ^ 2) := by
        rw [hypersurfaceStdParaboloid_apply, hypersurfaceStdParaboloid_apply, hξ_last,
          hnorm_sq_eq]
        field_simp [hρ_pos.ne']; ring
      rw [hvert_id, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hρ_pos) 2)]
      have hρ_inv_le : ρ⁻¹ ^ 2 ≤ 1 := by
        have h1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ_ge1
        nlinarith [inv_nonneg.mpr hρ_pos.le]
      have hτ_sq : (1 / 2 : ℝ) * (τ - t₀) ^ 2 ≤ ((ρ * A + C_sl) ^ 2 / 2) / (M : ℝ) ^ 2 := by
        have h1 : (τ - t₀) ^ 2 ≤ ((ρ * A + C_sl) / (M : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith [abs_le.mp hτ_diff]) (abs_le.mp hτ_diff).2
        rw [div_pow] at h1
        rw [show ((ρ * A + C_sl) ^ 2 / 2) / (M : ℝ) ^ 2 =
            (1 / 2 : ℝ) * ((ρ * A + C_sl) ^ 2 / (M : ℝ) ^ 2) by ring]; linarith
      calc ρ⁻¹ ^ 2 * |(ξ (Fin.last (d + 1)) -
              hypersurfaceStdParaboloid (d + 1) (hypersurfaceHorizProj ξ)) +
              (1 / 2 : ℝ) * (τ - t₀) ^ 2|
          ≤ 1 * (|ξ (Fin.last (d + 1)) -
              hypersurfaceStdParaboloid (d + 1) (hypersurfaceHorizProj ξ)| +
              |(1 / 2 : ℝ) * (τ - t₀) ^ 2|) :=
            mul_le_mul hρ_inv_le (abs_add_le _ _) (abs_nonneg _) zero_le_one
        _ ≤ A / (M : ℝ) ^ 2 + ((ρ * A + C_sl) ^ 2 / 2) / (M : ℝ) ^ 2 := by
            rw [one_mul, abs_of_nonneg (show (0 : ℝ) ≤ (1 / 2 : ℝ) * (τ - t₀) ^ 2 by positivity)]
            exact add_le_add hcap.2 hτ_sq
        _ ≤ A_d / (M : ℝ) ^ 2 := by
            rw [← add_div]
            exact div_le_div_of_nonneg_right (by dsimp only [A_d]; linarith) (by positivity)
  -- Bound the fiber cardinality of `snap` on `U`
  let fiber : ParabGridIdx d M → Finset (ParabGridIdx (d + 1) M) :=
    fun γ ↦ U.filter fun α ↦ snap α = γ
  have hfiber_card : ∀ γ : ParabGridIdx d M, (fiber γ).card ≤ (2 * K_fib + 1) ^ (d + 1) := by
    intro γ
    by_cases hne : (fiber γ).Nonempty
    · obtain ⟨α₀, hα₀⟩ := hne
      have hα₀U : α₀ ∈ U := (Finset.mem_filter.mp hα₀).1
      have hα₀s : snap α₀ = γ := (Finset.mem_filter.mp hα₀).2
      let box : Finset (Fin (d + 1) → ℤ) :=
        Fintype.piFinset fun j : Fin (d + 1) ↦
          Finset.Icc ((α₀ j : ℤ) - (K_fib : ℤ)) ((α₀ j : ℤ) + (K_fib : ℤ))
      let toInt : ParabGridIdx (d + 1) M → (Fin (d + 1) → ℤ) := fun α j ↦ (α j : ℤ)
      have hinj : Set.InjOn toInt (fiber γ) := fun α₁ _ α₂ _ h ↦ by
        ext j; exact Int.ofNat.inj (congrFun h j)
      have hmaps : Set.MapsTo toInt (fiber γ) box := fun α hαf ↦ by
        have hαU : α ∈ U := (Finset.mem_filter.mp hαf).1
        have hαs : snap α = γ := (Finset.mem_filter.mp hαf).2
        simp only [box, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc, toInt]
        intro j
        have hQ_cast : ∀ i : Fin d,
            |Q (parabGridCenter (d + 1) M α - parabGridCenter (d + 1) M α₀) i.castSucc| ≤
              2 * ρ / (M : ℝ) := fun i ↦ by
          have h1 : Q (parabGridCenter (d + 1) M α - parabGridCenter (d + 1) M α₀) i.castSucc =
              ρ * (y_center α i - y_center α₀ i) := by
            rw [map_sub, WithLp.ofLp_sub, Pi.sub_apply]
            simp only [y_center]; field_simp [hρ_pos.ne']
          rw [h1, abs_mul, abs_of_pos hρ_pos]
          have h2 : |y_center α i - y_center α₀ i| ≤ 2 * (M : ℝ)⁻¹ := by
            have h3 := abs_sub_le (y_center α i) (parabGridCenter d M γ i) (y_center α₀ i)
            rw [abs_sub_comm (parabGridCenter d M γ i)] at h3
            linarith [hαs ▸ hsnap_close α i, hα₀s ▸ hsnap_close α₀ i]
          calc ρ * |y_center α i - y_center α₀ i| ≤ ρ * (2 * (M : ℝ)⁻¹) :=
                mul_le_mul_of_nonneg_left h2 hρ_pos.le
            _ = 2 * ρ / (M : ℝ) := by rw [inv_eq_one_div]; ring
        have hQ_last :
            |Q (parabGridCenter (d + 1) M α - parabGridCenter (d + 1) M α₀) (Fin.last d)| ≤
              2 * C_sl / (M : ℝ) := by
          rw [householderIsometry_last_eq_inner]
          have hsub : parabGridCenter (d + 1) M α - parabGridCenter (d + 1) M α₀ =
              (parabGridCenter (d + 1) M α - c₀) - (parabGridCenter (d + 1) M α₀ - c₀) := by abel
          rw [hsub, inner_sub_left]
          calc |⟪parabGridCenter (d + 1) M α - c₀, u⟫ - ⟪parabGridCenter (d + 1) M α₀ - c₀, u⟫|
              ≤ |⟪parabGridCenter (d + 1) M α - c₀, u⟫| +
                  |⟪parabGridCenter (d + 1) M α₀ - c₀, u⟫| := abs_sub _ _
            _ ≤ C_sl / (M : ℝ) + C_sl / (M : ℝ) := add_le_add (hslab α hαU) (hslab α₀ hα₀U)
            _ = 2 * C_sl / (M : ℝ) := by ring
        have hnorm_c : ‖parabGridCenter (d + 1) M α - parabGridCenter (d + 1) M α₀‖ ≤
            (2 * (d : ℝ) * ρ + 2 * C_sl) / (M : ℝ) := by
          rw [← Q.norm_map]
          set v := Q (parabGridCenter (d + 1) M α - parabGridCenter (d + 1) M α₀)
          have h1 : ‖v‖ ≤ ∑ r : Fin (d + 1), |v r| := by
            have hsq : ‖v‖ ^ 2 ≤ (∑ r : Fin (d + 1), |v r|) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              have hterms : ∀ r : Fin (d + 1), ‖v r‖ ^ 2 ≤ |v r| * ∑ s : Fin (d + 1), |v s| :=
                fun r ↦ by
                  rw [Real.norm_eq_abs, sq]
                  exact mul_le_mul_of_nonneg_left
                    (Finset.single_le_sum (fun s _ ↦ abs_nonneg (v s)) (Finset.mem_univ r))
                    (abs_nonneg _)
              calc ∑ r : Fin (d + 1), ‖v r‖ ^ 2
                  ≤ ∑ r : Fin (d + 1), |v r| * ∑ s : Fin (d + 1), |v s| :=
                    Finset.sum_le_sum fun r _ ↦ hterms r
                _ = (∑ r : Fin (d + 1), |v r|) ^ 2 := by rw [← Finset.sum_mul, sq]
            nlinarith [norm_nonneg v,
              Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ abs_nonneg (v r)]
          rw [Fin.sum_univ_castSucc] at h1
          calc ‖v‖ ≤ ∑ i : Fin d, |v i.castSucc| + |v (Fin.last d)| := h1
            _ ≤ ∑ _i : Fin d, (2 * ρ / (M : ℝ)) + 2 * C_sl / (M : ℝ) :=
                add_le_add (Finset.sum_le_sum fun i _ ↦ hQ_cast i) hQ_last
            _ = (2 * (d : ℝ) * ρ + 2 * C_sl) / (M : ℝ) := by simp; ring
        have hcoord : |parabGridCenter (d + 1) M α j - parabGridCenter (d + 1) M α₀ j| ≤
            (2 * (d : ℝ) * ρ + 2 * C_sl) / (M : ℝ) := by
          have h1 := PiLp.norm_apply_le
            (parabGridCenter (d + 1) M α - parabGridCenter (d + 1) M α₀) j
          rw [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply] at h1
          exact h1.trans hnorm_c
        have hcoord_eq : parabGridCenter (d + 1) M α j - parabGridCenter (d + 1) M α₀ j =
            2 * (((α j : ℤ) : ℝ) - ((α₀ j : ℤ) : ℝ)) / (M : ℝ) := by
          rw [parabGridCenter_apply, parabGridCenter_apply]; push_cast; ring
        rw [hcoord_eq, abs_div, abs_of_pos hM_pos, abs_mul, abs_of_pos two_pos] at hcoord
        have hle_r : |((α j : ℤ) : ℝ) - ((α₀ j : ℤ) : ℝ)| ≤ (K_fib : ℝ) := by
          have h1 := (div_le_div_iff_of_pos_right hM_pos).mp hcoord
          linarith [Nat.le_ceil ((d : ℝ) * ρ + C_sl)]
        have hab := abs_le.mp (by exact_mod_cast hle_r : |(α j : ℤ) - (α₀ j : ℤ)| ≤ (K_fib : ℤ))
        exact ⟨by omega, by omega⟩
      calc (fiber γ).card = ((fiber γ).image toInt).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ box.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
        _ = (2 * K_fib + 1) ^ (d + 1) := by
            simp only [box, Fintype.card_piFinset, Int.card_Icc]
            have h1 : ∀ j : Fin (d + 1),
                (((α₀ j : ℤ) + (K_fib : ℤ) + 1 - ((α₀ j : ℤ) - (K_fib : ℤ))).toNat) =
                  2 * K_fib + 1 := fun j ↦ by omega
            simp [h1]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; exact Nat.zero_le _
  -- Group `g` by fibers and apply `hdec` on each slice `t : ℝ`
  rw [← decoupling_iff_freqAffineSchwartz B ξ₀ U f hp0 two_pos]
  let G : ParabGridIdx d M → 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ) :=
    fun γ ↦ ∑ α ∈ fiber γ, g α
  have hsum_G : (∑ α ∈ U, (g α : EuclideanSpace ℝ (Fin (d + 2)) → ℂ)) =
      ∑ γ : ParabGridIdx d M, (G γ : EuclideanSpace ℝ (Fin (d + 2)) → ℂ) := by
    ext x; simp only [Finset.sum_apply, G, sum_apply]
    exact (Finset.sum_fiberwise_of_maps_to (s := U) (t := Finset.univ)
      (g := snap) (fun _ _ ↦ Finset.mem_univ _) (fun α ↦ g α x)).symm
  have hG_slice_supp : ∀ (t : ℝ) (γ : ParabGridIdx d M),
      Function.support ((𝓕 (sliceSchwartz d t (G γ)) : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
        EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⊆ parabGridCap d M A_d γ := fun t γ ↦ by
    refine support_fourier_sliceSchwartz_subset t (G γ) (parabGridCap d M A_d γ) fun η τ hmem ↦ ?_
    rw [Function.mem_support] at hmem
    have hsum_f : (𝓕 (G γ) : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) (splitSlabMap d (η, τ)) =
        ∑ α ∈ fiber γ,
          (𝓕 (g α) : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) (splitSlabMap d (η, τ)) := by
      dsimp only [G]; rw [FourierTransform.fourier_sum, sum_apply]
    rw [hsum_f] at hmem
    obtain ⟨α, hαf, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmem
    rw [← (Finset.mem_filter.mp hαf).2]
    exact hg_supp α (Finset.mem_filter.mp hαf).1 η τ hne
  have hslice_dec : ∀ t : ℝ,
      eLpNorm (∑ γ : ParabGridIdx d M,
        (sliceSchwartz d t (G γ) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ))
        (ENNReal.ofReal p) volume ^ p ≤
      ENNReal.ofReal D ^ p *
        (∑ γ : ParabGridIdx d M,
          eLpNorm (sliceSchwartz d t (G γ) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (p / 2 : ℝ) := fun t ↦ by
    have h2 := ENNReal.rpow_le_rpow (hdec (fun γ ↦ sliceSchwartz d t (G γ)) (hG_slice_supp t))
      hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * p = p / 2 by ring] at h2
    exact h2
  have hG_lp_tonelli : ∀ h : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ),
      eLpNorm (h : EuclideanSpace ℝ (Fin (d + 2)) → ℂ) (ENNReal.ofReal p) volume ^ p =
      ∫⁻ t : ℝ, eLpNorm (sliceSchwartz d t h : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
        (ENNReal.ofReal p) volume ^ p := fun h ↦ by
    have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
      h.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
    have hmp := measurePreserving_splitSlabMap d
    rw [← hmp.lintegral_comp (h.continuous.measurable.eNorm.pow_const p), Measure.volume_eq_prod]
    rw [show (∫⁻ a : EuclideanSpace ℝ (Fin (d + 1)) × ℝ,
          ‖h (splitSlabMap d a)‖ₑ ^ p ∂volume.prod volume) =
        ∫⁻ t : ℝ, ∫⁻ z : EuclideanSpace ℝ (Fin (d + 1)), ‖h (splitSlabMap d (z, t))‖ₑ ^ p from
      lintegral_prod_symm (fun a ↦ ‖h (splitSlabMap d a)‖ₑ ^ p)
        ((h.continuous.comp (continuous_splitSlabMap d)).measurable.eNorm.pow_const p).aemeasurable]
    refine lintegral_congr fun t ↦ ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
      (sliceSchwartz d t h).continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]; rfl
  have hsum_G_dec : eLpNorm (∑ γ : ParabGridIdx d M, (G γ : EuclideanSpace ℝ (Fin (d + 2)) → ℂ))
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal D * (∑ γ : ParabGridIdx d M,
        eLpNorm (G γ : EuclideanSpace ℝ (Fin (d + 2)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have hcoe_sum : (∑ γ : ParabGridIdx d M, (G γ : EuclideanSpace ℝ (Fin (d + 2)) → ℂ)) =
        ((∑ γ : ParabGridIdx d M, G γ : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) :
          EuclideanSpace ℝ (Fin (d + 2)) → ℂ) := by
      ext x; simp [Finset.sum_apply, sum_apply]
    have hpow : eLpNorm (∑ γ : ParabGridIdx d M, (G γ : EuclideanSpace ℝ (Fin (d + 2)) → ℂ))
          (ENNReal.ofReal p) volume ^ p ≤
        ENNReal.ofReal D ^ p * (∑ γ : ParabGridIdx d M,
          eLpNorm (G γ : EuclideanSpace ℝ (Fin (d + 2)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (p / 2 : ℝ) := by
      rw [hcoe_sum, hG_lp_tonelli]
      have hslice_sum : ∀ t : ℝ,
          (sliceSchwartz d t (∑ γ : ParabGridIdx d M, G γ) :
            EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =
          ∑ γ : ParabGridIdx d M,
            (sliceSchwartz d t (G γ) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) := fun t ↦ by
        rw [map_sum]; ext y; simp [Finset.sum_apply, sum_apply]
      simp_rw [hslice_sum]
      refine (lintegral_mono hslice_dec).trans ?_
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top).ne]
      refine mul_le_mul_right ?_ _
      let a : ParabGridIdx d M → ℝ → ℝ≥0∞ := fun γ t ↦
        eLpNorm (sliceSchwartz d t (G γ) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ)
      have ha_meas : ∀ γ ∈ (Finset.univ : Finset (ParabGridIdx d M)),
          AEMeasurable (a γ) volume := fun γ _ ↦ by
        have hrew : a γ = fun t ↦ (∫⁻ y, ‖G γ (splitSlabMap d (y, t))‖ₑ ^ p) ^ (2 / p) := by
          ext t; dsimp only [a]
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
            ENNReal.ofReal_ne_top (sliceSchwartz d t (G γ)).continuous.aestronglyMeasurable,
            ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
            show (1 / p) * 2 = 2 / p by ring]; rfl
        rw [hrew]
        have hjoint : Measurable (fun p' : EuclideanSpace ℝ (Fin (d + 1)) × ℝ ↦
            ‖G γ (splitSlabMap d p')‖ₑ ^ p) :=
          ((G γ).continuous.comp (continuous_splitSlabMap d)).measurable.eNorm.pow_const p
        exact (hjoint.lintegral_prod_left').pow_const (2 / p) |>.aemeasurable
      have hmink := lintegral_finset_sum_rpow_le volume Finset.univ a (r := p / 2)
        (by linarith) ha_meas
      have hmink_pow := ENNReal.rpow_le_rpow hmink (by positivity : (0 : ℝ) ≤ p / 2)
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by positivity : p / 2 ≠ 0),
        ENNReal.rpow_one] at hmink_pow
      refine hmink_pow.trans_eq ?_
      congr 1; refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hinner : ∀ t : ℝ, a γ t ^ (p / 2 : ℝ) =
          eLpNorm (sliceSchwartz d t (G γ) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ p := fun t ↦ by
        dsimp only [a]; rw [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]
      simp_rw [hinner, ← hG_lp_tonelli (G γ), ← ENNReal.rpow_mul,
        show p * (1 / (p / 2)) = 2 by field_simp [hp0.ne']]
    have hroot := ENNReal.rpow_le_rpow hpow (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul,
      show (p / 2 : ℝ) * (1 / p) = 1 / 2 by field_simp [hp0.ne']] at hroot
    exact hroot
  -- Expand each fiber `G γ = ∑_{α ∈ fiber γ} g α` via Cauchy–Schwarz
  have hfib_sum : (∑ γ : ParabGridIdx d M,
        eLpNorm (G γ : EuclideanSpace ℝ (Fin (d + 2)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((((2 * K_fib + 1) ^ (d + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
        (∑ α ∈ U, eLpNorm (g α : EuclideanSpace ℝ (Fin (d + 2)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have heach : ∀ γ : ParabGridIdx d M,
        eLpNorm (G γ : EuclideanSpace ℝ (Fin (d + 2)) → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
        ENNReal.ofReal (((2 * K_fib + 1) ^ (d + 1) : ℕ) : ℝ) *
          ∑ α ∈ fiber γ, eLpNorm (g α : EuclideanSpace ℝ (Fin (d + 2)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ) := fun γ ↦ by
      have hcoe : (G γ : EuclideanSpace ℝ (Fin (d + 2)) → ℂ) =
          ∑ α ∈ fiber γ, (g α : EuclideanSpace ℝ (Fin (d + 2)) → ℂ) := by
        ext x; simp [G, Finset.sum_apply, sum_apply]
      rw [hcoe]
      have hcs := ENNReal.rpow_le_rpow
        (eLpNorm_finset_sum_le_cs (fiber γ)
          (fun α ↦ (g α : EuclideanSpace ℝ (Fin (d + 2)) → ℂ)) hp1) zero_le_two
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
        ← Real.rpow_mul (Nat.cast_nonneg _), show (1 / 2 : ℝ) * 2 = 1 by norm_num,
        Real.rpow_one] at hcs
      exact hcs.trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by exact_mod_cast hfiber_card γ)) _)
    have hsum : ∑ γ : ParabGridIdx d M,
          eLpNorm (G γ : EuclideanSpace ℝ (Fin (d + 2)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
        ENNReal.ofReal (((2 * K_fib + 1) ^ (d + 1) : ℕ) : ℝ) *
          ∑ α ∈ U, eLpNorm (g α : EuclideanSpace ℝ (Fin (d + 2)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ) := by
      calc ∑ γ : ParabGridIdx d M,
            eLpNorm (G γ : EuclideanSpace ℝ (Fin (d + 2)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)
          ≤ ∑ γ : ParabGridIdx d M, ENNReal.ofReal (((2 * K_fib + 1) ^ (d + 1) : ℕ) : ℝ) *
              ∑ α ∈ fiber γ, eLpNorm (g α : EuclideanSpace ℝ (Fin (d + 2)) → ℂ)
                (ENNReal.ofReal p) volume ^ (2 : ℝ) :=
            Finset.sum_le_sum fun γ _ ↦ heach γ
        _ = ENNReal.ofReal (((2 * K_fib + 1) ^ (d + 1) : ℕ) : ℝ) *
              ∑ γ : ParabGridIdx d M, ∑ α ∈ fiber γ,
                eLpNorm (g α : EuclideanSpace ℝ (Fin (d + 2)) → ℂ)
                  (ENNReal.ofReal p) volume ^ (2 : ℝ) := by rw [Finset.mul_sum]
        _ = ENNReal.ofReal (((2 * K_fib + 1) ^ (d + 1) : ℕ) : ℝ) *
              ∑ α ∈ U, eLpNorm (g α : EuclideanSpace ℝ (Fin (d + 2)) → ℂ)
                (ENNReal.ofReal p) volume ^ (2 : ℝ) := by
            congr 1
            exact Finset.sum_fiberwise_of_maps_to (s := U) (t := Finset.univ)
              (g := snap) (fun _ _ ↦ Finset.mem_univ _) _
    refine (ENNReal.rpow_le_rpow hsum (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity)]
  rw [hsum_G]
  refine hsum_G_dec.trans ((mul_le_mul_right hfib_sum _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hD]

end SlabDecoupling

end

end MeasureTheory
