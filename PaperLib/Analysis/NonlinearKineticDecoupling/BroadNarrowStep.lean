module

public import PaperLib.Analysis.NonlinearKineticDecoupling.NarrowSlab
public import PaperLib.Analysis.NonlinearKineticDecoupling.ScaleIteration

/-!
# Single-Step Bourgain–Guth Broad–Narrow Recursion

This module establishes the optimal critical `(ℓ², L^{2(d+2)/d})` paraboloid decoupling constant
`optParaboloidDec d N`, divisor-scale parabolic rescaling (`finsetLpMixedNorm_divSubCaps_le`),
and the single-step Bourgain–Guth broad–narrow scale recursion (`optParaboloidDec_topScale_le`)
combining:

* multilinear scale iteration (`global_multilinear_decoupling_of_scale`),
* the broad–narrow dichotomy and local cap Bernstein (`broad_or_narrow_caps`,
  `broad_cube_prod_le_multilinear_term`), and
* narrow-slab decoupling on `polyMeasure`.

## Main declarations

* `MeasureTheory.optParaboloidDec`, `MeasureTheory.divSubCaps`,
  `MeasureTheory.finsetLpMixedNorm_divSubCaps_le`.
* `MeasureTheory.broadRecConst`, `MeasureTheory.narrowWeightConst`.
* `MeasureTheory.optParaboloidDec_topScale_le`.
-/

open scoped BigOperators ENNReal NNReal FourierTransform InnerProductSpace
open MeasureTheory Set Filter

namespace MeasureTheory

@[expose] public section

/-! ### Optimal critical decoupling constant and divisor-scale parabolic rescaling -/

section OptimalConstant

/-- Optimal `(ℓ², L^{2(d+2)/d})` paraboloid decoupling constant at scale `N`. -/
noncomputable def optParaboloidDec (d N : ℕ) : ℝ≥0∞ :=
  decouplingConst Finset.univ
    (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k))
    2 (paraboloidCritENNReal d) volume

@[simp] lemma optParaboloidDec_def (d N : ℕ) :
    optParaboloidDec d N =
      decouplingConst Finset.univ
        (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k))
        2 (paraboloidCritENNReal d) volume := rfl

lemma hasLpDecoupling_optParaboloidDec (d N : ℕ) :
    HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k))
      2 (paraboloidCritENNReal d) (optParaboloidDec d N) volume :=
  hasLpDecoupling_decouplingConst _ _ two_ne_zero _ _

lemma optParaboloidDec_le_of_hasLpDecoupling {d N : ℕ} {D : ℝ≥0∞}
    (h : HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k))
      2 (paraboloidCritENNReal d) D volume) :
    optParaboloidDec d N ≤ D :=
  (decouplingConst_le_iff two_ne_zero).2 h

lemma optParaboloidDec_mono {d N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    optParaboloidDec d N ≤ optParaboloidDec d M :=
  optParaboloidDec_le_of_hasLpDecoupling
    (hasLpDecoupling_paraboloidCap_mono hN hNM two_ne_zero (hasLpDecoupling_optParaboloidDec d M))

lemma optParaboloidDec_le_trivial {d N : ℕ} (hd : 1 ≤ d) :
    optParaboloidDec d N ≤ (N : ℝ≥0∞) ^ ((d : ℝ) / 2) :=
  optParaboloidDec_le_of_hasLpDecoupling
    (hasLpDecoupling_paraboloidCap_trivial d N
      (one_le_two.trans (two_le_paraboloidCritENNReal hd)))

lemma optParaboloidDec_ne_top {d N : ℕ} (hd : 1 ≤ d) :
    optParaboloidDec d N ≠ ∞ :=
  ne_top_of_le_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top N))
    (optParaboloidDec_le_trivial hd)

/-- Subcaps at scale `N = M * Q` lying inside a coarse scale-`M` cap `τ`. -/
def divSubCaps {d : ℕ} (N M Q : ℕ) (τ : Fin d → Fin M) : Finset (Fin d → Fin N) :=
  Finset.univ.filter fun θ ↦ ∀ i : Fin d, (θ i : ℕ) / Q = (τ i : ℕ)

@[simp] lemma mem_divSubCaps_iff {d N M Q : ℕ} {τ : Fin d → Fin M} {θ : Fin d → Fin N} :
    θ ∈ divSubCaps N M Q τ ↔ ∀ i : Fin d, (θ i : ℕ) / Q = (τ i : ℕ) := by
  simp [divSubCaps]

lemma paraboloidCap_subset_of_mem_divSubCaps {d N M Q : ℕ} (hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (hN : N = M * Q) {τ : Fin d → Fin M} {θ : Fin d → Fin N} (hθ : θ ∈ divSubCaps N M Q τ) :
    paraboloidCap d N θ ⊆ paraboloidCap d M τ := by
  intro ξ hξ
  rw [mem_paraboloidCap_iff] at hξ ⊢
  rw [mem_divSubCaps_iff] at hθ
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have hNpos : (0 : ℝ) < N := by subst hN; positivity
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hdiv : (θ i : ℕ) / Q = (τ i : ℕ) := hθ i
    have hlo_nat : (τ i : ℕ) * Q ≤ (θ i : ℕ) := by
      have := Nat.div_mul_le_self (θ i : ℕ) Q; rwa [hdiv] at this
    have hhi_nat : (θ i : ℕ) + 1 ≤ ((τ i : ℕ) + 1) * Q := by
      have h1 := Nat.div_add_mod (θ i : ℕ) Q
      have h2 := Nat.mod_lt (θ i : ℕ) hQ
      rw [hdiv] at h1
      nlinarith
    have hNcast : (N : ℝ) = (M : ℝ) * (Q : ℝ) := by exact_mod_cast hN
    have hlo : ((τ i : ℕ) : ℝ) / (M : ℝ) ≤ ((θ i : ℕ) : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ hMpos hNpos, hNcast]
      have hcast : ((τ i : ℕ) : ℝ) * (Q : ℝ) ≤ ((θ i : ℕ) : ℝ) := by exact_mod_cast hlo_nat
      nlinarith
    have hhi : (((θ i : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (((τ i : ℕ) + 1 : ℕ) : ℝ) / (M : ℝ) := by
      rw [div_le_div_iff₀ hNpos hMpos, hNcast]
      have hcast : (((θ i : ℕ) + 1 : ℕ) : ℝ) ≤ (((τ i : ℕ) + 1 : ℕ) : ℝ) * (Q : ℝ) := by
        exact_mod_cast hhi_nat
      nlinarith
    exact ⟨hlo.trans (hξ.1 i).1, (hξ.1 i).2.trans_le hhi⟩
  · refine hξ.2.trans ?_
    have hMN : (M : ℝ) ≤ (N : ℝ) := by
      have : M ≤ M * Q := Nat.le_mul_of_pos_right M hQ
      exact_mod_cast (hN ▸ this)
    have hinv : (N : ℝ)⁻¹ ≤ (M : ℝ)⁻¹ := inv_anti₀ hMpos hMN
    exact sq_le_sq' (by linarith [inv_nonneg.2 hNpos.le, inv_nonneg.2 hMpos.le]) hinv

/-- Exact parabolic rescaling across a divisor scale `N = M * Q`: summing `f` over subcaps of each
coarse cap `τ` satisfies the exact `(ℓ², L^{p_c})` bound with constant `optParaboloidDec d Q`. -/
lemma finsetLpMixedNorm_divSubCaps_le {d N M Q : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (hN : N = M * Q)
    {f : (Fin d → Fin N) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : ∀ θ, f θ ∈ fourierSupportedIn (paraboloidCap d N θ)) :
    finsetLpMixedNorm Finset.univ 2 (paraboloidCritENNReal d)
        (fun τ : Fin d → Fin M ↦ ∑ θ ∈ divSubCaps N M Q τ, f θ) volume ≤
      optParaboloidDec d Q *
        finsetLpMixedNorm Finset.univ 2 (paraboloidCritENNReal d) f volume := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have hpc1 : 1 ≤ paraboloidCritENNReal d := one_le_two.trans (two_le_paraboloidCritENNReal hd)
  have hN1 : 1 ≤ N := by subst hN; exact Nat.mul_pos hM hQ
  have hfLp : ∀ θ : Fin d → Fin N, MemLp (f θ) (paraboloidCritENNReal d) volume := fun θ ↦
    memLp_of_fourierSupportedIn_bounded (isBounded_paraboloidCap hN1 θ) (hf θ) hpc1
  have hcap : ∀ τ : Fin d → Fin M,
      eLpNorm (∑ θ ∈ divSubCaps N M Q τ, f θ) (paraboloidCritENNReal d) volume ≤
        optParaboloidDec d Q *
          finsetLpMixedNorm (divSubCaps N M Q τ) 2 (paraboloidCritENNReal d) f volume := by
    intro τ
    let e : (Fin d → Fin N) → (Fin d → Fin Q) := fun θ i ↦ ⟨(θ i : ℕ) % Q, Nat.mod_lt _ hQ⟩
    have he_inj : Set.InjOn e (divSubCaps N M Q τ : Set (Fin d → Fin N)) := by
      intro θ₁ h₁ θ₂ h₂ heq
      have hd1 := mem_divSubCaps_iff.1 (Finset.mem_coe.1 h₁)
      have hd2 := mem_divSubCaps_iff.1 (Finset.mem_coe.1 h₂)
      ext i
      have hm : (θ₁ i : ℕ) % Q = (θ₂ i : ℕ) % Q := by
        simpa [e, Fin.ext_iff] using congrFun heq i
      have h1 := Nat.div_add_mod (θ₁ i : ℕ) Q
      have h2 := Nat.div_add_mod (θ₂ i : ℕ) Q
      rw [hd1 i] at h1
      rw [hd2 i] at h2
      omega
    have hdec_τ : HasLpDecoupling (divSubCaps N M Q τ)
        (fun θ ↦ fourierSupportedIn (paraboloidCap d N θ))
        2 (paraboloidCritENNReal d) (optParaboloidDec d Q) volume := by
      refine hasLpDecoupling_of_paraboloidFreqMap (gridCapCenter τ) (inv_ne_zero hMpos.ne')
        e he_inj (fun _ _ ↦ Finset.mem_univ _) (fun θ hθ ξ hξ ↦ ?_) two_ne_zero
        (hasLpDecoupling_optParaboloidDec d Q)
      rw [mem_paraboloidCap_iff] at hξ ⊢
      rw [mem_divSubCaps_iff] at hθ
      refine ⟨fun i ↦ ?_, ?_⟩
      · simp only [paraboloidFreqMap_castSucc, inv_inv, gridCapCenter_apply]
        have hdm := Nat.div_add_mod (θ i : ℕ) Q
        rw [hθ i] at hdm
        have hdmR : (Q : ℝ) * ((τ i : ℕ) : ℝ) + ((e θ i : ℕ) : ℝ) = ((θ i : ℕ) : ℝ) := by
          exact_mod_cast hdm
        have hlo := (hξ.1 i).1
        have hhi := (hξ.1 i).2
        have hNcast : (N : ℝ) = (M : ℝ) * (Q : ℝ) := by exact_mod_cast hN
        rw [hNcast] at hlo hhi
        constructor
        · rw [div_le_iff₀ hQpos]
          have h1 : ((θ i : ℕ) : ℝ) ≤ ξ (Fin.castSucc i) * ((M : ℝ) * (Q : ℝ)) :=
            (div_le_iff₀ (mul_pos hMpos hQpos)).1 hlo
          have h2 : (M : ℝ) * (ξ (Fin.castSucc i) - ((τ i : ℕ) : ℝ) / (M : ℝ)) * (Q : ℝ) =
              ξ (Fin.castSucc i) * ((M : ℝ) * (Q : ℝ)) - (Q : ℝ) * ((τ i : ℕ) : ℝ) := by
            field_simp [hMpos.ne']
          linarith
        · rw [lt_div_iff₀ hQpos]
          have h1 : ξ (Fin.castSucc i) * ((M : ℝ) * (Q : ℝ)) < (((θ i : ℕ) + 1 : ℕ) : ℝ) :=
            (lt_div_iff₀ (mul_pos hMpos hQpos)).1 hhi
          have h2 : (M : ℝ) * (ξ (Fin.castSucc i) - ((τ i : ℕ) : ℝ) / (M : ℝ)) * (Q : ℝ) =
              ξ (Fin.castSucc i) * ((M : ℝ) * (Q : ℝ)) - (Q : ℝ) * ((τ i : ℕ) : ℝ) := by
            field_simp [hMpos.ne']
          push_cast at h1 ⊢
          linarith
      · rw [paraboloidFreqMap_height, inv_pow, inv_inv, abs_mul, abs_of_pos (pow_pos hMpos 2)]
        have hNcast : (N : ℝ) = (M : ℝ) * (Q : ℝ) := by exact_mod_cast hN
        calc (M : ℝ) ^ 2 * |ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2|
            ≤ (M : ℝ) ^ 2 * ((N : ℝ)⁻¹) ^ 2 :=
              mul_le_mul_of_nonneg_left hξ.2 (sq_nonneg _)
          _ = ((Q : ℝ)⁻¹) ^ 2 := by rw [hNcast]; field_simp [hMpos.ne', hQpos.ne']
    exact hdec_τ f (fun θ _ ↦ hfLp θ) (fun θ _ ↦ hf θ)
  have hpart : ∑ τ : Fin d → Fin M,
        ∑ θ ∈ divSubCaps N M Q τ, eLpNorm (f θ) (paraboloidCritENNReal d) volume ^ (2 : ℝ) =
      ∑ θ : Fin d → Fin N, eLpNorm (f θ) (paraboloidCritENNReal d) volume ^ (2 : ℝ) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext θ
      simp only [Finset.mem_biUnion, Finset.mem_univ, mem_divSubCaps_iff, true_and, iff_true]
      refine ⟨fun i ↦ ⟨(θ i : ℕ) / Q, ?_⟩, fun _ ↦ rfl⟩
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hN]; exact (θ i).isLt)
    · intro τ₁ _ τ₂ _ hne
      refine Finset.disjoint_left.2 fun θ h₁ h₂ ↦ hne ?_
      ext i
      rw [← mem_divSubCaps_iff.1 h₁ i, mem_divSubCaps_iff.1 h₂ i]
  rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
    finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top]
  simp only [show (2 : ℝ≥0∞).toReal = 2 by simp]
  calc (∑ τ : Fin d → Fin M,
          eLpNorm (∑ θ ∈ divSubCaps N M Q τ, f θ) (paraboloidCritENNReal d) volume ^ (2 : ℝ)) ^
            (1 / (2 : ℝ))
      ≤ (∑ τ : Fin d → Fin M,
          (optParaboloidDec d Q *
            finsetLpMixedNorm (divSubCaps N M Q τ) 2 (paraboloidCritENNReal d) f volume) ^
              (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        gcongr with τ _; exact hcap τ
    _ = (optParaboloidDec d Q ^ (2 : ℝ) *
          ∑ τ : Fin d → Fin M, ∑ θ ∈ divSubCaps N M Q τ,
            eLpNorm (f θ) (paraboloidCritENNReal d) volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
          show (2 : ℝ≥0∞).toReal = 2 by simp, ← ENNReal.rpow_mul,
          one_div_mul_cancel (two_ne_zero' ℝ), ENNReal.rpow_one]
    _ = optParaboloidDec d Q *
          (∑ θ : Fin d → Fin N,
            eLpNorm (f θ) (paraboloidCritENNReal d) volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        rw [hpart, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
          mul_one_div_cancel (two_ne_zero' ℝ), ENNReal.rpow_one]

end OptimalConstant

/-! ### Elementary `ℝ≥0∞` power and summation helpers -/

section ENNRealAux

lemma ennreal_add_rpow_le_two_rpow_mul {a b : ℝ≥0∞} {p : ℝ} (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ≥0∞) ^ p * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by
    rw [two_mul]
    exact add_le_add (le_max_left a b) (le_max_right a b)
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := ENNReal.rpow_le_rpow h1 hp
    _ = (2 : ℝ≥0∞) ^ p * (max a b) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ (2 : ℝ≥0∞) ^ p * (a ^ p + b ^ p) := by
        gcongr
        rcases le_total a b with h | h
        · rw [max_eq_right h]; exact le_add_left le_rfl
        · rw [max_eq_left h]; exact le_add_right le_rfl

lemma ennreal_rpow_add_le_of_le_one {a b : ℝ≥0∞} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (a + b) ^ t ≤ a ^ t + b ^ t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  by_cases ha : a = ∞
  · subst ha; simp [ENNReal.top_rpow_of_pos ht_pos]
  by_cases hb : b = ∞
  · subst hb; simp [ENNReal.top_rpow_of_pos ht_pos]
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_rpow_of_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ht0,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ht0,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ht0,
    ← ENNReal.ofReal_add (Real.rpow_nonneg ENNReal.toReal_nonneg t)
      (Real.rpow_nonneg ENNReal.toReal_nonneg t)]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_add_le_add_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg ht0 ht1)

lemma pbd_prod_rpow {ι : Type*} (s : Finset ι) (x : ι → ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) :
    (∏ i ∈ s, x i) ^ p = ∏ i ∈ s, x i ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hp, ih]

lemma ennreal_tsum_finset_sum {α β : Type*} (s : Finset α) (f : β → α → ℝ≥0∞) :
    ∑' b : β, ∑ a ∈ s, f b a = ∑ a ∈ s, ∑' b : β, f b a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [tsum_add, ih]

/-- For `p ≥ 2`, `∑ k, x k ^ p ≤ (∑ k, x k ^ 2) ^ (p / 2)` (embedding `ℓ² ↪ ℓ^p`). -/
lemma finset_sum_rpow_le_rpow_sum_sq {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 2 ≤ p)
    (x : ι → ℝ≥0∞) :
    ∑ i ∈ s, x i ^ p ≤ (∑ i ∈ s, x i ^ (2 : ℝ)) ^ (p / 2) := by
  have hmul : ∀ a : ℝ≥0∞, a ^ (p / 2 - 1) * a = a ^ (p / 2) := fun a ↦ by
    simpa only [ENNReal.rpow_one, sub_add_cancel] using
      (ENNReal.rpow_add_of_nonneg (x := a) (p / 2 - 1) 1 (by linarith) zero_le_one).symm
  have hstep : ∀ i ∈ s, x i ^ p ≤ (∑ j ∈ s, x j ^ (2 : ℝ)) ^ (p / 2 - 1) * x i ^ (2 : ℝ) := by
    intro i hi
    have hle : x i ^ (2 : ℝ) ≤ ∑ j ∈ s, x j ^ (2 : ℝ) :=
      Finset.single_le_sum (f := fun j ↦ x j ^ (2 : ℝ)) (fun _ _ ↦ zero_le) hi
    calc x i ^ p
        = (x i ^ (2 : ℝ)) ^ (p / 2) := by
            rw [← ENNReal.rpow_mul, mul_div_cancel₀ p (two_ne_zero' ℝ)]
      _ = (x i ^ (2 : ℝ)) ^ (p / 2 - 1) * x i ^ (2 : ℝ) := (hmul _).symm
      _ ≤ (∑ j ∈ s, x j ^ (2 : ℝ)) ^ (p / 2 - 1) * x i ^ (2 : ℝ) :=
            mul_le_mul_left (ENNReal.rpow_le_rpow hle (by linarith)) _
  calc ∑ i ∈ s, x i ^ p
      ≤ ∑ i ∈ s, (∑ j ∈ s, x j ^ (2 : ℝ)) ^ (p / 2 - 1) * x i ^ (2 : ℝ) :=
        Finset.sum_le_sum hstep
    _ = (∑ j ∈ s, x j ^ (2 : ℝ)) ^ (p / 2 - 1) * ∑ i ∈ s, x i ^ (2 : ℝ) := by
        rw [Finset.mul_sum]
    _ = (∑ j ∈ s, x j ^ (2 : ℝ)) ^ (p / 2) := hmul _

end ENNRealAux

/-! ### Single-step Bourgain–Guth broad–narrow scale recursion -/

section BroadNarrowRecursion

/-- Broad-term prefactor in the Bourgain–Guth scale recursion; finite and independent of `s, m`. -/
noncomputable def broadRecConst (d K₀ : ℕ) (E ε₁ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((broadScale d K₀ : ℝ) ^ (2 * d)) *
    ENNReal.ofReal ((broadScale d K₀ : ℝ) ^ (d * (d + 1))) ^ (1 / paraboloidCritReal d) *
    capBernsteinConst d E ^ (1 / (2 : ℝ)) *
    multilinearIterConst d E (((K₀ : ℝ) ^ d)⁻¹ / 2) ε₁

@[simp] lemma broadRecConst_def (d K₀ : ℕ) (E ε₁ : ℝ) :
    broadRecConst d K₀ E ε₁ =
      ENNReal.ofReal ((broadScale d K₀ : ℝ) ^ (2 * d)) *
        ENNReal.ofReal ((broadScale d K₀ : ℝ) ^ (d * (d + 1))) ^ (1 / paraboloidCritReal d) *
        capBernsteinConst d E ^ (1 / (2 : ℝ)) *
        multilinearIterConst d E (((K₀ : ℝ) ^ d)⁻¹ / 2) ε₁ := rfl

lemma broadRecConst_ne_top {d K₀ : ℕ} (hd : 1 ≤ d) {E ε₁ : ℝ}
    (hE : ((d + 1 : ℕ) : ℝ) < E) :
    broadRecConst d K₀ E ε₁ ≠ ∞ := by
  have hpc0 : 0 < paraboloidCritReal d := zero_lt_two.trans (paraboloidCritReal_gt_two hd)
  have h2E : ((d + 1 : ℕ) : ℝ) < 2 * E := by
    have : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
    linarith
  refine ENNReal.mul_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hpc0.le) ENNReal.ofReal_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (capBernsteinConst_ne_top h2E)))
    (multilinearIterConst_ne_top hd hE)

/-- Narrow-term weight-summing constant, finite and independent of `K₀, K, s, m`. -/
noncomputable def narrowWeightConst (d : ℕ) (E : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) ^ (2 : ℝ) *
    latticeSumConst (d + 1) E) ^ (1 / paraboloidCritReal d)

@[simp] lemma narrowWeightConst_def (d : ℕ) (E : ℝ) :
    narrowWeightConst d E =
      (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) ^ (2 : ℝ) *
        latticeSumConst (d + 1) E) ^ (1 / paraboloidCritReal d) := rfl

lemma narrowWeightConst_ne_top {d : ℕ} (hd : 1 ≤ d) {E : ℝ} (hE : ((d + 1 : ℕ) : ℝ) < E) :
    narrowWeightConst d E ≠ ∞ := by
  have hpc0 : 0 < paraboloidCritReal d := zero_lt_two.trans (paraboloidCritReal_gt_two hd)
  exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hpc0.le)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (latticeSumConst_ne_top hE))

/-- **Single-step Bourgain–Guth broad–narrow recursion on `topScale K s m`**:
given a uniform narrow-slab decoupling constant `D_nar` on `polyMeasure E c K`, the critical
decoupling constant at scale `N = topScale K s m` is bounded by the sum of the broad multilinear
scale-iteration term, the narrow-slab term at scale `N / K₀`, and the insignificant term at
scale `N / K`. -/
theorem optParaboloidDec_topScale_le {d K₀ s m : ℕ} (hd : 1 ≤ d) (hK₀ : 1 ≤ K₀)
    (_hs : 1 ≤ s) (hm : 1 ≤ m) {E ε₁ : ℝ} (hE : ((d + 1 : ℕ) : ℝ) < E) (hε₁ : 0 < ε₁)
    {D_nar : ℝ≥0∞}
    (hnar : ∀ (x₀ n : EuclideanSpace ℝ (Fin d)),
      (∀ i, 0 ≤ x₀ i ∧ x₀ i ≤ 1) → ‖n‖ = 1 →
      ∀ (T : Finset (Fin d → Fin K₀)),
        (∀ τ ∈ T, |⟪WithLp.toLp 2 (gridCapCenter τ) - x₀, n⟫_ℝ| ≤
          (1 + Real.sqrt (d : ℝ)) * (K₀ : ℝ)⁻¹) →
      ∀ (c : EuclideanSpace ℝ (Fin (d + 1))),
        HasLpDecoupling T (fun τ ↦ fourierSupportedIn (paraboloidCap d K₀ τ))
          2 (paraboloidCritENNReal d) D_nar (polyMeasure E c (broadScale d K₀ : ℝ))) :
    let K := broadScale d K₀
    let N := topScale K s m
    optParaboloidDec d N ≤
      broadRecConst d K₀ E ε₁ *
        ENNReal.ofReal ((K : ℝ) ^ ((s : ℝ) * ε₁ / paraboloidCritReal d)) *
        (∏ k : Fin s,
          optParaboloidDec d (remScale K s m k.1) ^ (1 / (2 : ℝ) ^ (k.1 + 1))) *
        optParaboloidDec d m ^ (1 / (2 : ℝ) ^ s) +
      2 * narrowWeightConst d E * D_nar * optParaboloidDec d (N / K₀) +
      2 * optParaboloidDec d (N / K) := by
  classical
  dsimp only
  let K : ℕ := broadScale d K₀
  let N : ℕ := topScale K s m
  have hK : 1 ≤ K := broadScale_pos hK₀
  have hK₀_pos : (0 : ℝ) < K₀ := Nat.cast_pos.2 hK₀
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hN1 : 1 ≤ N := topScale_pos hK s hm
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
  have hE0 : 0 ≤ E := hd1_pos.le.trans hE.le
  let pc : ℝ := paraboloidCritReal d
  let p_c : ℝ≥0∞ := paraboloidCritENNReal d
  have hpc2 : 2 < pc := paraboloidCritReal_gt_two hd
  have hpc0 : 0 < pc := zero_lt_two.trans hpc2
  have hp_c0 : p_c ≠ 0 := paraboloidCritENNReal_ne_zero hd
  have hp_ctop : p_c ≠ ∞ := paraboloidCritENNReal_ne_top d
  have hp_c_toReal : p_c.toReal = pc := paraboloidCritENNReal_toReal hd
  have hp_c1 : 1 ≤ p_c := one_le_two.trans (two_le_paraboloidCritENNReal hd)
  -- Divisibility identities: `K₀ ∣ K`, `K ∣ N`, `K₀ ∣ N`
  have hK₀_dvd_K : K₀ ∣ K := dvd_broadScale d K₀
  let Q_K : ℕ := K / K₀
  have hK_eq_KQ : K = K₀ * Q_K := (mul_broadScale_div d K₀).symm
  have hQ_K1 : 1 ≤ Q_K := broadScale_div_pos hK₀
  have hK_mul_rem0 : K * remScale K s m 0 = N := by
    have h0 := scaleL_mul_remScale (K := K) (s := s) (m := m) (k := 0) (Nat.zero_le s)
    rwa [scaleL_zero] at h0
  have hK_dvd_N : K ∣ N := ⟨remScale K s m 0, hK_mul_rem0.symm⟩
  let Q_N : ℕ := N / K
  have hQ_N_eq_rem0 : Q_N = remScale K s m 0 := by
    simp only [Q_N, ← hK_mul_rem0]
    exact Nat.mul_div_cancel_left _ hK
  have hN_eq_KQN : N = K * Q_N := (Nat.mul_div_cancel' hK_dvd_N).symm
  have hQ_N1 : 1 ≤ Q_N := hQ_N_eq_rem0 ▸ remScale_pos hK s hm 0
  have hK₀_dvd_N : K₀ ∣ N := dvd_trans hK₀_dvd_K hK_dvd_N
  let Q_N0 : ℕ := N / K₀
  have hN_eq_K0QN0 : N = K₀ * Q_N0 := (Nat.mul_div_cancel' hK₀_dvd_N).symm
  have hQ_N0_eq : Q_N0 = Q_K * Q_N := by
    have hmul : K₀ * Q_N0 = K₀ * (Q_K * Q_N) := by
      rw [← hN_eq_K0QN0, hN_eq_KQN, hK_eq_KQ, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left hK₀ hmul
  have hQ_N01 : 1 ≤ Q_N0 := hQ_N0_eq ▸ Nat.mul_pos hQ_K1 hQ_N1
  -- Prove `HasLpDecoupling` with the desired constant
  refine optParaboloidDec_le_of_hasLpDecoupling fun f hfLp hfS ↦ ?_
  have hf : ∀ θ : Fin d → Fin N, f θ ∈ fourierSupportedIn (paraboloidCap d N θ) :=
    fun θ ↦ hfS θ (Finset.mem_univ θ)
  let MIX : ℝ≥0∞ := finsetLpMixedNorm Finset.univ 2 p_c f volume
  -- Scale-`K` cap sums `fK Ω` and scale-`K₀` cap sums `fK₀ τ`
  let fK : (Fin d → Fin K) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ :=
    fun Ω ↦ capSum K s m 0 f (fun i ↦ Fin.cast (scaleL_zero K).symm (Ω i))
  have hfK_eq_div : ∀ Ω : Fin d → Fin K, fK Ω = ∑ θ ∈ divSubCaps N K Q_N Ω, f θ := fun Ω ↦ by
    simp only [fK, capSum_eq_sum]
    congr 1
    ext θ
    rw [mem_divSubCaps_iff, hQ_N_eq_rem0]
    exact ⟨fun h i ↦ by simpa only [Fin.val_cast] using topSubCaps_div_eq h i,
      fun h ↦ Finset.mem_filter.2 ⟨Finset.mem_univ θ, fun i ↦ by
        simpa only [Fin.val_cast] using h i⟩⟩
  have hfK_supp : ∀ Ω : Fin d → Fin K, fK Ω ∈ fourierSupportedIn (paraboloidCap d K Ω) := fun Ω ↦ by
    rw [hfK_eq_div Ω]
    exact sum_mem_fourierSupportedIn fun θ hθ ↦
      fourierSupportedIn_mono (paraboloidCap_subset_of_mem_divSubCaps hK hQ_N1 hN_eq_KQN hθ) (hf θ)
  have hfK_Lp : ∀ Ω : Fin d → Fin K, MemLp (fK Ω) p_c volume := fun Ω ↦
    memLp_of_fourierSupportedIn_bounded (isBounded_paraboloidCap hK Ω) (hfK_supp Ω) hp_c1
  have hsum_fK : ∑ Ω : Fin d → Fin K, fK Ω = ∑ θ : Fin d → Fin N, f θ := by
    simp only [hfK_eq_div]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext θ
      simp only [Finset.mem_biUnion, Finset.mem_univ, mem_divSubCaps_iff, true_and, iff_true]
      refine ⟨fun i ↦ ⟨(θ i : ℕ) / Q_N,
        Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hN_eq_KQN]; exact (θ i).isLt)⟩, fun _ ↦ rfl⟩
    · intro Ω₁ _ Ω₂ _ hne
      refine Finset.disjoint_left.2 fun θ h₁ h₂ ↦ hne ?_
      ext i
      rw [← mem_divSubCaps_iff.1 h₁ i, mem_divSubCaps_iff.1 h₂ i]
  let fK₀ : (Fin d → Fin K₀) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ :=
    fun τ ↦ ∑ θ ∈ divSubCaps N K₀ Q_N0 τ, f θ
  have hfK₀_supp : ∀ τ : Fin d → Fin K₀, fK₀ τ ∈ fourierSupportedIn (paraboloidCap d K₀ τ) :=
    fun τ ↦ sum_mem_fourierSupportedIn fun θ hθ ↦
      fourierSupportedIn_mono (paraboloidCap_subset_of_mem_divSubCaps hK₀ hQ_N01 hN_eq_K0QN0 hθ)
        (hf θ)
  have hfK₀_Lp : ∀ τ : Fin d → Fin K₀, MemLp (fK₀ τ) p_c volume := fun τ ↦
    memLp_of_fourierSupportedIn_bounded (isBounded_paraboloidCap hK₀ τ) (hfK₀_supp τ) hp_c1
  have hfK₀_eq_sumK : ∀ τ : Fin d → Fin K₀, fK₀ τ = ∑ Ω ∈ divSubCaps K K₀ Q_K τ, fK Ω := by
    intro τ
    simp only [fK₀, hfK_eq_div]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext θ
      simp only [Finset.mem_biUnion, mem_divSubCaps_iff]
      constructor
      · intro hθ
        refine ⟨fun i ↦ ⟨(θ i : ℕ) / Q_N,
          Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hN_eq_KQN]; exact (θ i).isLt)⟩, ?_, fun _ ↦ rfl⟩
        intro i
        dsimp only
        rw [Nat.div_div_eq_div_mul, mul_comm Q_N Q_K, ← hQ_N0_eq, hθ i]
      · rintro ⟨Ω, hΩ, hθ⟩ i
        rw [hQ_N0_eq, mul_comm Q_K Q_N, ← Nat.div_div_eq_div_mul, hθ i, hΩ i]
    · intro Ω₁ _ Ω₂ _ hne
      refine Finset.disjoint_left.2 fun θ h₁ h₂ ↦ hne ?_
      ext i
      rw [← mem_divSubCaps_iff.1 h₁ i, mem_divSubCaps_iff.1 h₂ i]
  -- Lattice of `K`-cubes `B u` with centers `cu u = K • toEuclidInt u`
  let cu : (Fin (d + 1) → ℤ) → EuclideanSpace ℝ (Fin (d + 1)) := fun u ↦ (K : ℝ) • toEuclidInt u
  let B : (Fin (d + 1) → ℤ) → Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    fun u ↦ euclidCube (cu u) (K : ℝ)
  -- Transverse `(d + 1)`-tuples of scale-`K` caps
  let ν : ℝ := ((K₀ : ℝ) ^ d)⁻¹ / 2
  have hν_pos : 0 < ν := by positivity
  let isTrans : (Fin (d + 1) → Fin d → Fin K) → Prop := fun Ω ↦
    ∀ u : Fin (d + 1) → Fin d → ℝ,
      (∀ j i, ((Ω j i : ℕ) : ℝ) / (K : ℝ) ≤ u j i ∧
        u j i ≤ (((Ω j i : ℕ) + 1 : ℕ) : ℝ) / (K : ℝ)) →
      ν ≤ |Matrix.det (fun i j : Fin d ↦ u j.succ i - u 0 i)|
  let TransTuples : Finset (Fin (d + 1) → Fin d → Fin K) := Finset.univ.filter isTrans
  -- Three global terms decomposed over cubes `u : Fin (d + 1) → ℤ`
  let MultiTerm : (Fin (d + 1) → Fin d → Fin K) → (Fin (d + 1) → ℤ) → ℝ≥0∞ :=
    fun Ω u ↦
      ENNReal.ofReal ((K : ℝ) ^ (d + 1)) *
        (∏ j : Fin (d + 1),
          ENNReal.ofReal (((K : ℝ) ^ (d + 1))⁻¹) *
            ∫⁻ y, ‖fK (Ω j) y‖ₑ ^ (2 : ℝ) * pbdWeight E (cu u) (K : ℝ) y) ^
          (ballInflationR d / (d : ℝ))
  let BroadTerm : (Fin (d + 1) → ℤ) → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal ((K : ℝ) ^ (2 * d)) ^ pc * capBernsteinConst d E ^ (pc / 2) *
      ∑ Ω ∈ TransTuples, MultiTerm Ω u
  let NarrowTerm : (Fin (d + 1) → ℤ) → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * D_nar ^ pc *
      (∑ τ : Fin d → Fin K₀,
        (∫⁻ y, ‖fK₀ τ y‖ₑ ^ pc * pbdWeight E (cu u) (K : ℝ) y) ^ (2 / pc)) ^ (pc / 2)
  let InsigTerm : (Fin (d + 1) → ℤ) → ℝ≥0∞ := fun u ↦
    ∑ Ω : Fin d → Fin K, ∫⁻ x in B u, ‖fK Ω x‖ₑ ^ pc
  -- STEP 1: Pointwise cube bound via `broad_or_narrow_caps`
  have hcube : ∀ u : Fin (d + 1) → ℤ,
      ∫⁻ x in B u, ‖(∑ θ : Fin d → Fin N, f θ) x‖ₑ ^ pc ≤
        BroadTerm u + (2 : ℝ≥0∞) ^ pc * NarrowTerm u + (2 : ℝ≥0∞) ^ pc * InsigTerm u := by
    intro u
    let μu : Measure (EuclideanSpace ℝ (Fin (d + 1))) := volume.restrict (B u)
    let a : (Fin d → Fin K) → ℝ≥0∞ := fun Ω ↦ eLpNorm (fK Ω) p_c μu
    let M : ℝ≥0∞ := Finset.univ.sup a
    have ha_pow : ∀ Ω : Fin d → Fin K, a Ω ^ pc = ∫⁻ x in B u, ‖fK Ω x‖ₑ ^ pc := fun Ω ↦ by
      dsimp only [a, μu]
      rw [eLpNorm_eq_eLpNorm' hp_c0 hp_ctop (hfK_Lp Ω).aestronglyMeasurable.restrict, eLpNorm',
        hp_c_toReal, ← ENNReal.rpow_mul, one_div_mul_cancel hpc0.ne', ENNReal.rpow_one]
    have hM_pow_le : M ^ pc ≤ InsigTerm u := by
      have hne : (Finset.univ : Finset (Fin d → Fin K)).Nonempty :=
        ⟨fun _ ↦ ⟨0, hK⟩, Finset.mem_univ _⟩
      obtain ⟨Ωm, _, hΩm⟩ := Finset.exists_mem_eq_sup Finset.univ hne a
      rw [show M = a Ωm from hΩm, ha_pow Ωm]
      exact Finset.single_le_sum (f := fun Ω ↦ ∫⁻ x in B u, ‖fK Ω x‖ₑ ^ pc)
        (fun _ _ ↦ zero_le) (Finset.mem_univ Ωm)
    have hsum_meas : AEStronglyMeasurable (∑ Ω : Fin d → Fin K, fK Ω) μu :=
      (Finset.aestronglyMeasurable_sum Finset.univ fun Ω _ ↦
        (hfK_Lp Ω).aestronglyMeasurable).restrict
    have hLHS_pow : ∫⁻ x in B u, ‖(∑ θ : Fin d → Fin N, f θ) x‖ₑ ^ pc =
        eLpNorm (∑ Ω : Fin d → Fin K, fK Ω) p_c μu ^ pc := by
      rw [← hsum_fK, eLpNorm_eq_eLpNorm' hp_c0 hp_ctop hsum_meas, eLpNorm', hp_c_toReal,
        ← ENNReal.rpow_mul, one_div_mul_cancel hpc0.ne', ENNReal.rpow_one]
    let S : Finset (Fin d → Fin K) :=
      Finset.univ.filter fun Ω ↦ ENNReal.ofReal (((K : ℝ) ^ d)⁻¹) * M ≤ a Ω
    have hS_ne : S.Nonempty := by
      have hne : (Finset.univ : Finset (Fin d → Fin K)).Nonempty :=
        ⟨fun _ ↦ ⟨0, hK⟩, Finset.mem_univ _⟩
      obtain ⟨Ωm, _, hΩm⟩ := Finset.exists_mem_eq_sup Finset.univ hne a
      refine ⟨Ωm, Finset.mem_filter.2 ⟨Finset.mem_univ Ωm, ?_⟩⟩
      rw [← hΩm]
      have hinv1 : ENNReal.ofReal (((K : ℝ) ^ d)⁻¹) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀
          (one_le_pow₀ (by exact_mod_cast hK)))
      exact (mul_le_mul_left hinv1 M).trans (one_mul M).le
    have hKd_eq : ((Finset.univ : Finset (Fin d → Fin K)).card : ℝ≥0∞) =
        ENNReal.ofReal ((K : ℝ) ^ d) := by
      simp [ENNReal.ofReal_pow hK_pos.le]
    have hKd_cancel : ENNReal.ofReal ((K : ℝ) ^ d) * ENNReal.ofReal (((K : ℝ) ^ d)⁻¹) = 1 := by
      rw [← ENNReal.ofReal_mul (pow_pos hK_pos d).le,
        mul_inv_cancel₀ (pow_ne_zero d hK_pos.ne'), ENNReal.ofReal_one]
    rcases broad_or_narrow_caps hd hK₀ S hS_ne with
      ⟨Ωt, hΩt_S, hΩt_trans⟩ | ⟨x₀, hx₀, n, hn, hS_slab⟩
    · -- BROAD CASE on `B u`
      have hM_le_j : ∀ j : Fin (d + 1), M ≤ ENNReal.ofReal ((K : ℝ) ^ d) * a (Ωt j) := fun j ↦ by
        have hmem := (Finset.mem_filter.1 (hΩt_S j)).2
        calc M = 1 * M := (one_mul M).symm
          _ = ENNReal.ofReal ((K : ℝ) ^ d) * (ENNReal.ofReal (((K : ℝ) ^ d)⁻¹) * M) := by
              rw [← mul_assoc, hKd_cancel]
          _ ≤ ENNReal.ofReal ((K : ℝ) ^ d) * a (Ωt j) := mul_le_mul_right hmem _
      have hM_geom : M ≤ ENNReal.ofReal ((K : ℝ) ^ d) *
          (∏ j : Fin (d + 1), a (Ωt j)) ^ (1 / ((d + 1 : ℕ) : ℝ)) := by
        have hprod : M ^ (d + 1) ≤ (ENNReal.ofReal ((K : ℝ) ^ d)) ^ (d + 1) *
            ∏ j : Fin (d + 1), a (Ωt j) := by
          calc M ^ (d + 1) = ∏ _j : Fin (d + 1), M := by simp
            _ ≤ ∏ j : Fin (d + 1), (ENNReal.ofReal ((K : ℝ) ^ d) * a (Ωt j)) :=
                Finset.prod_le_prod fun j _ ↦ hM_le_j j
            _ = (ENNReal.ofReal ((K : ℝ) ^ d)) ^ (d + 1) * ∏ j : Fin (d + 1), a (Ωt j) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hrpow := ENNReal.rpow_le_rpow hprod (one_div_nonneg.2 hd1_pos.le)
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          mul_one_div_cancel hd1_pos.ne', ENNReal.rpow_one,
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hd1_pos.le),
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          mul_one_div_cancel hd1_pos.ne', ENNReal.rpow_one] at hrpow
        exact hrpow
      have htri_u : eLpNorm (∑ Ω : Fin d → Fin K, fK Ω) p_c μu ≤
          ENNReal.ofReal ((K : ℝ) ^ (2 * d)) *
            (∏ j : Fin (d + 1), a (Ωt j)) ^ (1 / ((d + 1 : ℕ) : ℝ)) := by
        calc eLpNorm (∑ Ω : Fin d → Fin K, fK Ω) p_c μu
            ≤ ∑ Ω : Fin d → Fin K, a Ω := eLpNorm_sum_le hp_c1
          _ ≤ ∑ _Ω : Fin d → Fin K, M :=
              Finset.sum_le_sum fun Ω _ ↦ Finset.le_sup (Finset.mem_univ Ω)
          _ = ENNReal.ofReal ((K : ℝ) ^ d) * M := by
              rw [Finset.sum_const, nsmul_eq_mul, hKd_eq]
          _ ≤ ENNReal.ofReal ((K : ℝ) ^ d) *
                (ENNReal.ofReal ((K : ℝ) ^ d) *
                  (∏ j : Fin (d + 1), a (Ωt j)) ^ (1 / ((d + 1 : ℕ) : ℝ))) :=
              mul_le_mul_right hM_geom _
          _ = ENNReal.ofReal ((K : ℝ) ^ (2 * d)) *
                (∏ j : Fin (d + 1), a (Ωt j)) ^ (1 / ((d + 1 : ℕ) : ℝ)) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hK_pos d).le, ← pow_add,
                show d + d = 2 * d by omega]
      have hpow_u : ∫⁻ x in B u, ‖(∑ θ : Fin d → Fin N, f θ) x‖ₑ ^ pc ≤
          ENNReal.ofReal ((K : ℝ) ^ (2 * d)) ^ pc *
            (∏ j : Fin (d + 1), ∫⁻ x in B u, ‖fK (Ωt j) x‖ₑ ^ pc) ^ (1 / ((d + 1 : ℕ) : ℝ)) := by
        rw [hLHS_pow]
        have hr := ENNReal.rpow_le_rpow htri_u hpc0.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hpc0.le, ← ENNReal.rpow_mul,
          mul_comm (1 / ((d + 1 : ℕ) : ℝ)) pc, ENNReal.rpow_mul,
          pbd_prod_rpow _ _ hpc0.le] at hr
        refine hr.trans_eq ?_
        congr 2
        exact Finset.prod_congr rfl fun j _ ↦ ha_pow (Ωt j)
      have hbern := broad_cube_prod_le_multilinear_term hd hK hE0 Ωt
        (fun j ↦ hfK_supp (Ωt j)) (cu u)
      have hΩt_mem : Ωt ∈ TransTuples := Finset.mem_filter.2 ⟨Finset.mem_univ Ωt, hΩt_trans⟩
      have hbroad_le : ∫⁻ x in B u, ‖(∑ θ : Fin d → Fin N, f θ) x‖ₑ ^ pc ≤ BroadTerm u := by
        calc ∫⁻ x in B u, ‖(∑ θ : Fin d → Fin N, f θ) x‖ₑ ^ pc
            ≤ ENNReal.ofReal ((K : ℝ) ^ (2 * d)) ^ pc *
                (capBernsteinConst d E ^ (pc / 2) * MultiTerm Ωt u) := by
              refine hpow_u.trans (mul_le_mul_right ?_ _)
              simpa only [MultiTerm, mul_assoc] using hbern
          _ = ENNReal.ofReal ((K : ℝ) ^ (2 * d)) ^ pc * capBernsteinConst d E ^ (pc / 2) *
                MultiTerm Ωt u := by rw [mul_assoc]
          _ ≤ BroadTerm u := mul_le_mul_right
                (Finset.single_le_sum (f := fun Ω ↦ MultiTerm Ω u)
                  (fun _ _ ↦ zero_le) hΩt_mem) _
      exact hbroad_le.trans (le_add_right (le_add_right le_rfl))
    · -- NARROW CASE on `B u`
      let parentK₀ : (Fin d → Fin K) → (Fin d → Fin K₀) :=
        fun Ω i ↦ ⟨(Ω i : ℕ) / Q_K,
          Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hK_eq_KQ]; exact (Ω i).isLt)⟩
      let T : Finset (Fin d → Fin K₀) := S.image parentK₀
      have hT_slab : ∀ τ ∈ T, |⟪WithLp.toLp 2 (gridCapCenter τ) - x₀, n⟫_ℝ| ≤
          (1 + Real.sqrt (d : ℝ)) * (K₀ : ℝ)⁻¹ := by
        intro τ hτ
        obtain ⟨Ω, hΩ_S, rfl⟩ := Finset.mem_image.1 hτ
        have hdist : ‖WithLp.toLp 2 (gridCapCenter (parentK₀ Ω)) -
            WithLp.toLp 2 (gridCapCenter Ω)‖ ≤ Real.sqrt (d : ℝ) * (K₀ : ℝ)⁻¹ := by
          rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (inv_nonneg.2 hK₀_pos.le),
            ← Real.sqrt_mul (Nat.cast_nonneg d)]
          refine Real.sqrt_le_sqrt ?_
          calc ∑ i : Fin d, ‖(WithLp.toLp 2 (gridCapCenter (parentK₀ Ω)) -
                  WithLp.toLp 2 (gridCapCenter Ω)) i‖ ^ 2
              ≤ ∑ _i : Fin d, ((K₀ : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                  rw [PiLp.sub_apply, Real.norm_eq_abs]
                  change |gridCapCenter (parentK₀ Ω) i - gridCapCenter Ω i| ^ 2 ≤ _
                  rw [gridCapCenter_apply, gridCapCenter_apply]
                  have hdm := Nat.div_add_mod (Ω i : ℕ) Q_K
                  have hmod : (Ω i : ℕ) % Q_K < Q_K := Nat.mod_lt _ hQ_K1
                  have hKcast : (K : ℝ) = (K₀ : ℝ) * (Q_K : ℝ) := by exact_mod_cast hK_eq_KQ
                  have hQ_Kpos : (0 : ℝ) < Q_K := Nat.cast_pos.2 hQ_K1
                  have hdiff_eq : ((Ω i : ℕ) : ℝ) / (K : ℝ) -
                      (((parentK₀ Ω i : ℕ) : ℝ) / (K₀ : ℝ)) =
                      (((Ω i : ℕ) % Q_K : ℕ) : ℝ) / ((K₀ : ℝ) * (Q_K : ℝ)) := by
                    have hdmR : (Q_K : ℝ) * ((parentK₀ Ω i : ℕ) : ℝ) +
                        (((Ω i : ℕ) % Q_K : ℕ) : ℝ) = ((Ω i : ℕ) : ℝ) := by
                      exact_mod_cast hdm
                    rw [hKcast]; field_simp [hK₀_pos.ne', hQ_Kpos.ne']; linarith
                  have habs : |((parentK₀ Ω i : ℕ) : ℝ) / (K₀ : ℝ) - ((Ω i : ℕ) : ℝ) / (K : ℝ)| ≤
                      (K₀ : ℝ)⁻¹ := by
                    rw [abs_sub_comm, hdiff_eq, abs_of_nonneg (by positivity)]
                    have hmodR : (((Ω i : ℕ) % Q_K : ℕ) : ℝ) ≤ (Q_K : ℝ) := by
                      exact_mod_cast hmod.le
                    rw [div_le_iff₀ (mul_pos hK₀_pos hQ_Kpos)]
                    calc (((Ω i : ℕ) % Q_K : ℕ) : ℝ) ≤ (Q_K : ℝ) := hmodR
                      _ = (K₀ : ℝ)⁻¹ * ((K₀ : ℝ) * (Q_K : ℝ)) := by field_simp [hK₀_pos.ne']
                  exact sq_le_sq' (by linarith [abs_nonneg (((parentK₀ Ω i : ℕ) : ℝ) / (K₀ : ℝ) -
                    ((Ω i : ℕ) : ℝ) / (K : ℝ)), inv_nonneg.2 hK₀_pos.le]) habs
            _ = (d : ℝ) * ((K₀ : ℝ)⁻¹) ^ 2 := by simp
        have hsplit : ⟪WithLp.toLp 2 (gridCapCenter (parentK₀ Ω)) - x₀, n⟫_ℝ =
            ⟪WithLp.toLp 2 (gridCapCenter (parentK₀ Ω)) - WithLp.toLp 2 (gridCapCenter Ω), n⟫_ℝ +
              ⟪WithLp.toLp 2 (gridCapCenter Ω) - x₀, n⟫_ℝ := by
          rw [← inner_add_left]; congr 1; abel
        rw [hsplit]
        have hcs : |⟪WithLp.toLp 2 (gridCapCenter (parentK₀ Ω)) -
            WithLp.toLp 2 (gridCapCenter Ω), n⟫_ℝ| ≤ Real.sqrt (d : ℝ) * (K₀ : ℝ)⁻¹ := by
          calc |⟪WithLp.toLp 2 (gridCapCenter (parentK₀ Ω)) -
                WithLp.toLp 2 (gridCapCenter Ω), n⟫_ℝ|
              ≤ ‖WithLp.toLp 2 (gridCapCenter (parentK₀ Ω)) -
                  WithLp.toLp 2 (gridCapCenter Ω)‖ * ‖n‖ := abs_real_inner_le_norm _ _
            _ = ‖WithLp.toLp 2 (gridCapCenter (parentK₀ Ω)) -
                  WithLp.toLp 2 (gridCapCenter Ω)‖ := by rw [hn, mul_one]
            _ ≤ Real.sqrt (d : ℝ) * (K₀ : ℝ)⁻¹ := hdist
        calc |⟪WithLp.toLp 2 (gridCapCenter (parentK₀ Ω)) -
                WithLp.toLp 2 (gridCapCenter Ω), n⟫_ℝ +
              ⟪WithLp.toLp 2 (gridCapCenter Ω) - x₀, n⟫_ℝ|
            ≤ |⟪WithLp.toLp 2 (gridCapCenter (parentK₀ Ω)) -
                WithLp.toLp 2 (gridCapCenter Ω), n⟫_ℝ| +
              |⟪WithLp.toLp 2 (gridCapCenter Ω) - x₀, n⟫_ℝ| := abs_add_le _ _
          _ ≤ Real.sqrt (d : ℝ) * (K₀ : ℝ)⁻¹ + (K₀ : ℝ)⁻¹ := add_le_add hcs (hS_slab Ω hΩ_S)
          _ = (1 + Real.sqrt (d : ℝ)) * (K₀ : ℝ)⁻¹ := by ring
      let covered : Finset (Fin d → Fin K) := T.biUnion (divSubCaps K K₀ Q_K)
      let rem : Finset (Fin d → Fin K) := Finset.univ \ covered
      have hsplit_sum : ∑ Ω : Fin d → Fin K, fK Ω =
          (∑ τ ∈ T, fK₀ τ) + ∑ Ω ∈ rem, fK Ω := by
        have hcov_sum : ∑ τ ∈ T, fK₀ τ = ∑ Ω ∈ covered, fK Ω := by
          simp only [hfK₀_eq_sumK, covered]
          rw [Finset.sum_biUnion]
          intro τ₁ _ τ₂ _ hne
          refine Finset.disjoint_left.2 fun Ω h₁ h₂ ↦ hne ?_
          ext i
          rw [← mem_divSubCaps_iff.1 h₁ i, mem_divSubCaps_iff.1 h₂ i]
        rw [hcov_sum, ← Finset.sum_union Finset.disjoint_sdiff]
        congr 1
        ext Ω
        simp
      have hrem_notS : ∀ Ω ∈ rem, Ω ∉ S := fun Ω hΩ hS_mem ↦ by
        have hnotcov : Ω ∉ covered := (Finset.mem_sdiff.1 hΩ).2
        apply hnotcov
        exact Finset.mem_biUnion.2 ⟨parentK₀ Ω, Finset.mem_image_of_mem parentK₀ hS_mem,
          mem_divSubCaps_iff.2 fun _ ↦ rfl⟩
      have hrem_le_M : eLpNorm (∑ Ω ∈ rem, fK Ω) p_c μu ≤ M := by
        calc eLpNorm (∑ Ω ∈ rem, fK Ω) p_c μu
            ≤ ∑ Ω ∈ rem, a Ω := eLpNorm_sum_le hp_c1
          _ ≤ ∑ _Ω ∈ rem, ENNReal.ofReal (((K : ℝ) ^ d)⁻¹) * M := Finset.sum_le_sum fun Ω hΩ ↦ by
                have hlt : ¬ (ENNReal.ofReal (((K : ℝ) ^ d)⁻¹) * M ≤ a Ω) := fun hle ↦
                  hrem_notS Ω hΩ (Finset.mem_filter.2 ⟨Finset.mem_univ Ω, hle⟩)
                exact (not_le.1 hlt).le
          _ = (rem.card : ℝ≥0∞) * (ENNReal.ofReal (((K : ℝ) ^ d)⁻¹) * M) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ENNReal.ofReal ((K : ℝ) ^ d) * (ENNReal.ofReal (((K : ℝ) ^ d)⁻¹) * M) := by
                gcongr
                rw [← hKd_eq]
                exact Nat.cast_le.2 (Finset.card_le_univ rem)
          _ = M := by rw [← mul_assoc, hKd_cancel, one_mul]
      have hT_pow : eLpNorm (∑ τ ∈ T, fK₀ τ) p_c μu ^ pc ≤ NarrowTerm u := by
        have hT_meas : AEStronglyMeasurable (∑ τ ∈ T, fK₀ τ) volume :=
          Finset.aestronglyMeasurable_sum T fun τ _ ↦ (hfK₀_Lp τ).aestronglyMeasurable
        rw [eLpNorm_eq_eLpNorm' hp_c0 hp_ctop hT_meas.restrict, eLpNorm', hp_c_toReal,
          ← ENNReal.rpow_mul, one_div_mul_cancel hpc0.ne', ENNReal.rpow_one]
        have hwt_cube : ∫⁻ x in B u, ‖(∑ τ ∈ T, fK₀ τ) x‖ₑ ^ pc ≤
            ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
              ∫⁻ x, ‖(∑ τ ∈ T, fK₀ τ) x‖ₑ ^ pc * pbdWeight E (cu u) (K : ℝ) x := by
          have hinv : ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
              ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (-E)) = 1 := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) E),
              ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ((d + 1 : ℕ) : ℝ)),
              add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
          calc ∫⁻ x in B u, ‖(∑ τ ∈ T, fK₀ τ) x‖ₑ ^ pc
              = ∫⁻ x in B u, ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
                  (‖(∑ τ ∈ T, fK₀ τ) x‖ₑ ^ pc *
                    ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (-E))) := by
                refine setLIntegral_congr_fun (measurableSet_euclidCube _ _) fun x _ ↦ ?_
                have hassoc : ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
                    (‖(∑ τ ∈ T, fK₀ τ) x‖ₑ ^ pc *
                      ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (-E))) =
                    (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
                      ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (-E))) *
                      ‖(∑ τ ∈ T, fK₀ τ) x‖ₑ ^ pc := by ring
                rw [hassoc, hinv, one_mul]
            _ ≤ ∫⁻ x in B u, ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
                  (‖(∑ τ ∈ T, fK₀ τ) x‖ₑ ^ pc * pbdWeight E (cu u) (K : ℝ) x) := by
                refine setLIntegral_mono_ae' (measurableSet_euclidCube _ _)
                  (Eventually.of_forall fun x hx ↦ ?_)
                gcongr
                exact polyWeight_ge_on_euclidCube hE0 hK_pos hx
            _ ≤ ∫⁻ x, ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
                  (‖(∑ τ ∈ T, fK₀ τ) x‖ₑ ^ pc * pbdWeight E (cu u) (K : ℝ) x) :=
                setLIntegral_le_lintegral _ _
            _ = ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
                  ∫⁻ x, ‖(∑ τ ∈ T, fK₀ τ) x‖ₑ ^ pc * pbdWeight E (cu u) (K : ℝ) x :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        have hnar_u := hnar x₀ n hx₀ hn T hT_slab (cu u)
        have hfK₀_polyLp : ∀ τ ∈ T, MemLp (fK₀ τ) p_c (polyMeasure E (cu u) (K : ℝ)) := fun τ _ ↦
          memLp_polyMeasure_of_memLp_volume hE0 (cu u) hK_pos (hfK₀_Lp τ)
        have hdec_u := hnar_u fK₀ hfK₀_polyLp (fun τ _ ↦ hfK₀_supp τ)
        have hdec_pow : ∫⁻ x, ‖(∑ τ ∈ T, fK₀ τ) x‖ₑ ^ pc * pbdWeight E (cu u) (K : ℝ) x ≤
            D_nar ^ pc *
              (∑ τ ∈ T,
                (∫⁻ x, ‖fK₀ τ x‖ₑ ^ pc * pbdWeight E (cu u) (K : ℝ) x) ^ (2 / pc)) ^ (pc / 2) := by
          have hlhs_pm : eLpNorm (∑ τ ∈ T, fK₀ τ) p_c (polyMeasure E (cu u) (K : ℝ)) ^ pc =
              ∫⁻ x, ‖(∑ τ ∈ T, fK₀ τ) x‖ₑ ^ pc * pbdWeight E (cu u) (K : ℝ) x := by
            rw [eLpNorm_polyMeasure (cu u) hK_pos hp_c0 hp_ctop hT_meas, hp_c_toReal,
              ← ENNReal.rpow_mul, one_div_mul_cancel hpc0.ne', ENNReal.rpow_one]
          have hpow := ENNReal.rpow_le_rpow hdec_u hpc0.le
          rw [hlhs_pm, ENNReal.mul_rpow_of_nonneg _ _ hpc0.le,
            finsetLpMixedNorm_of_ne_zero_of_ne_top T two_ne_zero ENNReal.ofNat_ne_top,
            show (2 : ℝ≥0∞).toReal = 2 by simp, ← ENNReal.rpow_mul, one_div_mul_eq_div] at hpow
          refine hpow.trans_eq ?_
          congr 2
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [eLpNorm_polyMeasure (cu u) hK_pos hp_c0 hp_ctop (hfK₀_Lp τ).aestronglyMeasurable,
            hp_c_toReal, ← ENNReal.rpow_mul, one_div_mul_eq_div]
        have hT_sub_univ :
            (∑ τ ∈ T,
              (∫⁻ x, ‖fK₀ τ x‖ₑ ^ pc * pbdWeight E (cu u) (K : ℝ) x) ^ (2 / pc)) ^ (pc / 2) ≤
            (∑ τ : Fin d → Fin K₀,
              (∫⁻ x, ‖fK₀ τ x‖ₑ ^ pc * pbdWeight E (cu u) (K : ℝ) x) ^ (2 / pc)) ^ (pc / 2) :=
          ENNReal.rpow_le_rpow (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le) (by positivity)
        calc ∫⁻ x in B u, ‖(∑ τ ∈ T, fK₀ τ) x‖ₑ ^ pc
            ≤ ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
                (D_nar ^ pc *
                  (∑ τ : Fin d → Fin K₀,
                    (∫⁻ x, ‖fK₀ τ x‖ₑ ^ pc * pbdWeight E (cu u) (K : ℝ) x) ^ (2 / pc)) ^
                      (pc / 2)) :=
              hwt_cube.trans (mul_le_mul_right (hdec_pow.trans (mul_le_mul_right hT_sub_univ _)) _)
          _ = NarrowTerm u := by rw [← mul_assoc]
      rw [hLHS_pow, hsplit_sum]
      have htri_nar : eLpNorm ((∑ τ ∈ T, fK₀ τ) + ∑ Ω ∈ rem, fK Ω) p_c μu ≤
          eLpNorm (∑ τ ∈ T, fK₀ τ) p_c μu + M :=
        (eLpNorm_add_le hp_c1).trans (add_le_add le_rfl hrem_le_M)
      calc eLpNorm ((∑ τ ∈ T, fK₀ τ) + ∑ Ω ∈ rem, fK Ω) p_c μu ^ pc
          ≤ (eLpNorm (∑ τ ∈ T, fK₀ τ) p_c μu + M) ^ pc := ENNReal.rpow_le_rpow htri_nar hpc0.le
        _ ≤ (2 : ℝ≥0∞) ^ pc * (eLpNorm (∑ τ ∈ T, fK₀ τ) p_c μu ^ pc + M ^ pc) :=
            ennreal_add_rpow_le_two_rpow_mul hpc0.le
        _ ≤ (2 : ℝ≥0∞) ^ pc * (NarrowTerm u + InsigTerm u) :=
            mul_le_mul_right (add_le_add hT_pow hM_pow_le) _
        _ = (2 : ℝ≥0∞) ^ pc * NarrowTerm u + (2 : ℝ≥0∞) ^ pc * InsigTerm u := mul_add _ _ _
        _ ≤ BroadTerm u + (2 : ℝ≥0∞) ^ pc * NarrowTerm u + (2 : ℝ≥0∞) ^ pc * InsigTerm u := by
            rw [add_assoc]; exact le_add_left le_rfl
  -- STEP 2: Sum over all cubes `u : Fin (d + 1) → ℤ` and take `(1 / pc)`-th power
  have htile : ∫⁻ x, ‖(∑ θ : Fin d → Fin N, f θ) x‖ₑ ^ pc =
      ∑' u : Fin (d + 1) → ℤ, ∫⁻ x in B u, ‖(∑ θ : Fin d → Fin N, f θ) x‖ₑ ^ pc := by
    have h0 := lintegral_tile_int (0 : EuclideanSpace ℝ (Fin (d + 1))) hK_pos
      (fun x ↦ ‖(∑ θ : Fin d → Fin N, f θ) x‖ₑ ^ pc)
    simpa only [zero_add, B, cu] using h0
  have hsum_all : (∫⁻ x, ‖(∑ θ : Fin d → Fin N, f θ) x‖ₑ ^ pc) ^ (1 / pc) ≤
      (∑' u, BroadTerm u) ^ (1 / pc) +
        2 * (∑' u, NarrowTerm u) ^ (1 / pc) +
        2 * (∑' u, InsigTerm u) ^ (1 / pc) := by
    have h1 : ∫⁻ x, ‖(∑ θ : Fin d → Fin N, f θ) x‖ₑ ^ pc ≤
        (∑' u, BroadTerm u) +
          (2 : ℝ≥0∞) ^ pc * (∑' u, NarrowTerm u) +
          (2 : ℝ≥0∞) ^ pc * (∑' u, InsigTerm u) := by
      rw [htile]
      calc ∑' u, ∫⁻ x in B u, ‖(∑ θ : Fin d → Fin N, f θ) x‖ₑ ^ pc
          ≤ ∑' u, (BroadTerm u + (2 : ℝ≥0∞) ^ pc * NarrowTerm u +
              (2 : ℝ≥0∞) ^ pc * InsigTerm u) := tsum_le_tsum hcube
        _ = (∑' u, BroadTerm u) + (∑' u, (2 : ℝ≥0∞) ^ pc * NarrowTerm u) +
              (∑' u, (2 : ℝ≥0∞) ^ pc * InsigTerm u) := by
            rw [tsum_add, tsum_add]
        _ = (∑' u, BroadTerm u) + (2 : ℝ≥0∞) ^ pc * (∑' u, NarrowTerm u) +
              (2 : ℝ≥0∞) ^ pc * (∑' u, InsigTerm u) := by
            congr 1
            · congr 1
              exact ENNReal.tsum_mul_left
            · exact ENNReal.tsum_mul_left
    have hinv_le1 : 1 / pc ≤ 1 := (div_le_one hpc0).2 (by linarith)
    have hinv_nn : 0 ≤ 1 / pc := one_div_nonneg.2 hpc0.le
    calc (∫⁻ x, ‖(∑ θ : Fin d → Fin N, f θ) x‖ₑ ^ pc) ^ (1 / pc)
        ≤ ((∑' u, BroadTerm u) + (2 : ℝ≥0∞) ^ pc * (∑' u, NarrowTerm u) +
            (2 : ℝ≥0∞) ^ pc * (∑' u, InsigTerm u)) ^ (1 / pc) :=
          ENNReal.rpow_le_rpow h1 hinv_nn
      _ ≤ ((∑' u, BroadTerm u) + (2 : ℝ≥0∞) ^ pc * (∑' u, NarrowTerm u)) ^ (1 / pc) +
            ((2 : ℝ≥0∞) ^ pc * (∑' u, InsigTerm u)) ^ (1 / pc) :=
          ennreal_rpow_add_le_of_le_one hinv_nn hinv_le1
      _ ≤ (∑' u, BroadTerm u) ^ (1 / pc) +
            ((2 : ℝ≥0∞) ^ pc * (∑' u, NarrowTerm u)) ^ (1 / pc) +
            ((2 : ℝ≥0∞) ^ pc * (∑' u, InsigTerm u)) ^ (1 / pc) :=
          add_le_add (ennreal_rpow_add_le_of_le_one hinv_nn hinv_le1) le_rfl
      _ = (∑' u, BroadTerm u) ^ (1 / pc) +
            2 * (∑' u, NarrowTerm u) ^ (1 / pc) +
            2 * (∑' u, InsigTerm u) ^ (1 / pc) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hinv_nn, ENNReal.mul_rpow_of_nonneg _ _ hinv_nn,
            ← ENNReal.rpow_mul, mul_one_div_cancel hpc0.ne', ENNReal.rpow_one]
  -- STEP 3A: Bound the global Broad sum via `global_multilinear_decoupling_of_scale`
  have hBroad_glob : (∑' u, BroadTerm u) ^ (1 / pc) ≤
      broadRecConst d K₀ E ε₁ *
        ENNReal.ofReal ((K : ℝ) ^ ((s : ℝ) * ε₁ / pc)) *
        (∏ k : Fin s,
          optParaboloidDec d (remScale K s m k.1) ^ (1 / (2 : ℝ) ^ (k.1 + 1))) *
        optParaboloidDec d m ^ (1 / (2 : ℝ) ^ s) * MIX := by
    let Biter : ℝ≥0∞ :=
      multilinearIterConst d E ν ε₁ *
        ENNReal.ofReal ((K : ℝ) ^ ((s : ℝ) * ε₁ / pc)) *
        (∏ k : Fin s,
          optParaboloidDec d (remScale K s m k.1) ^ (1 / (2 : ℝ) ^ (k.1 + 1))) *
        optParaboloidDec d m ^ (1 / (2 : ℝ) ^ s) * MIX
    have hΩ_bd : ∀ Ω ∈ TransTuples, (∑' u, MultiTerm Ω u) ≤ Biter ^ pc := fun Ω hΩ ↦ by
      have htrans : isTrans Ω := (Finset.mem_filter.1 hΩ).2
      have hg := global_multilinear_decoupling_of_scale hd hK hm hE hν_pos hε₁ Ω htrans
        (optParaboloidDec d) (fun k _ ↦ hasLpDecoupling_optParaboloidDec d (remScale K s m k)) hf
      have hpow := ENNReal.rpow_le_rpow hg hpc0.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hpc0.ne', ENNReal.rpow_one] at hpow
      exact hpow
    have hcard_le : (TransTuples.card : ℝ≥0∞) ≤ ENNReal.ofReal ((K : ℝ) ^ (d * (d + 1))) := by
      have hc : TransTuples.card ≤ K ^ (d * (d + 1)) := by
        calc TransTuples.card ≤ (Finset.univ : Finset (Fin (d + 1) → Fin d → Fin K)).card :=
              Finset.card_le_univ TransTuples
          _ = (K ^ d) ^ (d + 1) := by simp
          _ = K ^ (d * (d + 1)) := (pow_mul K d (d + 1)).symm
      rw [ENNReal.ofReal_pow hK_pos.le, ENNReal.ofReal_natCast]
      exact_mod_cast hc
    have hsum_broad : ∑' u, BroadTerm u ≤
        ENNReal.ofReal ((K : ℝ) ^ (2 * d)) ^ pc * capBernsteinConst d E ^ (pc / 2) *
          ENNReal.ofReal ((K : ℝ) ^ (d * (d + 1))) * Biter ^ pc := by
      simp only [BroadTerm]
      rw [ENNReal.tsum_mul_left, ennreal_tsum_finset_sum]
      calc ENNReal.ofReal ((K : ℝ) ^ (2 * d)) ^ pc * capBernsteinConst d E ^ (pc / 2) *
              ∑ Ω ∈ TransTuples, ∑' u, MultiTerm Ω u
          ≤ ENNReal.ofReal ((K : ℝ) ^ (2 * d)) ^ pc * capBernsteinConst d E ^ (pc / 2) *
              ∑ _Ω ∈ TransTuples, Biter ^ pc := by
            gcongr with Ω hΩ; exact hΩ_bd Ω hΩ
        _ = ENNReal.ofReal ((K : ℝ) ^ (2 * d)) ^ pc * capBernsteinConst d E ^ (pc / 2) *
              (TransTuples.card : ℝ≥0∞) * Biter ^ pc := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ENNReal.ofReal ((K : ℝ) ^ (2 * d)) ^ pc * capBernsteinConst d E ^ (pc / 2) *
              ENNReal.ofReal ((K : ℝ) ^ (d * (d + 1))) * Biter ^ pc := by gcongr
    have hr := ENNReal.rpow_le_rpow hsum_broad (one_div_nonneg.2 hpc0.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hpc0.le),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hpc0.le),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hpc0.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hpc0.ne', ENNReal.rpow_one,
      ← ENNReal.rpow_mul, show (pc / 2) * (1 / pc) = 1 / 2 by field_simp [hpc0.ne'],
      ← ENNReal.rpow_mul, mul_one_div_cancel hpc0.ne', ENNReal.rpow_one] at hr
    refine hr.trans_eq ?_
    simp only [broadRecConst_def, Biter, K, pc, ν]
    ring
  -- STEP 3B: Bound global Narrow sum via `tsum_finset_rpow_swap_le` + `tsum_polyWeight_shift_le`
  have hNarrow_glob : (∑' u, NarrowTerm u) ^ (1 / pc) ≤
      narrowWeightConst d E * D_nar * optParaboloidDec d Q_N0 * MIX := by
    let h : (Fin (d + 1) → ℤ) → (Fin d → Fin K₀) → ℝ≥0∞ :=
      fun u τ ↦ ∫⁻ y, ‖fK₀ τ y‖ₑ ^ pc * pbdWeight E (cu u) (K : ℝ) y
    have htsum_h : ∀ τ : Fin d → Fin K₀,
        ∑' u, h u τ ≤
          ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * latticeSumConst (d + 1) E *
            ∫⁻ y, ‖fK₀ τ y‖ₑ ^ pc := fun τ ↦ by
      have hmeas_u : ∀ u : Fin (d + 1) → ℤ,
          AEMeasurable (fun y ↦ ‖fK₀ τ y‖ₑ ^ pc * pbdWeight E (cu u) (K : ℝ) y) volume :=
        fun u ↦ ((hfK₀_Lp τ).aestronglyMeasurable.eNorm.pow_const pc).mul
          (pbd_cont_wt E (cu u) hK_pos).aemeasurable
      calc ∑' u, ∫⁻ y, ‖fK₀ τ y‖ₑ ^ pc * pbdWeight E (cu u) (K : ℝ) y
          = ∫⁻ y, ∑' u, ‖fK₀ τ y‖ₑ ^ pc * pbdWeight E (cu u) (K : ℝ) y :=
            (lintegral_tsum hmeas_u).symm
        _ = ∫⁻ y, ‖fK₀ τ y‖ₑ ^ pc * ∑' u, pbdWeight E (cu u) (K : ℝ) y := by
            refine lintegral_congr fun y ↦ ?_; rw [ENNReal.tsum_mul_left]
        _ ≤ ∫⁻ y, ‖fK₀ τ y‖ₑ ^ pc *
              (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * latticeSumConst (d + 1) E) := by
            refine lintegral_mono fun y ↦ mul_le_mul_right ?_ _
            have hsh := tsum_polyWeight_shift_le hE0 (0 : EuclideanSpace ℝ (Fin (d + 1))) hK_pos y
            simpa only [zero_add, cu] using hsh
        _ = ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * latticeSumConst (d + 1) E *
              ∫⁻ y, ‖fK₀ τ y‖ₑ ^ pc := by
            rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (latticeSumConst_ne_top hE)), mul_comm]
    have hswap := tsum_finset_rpow_swap_le (Finset.univ : Finset (Fin d → Fin K₀)) hpc2.le h
    have hfin_bd : (∑ τ : Fin d → Fin K₀, (∑' u, h u τ) ^ (2 / pc)) ^ (1 / (2 : ℝ)) ≤
        (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * latticeSumConst (d + 1) E) ^ (1 / pc) *
          finsetLpMixedNorm Finset.univ 2 p_c fK₀ volume := by
      let Wc : ℝ≥0∞ := ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * latticeSumConst (d + 1) E
      rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
        show (2 : ℝ≥0∞).toReal = 2 by simp]
      calc (∑ τ : Fin d → Fin K₀, (∑' u, h u τ) ^ (2 / pc)) ^ (1 / (2 : ℝ))
          ≤ (∑ τ : Fin d → Fin K₀,
              (Wc * ∫⁻ y, ‖fK₀ τ y‖ₑ ^ pc) ^ (2 / pc)) ^ (1 / (2 : ℝ)) := by
            gcongr with τ _; exact htsum_h τ
        _ = (Wc ^ (2 / pc) * ∑ τ : Fin d → Fin K₀,
              (∫⁻ y, ‖fK₀ τ y‖ₑ ^ pc) ^ (2 / pc)) ^ (1 / (2 : ℝ)) := by
            congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ ↦
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ = Wc ^ (1 / pc) *
              (∑ τ : Fin d → Fin K₀, eLpNorm (fK₀ τ) p_c volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
              show (2 / pc) * (1 / 2) = 1 / pc by field_simp [hpc0.ne']]
            congr 2
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            rw [eLpNorm_eq_eLpNorm' hp_c0 hp_ctop (hfK₀_Lp τ).aestronglyMeasurable, eLpNorm',
              hp_c_toReal, ← ENNReal.rpow_mul, one_div_mul_eq_div]
    have hresc := finsetLpMixedNorm_divSubCaps_le hd hK₀ hQ_N01 hN_eq_K0QN0 hf
    simp only [NarrowTerm]
    rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hpc0.le),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hpc0.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hpc0.ne', ENNReal.rpow_one]
    calc ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) ^ (1 / pc) * D_nar *
            (∑' u, (∑ τ : Fin d → Fin K₀, h u τ ^ (2 / pc)) ^ (pc / 2)) ^ (1 / pc)
        ≤ ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) ^ (1 / pc) * D_nar *
            ((ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * latticeSumConst (d + 1) E) ^
              (1 / pc) * (optParaboloidDec d Q_N0 * MIX)) := by
          gcongr
          exact hswap.trans (hfin_bd.trans (mul_le_mul_right hresc _))
      _ = narrowWeightConst d E * D_nar * optParaboloidDec d Q_N0 * MIX := by
          simp only [narrowWeightConst_def, pc]
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hpc0.le),
            ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hpc0.le),
            ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / pc) = 1 / pc + 1 / pc by ring,
            ENNReal.rpow_add_of_nonneg _ _ (one_div_nonneg.2 hpc0.le) (one_div_nonneg.2 hpc0.le)]
          ring
  -- STEP 3C: Bound the global Insignificant sum via `ℓ² ↪ ℓ^{pc}` and scale-`K` rescaling
  have hInsig_glob : (∑' u, InsigTerm u) ^ (1 / pc) ≤ optParaboloidDec d Q_N * MIX := by
    have hsum_eq : ∑' u, InsigTerm u = ∑ Ω : Fin d → Fin K, eLpNorm (fK Ω) p_c volume ^ pc := by
      simp only [InsigTerm]
      rw [ennreal_tsum_finset_sum]
      refine Finset.sum_congr rfl fun Ω _ ↦ ?_
      have ht := lintegral_tile_int (0 : EuclideanSpace ℝ (Fin (d + 1))) hK_pos
        (fun x ↦ ‖fK Ω x‖ₑ ^ pc)
      rw [eLpNorm_eq_eLpNorm' hp_c0 hp_ctop (hfK_Lp Ω).aestronglyMeasurable, eLpNorm', hp_c_toReal,
        ← ENNReal.rpow_mul, one_div_mul_cancel hpc0.ne', ENNReal.rpow_one]
      simpa only [zero_add, B, cu] using ht.symm
    have hle_mix : (∑' u, InsigTerm u) ^ (1 / pc) ≤
        finsetLpMixedNorm Finset.univ 2 p_c fK volume := by
      rw [hsum_eq, finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
        show (2 : ℝ≥0∞).toReal = 2 by simp]
      have h2p := finset_sum_rpow_le_rpow_sum_sq (Finset.univ : Finset (Fin d → Fin K)) hpc2.le
        (fun Ω ↦ eLpNorm (fK Ω) p_c volume)
      have hr := ENNReal.rpow_le_rpow h2p (one_div_nonneg.2 hpc0.le)
      rw [← ENNReal.rpow_mul, show (pc / 2) * (1 / pc) = 1 / 2 by field_simp [hpc0.ne']] at hr
      exact hr
    have hrescK : finsetLpMixedNorm Finset.univ 2 p_c fK volume ≤ optParaboloidDec d Q_N * MIX := by
      have h := finsetLpMixedNorm_divSubCaps_le hd hK hQ_N1 hN_eq_KQN hf
      have hfun : fK = fun Ω : Fin d → Fin K ↦ ∑ θ ∈ divSubCaps N K Q_N Ω, f θ := funext hfK_eq_div
      simpa only [hfun] using h
    exact hle_mix.trans hrescK
  -- STEP 4: Combine all three global bounds
  have hsum_meas_glob : AEStronglyMeasurable (∑ θ : Fin d → Fin N, f θ) volume :=
    Finset.aestronglyMeasurable_sum Finset.univ fun θ _ ↦
      (hfLp θ (Finset.mem_univ θ)).aestronglyMeasurable
  rw [eLpNorm_eq_eLpNorm' hp_c0 hp_ctop hsum_meas_glob, eLpNorm', hp_c_toReal]
  calc (∫⁻ x, ‖(∑ θ : Fin d → Fin N, f θ) x‖ₑ ^ pc) ^ (1 / pc)
      ≤ (∑' u, BroadTerm u) ^ (1 / pc) +
          2 * (∑' u, NarrowTerm u) ^ (1 / pc) +
          2 * (∑' u, InsigTerm u) ^ (1 / pc) := hsum_all
    _ ≤ (broadRecConst d K₀ E ε₁ *
            ENNReal.ofReal ((K : ℝ) ^ ((s : ℝ) * ε₁ / pc)) *
            (∏ k : Fin s,
              optParaboloidDec d (remScale K s m k.1) ^ (1 / (2 : ℝ) ^ (k.1 + 1))) *
            optParaboloidDec d m ^ (1 / (2 : ℝ) ^ s) * MIX) +
          2 * (narrowWeightConst d E * D_nar * optParaboloidDec d Q_N0 * MIX) +
          2 * (optParaboloidDec d Q_N * MIX) := by
        gcongr
    _ = (broadRecConst d K₀ E ε₁ *
            ENNReal.ofReal ((K : ℝ) ^ ((s : ℝ) * ε₁ / pc)) *
            (∏ k : Fin s,
              optParaboloidDec d (remScale K s m k.1) ^ (1 / (2 : ℝ) ^ (k.1 + 1))) *
            optParaboloidDec d m ^ (1 / (2 : ℝ) ^ s) +
          2 * narrowWeightConst d E * D_nar * optParaboloidDec d Q_N0 +
          2 * optParaboloidDec d Q_N) * MIX := by ring

end BroadNarrowRecursion

end

end MeasureTheory
