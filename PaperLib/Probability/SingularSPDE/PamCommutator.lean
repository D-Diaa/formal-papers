module

public import PaperLib.Probability.SingularSPDE.PamPointwise

/-!
# Gubinelli–Imkeller–Perkowski Three-Term Commutator on $\mathbb{T}^2$

This module proves, under standard Lean axioms, the single-block paraproduct commutator estimate,
the
Gubinelli–Imkeller–Perkowski (GIP) three-term commutator theorem
$$\|\mathcal{C}_{\chi,\varrho}(f, g, h)\|_{\mathcal{C}^{\alpha+\beta+\gamma}}
  \le C \|f\|_{\mathcal{C}^\alpha} \|g\|_{\mathcal{C}^\beta} \|h\|_{\mathcal{C}^\gamma}$$
for $0 < \alpha < 1$, $\beta + \gamma < 0$, $\alpha + \beta + \gamma > 0$, its trilinearity
under subtraction, and its smooth-noise consistency identity
$\mathcal{C}(f, g, h) = (f \prec g) \circ h - f \cdot (g \circ h)$.
-/

@[expose] public section

open scoped MeasureTheory Topology FourierTransform
open MeasureTheory Filter

namespace ProbabilityTheory

section GipCommutator

/-- **Single-block Littlewood–Paley paraproduct commutator**: for $0 < \alpha < 1$ and
$\beta \in \mathbb{R}$,
$\|\Delta_i(f \prec g)(x) - f(x) \Delta_i g(x)\| \le C 2^{-i(\alpha+\beta)}
\|f\|_{\mathcal{C}^\alpha} \|g\|_{\mathcal{C}^\beta}$. -/
theorem exists_paraproduct_block_comm_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g : TorusDistribution 2},
      MemTorusBesovHolder χ ϱ α f → MemTorusBesovHolder χ ϱ β g →
      ∀ {i : ℤ}, -1 ≤ i → ∀ x : UnitAddTorus (Fin 2),
        ‖torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) x -
          torusContinuousRep χ ϱ f x * torusLPBlock χ ϱ i g x‖ ≤
          C * (2 : ℝ) ^ (-(i : ℝ) * (α + β)) *
            torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g := by
  obtain ⟨Cp, hCp, hPara⟩ := exists_paraproduct_pos_const hLP hα0 β
  obtain ⟨Ch, hCh, hHold⟩ := exists_besov_holder_partialSum_const hα0 hα1
  have hK := lpKernelConst_pos χ ϱ
  have hrα : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα0)
  have h1α : 0 < 1 - (2 : ℝ) ^ (-α) := sub_pos.mpr hrα
  let Iρ : ℝ :=
    ∫ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ^ α * ‖𝓕⁻ (fun ξ ↦ (ϱ ξ : ℂ)) y‖
  have hIρ0 : 0 ≤ Iρ := integral_nonneg fun _ ↦ by positivity
  let C_low : ℝ := (Cp + ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹)) * (2 : ℝ) ^ (3 * α)
  let C_hi : ℝ := 8 * (Iρ * Ch * (2 : ℝ) ^ (5 * |β|) +
    (1 - (2 : ℝ) ^ (-α))⁻¹ * lpKernelConst χ ϱ * (2 : ℝ) ^ (3 * α + 5 * |β|))
  let C : ℝ := max C_low C_hi + 1
  refine ⟨C, by positivity, fun {f g} hf hg {i} hi x ↦ ?_⟩
  have hf0 := torusBesovNorm_nonneg χ ϱ α f
  have hg0 := torusBesovNorm_nonneg χ ϱ β g
  by_cases hi_small : i ≤ 3
  · have h1 := (hPara hf hg).1.norm_torusLPBlock_le hi x
    have h1' : ‖torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) x‖ ≤
        Cp * torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g *
          (2 : ℝ) ^ (-(i : ℝ) * β) :=
      h1.trans (mul_le_mul_of_nonneg_right (hPara hf hg).2 (by positivity))
    have h2 : ‖torusContinuousRep χ ϱ f x * torusLPBlock χ ϱ i g x‖ ≤
        ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹) * torusBesovNorm χ ϱ α f *
          torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(i : ℝ) * β) := by
      rw [norm_mul]
      exact (mul_le_mul (norm_torusContinuousRep_le hα0 hf x) (hg.norm_torusLPBlock_le hi x)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hpow : (2 : ℝ) ^ (-(i : ℝ) * β) ≤
        (2 : ℝ) ^ (3 * α) * (2 : ℝ) ^ (-(i : ℝ) * (α + β)) := by
      rw [← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have : (i : ℝ) ≤ 3 := by exact_mod_cast hi_small
      nlinarith
    have htri := norm_sub_le (torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) x)
      (torusContinuousRep χ ϱ f x * torusLPBlock χ ϱ i g x)
    have hsum : ‖torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) x -
        torusContinuousRep χ ϱ f x * torusLPBlock χ ϱ i g x‖ ≤
        (Cp + ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹)) * torusBesovNorm χ ϱ α f *
          torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(i : ℝ) * β) := by linarith
    refine hsum.trans ?_
    have hmul := mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (mul_nonneg
        (by positivity : 0 ≤ Cp + ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹)) hf0) hg0)
    have hleC : C_low ≤ C := (le_max_left _ _).trans (by dsimp only [C]; linarith)
    have hCmul := mul_le_mul_of_nonneg_right hleC
      (by positivity : 0 ≤ (2 : ℝ) ^ (-(i : ℝ) * (α + β)) *
        torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g)
    dsimp only [C_low] at hCmul
    linarith
  · have hi4 : 4 ≤ i := by omega
    have hpara_eq := pamLPBlock_para_eq_sum hLP hf hg hi x
    have hg_eq : torusLPBlock χ ϱ i g x =
        ∑ m ∈ Finset.Icc (i - 3).toNat (i + 4).toNat,
          torusLPBlock χ ϱ i (torusLPBlockDist χ ϱ ((m : ℤ) + 1) g) x := by
      simp_rw [torusLPBlock_def, torusLPBlockDist_val hLP]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hsym : lpSymbol χ ϱ i (torusFreqVec k) = 0
      · simp [hsym]
      have hsum1 : ∑ m ∈ Finset.Icc (i - 3).toNat (i + 4).toNat,
          lpSymbol χ ϱ ((m : ℤ) + 1) (torusFreqVec k) = 1 := by
        have hzero : ∀ n : ℕ, n ∉ Finset.Icc i.toNat (i + 2).toNat →
            lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) = 0 := fun n hn ↦ by
          rw [Finset.mem_Icc] at hn
          have hge : 2 ≤ |i - ((n : ℤ) - 1)| := by
            rcases lt_or_ge n i.toNat with hlt | hge'
            · have h1 : 2 ≤ i - ((n : ℤ) - 1) := by omega
              exact h1.trans (le_abs_self _)
            · have hgt : (i + 2).toNat < n := by omega
              have h1 : 2 ≤ -(i - ((n : ℤ) - 1)) := by omega
              exact h1.trans (neg_le_abs _)
          exact (mul_eq_zero.mp (lpSymbol_mul_lpSymbol_eq_zero_of_abs_sub_ge_two hLP hge
            (torusFreqVec k))).resolve_left hsym
        have h1 : ∑ n ∈ Finset.Icc i.toNat (i + 2).toNat,
            lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) = 1 :=
          (hasSum_sum_of_ne_finset_zero hzero).unique (hasSum_lpSymbol_shifted hLP (torusFreqVec k))
        have hsub :
            Finset.Icc (i - 2).toNat i.toNat ⊆ Finset.Icc (i - 3).toNat (i + 4).toNat := by
          intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
        rw [← Finset.sum_subset_zero_on_sdiff hsub (fun m hm ↦ by
          rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hm
          have hge : 2 ≤ |i - ((m : ℤ) + 1)| := by
            by_cases hlt : m < (i - 2).toNat
            · have h1 : 2 ≤ i - ((m : ℤ) + 1) := by omega
              exact h1.trans (le_abs_self _)
            · have hgt : i.toNat < m := by omega
              have h1 : 2 ≤ -(i - ((m : ℤ) + 1)) := by omega
              exact h1.trans (neg_le_abs _)
          exact (mul_eq_zero.mp (lpSymbol_mul_lpSymbol_eq_zero_of_abs_sub_ge_two hLP hge
            (torusFreqVec k))).resolve_left hsym) (fun _ _ ↦ rfl)]
        rw [← h1]
        refine Finset.sum_bij (fun m _ ↦ m + 2) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
        · intro a₁ _ a₂ _ h; omega
        · intro n hn; rw [Finset.mem_Icc] at hn
          refine ⟨n - 2, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro m _; congr 1; omega
      calc (lpSymbol χ ϱ i (torusFreqVec k) : ℂ) * g.val k * UnitAddTorus.mFourier k x
          = ((∑ m ∈ Finset.Icc (i - 3).toNat (i + 4).toNat,
              (lpSymbol χ ϱ ((m : ℤ) + 1) (torusFreqVec k) : ℂ)) *
              ((lpSymbol χ ϱ i (torusFreqVec k) : ℂ) * g.val k *
                UnitAddTorus.mFourier k x)) := by
            rw [← Complex.ofReal_sum, hsum1, Complex.ofReal_one, one_mul]
        _ = ∑ m ∈ Finset.Icc (i - 3).toNat (i + 4).toNat,
              (lpSymbol χ ϱ i (torusFreqVec k) : ℂ) *
                ((lpSymbol χ ϱ ((m : ℤ) + 1) (torusFreqVec k) : ℂ) * g.val k) *
                UnitAddTorus.mFourier k x := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpara_eq, hg_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hcard : ((Finset.Icc (i - 3).toNat (i + 4).toNat).card : ℝ) ≤ 8 := by
      rw [Nat.card_Icc]; exact_mod_cast (show (i + 4).toNat + 1 - (i - 3).toNat ≤ 8 by omega)
    let B : ℝ := (Iρ * Ch * (2 : ℝ) ^ (5 * |β|) +
        (1 - (2 : ℝ) ^ (-α))⁻¹ * lpKernelConst χ ϱ * (2 : ℝ) ^ (3 * α + 5 * |β|)) *
      (2 : ℝ) ^ (-(i : ℝ) * (α + β)) * torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g
    have hterm : ∀ m ∈ Finset.Icc (i - 3).toNat (i + 4).toNat,
        ‖torusLPBlock χ ϱ i (torusParaShell χ ϱ m f g) x -
          torusContinuousRep χ ϱ f x *
            torusLPBlock χ ϱ i
              (torusLPBlockDist χ ϱ ((m : ℤ) + 1) g) x‖ ≤ B := fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      have hm1 : 1 ≤ m := by omega
      have hsplit : torusLPBlock χ ϱ i (torusParaShell χ ϱ m f g) x -
          torusContinuousRep χ ϱ f x *
            torusLPBlock χ ϱ i (torusLPBlockDist χ ϱ ((m : ℤ) + 1) g) x =
          (torusLPBlock χ ϱ i (torusParaShell χ ϱ m f g) x -
            torusLPPartialSum χ ϱ (m + 1) f x *
              torusLPBlock χ ϱ i (torusLPBlockDist χ ϱ ((m : ℤ) + 1) g) x) +
          (torusLPPartialSum χ ϱ (m + 1) f x - torusContinuousRep χ ϱ f x) *
            torusLPBlock χ ϱ i (torusLPBlockDist χ ϱ ((m : ℤ) + 1) g) x := by ring
      rw [hsplit]
      have hdiff_b : |(i : ℝ) - (((m : ℤ) + 1 : ℤ) : ℝ)| ≤ 5 := by
        have h1 : (i : ℝ) - 3 ≤ (m : ℝ) := by
          exact_mod_cast (show i - 3 ≤ (m : ℤ) by omega)
        have h2 : (m : ℝ) ≤ (i : ℝ) + 4 := by
          exact_mod_cast (show (m : ℤ) ≤ i + 4 by omega)
        rw [abs_le]; push_cast; constructor <;> linarith
      have h2β : (2 : ℝ) ^ (-(((m : ℤ) + 1 : ℤ) : ℝ) * β) ≤
          (2 : ℝ) ^ (5 * |β|) * (2 : ℝ) ^ (-(i : ℝ) * β) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have h1 : ((i : ℝ) - (((m : ℤ) + 1 : ℤ) : ℝ)) * β ≤
            |(i : ℝ) - (((m : ℤ) + 1 : ℤ) : ℝ)| * |β| :=
          (le_abs_self _).trans_eq (abs_mul _ _)
        have h2 := mul_le_mul_of_nonneg_right hdiff_b (abs_nonneg β)
        linarith
      have hcomm : ‖torusLPBlock χ ϱ i (torusParaShell χ ϱ m f g) x -
          torusLPPartialSum χ ϱ (m + 1) f x *
            torusLPBlock χ ϱ i (torusLPBlockDist χ ϱ ((m : ℤ) + 1) g) x‖ ≤
          Iρ * Ch * (2 : ℝ) ^ (5 * |β|) * (2 : ℝ) ^ (-(i : ℝ) * (α + β)) *
            torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g := by
        let SF := torusFreqCube 2 ((m : ℤ) - 1)
        let SG := torusFreqCube 2 ((m : ℤ) + 1)
        let cF : (Fin 2 → ℤ) → ℂ := fun k₁ ↦
          (∑ l ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) - 1),
            (lpSymbol χ ϱ l (torusFreqVec k₁) : ℂ)) * f.val k₁
        let cG : (Fin 2 → ℤ) → ℂ := fun k₂ ↦
          (lpSymbol χ ϱ ((m : ℤ) + 1) (torusFreqVec k₂) : ℂ) * g.val k₂
        have hsub_cube :
            ∀ l ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) - 1), torusFreqCube 2 l ⊆ SF := by
          intro l hl k₁ hk₁
          rw [Finset.mem_Icc] at hl
          dsimp only [SF]
          rw [mem_torusFreqCube_iff] at hk₁ ⊢
          intro d; have := hk₁ d
          have hpow : (2 : ℤ) ^ l.toNat ≤ (2 : ℤ) ^ ((m : ℤ) - 1).toNat :=
            Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) (by omega))
          omega
        have hF_eq : ∀ y, ∑ k₁ ∈ SF, cF k₁ * UnitAddTorus.mFourier k₁ y =
            torusLPPartialSum χ ϱ (m + 1) f y := fun y ↦ by
          rw [torusLPPartialSum_apply]
          have hbij : ∑ n ∈ Finset.range (m + 1), torusLPBlock χ ϱ ((n : ℤ) - 1) f y =
              ∑ l ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) - 1), torusLPBlock χ ϱ l f y := by
            refine Finset.sum_bij (fun n _ ↦ (n : ℤ) - 1) ?_ ?_ ?_ ?_
            · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
            · intro a₁ _ a₂ _ h; omega
            · intro l hl; rw [Finset.mem_Icc] at hl
              refine ⟨(l + 1).toNat, Finset.mem_range.mpr (by omega), by omega⟩
            · intro _ _; rfl
          rw [hbij]
          have hblk : ∀ l ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) - 1),
              torusLPBlock χ ϱ l f y = ∑ k₁ ∈ SF,
                (lpSymbol χ ϱ l (torusFreqVec k₁) : ℂ) * f.val k₁ *
                  UnitAddTorus.mFourier k₁ y := fun l hl ↦ by
            rw [torusLPBlock_def]
            refine Finset.sum_subset (hsub_cube l hl) fun k₁ _ hnot ↦ ?_
            simp [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP l hnot]
          rw [Finset.sum_congr rfl hblk, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          dsimp only [cF]; rw [Finset.sum_mul, Finset.sum_mul]
        have hG_eq : ∀ y, ∑ k₂ ∈ SG, cG k₂ * UnitAddTorus.mFourier k₂ y =
            torusLPBlock χ ϱ ((m : ℤ) + 1) g y := fun y ↦ by
          rw [torusLPBlock_def]
        have hLHS1 : torusLPBlock χ ϱ i (torusParaShell χ ϱ m f g) x =
            ∑ k₁ ∈ SF, ∑ k₂ ∈ SG,
              (ϱ (((2 : ℝ) ^ (-i)) • torusFreqVec (k₁ + k₂)) : ℂ) * (cF k₁ * cG k₂) *
                UnitAddTorus.mFourier (k₁ + k₂) x := by
          have hshell_eq : ∀ k : Fin 2 → ℤ, (torusParaShell χ ϱ m f g).val k =
              ∑ k₁ ∈ SF, cF k₁ * cG (k - k₁) := fun k ↦ by
            rw [torusParaShell_val hLP]
            have hcube : ∀ l ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) - 1),
                torusBlockMulHat χ ϱ l ((m : ℤ) + 1) f g k =
                ∑ k₁ ∈ SF, (lpSymbol χ ϱ l (torusFreqVec k₁) : ℂ) * f.val k₁ *
                  cG (k - k₁) := fun l hl ↦ by
              rw [torusBlockMulHat_def]
              refine Finset.sum_subset_zero_on_sdiff (hsub_cube l hl) (fun k₁ hk₁ ↦ ?_)
                (fun k₁ _ ↦ by dsimp only [cG]; ring)
              rw [Finset.mem_sdiff] at hk₁
              simp [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP l hk₁.2]
            rw [Finset.sum_congr rfl hcube, Finset.sum_comm]
            refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
            dsimp only [cF]
            rw [Finset.sum_mul, Finset.sum_mul]
          rw [torusLPBlock_def]
          simp_rw [hshell_eq, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
          refine Finset.sum_bij_ne_zero (fun k _ _ ↦ k - k₁) ?_ ?_ ?_ ?_
          · intro k _ hne
            by_contra hnot
            exact hne (by
              dsimp only [cG]
              simp [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP _ hnot])
          · intro a₁ _ _ a₂ _ _ h; exact sub_left_inj.mp h
          · intro k₂ hk₂ hne
            have hsym_ne : lpSymbol χ ϱ i (torusFreqVec (k₁ + k₂)) ≠ 0 := by
              intro hz; apply hne
              rw [lpSymbol_of_nonneg χ ϱ (by omega : 0 ≤ i)] at hz
              rw [hz, Complex.ofReal_zero, zero_mul, zero_mul]
            have hmem : k₁ + k₂ ∈ torusFreqCube 2 i := by
              by_contra hnot
              exact hsym_ne (lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP i hnot)
            refine ⟨k₁ + k₂, hmem, ?_, add_sub_cancel_left k₁ k₂⟩
            rw [add_sub_cancel_left, lpSymbol_of_nonneg χ ϱ (by omega : 0 ≤ i)]
            exact hne
          · intro k _ _
            have hk_eq : k₁ + (k - k₁) = k := add_sub_cancel k₁ k
            rw [lpSymbol_of_nonneg χ ϱ (by omega : 0 ≤ i), hk_eq]
        have hLHS2 : torusLPBlock χ ϱ i (torusLPBlockDist χ ϱ ((m : ℤ) + 1) g) x =
            ∑ k₂ ∈ SG, (ϱ (((2 : ℝ) ^ (-i)) • torusFreqVec k₂) : ℂ) * cG k₂ *
              UnitAddTorus.mFourier k₂ x := by
          rw [torusLPBlock_def]
          refine (Finset.sum_subset_zero_on_sdiff (Finset.subset_union_left (s₂ := SG)) ?_
            (fun _ _ ↦ rfl)).trans ?_
          · intro k₂ hk₂
            rw [Finset.mem_sdiff] at hk₂
            simp [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP i hk₂.2]
          · symm
            refine Finset.sum_subset_zero_on_sdiff
              (Finset.subset_union_right (s₁ := torusFreqCube 2 i)) ?_ (fun k₂ _ ↦ ?_)
            · intro k₂ hk₂
              rw [Finset.mem_sdiff] at hk₂
              rw [torusLPBlockDist_val hLP,
                lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP _ hk₂.2]
              simp
            · rw [torusLPBlockDist_val hLP, lpSymbol_of_nonneg χ ϱ (by omega : 0 ≤ i)]
        rw [hLHS1, ← hF_eq x, hLHS2]
        have hcb := norm_trigPoly_commutator_comp_smul_le
          (f := fun ξ ↦ (ϱ ξ : ℂ)) (Complex.ofRealCLM.contDiff.comp hLP.2.1)
          (hasCompactSupport_ofReal_lpRho hLP) (c := (2 : ℝ) ^ (-i)) (by positivity) hα0.le
          SF SG cF cG (K := Ch * torusBesovNorm χ ϱ α f)
          (M := torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(((m : ℤ) + 1 : ℤ) : ℝ) * β))
          (fun u z ↦ by
            rw [hF_eq, hF_eq]
            have h1 := hHold hLP (m + 1) hf u (-z)
            rw [← sub_eq_add_neg, norm_neg] at h1
            exact h1.trans_eq (by ring))
          (fun y ↦ by rw [hG_eq]; exact hg.norm_torusLPBlock_le (by omega) y) x
        refine hcb.trans ?_
        have hpow_i : ((2 : ℝ) ^ (-i)) ^ α = (2 : ℝ) ^ (-(i : ℝ) * α) := by
          rw [← Real.rpow_intCast (2 : ℝ) (-i), ← Real.rpow_mul two_pos.le]
          congr 1; push_cast; ring
        rw [hpow_i]
        have hmul := mul_le_mul_of_nonneg_left h2β
          (by positivity : 0 ≤ (2 : ℝ) ^ (-(i : ℝ) * α) * Iρ *
            (Ch * torusBesovNorm χ ϱ α f) * torusBesovNorm χ ϱ β g)
        have hpow_comb : (2 : ℝ) ^ (-(i : ℝ) * α) * (2 : ℝ) ^ (-(i : ℝ) * β) =
            (2 : ℝ) ^ (-(i : ℝ) * (α + β)) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        have heq_rhs : (2 : ℝ) ^ (-(i : ℝ) * α) * Iρ * (Ch * torusBesovNorm χ ϱ α f) *
            (torusBesovNorm χ ϱ β g * ((2 : ℝ) ^ (5 * |β|) * (2 : ℝ) ^ (-(i : ℝ) * β))) =
            Iρ * Ch * (2 : ℝ) ^ (5 * |β|) * (2 : ℝ) ^ (-(i : ℝ) * (α + β)) *
              torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g := by
          rw [← hpow_comb]; ring
        dsimp only [Iρ] at hmul heq_rhs ⊢
        linarith
      have hrem : ‖(torusLPPartialSum χ ϱ (m + 1) f x - torusContinuousRep χ ϱ f x) *
          torusLPBlock χ ϱ i (torusLPBlockDist χ ϱ ((m : ℤ) + 1) g) x‖ ≤
          (1 - (2 : ℝ) ^ (-α))⁻¹ * lpKernelConst χ ϱ * (2 : ℝ) ^ (3 * α + 5 * |β|) *
            (2 : ℝ) ^ (-(i : ℝ) * (α + β)) *
            torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g := by
        rw [norm_mul]
        have hrem_f := norm_torusLPPartialSum_sub_rep_le hα0 hf (N := m + 1) (by omega) x
        have hrem_g := norm_torusLPBlock_le_of_finite_freq hLP i hi
          (S := torusFreqCube 2 ((m : ℤ) + 1))
          (fun k hk ↦ by
            rw [torusLPBlockDist_val hLP,
              lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP _ hk]
            simp)
          (M := torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(((m : ℤ) + 1 : ℤ) : ℝ) * β))
          (fun y ↦ by
            have hrew : ∑ k ∈ torusFreqCube 2 ((m : ℤ) + 1),
                (torusLPBlockDist χ ϱ ((m : ℤ) + 1) g).val k *
                  UnitAddTorus.mFourier k y =
                torusLPBlock χ ϱ ((m : ℤ) + 1) g y := by
              rw [torusLPBlock_def]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [torusLPBlockDist_val hLP]
            rw [hrew]; exact hg.norm_torusLPBlock_le (by omega) y) x
        have h2α : ((2 : ℝ) ^ (-α)) ^ ((m + 1) - 1) ≤
            (2 : ℝ) ^ (3 * α) * (2 : ℝ) ^ (-(i : ℝ) * α) := by
          rw [Nat.add_sub_cancel, ← Real.rpow_natCast ((2 : ℝ) ^ (-α)),
            ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have h1 : (i : ℝ) - 3 ≤ (m : ℝ) := by
            exact_mod_cast (show i - 3 ≤ (m : ℤ) by omega)
          nlinarith
        have hprod := mul_le_mul hrem_f hrem_g (norm_nonneg _) (by positivity)
        have h2prod : ((2 : ℝ) ^ (-α)) ^ ((m + 1) - 1) *
            (2 : ℝ) ^ (-(((m : ℤ) + 1 : ℤ) : ℝ) * β) ≤
            (2 : ℝ) ^ (3 * α + 5 * |β|) * (2 : ℝ) ^ (-(i : ℝ) * (α + β)) := by
          refine (mul_le_mul h2α h2β (by positivity) (by positivity)).trans_eq ?_
          rw [Real.rpow_add two_pos (3 * α) (5 * |β|),
            show (2 : ℝ) ^ (-(i : ℝ) * (α + β)) =
              (2 : ℝ) ^ (-(i : ℝ) * α) * (2 : ℝ) ^ (-(i : ℝ) * β) by
              rw [← Real.rpow_add two_pos]; congr 1; ring]
          ring
        have hmul := mul_le_mul_of_nonneg_left h2prod
          (by positivity : 0 ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ * lpKernelConst χ ϱ *
            torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g)
        linarith
      exact (norm_add_le _ _).trans (by dsimp only [B]; linarith)
    calc ‖∑ m ∈ Finset.Icc (i - 3).toNat (i + 4).toNat,
          (torusLPBlock χ ϱ i (torusParaShell χ ϱ m f g) x -
            torusContinuousRep χ ϱ f x *
              torusLPBlock χ ϱ i (torusLPBlockDist χ ϱ ((m : ℤ) + 1) g) x)‖
        ≤ ∑ m ∈ Finset.Icc (i - 3).toNat (i + 4).toNat,
            ‖torusLPBlock χ ϱ i (torusParaShell χ ϱ m f g) x -
              torusContinuousRep χ ϱ f x *
                torusLPBlock χ ϱ i
                  (torusLPBlockDist χ ϱ ((m : ℤ) + 1) g) x‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc (i - 3).toNat (i + 4).toNat, B := Finset.sum_le_sum hterm
      _ = ((Finset.Icc (i - 3).toNat (i + 4).toNat).card : ℝ) * B := by simp
      _ ≤ 8 * B := mul_le_mul_of_nonneg_right hcard (by dsimp only [B]; positivity)
      _ ≤ C * (2 : ℝ) ^ (-(i : ℝ) * (α + β)) *
            torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g := by
          have hleC : C_hi ≤ C := (le_max_right _ _).trans (by dsimp only [C]; linarith)
          have hmul := mul_le_mul_of_nonneg_right hleC
            (by positivity : 0 ≤ (2 : ℝ) ^ (-(i : ℝ) * (α + β)) *
              torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g)
          dsimp only [C_hi, B] at hmul ⊢
          linarith

/-- Spectral support bound for a block product `(Δ_i g)(Δ_{j-1} h)` with `-1 ≤ i ≤ j`. -/
theorem torusBlockMulDist_val_eq_zero_of_norm_gt {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (j : ℕ) {i : ℤ} (hi_lo : -1 ≤ i)
    (hi_hi : i ≤ (j : ℤ)) (g h : TorusDistribution 2) {k : Fin 2 → ℤ}
    (hk : 4 * (2 : ℝ) ^ j < ‖torusFreqVec k‖) :
    (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h).val k = 0 := by
  rw [torusBlockMulDist_val hLP, torusBlockMulHat_def]
  refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
  by_cases h1 : lpSymbol χ ϱ i (torusFreqVec k₁) = 0
  · simp [h1]
  by_cases h2 : lpSymbol χ ϱ ((j : ℤ) - 1) (torusFreqVec (k - k₁)) = 0
  · simp [h2]
  exfalso
  have hk1 : ‖torusFreqVec k₁‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
    rcases eq_or_lt_of_le hi_lo with rfl | higt
    · linarith [norm_mem_tsupport_lpSymbol_neg_one hLP h1,
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
    · have hle := (norm_mem_tsupport_lpSymbol_nonneg hLP (by omega) h1).2
      have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := by
        rw [← zpow_natCast]; exact zpow_le_zpow_right₀ one_le_two hi_hi
      linarith
  have hk2 : ‖torusFreqVec (k - k₁)‖ ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ j := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simpa using norm_mem_tsupport_lpSymbol_neg_one hLP h2
    · have hle := (norm_mem_tsupport_lpSymbol_nonneg hLP (by omega) h2).2
      have hpow : (2 : ℝ) ^ ((j : ℤ) - 1) * 2 = (2 : ℝ) ^ j := by
        rw [← zpow_natCast, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
      linarith
  have htri : ‖torusFreqVec k‖ ≤ ‖torusFreqVec k₁‖ + ‖torusFreqVec (k - k₁)‖ := by
    have : torusFreqVec k = torusFreqVec k₁ + torusFreqVec (k - k₁) := by
      rw [← torusFreqVec_add_two, add_sub_cancel]
    rw [this]; exact norm_add_le _ _
  linarith

/-- High-frequency decoupling for the commutator shell: for `j : ℕ`, `-1 ≤ i ≤ j`,
`f_hi = f - S_{j+6} f`, and `v = (Δ_i g)(Δ_{j-1} h)`, the product `f_hi · v` collapses to the
single paraproduct `v ≺ f_hi` and vanishes at low frequencies and low blocks. -/
private lemma torusProduct_highFreq_blockMul {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α : ℝ} (hα : 0 < α) {f g h : TorusDistribution 2}
    (hf : MemTorusBesovHolder χ ϱ α f) (j : ℕ) {i : ℤ} (hi_lo : -1 ≤ i)
    (hi_hi : i ≤ (j : ℤ)) :
    let f_hi := f - torusLPPartialSumDist χ ϱ (j + 6) f
    let v := torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h
    torusProduct χ ϱ f_hi v = torusParaproduct χ ϱ v f_hi ∧
      (∀ k₀ : ℤ, -1 ≤ k₀ → k₀ < (j : ℤ) - 1 → ∀ x,
        torusLPBlock χ ϱ k₀ (torusProduct χ ϱ f_hi v) x = 0) ∧
      (∀ k : Fin 2 → ℤ, ‖torusFreqVec k‖ < (4 / 3 : ℝ) * (2 : ℝ) ^ j →
        (torusProduct χ ϱ f_hi v).val k = 0) := by
  dsimp only
  set f_hi := f - torusLPPartialSumDist χ ϱ (j + 6) f
  set v := torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h
  have hf_hi : MemTorusBesovHolder χ ϱ α f_hi :=
    (memTorusBesovHolder_sub_torusLPPartialSumDist hLP hf (j + 6)).1
  have hv_sm : IsSmoothTorusDist v := isSmoothTorusDist_torusBlockMulDist hLP i ((j : ℤ) - 1) g h
  have hv1 : MemTorusBesovHolder χ ϱ 1 v := hv_sm.memTorusBesovHolder hLP 1
  have hv_blk_zero :
      ∀ m : ℤ, (j : ℤ) + 3 ≤ m → ∀ y, torusLPBlock χ ϱ m v y = 0 := fun m hm y ↦ by
    rw [torusLPBlock_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hsym : lpSymbol χ ϱ m (torusFreqVec k) = 0
    · simp [hsym]
    have hlo := (norm_mem_tsupport_lpSymbol_nonneg hLP (by omega : 0 ≤ m) hsym).1
    have hpow : (8 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := by
      have : (2 : ℝ) ^ ((j : ℤ) + 3) ≤ (2 : ℝ) ^ m := zpow_le_zpow_right₀ one_le_two hm
      rw [zpow_add₀ (by norm_num), zpow_natCast,
        show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num] at this
      linarith
    rw [torusBlockMulDist_val_eq_zero_of_norm_gt hLP j hi_lo hi_hi g h
      (by linarith [pow_pos (two_pos (α := ℝ)) j])]
    simp
  have hbm_zero_f : ∀ l m : ℤ, l ≤ (j : ℤ) + 3 → ∀ k,
      torusBlockMulHat χ ϱ l m f_hi v k = 0 := fun l m hlhi k ↦ by
    rw [torusBlockMulHat_eq_mFourierCoeff hLP]
    dsimp only [f_hi]
    simp_rw [torusLPBlock_sub_torusLPPartialSumDist_eq_zero hLP (l := l) (N := j + 6) (by omega) f,
      zero_mul]
    simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hbm_zero_v : ∀ l m : ℤ, (j : ℤ) + 3 ≤ m → ∀ k,
      torusBlockMulHat χ ϱ l m f_hi v k = 0 := fun l m hm k ↦ by
    rw [torusBlockMulHat_eq_mFourierCoeff hLP]
    simp_rw [hv_blk_zero m hm, mul_zero]
    simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hpara_zero : torusParaproduct χ ϱ f_hi v = 0 := by
    ext k
    rw [Submodule.coe_zero, Pi.zero_apply, torusParaproduct_val_of_mem hLP hf_hi hv1]
    have hzero : ∀ m : ℕ, ∑ l ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) - 1),
        torusBlockMulHat χ ϱ l ((m : ℤ) + 1) f_hi v k = 0 := fun m ↦
      Finset.sum_eq_zero fun l hl ↦ by
        rw [Finset.mem_Icc] at hl
        by_cases hm : (j : ℤ) + 3 ≤ (m : ℤ) + 1
        · exact hbm_zero_v l ((m : ℤ) + 1) hm k
        · exact hbm_zero_f l ((m : ℤ) + 1) (by omega) k
    simp only [hzero, tsum_zero]
  have hres_zero : torusResonant χ ϱ f_hi v = 0 := by
    have hhas := hasTorusResonantProduct_of_add_pos hLP (by linarith : 0 < α + 1) hf_hi hv1
    ext k
    rw [Submodule.coe_zero, Pi.zero_apply, ← (hhas k).tsum_eq]
    have hzero : ∀ m : ℕ, ∑ l ∈ Finset.Icc (max (-1 : ℤ) ((m : ℤ) - 2)) (m : ℤ),
        torusBlockMulHat χ ϱ l ((m : ℤ) - 1) f_hi v k = 0 := fun m ↦
      Finset.sum_eq_zero fun l hl ↦ by
        rw [Finset.mem_Icc] at hl
        by_cases hm : (j : ℤ) + 3 ≤ (m : ℤ) - 1
        · exact hbm_zero_v l ((m : ℤ) - 1) hm k
        · exact hbm_zero_f l ((m : ℤ) - 1) (by omega) k
    simp only [hzero, tsum_zero]
  have hprod_eq : torusProduct χ ϱ f_hi v = torusParaproduct χ ϱ v f_hi := by
    rw [torusProduct_def, hpara_zero, hres_zero, zero_add, add_zero]
  have hshell_zero :
      ∀ m : ℕ, m ≤ j + 2 → torusParaShell χ ϱ m v f_hi = 0 := fun m hm ↦ by
    ext k
    rw [Submodule.coe_zero, Pi.zero_apply, torusParaShell_val hLP]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    rw [pamBlockMulHat_comm hLP]
    exact hbm_zero_f ((m : ℤ) + 1) l (by omega) k
  refine ⟨hprod_eq, ?_, ?_⟩
  · intro k₀ hk₀ hk₀lt x
    rw [hprod_eq, pamLPBlock_para_eq_sum hLP hv1 hf_hi hk₀ x]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [hshell_zero m (by omega), torusLPBlock_zero]; rfl
  · intro k hk
    rw [hprod_eq, torusParaproduct_val_of_mem hLP hv1 hf_hi]
    have hzero : ∀ m : ℕ, ∑ l ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) - 1),
        torusBlockMulHat χ ϱ l ((m : ℤ) + 1) v f_hi k = 0 := fun m ↦ by
      by_cases hm : m ≤ j + 2
      · have := congr_arg (fun w : TorusDistribution 2 ↦ w.val k) (hshell_zero m hm)
        simpa only [torusParaShell_val hLP, Submodule.coe_zero, Pi.zero_apply] using this
      · refine Finset.sum_eq_zero fun l hl ↦ ?_
        rw [Finset.mem_Icc] at hl
        have hpow : (8 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := by
          have : (2 : ℝ) ^ (j + 3) ≤ (2 : ℝ) ^ m :=
            pow_le_pow_right₀ one_le_two (by omega)
          rw [pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num] at this
          linarith
        exact torusBlockMulHat_para_eq_zero_of_norm_lt hLP hl.1 hl.2 v f_hi (by linarith)
    simp only [hzero, tsum_zero]

/-- **Gubinelli–Imkeller–Perkowski three-term commutator theorem** on $\mathbb{T}^2$:
for $0 < \alpha < 1$, $\beta + \gamma < 0$, and $\alpha + \beta + \gamma > 0$, the commutator
$\mathcal{C}_{\chi,\varrho}(f, g, h)$ converges in $\mathcal{C}^{\alpha+\beta+\gamma}$ and obeys
$\|\mathcal{C}_{\chi,\varrho}(f, g, h)\|_{\mathcal{C}^{\alpha+\beta+\gamma}} \le
C \|f\|_{\mathcal{C}^\alpha} \|g\|_{\mathcal{C}^\beta} \|h\|_{\mathcal{C}^\gamma}$. -/
theorem exists_gip_commutator_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβγ : β + γ < 0) (hαβγ : 0 < α + β + γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g h : TorusDistribution 2},
      MemTorusBesovHolder χ ϱ α f → MemTorusBesovHolder χ ϱ β g →
      MemTorusBesovHolder χ ϱ γ h →
        HasTorusCommutator χ ϱ f g h (torusCommutator χ ϱ f g h) ∧
        MemTorusBesovHolder χ ϱ (α + β + γ) (torusCommutator χ ϱ f g h) ∧
        torusBesovNorm χ ϱ (α + β + γ) (torusCommutator χ ϱ f g h) ≤
          C * torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g *
            torusBesovNorm χ ϱ γ h := by
  obtain ⟨Ccm, hCcm, hComm⟩ := exists_paraproduct_block_comm_const hLP hα0 hα1 β
  obtain ⟨Cpr, hCpr, hPara⟩ := exists_paraproduct_rep_bound_const hLP α
  have hK := lpKernelConst_pos χ ϱ
  have hrα : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα0)
  have h1α : 0 < 1 - (2 : ℝ) ^ (-α) := sub_pos.mpr hrα
  have hrA : (2 : ℝ) ^ (-(α + β + γ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hαβγ)
  have h1A : 0 < 1 - (2 : ℝ) ^ (-(α + β + γ)) := sub_pos.mpr hrA
  have hrB : 1 < (2 : ℝ) ^ (-(β + γ)) :=
    Real.one_lt_rpow one_lt_two (by linarith)
  have h1B : 0 < (2 : ℝ) ^ (-(β + γ)) - 1 := sub_pos.mpr hrB
  let K_tail : ℝ := 1 + 3 * lpKernelConst χ ϱ * (2 : ℝ) ^ |α|
  let CA0 : ℝ := (Ccm * (2 : ℝ) ^ (2 * |α + β|) +
    (1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ (2 * |β|)) * (2 : ℝ) ^ |γ|
  let CB0 : ℝ := Cpr * K_tail * (2 : ℝ) ^ (2 * |β| + |γ|)
  let C_A : ℝ := 3 * lpKernelConst χ ϱ * CA0 * (2 : ℝ) ^ (6 * (α + β + γ)) *
    (1 - (2 : ℝ) ^ (-(α + β + γ)))⁻¹
  let C_B : ℝ := 3 * CB0 * ((2 : ℝ) ^ (-(β + γ)) - 1)⁻¹ * (2 : ℝ) ^ (2 * -(β + γ))
  let C : ℝ := C_A + C_B
  refine ⟨C, by positivity, fun {f g h} hf hg hh ↦ ?_⟩
  have hf0 := torusBesovNorm_nonneg χ ϱ α f
  have hg0 := torusBesovNorm_nonneg χ ϱ β g
  have hh0 := torusBesovNorm_nonneg χ ϱ γ h
  let Nfgh : ℝ :=
    torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ γ h
  have hNfgh0 : 0 ≤ Nfgh := by dsimp only [Nfgh]; positivity
  let A_dist : ℕ → TorusDistribution 2 := fun j ↦
    ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
      (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) (torusParaproduct χ ϱ f g) h -
        torusProduct χ ϱ (torusLPPartialSumDist χ ϱ (j + 6) f)
          (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h))
  let B_dist : ℕ → TorusDistribution 2 := fun j ↦
    ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
      torusProduct χ ϱ (f - torusLPPartialSumDist χ ϱ (j + 6) f)
        (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h)
  have hshell_split : ∀ j : ℕ, torusCommutatorShell χ ϱ j f g h = A_dist j - B_dist j :=
    fun j ↦ by
      rw [torusCommutatorShell_def]
      dsimp only [A_dist, B_dist]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlo_m := (isSmoothTorusDist_torusLPPartialSumDist hLP (j + 6) f).memTorusBesovHolder
        hLP α
      have hhi_m := (memTorusBesovHolder_sub_torusLPPartialSumDist hLP hf (j + 6)).1
      have hv_m := (isSmoothTorusDist_torusBlockMulDist hLP i ((j : ℤ) - 1) g h
        ).memTorusBesovHolder hLP 1
      have hadd := torusProduct_add_left hLP (by linarith : 0 < α + 1) hlo_m hhi_m hv_m
      rw [add_sub_cancel] at hadd
      rw [hadd]; abel
  have hI_card : ∀ j : ℕ,
      ((Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ)).card : ℝ) ≤ 3 := fun j ↦ by
    rw [Int.card_Icc]
    exact_mod_cast (show ((j : ℤ) + 1 - max (-1 : ℤ) ((j : ℤ) - 2)).toNat ≤ 3 by omega)
  have hA_term : ∀ (j : ℕ) (i : ℤ),
      i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ) →
      let a := torusBlockMulDist χ ϱ i ((j : ℤ) - 1) (torusParaproduct χ ϱ f g) h -
        torusProduct χ ϱ (torusLPPartialSumDist χ ϱ (j + 6) f)
          (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h)
      (∀ k : Fin 2 → ℤ, 48 * (2 : ℝ) ^ j < ‖torusFreqVec k‖ → a.val k = 0) ∧
      (∀ k : Fin 2 → ℤ,
        ‖a.val k‖ ≤ CA0 * Nfgh * ((2 : ℝ) ^ (-(α + β + γ))) ^ j) ∧
      (∀ (k₀ : ℤ), -1 ≤ k₀ → ∀ x,
        ‖torusLPBlock χ ϱ k₀ a x‖ ≤
          lpKernelConst χ ϱ * CA0 * Nfgh *
            ((2 : ℝ) ^ (-(α + β + γ))) ^ j) := fun j i hi ↦ by
    dsimp only
    set a := torusBlockMulDist χ ϱ i ((j : ℤ) - 1) (torusParaproduct χ ϱ f g) h -
      torusProduct χ ϱ (torusLPPartialSumDist χ ϱ (j + 6) f)
        (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h)
    rw [Finset.mem_Icc] at hi
    have hi_lo : -1 ≤ i := (le_max_left _ _).trans hi.1
    have hi_lo2 : (j : ℤ) - 2 ≤ i := (le_max_right _ _).trans hi.1
    let u₁ := torusLPPartialSumDist χ ϱ (j + 6) f
    let v := torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h
    let S₁ : Finset (Fin 2 → ℤ) :=
      (Finset.range (j + 6)).biUnion fun m ↦ torusFreqCube 2 ((m : ℤ) - 1)
    let S₂ : Finset (Fin 2 → ℤ) :=
      (torusFreqCube 2 i).biUnion fun k₁ ↦
        (torusFreqCube 2 ((j : ℤ) - 1)).image fun k₂ ↦ k₁ + k₂
    have hu₁_supp : ∀ k ∉ S₁, u₁.val k = 0 := fun k hk ↦ by
      rw [torusLPPartialSumDist_val hLP]
      have hz : ∑ m ∈ Finset.range (j + 6),
          (lpSymbol χ ϱ ((m : ℤ) - 1) (torusFreqVec k) : ℂ) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          have hnot : k ∉ torusFreqCube 2 ((m : ℤ) - 1) := fun hmem ↦ hk <|
            Finset.mem_biUnion.mpr ⟨m, hm, hmem⟩
          simp [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP _ hnot]
      rw [hz, zero_mul]
    have hv_supp_fin : ∀ k ∉ S₂, v.val k = 0 := fun k hk ↦ by
      rw [torusBlockMulDist_val hLP, torusBlockMulHat_def]
      refine Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
      have hnot : k - k₁ ∉ torusFreqCube 2 ((j : ℤ) - 1) := fun hmem ↦ hk <|
        Finset.mem_biUnion.mpr ⟨k₁, hk₁,
          Finset.mem_image.mpr ⟨k - k₁, hmem, add_sub_cancel k₁ k⟩⟩
      simp [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP _ hnot]
    have hlo_sm := isSmoothTorusDist_torusLPPartialSumDist hLP (j + 6) f
    have hv_sm := isSmoothTorusDist_torusBlockMulDist hLP i ((j : ℤ) - 1) g h
    have hprod_rep := torusProduct_eq_ofFun_rep hLP one_pos one_pos
      (hlo_sm.memTorusBesovHolder hLP 1) (hv_sm.memTorusBesovHolder hLP 1)
    let F : UnitAddTorus (Fin 2) → ℂ := fun x ↦
      (torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) x -
        torusLPPartialSum χ ϱ (j + 6) f x * torusLPBlock χ ϱ i g x) *
      torusLPBlock χ ϱ ((j : ℤ) - 1) h x
    have ha_eq : a = TorusDistribution.ofFun F := by
      ext k
      dsimp only [a]
      rw [Submodule.coe_sub, Pi.sub_apply, hprod_rep, torusBlockMulDist_val hLP,
        torusBlockMulHat_eq_mFourierCoeff hLP, TorusDistribution.ofFun_val,
        TorusDistribution.ofFun_val]
      simp_rw [torusContinuousRep_torusLPPartialSumDist hLP,
        torusContRep_torusBlockMulDist hLP]
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← integral_sub]
      · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [F]; simp only [smul_eq_mul]; ring
      · exact ((UnitAddTorus.mFourier (-k)).continuous.smul
          ((continuous_torusLPBlock χ ϱ _ _).mul (continuous_torusLPBlock χ ϱ _ _))
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact ((UnitAddTorus.mFourier (-k)).continuous.smul
          ((continuous_torusLPPartialSum χ ϱ _ _).mul
            ((continuous_torusLPBlock χ ϱ _ _).mul (continuous_torusLPBlock χ ϱ _ _)))
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hF_bd :
        ∀ x, ‖F x‖ ≤ CA0 * Nfgh * ((2 : ℝ) ^ (-(α + β + γ))) ^ j := fun x ↦ by
      dsimp only [F]
      rw [norm_mul]
      have hsplit : torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) x -
          torusLPPartialSum χ ϱ (j + 6) f x * torusLPBlock χ ϱ i g x =
          (torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) x -
            torusContinuousRep χ ϱ f x * torusLPBlock χ ϱ i g x) +
          (torusContinuousRep χ ϱ f x - torusLPPartialSum χ ϱ (j + 6) f x) *
            torusLPBlock χ ϱ i g x := by ring
      have hc1 := hComm hf hg hi_lo x
      have hc2 : ‖(torusContinuousRep χ ϱ f x - torusLPPartialSum χ ϱ (j + 6) f x) *
          torusLPBlock χ ϱ i g x‖ ≤
          (1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ (-(j : ℝ) * α) *
            (2 : ℝ) ^ (-(i : ℝ) * β) *
            torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g := by
        rw [norm_mul, norm_sub_rev]
        have hfrem := norm_torusLPPartialSum_sub_rep_le hα0 hf (N := j + 6) (by omega) x
        have hpow_le : ((2 : ℝ) ^ (-α)) ^ ((j + 6) - 1) ≤ (2 : ℝ) ^ (-(j : ℝ) * α) := by
          have h1 : ((2 : ℝ) ^ (-α)) ^ ((j + 6) - 1) ≤ ((2 : ℝ) ^ (-α)) ^ j :=
            pow_le_pow_of_le_one (by positivity) hrα.le (by omega)
          refine h1.trans_eq ?_
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)), ← Real.rpow_mul two_pos.le]
          congr 1; ring
        have hfrem' : ‖torusLPPartialSum χ ϱ (j + 6) f x - torusContinuousRep χ ϱ f x‖ ≤
            (1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ (-(j : ℝ) * α) *
              torusBesovNorm χ ϱ α f :=
          hfrem.trans <| mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr h1α.le)) hf0
        exact (mul_le_mul hfrem' (hg.norm_torusLPBlock_le hi_lo x) (norm_nonneg _)
          (by positivity)).trans_eq (by ring)
      have hji : |(j : ℝ) - (i : ℝ)| ≤ 2 := by
        have h1 : (j : ℝ) - 2 ≤ (i : ℝ) := by exact_mod_cast hi_lo2
        have h2 : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hi.2
        rw [abs_le]; constructor <;> linarith
      have h2ab : (2 : ℝ) ^ (-(i : ℝ) * (α + β)) ≤
          (2 : ℝ) ^ (2 * |α + β|) * (2 : ℝ) ^ (-(j : ℝ) * (α + β)) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have h1 : ((j : ℝ) - (i : ℝ)) * (α + β) ≤ |(j : ℝ) - (i : ℝ)| * |α + β| :=
          (le_abs_self _).trans_eq (abs_mul _ _)
        have h2 := mul_le_mul_of_nonneg_right hji (abs_nonneg (α + β))
        linarith
      have h2b : (2 : ℝ) ^ (-(i : ℝ) * β) ≤
          (2 : ℝ) ^ (2 * |β|) * (2 : ℝ) ^ (-(j : ℝ) * β) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have h1 : ((j : ℝ) - (i : ℝ)) * β ≤ |(j : ℝ) - (i : ℝ)| * |β| :=
          (le_abs_self _).trans_eq (abs_mul _ _)
        have h2 := mul_le_mul_of_nonneg_right hji (abs_nonneg β)
        linarith
      have h2g : (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℤ) : ℝ) * γ) ≤
          (2 : ℝ) ^ |γ| * (2 : ℝ) ^ (-(j : ℝ) * γ) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have := le_abs_self γ; push_cast; linarith
      have hleft : ‖torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) x -
          torusLPPartialSum χ ϱ (j + 6) f x * torusLPBlock χ ϱ i g x‖ ≤
          (Ccm * (2 : ℝ) ^ (2 * |α + β|) +
            (1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ (2 * |β|)) *
            (2 : ℝ) ^ (-(j : ℝ) * (α + β)) *
            torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g := by
        rw [hsplit]
        have hc1' : ‖torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) x -
            torusContinuousRep χ ϱ f x * torusLPBlock χ ϱ i g x‖ ≤
            Ccm * (2 : ℝ) ^ (2 * |α + β|) * (2 : ℝ) ^ (-(j : ℝ) * (α + β)) *
              torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g :=
          hc1.trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2ab hCcm.le) hf0) hg0).trans_eq (by ring)
        have hc2' : ‖(torusContinuousRep χ ϱ f x - torusLPPartialSum χ ϱ (j + 6) f x) *
            torusLPBlock χ ϱ i g x‖ ≤
            (1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ (2 * |β|) *
              (2 : ℝ) ^ (-(j : ℝ) * (α + β)) *
              torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g := by
          refine hc2.trans ?_
          have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2b
              (by positivity : 0 ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ *
                (2 : ℝ) ^ (-(j : ℝ) * α))) hf0) hg0
          refine hmul.trans_eq ?_
          rw [show (2 : ℝ) ^ (-(j : ℝ) * (α + β)) =
            (2 : ℝ) ^ (-(j : ℝ) * α) * (2 : ℝ) ^ (-(j : ℝ) * β) by
              rw [← Real.rpow_add two_pos]; congr 1; ring]
          ring
        exact (norm_add_le _ _).trans (by linarith)
      have hh_bd : ‖torusLPBlock χ ϱ ((j : ℤ) - 1) h x‖ ≤
          torusBesovNorm χ ϱ γ h * ((2 : ℝ) ^ |γ| * (2 : ℝ) ^ (-(j : ℝ) * γ)) :=
        (hh.norm_torusLPBlock_le (by omega) x).trans (mul_le_mul_of_nonneg_left h2g hh0)
      refine (mul_le_mul hleft hh_bd (norm_nonneg _) (by positivity)).trans_eq ?_
      have hcomb : (2 : ℝ) ^ (-(j : ℝ) * (α + β)) * (2 : ℝ) ^ (-(j : ℝ) * γ) =
          ((2 : ℝ) ^ (-(α + β + γ))) ^ j := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_natCast ((2 : ℝ) ^ (-(α + β + γ))),
          ← Real.rpow_mul two_pos.le]
        congr 1; ring
      dsimp only [CA0, Nfgh]
      rw [← hcomb]; ring
    have ha_supp :
        ∀ k : Fin 2 → ℤ, 48 * (2 : ℝ) ^ j < ‖torusFreqVec k‖ → a.val k = 0 :=
      fun k hk ↦ by
        dsimp only [a]
        rw [Submodule.coe_sub, Pi.sub_apply]
        have h1 := torusBlockMulDist_val_eq_zero_of_norm_gt hLP j hi_lo hi.2
          (torusParaproduct χ ϱ f g) h (by linarith [pow_pos (two_pos (α := ℝ)) j])
        have h2 : (torusProduct χ ϱ u₁ v).val k = 0 := by
          rw [torusProduct_val_of_finite_freq hLP S₁ S₂ hu₁_supp hv_supp_fin]
          refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
          by_cases hu0 : u₁.val k₁ = 0
          · simp [hu0]
          by_cases hv0 : v.val (k - k₁) = 0
          · simp [hv0]
          exfalso
          have hk₁_le : ‖torusFreqVec k₁‖ ≤ (128 / 3 : ℝ) * (2 : ℝ) ^ j := by
            rw [torusLPPartialSumDist_val hLP] at hu0
            have hsum_ne : ∑ m ∈ Finset.range (j + 6),
                (lpSymbol χ ϱ ((m : ℤ) - 1) (torusFreqVec k₁) : ℂ) ≠ 0 :=
              left_ne_zero_of_mul hu0
            obtain ⟨m, hm, hsym⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
            rw [Finset.mem_range] at hm
            have hsym' : lpSymbol χ ϱ ((m : ℤ) - 1) (torusFreqVec k₁) ≠ 0 := by
              intro hz; exact hsym (by simp [hz])
            rcases Nat.eq_zero_or_pos m with rfl | hmpos
            · linarith [norm_mem_tsupport_lpSymbol_neg_one hLP hsym',
                one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
            · have hle := (norm_mem_tsupport_lpSymbol_nonneg hLP (by omega) hsym').2
              have hpow : (2 : ℝ) ^ ((m : ℤ) - 1) ≤ (16 : ℝ) * (2 : ℝ) ^ j := by
                have hle' : (2 : ℝ) ^ ((m : ℤ) - 1) ≤ (2 : ℝ) ^ ((j : ℤ) + 4) :=
                  zpow_le_zpow_right₀ one_le_two (by omega)
                rw [zpow_add₀ (by norm_num), zpow_natCast,
                  show (2 : ℝ) ^ (4 : ℤ) = 16 by norm_num] at hle'
                linarith
              linarith
          have hk₂_le : ‖torusFreqVec (k - k₁)‖ ≤ 4 * (2 : ℝ) ^ j := by
            by_contra hgt
            exact hv0 (torusBlockMulDist_val_eq_zero_of_norm_gt hLP j hi_lo hi.2 g h
              (lt_of_not_ge hgt))
          have htri :
              ‖torusFreqVec k‖ ≤ ‖torusFreqVec k₁‖ + ‖torusFreqVec (k - k₁)‖ := by
            have : torusFreqVec k = torusFreqVec k₁ + torusFreqVec (k - k₁) := by
              rw [← torusFreqVec_add_two, add_sub_cancel]
            rw [this]; exact norm_add_le _ _
          linarith [pow_pos (two_pos (α := ℝ)) j]
        change (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) (torusParaproduct χ ϱ f g) h).val k -
          (torusProduct χ ϱ u₁ v).val k = 0
        rw [h1, h2, sub_zero]
    refine ⟨ha_supp, fun k ↦ ?_, fun k₀ hk₀ x ↦ ?_⟩
    · rw [ha_eq, TorusDistribution.ofFun_val,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      refine (norm_integral_le_integral_norm _).trans <|
        (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun y ↦ by
            dsimp only
            rw [smul_eq_mul, norm_mul, norm_mFourier_two, one_mul]; exact hF_bd y)).trans_eq ?_
      rw [MeasureTheory.integral_const]; simp
    · have ha_sm : IsSmoothTorusDist a :=
        isSmoothTorusDist_of_bounded_freq (48 * (2 : ℝ) ^ j) (by positivity) ha_supp
      have hb1_sm := isSmoothTorusDist_torusBlockMulDist hLP i ((j : ℤ) - 1)
        (torusParaproduct χ ϱ f g) h
      have hc1_sm : IsSmoothTorusDist (torusProduct χ ϱ u₁ v) := by
        let S := S₁.biUnion fun k₁ ↦ S₂.image fun k₂ ↦ k₁ + k₂
        refine isSmoothTorusDist_of_finite_freq S fun k hk ↦ ?_
        rw [torusProduct_val_of_finite_freq hLP S₁ S₂ hu₁_supp hv_supp_fin]
        refine Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
        have hnot : k - k₁ ∉ S₂ := fun hmem ↦ hk <| Finset.mem_biUnion.mpr
          ⟨k₁, hk₁, Finset.mem_image.mpr ⟨k - k₁, hmem, add_sub_cancel k₁ k⟩⟩
        simp [hv_supp_fin (k - k₁) hnot]
      have ha_rep : ∀ y, torusContinuousRep χ ϱ a y = F y := fun y ↦ by
        dsimp only [a, F]
        rw [torusContinuousRep_sub one_pos (hb1_sm.memTorusBesovHolder hLP 1)
          (hc1_sm.memTorusBesovHolder hLP 1) y,
          torusContRep_torusBlockMulDist hLP,
          torusContinuousRep_torusProduct_of_finite_freq hLP S₁ S₂ hu₁_supp hv_supp_fin y,
          torusContinuousRep_torusLPPartialSumDist hLP,
          torusContRep_torusBlockMulDist hLP]
        ring
      exact (norm_torusLPBlock_le_of_rep_bound hLP one_pos (ha_sm.memTorusBesovHolder hLP 1)
        (fun y ↦ by rw [ha_rep y]; exact hF_bd y) hk₀ x).trans_eq (by ring)
  have hB_term : ∀ (j : ℕ) (i : ℤ),
      i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ) →
      let b := torusProduct χ ϱ (f - torusLPPartialSumDist χ ϱ (j + 6) f)
        (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h)
      (∀ k : Fin 2 → ℤ,
        ‖torusFreqVec k‖ < (4 / 3 : ℝ) * (2 : ℝ) ^ j → b.val k = 0) ∧
      (∀ k : Fin 2 → ℤ, ‖b.val k‖ ≤
        ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹) * CB0 * Nfgh *
          ((2 : ℝ) ^ (-(β + γ))) ^ j) ∧
      (∀ (k₀ : ℤ), -1 ≤ k₀ → k₀ < (j : ℤ) - 1 →
        ∀ x, torusLPBlock χ ϱ k₀ b x = 0) ∧
      (∀ (k₀ : ℤ), -1 ≤ k₀ → ∀ x,
        ‖torusLPBlock χ ϱ k₀ b x‖ ≤
          CB0 * Nfgh * (2 : ℝ) ^ (-(k₀ : ℝ) * α) * ((2 : ℝ) ^ (-(β + γ))) ^ j) :=
    fun j i hi ↦ by
      dsimp only
      set b := torusProduct χ ϱ (f - torusLPPartialSumDist χ ϱ (j + 6) f)
        (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h)
      rw [Finset.mem_Icc] at hi
      have hi_lo : -1 ≤ i := (le_max_left _ _).trans hi.1
      have hi_lo2 : (j : ℤ) - 2 ≤ i := (le_max_right _ _).trans hi.1
      have hdec := torusProduct_highFreq_blockMul hLP hα0 (g := g) (h := h) hf j hi_lo hi.2
      have hf_tail := memTorusBesovHolder_sub_torusLPPartialSumDist hLP hf (j + 6)
      have hv1 := (isSmoothTorusDist_torusBlockMulDist hLP i ((j : ℤ) - 1) g h
        ).memTorusBesovHolder hLP 1
      have hji : |(j : ℝ) - (i : ℝ)| ≤ 2 := by
        have h1 : (j : ℝ) - 2 ≤ (i : ℝ) := by exact_mod_cast hi_lo2
        have h2 : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hi.2
        rw [abs_le]; constructor <;> linarith
      have h2b : (2 : ℝ) ^ (-(i : ℝ) * β) ≤
          (2 : ℝ) ^ (2 * |β|) * (2 : ℝ) ^ (-(j : ℝ) * β) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have h1 : ((j : ℝ) - (i : ℝ)) * β ≤ |(j : ℝ) - (i : ℝ)| * |β| :=
          (le_abs_self _).trans_eq (abs_mul _ _)
        have h2 := mul_le_mul_of_nonneg_right hji (abs_nonneg β)
        linarith
      have h2g : (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℤ) : ℝ) * γ) ≤
          (2 : ℝ) ^ |γ| * (2 : ℝ) ^ (-(j : ℝ) * γ) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have := le_abs_self γ; push_cast; linarith
      let Mv : ℝ := (2 : ℝ) ^ (2 * |β| + |γ|) * torusBesovNorm χ ϱ β g *
        torusBesovNorm χ ϱ γ h * ((2 : ℝ) ^ (-(β + γ))) ^ j
      have hv_rep : ∀ y,
          ‖torusContinuousRep χ ϱ (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h) y‖ ≤ Mv :=
        fun y ↦ by
          rw [torusContRep_torusBlockMulDist hLP, norm_mul]
          have hg_bd := (hg.norm_torusLPBlock_le hi_lo y).trans
            (mul_le_mul_of_nonneg_left h2b hg0)
          have hh_bd := (hh.norm_torusLPBlock_le (by omega) y).trans
            (mul_le_mul_of_nonneg_left h2g hh0)
          refine (mul_le_mul hg_bd hh_bd (norm_nonneg _) (by positivity)).trans_eq ?_
          have hpow1 : (2 : ℝ) ^ (2 * |β| + |γ|) = (2 : ℝ) ^ (2 * |β|) * (2 : ℝ) ^ |γ| :=
            Real.rpow_add two_pos _ _
          have hpow2 : (2 : ℝ) ^ (-(j : ℝ) * β) * (2 : ℝ) ^ (-(j : ℝ) * γ) =
              ((2 : ℝ) ^ (-(β + γ))) ^ j := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_natCast ((2 : ℝ) ^ (-(β + γ))),
              ← Real.rpow_mul two_pos.le]
            congr 1; ring
          dsimp only [Mv]
          rw [hpow1, ← hpow2]; ring
      have hb_para := hPara one_pos hv1 hf_tail.1 hv_rep
      have hb_mem : MemTorusBesovHolder χ ϱ α b := by
        dsimp only [b]; rw [hdec.1]; exact hb_para.1
      have hb_norm : torusBesovNorm χ ϱ α b ≤ CB0 * Nfgh * ((2 : ℝ) ^ (-(β + γ))) ^ j := by
        dsimp only [b]; rw [hdec.1]
        have h1 := hb_para.2
        have h2 := mul_le_mul_of_nonneg_left hf_tail.2
          (by positivity : 0 ≤ Cpr * Mv)
        refine (h1.trans h2).trans_eq ?_
        dsimp only [CB0, K_tail, Mv, Nfgh]; ring
      refine ⟨hdec.2.2, fun k ↦ ?_, hdec.2.1, fun k₀ hk₀ x ↦ ?_⟩
      · have hrep := (hb_mem.hasTorusContinuousRep hLP hα0).2
        have hval : b.val k = UnitAddTorus.mFourierCoeff (torusContinuousRep χ ϱ b) k := by
          rw [← TorusDistribution.ofFun_val, ← hrep]
        rw [hval, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
        have hbd : ∀ y, ‖torusContinuousRep χ ϱ b y‖ ≤
            ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹) * CB0 * Nfgh *
              ((2 : ℝ) ^ (-(β + γ))) ^ j := fun y ↦
          (norm_torusContinuousRep_le hα0 hb_mem y).trans
            ((mul_le_mul_of_nonneg_left hb_norm (by positivity)).trans_eq (by ring))
        refine (norm_integral_le_integral_norm _).trans <|
          (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun y ↦ by
              dsimp only
              rw [smul_eq_mul, norm_mul, norm_mFourier_two, one_mul]; exact hbd y)).trans_eq ?_
        rw [MeasureTheory.integral_const]; simp
      · exact (hb_mem.norm_torusLPBlock_le hk₀ x).trans <|
          (mul_le_mul_of_nonneg_right hb_norm (by positivity)).trans_eq (by ring)
  -- Aggregated bounds on `A_dist j` and `B_dist j`
  have hA_val_bd : ∀ j k, ‖(A_dist j).val k‖ ≤
      3 * CA0 * Nfgh * ((2 : ℝ) ^ (-(α + β + γ))) ^ j := fun j k ↦ by
    dsimp only [A_dist]
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ), _
        ≤ ∑ _i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
            CA0 * Nfgh * ((2 : ℝ) ^ (-(α + β + γ))) ^ j :=
          Finset.sum_le_sum fun i hi ↦ (hA_term j i hi).2.1 k
      _ = ((Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ)).card : ℝ) *
            (CA0 * Nfgh * ((2 : ℝ) ^ (-(α + β + γ))) ^ j) := by simp
      _ ≤ 3 * (CA0 * Nfgh * ((2 : ℝ) ^ (-(α + β + γ))) ^ j) :=
          mul_le_mul_of_nonneg_right (hI_card j) (by positivity)
      _ = 3 * CA0 * Nfgh * ((2 : ℝ) ^ (-(α + β + γ))) ^ j := by ring
  have hA_blk_bd : ∀ (j : ℕ) (k₀ : ℤ), -1 ≤ k₀ → ∀ x,
      ‖torusLPBlock χ ϱ k₀ (A_dist j) x‖ ≤
        3 * lpKernelConst χ ϱ * CA0 * Nfgh * ((2 : ℝ) ^ (-(α + β + γ))) ^ j :=
    fun j k₀ hk₀ x ↦ by
      have hlin : torusLPBlock χ ϱ k₀ (A_dist j) x =
          ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
            torusLPBlock χ ϱ k₀
              (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) (torusParaproduct χ ϱ f g) h -
                torusProduct χ ϱ (torusLPPartialSumDist χ ϱ (j + 6) f)
                  (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h)) x := by
        dsimp only [A_dist]
        rw [torusLPBlock_def]
        simp_rw [Submodule.coe_sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [torusLPBlock_def]
      rw [hlin]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ), _
          ≤ ∑ _i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
              lpKernelConst χ ϱ * CA0 * Nfgh * ((2 : ℝ) ^ (-(α + β + γ))) ^ j :=
            Finset.sum_le_sum fun i hi ↦ (hA_term j i hi).2.2 k₀ hk₀ x
        _ = ((Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ)).card : ℝ) *
              (lpKernelConst χ ϱ * CA0 * Nfgh * ((2 : ℝ) ^ (-(α + β + γ))) ^ j) := by simp
        _ ≤ 3 * (lpKernelConst χ ϱ * CA0 * Nfgh * ((2 : ℝ) ^ (-(α + β + γ))) ^ j) :=
            mul_le_mul_of_nonneg_right (hI_card j) (by positivity)
        _ = 3 * lpKernelConst χ ϱ * CA0 * Nfgh * ((2 : ℝ) ^ (-(α + β + γ))) ^ j := by ring
  have hA_blk_zero : ∀ (j : ℕ) (k₀ : ℤ), (j : ℤ) + 7 ≤ k₀ → ∀ x,
      torusLPBlock χ ϱ k₀ (A_dist j) x = 0 := fun j k₀ hk₀ x ↦ by
    rw [torusLPBlock_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hsym : lpSymbol χ ϱ k₀ (torusFreqVec k) = 0
    · simp [hsym]
    have hlo := (norm_mem_tsupport_lpSymbol_nonneg hLP (by omega : 0 ≤ k₀) hsym).1
    have hpow : (128 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k₀ := by
      have : (2 : ℝ) ^ ((j : ℤ) + 7) ≤ (2 : ℝ) ^ k₀ :=
        zpow_le_zpow_right₀ one_le_two hk₀
      rw [zpow_add₀ (by norm_num), zpow_natCast,
        show (2 : ℝ) ^ (7 : ℤ) = 128 by norm_num] at this
      linarith
    have hval : (A_dist j).val k = 0 := by
      dsimp only [A_dist]
      rw [Submodule.coe_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i hi ↦
        (hA_term j i hi).1 k (by linarith [pow_pos (two_pos (α := ℝ)) j])
    rw [hval, mul_zero, zero_mul]
  have hB_val_zero : ∀ (j : ℕ) (k : Fin 2 → ℤ),
      ‖torusFreqVec k‖ < (4 / 3 : ℝ) * (2 : ℝ) ^ j → (B_dist j).val k = 0 :=
    fun j k hk ↦ by
      dsimp only [B_dist]
      rw [Submodule.coe_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i hi ↦ (hB_term j i hi).1 k hk
  have hB_val_bd : ∀ j k, ‖(B_dist j).val k‖ ≤
      3 * ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹) * CB0 * Nfgh *
        ((2 : ℝ) ^ (-(β + γ))) ^ j := fun j k ↦ by
    dsimp only [B_dist]
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ), _
        ≤ ∑ _i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
            ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹) * CB0 * Nfgh *
              ((2 : ℝ) ^ (-(β + γ))) ^ j :=
          Finset.sum_le_sum fun i hi ↦ (hB_term j i hi).2.1 k
      _ = ((Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ)).card : ℝ) *
            (((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹) * CB0 * Nfgh *
              ((2 : ℝ) ^ (-(β + γ))) ^ j) := by simp
      _ ≤ 3 * (((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹) * CB0 * Nfgh *
            ((2 : ℝ) ^ (-(β + γ))) ^ j) :=
          mul_le_mul_of_nonneg_right (hI_card j) (by positivity)
      _ = 3 * ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹) * CB0 * Nfgh *
            ((2 : ℝ) ^ (-(β + γ))) ^ j := by ring
  have hB_blk_zero : ∀ (j : ℕ) (k₀ : ℤ), -1 ≤ k₀ → k₀ < (j : ℤ) - 1 → ∀ x,
      torusLPBlock χ ϱ k₀ (B_dist j) x = 0 := fun j k₀ hk₀ hk₀lt x ↦ by
    have hlin : torusLPBlock χ ϱ k₀ (B_dist j) x =
        ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
          torusLPBlock χ ϱ k₀
            (torusProduct χ ϱ (f - torusLPPartialSumDist χ ϱ (j + 6) f)
              (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h)) x := by
      dsimp only [B_dist]
      rw [torusLPBlock_def]
      simp_rw [Submodule.coe_sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [torusLPBlock_def]
    rw [hlin]
    exact Finset.sum_eq_zero fun i hi ↦ (hB_term j i hi).2.2.1 k₀ hk₀ hk₀lt x
  have hB_blk_bd : ∀ (j : ℕ) (k₀ : ℤ), -1 ≤ k₀ → ∀ x,
      ‖torusLPBlock χ ϱ k₀ (B_dist j) x‖ ≤
        3 * CB0 * Nfgh * (2 : ℝ) ^ (-(k₀ : ℝ) * α) * ((2 : ℝ) ^ (-(β + γ))) ^ j :=
    fun j k₀ hk₀ x ↦ by
      have hlin : torusLPBlock χ ϱ k₀ (B_dist j) x =
          ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
            torusLPBlock χ ϱ k₀
              (torusProduct χ ϱ (f - torusLPPartialSumDist χ ϱ (j + 6) f)
                (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h)) x := by
        dsimp only [B_dist]
        rw [torusLPBlock_def]
        simp_rw [Submodule.coe_sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [torusLPBlock_def]
      rw [hlin]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ), _
          ≤ ∑ _i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
              CB0 * Nfgh * (2 : ℝ) ^ (-(k₀ : ℝ) * α) * ((2 : ℝ) ^ (-(β + γ))) ^ j :=
            Finset.sum_le_sum fun i hi ↦ (hB_term j i hi).2.2.2 k₀ hk₀ x
        _ = ((Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ)).card : ℝ) *
              (CB0 * Nfgh * (2 : ℝ) ^ (-(k₀ : ℝ) * α) *
                ((2 : ℝ) ^ (-(β + γ))) ^ j) := by simp
        _ ≤ 3 * (CB0 * Nfgh * (2 : ℝ) ^ (-(k₀ : ℝ) * α) *
              ((2 : ℝ) ^ (-(β + γ))) ^ j) :=
            mul_le_mul_of_nonneg_right (hI_card j) (by positivity)
        _ = 3 * CB0 * Nfgh * (2 : ℝ) ^ (-(k₀ : ℝ) * α) *
              ((2 : ℝ) ^ (-(β + γ))) ^ j := by ring
  -- Modewise summability and temperateness
  have hsumA_val : ∀ k : Fin 2 → ℤ, Summable (fun j : ℕ ↦ (A_dist j).val k) := fun k ↦
    Summable.of_norm <|
      ((summable_geometric_of_lt_one (by positivity) hrA).mul_left (3 * CA0 * Nfgh)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun j ↦ hA_val_bd j k)
  have hex_B :
      ∀ k : Fin 2 → ℤ, ∃ N : ℕ, ‖torusFreqVec k‖ < (4 / 3 : ℝ) * (2 : ℝ) ^ N :=
    fun k ↦ by
      refine ⟨Nat.ceil ‖torusFreqVec k‖ + 1, ?_⟩
      have h1 : ‖torusFreqVec k‖ ≤ (Nat.ceil ‖torusFreqVec k‖ : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ‖torusFreqVec k‖ + 1 : ℝ) ≤
          (2 : ℝ) ^ (Nat.ceil ‖torusFreqVec k‖ + 1) := by
        have : Nat.ceil ‖torusFreqVec k‖ + 1 ≤ 2 ^ (Nat.ceil ‖torusFreqVec k‖ + 1) :=
          Nat.lt_two_pow_self.le
        exact_mod_cast this
      linarith
  have hsumB_val :
      ∀ k : Fin 2 → ℤ, Summable (fun j : ℕ ↦ (B_dist j).val k) := fun k ↦ by
    obtain ⟨N, hN⟩ := hex_B k
    refine (hasSum_sum_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_).summable
    rw [Finset.mem_range, not_lt] at hj
    have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ one_le_two hj
    exact hB_val_zero j k (by linarith)
  have htemp : IsTemperateFourierSeq
      (fun k : Fin 2 → ℤ ↦ ∑' j : ℕ, (torusCommutatorShell χ ϱ j f g h).val k) := by
    let M : ℕ := Nat.ceil (-(β + γ))
    let C_tA : ℝ := 3 * CA0 * Nfgh * (1 - (2 : ℝ) ^ (-(α + β + γ)))⁻¹
    let C_tB : ℝ := 3 * ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹) * CB0 * Nfgh *
      ((2 : ℝ) ^ (-(β + γ)) - 1)⁻¹ * (2 : ℝ) ^ (-(β + γ))
    refine ⟨M, C_tA + C_tB, by positivity, fun k ↦ ?_⟩
    have hrew : (∑' j : ℕ, (torusCommutatorShell χ ϱ j f g h).val k) =
        (∑' j : ℕ, (A_dist j).val k) - (∑' j : ℕ, (B_dist j).val k) := by
      simp_rw [hshell_split, Submodule.coe_sub, Pi.sub_apply]
      exact (hsumA_val k).tsum_sub (hsumB_val k)
    dsimp only
    rw [hrew]
    have h1 : ‖∑' j : ℕ, (A_dist j).val k‖ ≤ C_tA := by
      have hgeom : HasSum
          (fun j : ℕ ↦ 3 * CA0 * Nfgh * ((2 : ℝ) ^ (-(α + β + γ))) ^ j) C_tA :=
        (hasSum_geometric_of_lt_one (by positivity) hrA).mul_left (3 * CA0 * Nfgh)
      exact (norm_tsum_le_tsum_norm (hsumA_val k).norm).trans <|
        ((hsumA_val k).norm.tsum_le_tsum (fun j ↦ hA_val_bd j k) hgeom.summable).trans_eq
          hgeom.tsum_eq
    have h2 : ‖∑' j : ℕ, (B_dist j).val k‖ ≤ C_tB * (1 + ‖torusFreqVec k‖) ^ M := by
      classical
      let N := Nat.find (hex_B k)
      have hN_spec : ‖torusFreqVec k‖ < (4 / 3 : ℝ) * (2 : ℝ) ^ N := Nat.find_spec (hex_B k)
      have hzero : ∀ j ∉ Finset.range N, (B_dist j).val k = 0 := fun j hj ↦ by
        rw [Finset.mem_range, not_lt] at hj
        have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ one_le_two hj
        exact hB_val_zero j k (by linarith)
      rw [(hasSum_sum_of_ne_finset_zero hzero).tsum_eq]
      cases hN : N with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, norm_zero]; positivity
      | succ m =>
        have hmin : ¬(‖torusFreqVec k‖ < (4 / 3 : ℝ) * (2 : ℝ) ^ m) :=
          Nat.find_min (hex_B k) (by omega)
        have hm_le : (4 / 3 : ℝ) * (2 : ℝ) ^ m ≤ ‖torusFreqVec k‖ := not_lt.mp hmin
        have h2N : (2 : ℝ) ^ (m + 1) ≤ 2 * (1 + ‖torusFreqVec k‖) := by
          rw [pow_succ]; linarith [norm_nonneg (torusFreqVec k)]
        have hr_pow : ((2 : ℝ) ^ (-(β + γ))) ^ (m + 1) ≤
            (2 : ℝ) ^ (-(β + γ)) * (1 + ‖torusFreqVec k‖) ^ M := by
          have h1' : ((2 : ℝ) ^ (-(β + γ))) ^ (m + 1) =
              ((2 : ℝ) ^ (m + 1)) ^ (-(β + γ)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(β + γ))), ← Real.rpow_mul two_pos.le,
              ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul two_pos.le]
            congr 1; ring
          rw [h1']
          have h2' : ((2 : ℝ) ^ (m + 1)) ^ (-(β + γ)) ≤
              (2 * (1 + ‖torusFreqVec k‖)) ^ (-(β + γ)) :=
            Real.rpow_le_rpow (by positivity) h2N (by linarith)
          have h3' : (2 * (1 + ‖torusFreqVec k‖)) ^ (-(β + γ)) =
              (2 : ℝ) ^ (-(β + γ)) * (1 + ‖torusFreqVec k‖) ^ (-(β + γ)) :=
            Real.mul_rpow (by norm_num) (by positivity)
          have h4' :
              (1 + ‖torusFreqVec k‖) ^ (-(β + γ)) ≤ (1 + ‖torusFreqVec k‖) ^ M := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (torusFreqVec k)])
              (Nat.le_ceil _)
          refine (h2'.trans_eq h3').trans (mul_le_mul_of_nonneg_left h4' (by positivity))
        have hgeom : ∑ j ∈ Finset.range (m + 1), ((2 : ℝ) ^ (-(β + γ))) ^ j ≤
            ((2 : ℝ) ^ (-(β + γ))) ^ (m + 1) * ((2 : ℝ) ^ (-(β + γ)) - 1)⁻¹ := by
          rw [geom_sum_eq hrB.ne', div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr h1B.le)
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j ∈ Finset.range (m + 1), ‖(B_dist j).val k‖
            ≤ ∑ j ∈ Finset.range (m + 1),
                3 * ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹) * CB0 * Nfgh *
                  ((2 : ℝ) ^ (-(β + γ))) ^ j :=
              Finset.sum_le_sum fun j _ ↦ hB_val_bd j k
          _ = 3 * ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹) * CB0 * Nfgh *
                ∑ j ∈ Finset.range (m + 1), ((2 : ℝ) ^ (-(β + γ))) ^ j := by
              rw [← Finset.mul_sum]
          _ ≤ 3 * ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹) * CB0 * Nfgh *
                (((2 : ℝ) ^ (-(β + γ))) ^ (m + 1) * ((2 : ℝ) ^ (-(β + γ)) - 1)⁻¹) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ ≤ 3 * ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹) * CB0 * Nfgh *
                (((2 : ℝ) ^ (-(β + γ)) * (1 + ‖torusFreqVec k‖) ^ M) *
                  ((2 : ℝ) ^ (-(β + γ)) - 1)⁻¹) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hr_pow (inv_nonneg.mpr h1B.le)) (by positivity)
          _ = C_tB * (1 + ‖torusFreqVec k‖) ^ M := by dsimp only [C_tB]; ring
    have hpow1 : (1 : ℝ) ≤ (1 + ‖torusFreqVec k‖) ^ M :=
      one_le_pow₀ (by linarith [norm_nonneg (torusFreqVec k)])
    have h1' : ‖∑' j : ℕ, (A_dist j).val k‖ ≤ C_tA * (1 + ‖torusFreqVec k‖) ^ M :=
      h1.trans (by nlinarith [show 0 ≤ C_tA by dsimp only [C_tA]; positivity])
    exact (norm_sub_le _ _).trans (by linarith)
  have hhas : HasTorusCommutator χ ϱ f g h (torusCommutator χ ϱ f g h) := fun k ↦ by
    have hval : (torusCommutator χ ϱ f g h).val k =
        ∑' j : ℕ, (torusCommutatorShell χ ϱ j f g h).val k :=
      congr_fun (torusDistOfFourierSeq_val_of_temperate htemp) k
    rw [hval]
    have hs : Summable (fun j : ℕ ↦ (torusCommutatorShell χ ϱ j f g h).val k) := by
      simp_rw [hshell_split, Submodule.coe_sub, Pi.sub_apply]
      exact (hsumA_val k).sub (hsumB_val k)
    exact hs.hasSum
  -- Blockwise Besov bound on `torusCommutator χ ϱ f g h`
  have hblk_bd : ∀ (k₀ : ℤ), -1 ≤ k₀ → ∀ x : UnitAddTorus (Fin 2),
      ‖torusLPBlock χ ϱ k₀ (torusCommutator χ ϱ f g h) x‖ ≤
        (C * Nfgh) * (2 : ℝ) ^ (-(k₀ : ℝ) * (α + β + γ)) := fun k₀ hk₀ x ↦ by
    have hsumA_blk : Summable (fun j : ℕ ↦ torusLPBlock χ ϱ k₀ (A_dist j) x) :=
      Summable.of_norm <|
        ((summable_geometric_of_lt_one (by positivity) hrA).mul_left
          (3 * lpKernelConst χ ϱ * CA0 * Nfgh)).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) (fun j ↦ hA_blk_bd j k₀ hk₀ x)
    have hsumB_blk : Summable (fun j : ℕ ↦ torusLPBlock χ ϱ k₀ (B_dist j) x) :=
      (hasSum_sum_of_ne_finset_zero (s := Finset.range (k₀ + 2).toNat) fun j hj ↦ by
        rw [Finset.mem_range, not_lt] at hj
        exact hB_blk_zero j k₀ hk₀ (by omega) x).summable
    have hsplit_blk : torusLPBlock χ ϱ k₀ (torusCommutator χ ϱ f g h) x =
        (∑' j : ℕ, torusLPBlock χ ϱ k₀ (A_dist j) x) -
          (∑' j : ℕ, torusLPBlock χ ϱ k₀ (B_dist j) x) := by
      rw [torusLPBlock_def]
      have hterm_eq : ∀ k ∈ torusFreqCube 2 k₀,
          (lpSymbol χ ϱ k₀ (torusFreqVec k) : ℂ) * (torusCommutator χ ϱ f g h).val k *
            UnitAddTorus.mFourier k x =
          (∑' j : ℕ, (lpSymbol χ ϱ k₀ (torusFreqVec k) : ℂ) * (A_dist j).val k *
            UnitAddTorus.mFourier k x) -
          (∑' j : ℕ, (lpSymbol χ ϱ k₀ (torusFreqVec k) : ℂ) * (B_dist j).val k *
            UnitAddTorus.mFourier k x) := fun k _ ↦ by
        have hval : (torusCommutator χ ϱ f g h).val k =
            (∑' j : ℕ, (A_dist j).val k) - (∑' j : ℕ, (B_dist j).val k) := by
          rw [← (hhas k).tsum_eq]
          simp_rw [hshell_split, Submodule.coe_sub, Pi.sub_apply]
          exact (hsumA_val k).tsum_sub (hsumB_val k)
        rw [hval, mul_sub, sub_mul, ← tsum_mul_left, ← tsum_mul_right,
          ← tsum_mul_left, ← tsum_mul_right]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_sub_distrib]
      have hA_swap : (∑ k ∈ torusFreqCube 2 k₀, ∑' j : ℕ,
          (lpSymbol χ ϱ k₀ (torusFreqVec k) : ℂ) * (A_dist j).val k *
            UnitAddTorus.mFourier k x) =
          ∑' j : ℕ, torusLPBlock χ ϱ k₀ (A_dist j) x := by
        have hs : HasSum (fun j : ℕ ↦ ∑ k ∈ torusFreqCube 2 k₀,
            (lpSymbol χ ϱ k₀ (torusFreqVec k) : ℂ) * (A_dist j).val k *
              UnitAddTorus.mFourier k x)
            (∑ k ∈ torusFreqCube 2 k₀, ∑' j : ℕ,
              (lpSymbol χ ϱ k₀ (torusFreqVec k) : ℂ) * (A_dist j).val k *
                UnitAddTorus.mFourier k x) :=
          hasSum_sum fun k _ ↦ (((hsumA_val k).mul_left _).mul_right _).hasSum
        rw [← hs.tsum_eq]
        exact tsum_congr fun j ↦ (torusLPBlock_def _ _ _ _ _).symm
      have hB_swap : (∑ k ∈ torusFreqCube 2 k₀, ∑' j : ℕ,
          (lpSymbol χ ϱ k₀ (torusFreqVec k) : ℂ) * (B_dist j).val k *
            UnitAddTorus.mFourier k x) =
          ∑' j : ℕ, torusLPBlock χ ϱ k₀ (B_dist j) x := by
        have hs : HasSum (fun j : ℕ ↦ ∑ k ∈ torusFreqCube 2 k₀,
            (lpSymbol χ ϱ k₀ (torusFreqVec k) : ℂ) * (B_dist j).val k *
              UnitAddTorus.mFourier k x)
            (∑ k ∈ torusFreqCube 2 k₀, ∑' j : ℕ,
              (lpSymbol χ ϱ k₀ (torusFreqVec k) : ℂ) * (B_dist j).val k *
                UnitAddTorus.mFourier k x) :=
          hasSum_sum fun k _ ↦ (((hsumB_val k).mul_left _).mul_right _).hasSum
        rw [← hs.tsum_eq]
        exact tsum_congr fun j ↦ (torusLPBlock_def _ _ _ _ _).symm
      rw [hA_swap, hB_swap]
    rw [hsplit_blk]
    -- Bound the A-sum (only `j ≥ (k₀ - 6).toNat` survive)
    have hA_sum_bd : ‖∑' j : ℕ, torusLPBlock χ ϱ k₀ (A_dist j) x‖ ≤
        C_A * Nfgh * (2 : ℝ) ^ (-(k₀ : ℝ) * (α + β + γ)) := by
      let j₀ : ℕ := (k₀ - 6).toNat
      have hshift : (∑' j : ℕ, torusLPBlock χ ϱ k₀ (A_dist j) x) =
          ∑' m : ℕ, torusLPBlock χ ϱ k₀ (A_dist (m + j₀)) x := by
        have h := hsumA_blk.sum_add_tsum_nat_add j₀
        have hz : ∑ j ∈ Finset.range j₀, torusLPBlock χ ϱ k₀ (A_dist j) x = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [Finset.mem_range] at hj
            exact hA_blk_zero j k₀ (by omega) x
        rw [hz, zero_add] at h
        exact h.symm
      rw [hshift]
      have hsum_sh : Summable (fun m : ℕ ↦ torusLPBlock χ ϱ k₀ (A_dist (m + j₀)) x) :=
        hsumA_blk.comp_injective (add_left_injective j₀)
      have hgeom : HasSum
          (fun m : ℕ ↦ (3 * lpKernelConst χ ϱ * CA0 * Nfgh *
            ((2 : ℝ) ^ (-(α + β + γ))) ^ j₀) * ((2 : ℝ) ^ (-(α + β + γ))) ^ m)
          ((3 * lpKernelConst χ ϱ * CA0 * Nfgh * ((2 : ℝ) ^ (-(α + β + γ))) ^ j₀) *
            (1 - (2 : ℝ) ^ (-(α + β + γ)))⁻¹) :=
        (hasSum_geometric_of_lt_one (by positivity) hrA).mul_left _
      have h1 : ‖∑' m : ℕ, torusLPBlock χ ϱ k₀ (A_dist (m + j₀)) x‖ ≤
          (3 * lpKernelConst χ ϱ * CA0 * Nfgh * ((2 : ℝ) ^ (-(α + β + γ))) ^ j₀) *
            (1 - (2 : ℝ) ^ (-(α + β + γ)))⁻¹ := by
        refine (norm_tsum_le_tsum_norm hsum_sh.norm).trans ?_
        refine (hsum_sh.norm.tsum_le_tsum (fun m ↦ ?_) hgeom.summable).trans_eq hgeom.tsum_eq
        refine (hA_blk_bd (m + j₀) k₀ hk₀ x).trans_eq ?_
        rw [pow_add]; ring
      have hpow_j₀ : ((2 : ℝ) ^ (-(α + β + γ))) ^ j₀ ≤
          (2 : ℝ) ^ (6 * (α + β + γ)) * (2 : ℝ) ^ (-(k₀ : ℝ) * (α + β + γ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(α + β + γ))), ← Real.rpow_mul two_pos.le,
          ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hj₀ : (k₀ : ℝ) - 6 ≤ (j₀ : ℝ) := by
          dsimp only [j₀]; exact_mod_cast (show k₀ - 6 ≤ ((k₀ - 6).toNat : ℤ) by omega)
        nlinarith
      refine h1.trans ?_
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_j₀
          (by positivity : 0 ≤ 3 * lpKernelConst χ ϱ * CA0 * Nfgh))
        (inv_nonneg.mpr h1A.le)
      refine hmul.trans_eq ?_
      dsimp only [C_A]; ring
    -- Bound the B-sum (only `j < (k₀ + 2).toNat` survive)
    have hB_sum_bd : ‖∑' j : ℕ, torusLPBlock χ ϱ k₀ (B_dist j) x‖ ≤
        C_B * Nfgh * (2 : ℝ) ^ (-(k₀ : ℝ) * (α + β + γ)) := by
      let n : ℕ := (k₀ + 2).toNat
      have hfin : (∑' j : ℕ, torusLPBlock χ ϱ k₀ (B_dist j) x) =
          ∑ j ∈ Finset.range n, torusLPBlock χ ϱ k₀ (B_dist j) x :=
        (hasSum_sum_of_ne_finset_zero fun j hj ↦ by
          rw [Finset.mem_range, not_lt] at hj
          exact hB_blk_zero j k₀ hk₀ (by omega) x).tsum_eq
      rw [hfin]
      have hgeom : ∑ j ∈ Finset.range n, ((2 : ℝ) ^ (-(β + γ))) ^ j ≤
          ((2 : ℝ) ^ (-(β + γ))) ^ n * ((2 : ℝ) ^ (-(β + γ)) - 1)⁻¹ := by
        rw [geom_sum_eq hrB.ne', div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr h1B.le)
      have hpow_n : (2 : ℝ) ^ (-(k₀ : ℝ) * α) * ((2 : ℝ) ^ (-(β + γ))) ^ n =
          (2 : ℝ) ^ (2 * -(β + γ)) * (2 : ℝ) ^ (-(k₀ : ℝ) * (α + β + γ)) := by
        have hn : (n : ℝ) = (k₀ : ℝ) + 2 := by
          dsimp only [n]; exact_mod_cast (show ((k₀ + 2).toNat : ℤ) = k₀ + 2 by omega)
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(β + γ))), ← Real.rpow_mul two_pos.le, hn,
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; ring
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.range n, ‖torusLPBlock χ ϱ k₀ (B_dist j) x‖
          ≤ ∑ j ∈ Finset.range n,
              3 * CB0 * Nfgh * (2 : ℝ) ^ (-(k₀ : ℝ) * α) * ((2 : ℝ) ^ (-(β + γ))) ^ j :=
            Finset.sum_le_sum fun j _ ↦ hB_blk_bd j k₀ hk₀ x
        _ = 3 * CB0 * Nfgh * (2 : ℝ) ^ (-(k₀ : ℝ) * α) *
              ∑ j ∈ Finset.range n, ((2 : ℝ) ^ (-(β + γ))) ^ j := by rw [← Finset.mul_sum]
        _ ≤ 3 * CB0 * Nfgh * (2 : ℝ) ^ (-(k₀ : ℝ) * α) *
              (((2 : ℝ) ^ (-(β + γ))) ^ n * ((2 : ℝ) ^ (-(β + γ)) - 1)⁻¹) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = C_B * Nfgh * (2 : ℝ) ^ (-(k₀ : ℝ) * (α + β + γ)) := by
            dsimp only [C_B]
            calc 3 * CB0 * Nfgh * (2 : ℝ) ^ (-(k₀ : ℝ) * α) *
                  (((2 : ℝ) ^ (-(β + γ))) ^ n * ((2 : ℝ) ^ (-(β + γ)) - 1)⁻¹)
                = 3 * CB0 * Nfgh * ((2 : ℝ) ^ (-(β + γ)) - 1)⁻¹ *
                    ((2 : ℝ) ^ (-(k₀ : ℝ) * α) * ((2 : ℝ) ^ (-(β + γ))) ^ n) := by ring
              _ = 3 * CB0 * Nfgh * ((2 : ℝ) ^ (-(β + γ)) - 1)⁻¹ *
                    ((2 : ℝ) ^ (2 * -(β + γ)) *
                      (2 : ℝ) ^ (-(k₀ : ℝ) * (α + β + γ))) := by
                  rw [hpow_n]
              _ = _ := by ring
    exact (norm_sub_le _ _).trans (by dsimp only [C]; linarith)
  refine ⟨hhas, ⟨C * Nfgh, by positivity, hblk_bd⟩, ?_⟩
  exact (torusBesovNorm_le_of_bound hblk_bd).trans_eq (by dsimp only [Nfgh]; ring)

end GipCommutator

end ProbabilityTheory
