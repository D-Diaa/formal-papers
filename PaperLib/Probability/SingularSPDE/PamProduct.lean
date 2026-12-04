module

public import PaperLib.Probability.SingularSPDE.PamCommutator

/-!
# Commutator Algebra, Laplacian–Paraproduct Commutator, and PAM Renormalized Product

Under standard Lean axioms, algebraic and Besov–Hölder properties building on `PamCommutator`:
1. Trilinearity (`torusCommutator_sub_{left,mid,right}`) and the smooth identity
   $\mathcal{C}(f, g, h) = (f \prec g) \circ h - f \cdot (g \circ h)$ for smooth $h$.
2. Little-Besov closure under `pamPartialDeriv`, `torusLaplacian`, and `(1 - Δ)`, together with
   the exact Fourier-mode Laplacian–paraproduct commutator
   $\Delta(u \prec X) - u \prec \Delta X = (\Delta u) \prec X + 2 \sum_{m=0}^1 (\partial_m u) \prec
   (\partial_m X) \in \mathcal{C}^{2\alpha - 2}(\mathbb{T}^2)$.
3. Decomposition `pamRem₁` of `pamRenormalizedProduct`, uniform and difference
   $\mathcal{C}^{2\alpha - 2}$ bounds, and the (under standard Lean axioms) smooth-noise consistency
   identity
   $u \diamond \widehat{\xi} = u \cdot (\xi - c)$.
-/

@[expose] public section

open Filter MeasureTheory Topology UnitAddTorus

namespace ProbabilityTheory

/-! ### Section 1: Commutator Trilinearity and Smooth Identity -/

section CommutatorAlgebra

/-- Left subtraction linearity of `torusCommutator` in the GIP commutator regime. -/
theorem torusCommutator_sub_left {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβγ : β + γ < 0) (hαβγ : 0 < α + β + γ)
    {f₁ f₂ g h : TorusDistribution 2}
    (hf₁ : MemTorusBesovHolder χ ϱ α f₁) (hf₂ : MemTorusBesovHolder χ ϱ α f₂)
    (hg : MemTorusBesovHolder χ ϱ β g) (hh : MemTorusBesovHolder χ ϱ γ h) :
    torusCommutator χ ϱ (f₁ - f₂) g h =
      torusCommutator χ ϱ f₁ g h - torusCommutator χ ϱ f₂ g h := by
  obtain ⟨_, _, hC⟩ := exists_gip_commutator_const hLP hα0 hα1 hβγ hαβγ
  have h1 := (hC hf₁ hg hh).1
  have h2 := (hC hf₂ hg hh).1
  refine (HasTorusCommutator.eq_torusCommutator (fun k ↦ ?_)).symm
  have hshell : ∀ j : ℕ, torusCommutatorShell χ ϱ j (f₁ - f₂) g h =
      torusCommutatorShell χ ϱ j f₁ g h - torusCommutatorShell χ ϱ j f₂ g h := fun j ↦ by
    rw [torusCommutatorShell_def, torusCommutatorShell_def, torusCommutatorShell_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hv1 := (isSmoothTorusDist_torusBlockMulDist hLP i ((j : ℤ) - 1) g h
      ).memTorusBesovHolder hLP 1
    rw [torusParaproduct_sub_left hLP hf₁ hf₂ hg, torusBlockMulDist_sub_left hLP,
      torusProduct_sub_left hLP (by linarith : 0 < α + 1) hf₁ hf₂ hv1]
    abel
  simpa only [hshell, Submodule.coe_sub, Pi.sub_apply] using (h1 k).sub (h2 k)

/-- Middle subtraction linearity of `torusCommutator` in the GIP commutator regime. -/
theorem torusCommutator_sub_mid {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβγ : β + γ < 0) (hαβγ : 0 < α + β + γ)
    {f g₁ g₂ h : TorusDistribution 2}
    (hf : MemTorusBesovHolder χ ϱ α f) (hg₁ : MemTorusBesovHolder χ ϱ β g₁)
    (hg₂ : MemTorusBesovHolder χ ϱ β g₂) (hh : MemTorusBesovHolder χ ϱ γ h) :
    torusCommutator χ ϱ f (g₁ - g₂) h =
      torusCommutator χ ϱ f g₁ h - torusCommutator χ ϱ f g₂ h := by
  obtain ⟨_, _, hC⟩ := exists_gip_commutator_const hLP hα0 hα1 hβγ hαβγ
  have h1 := (hC hf hg₁ hh).1
  have h2 := (hC hf hg₂ hh).1
  refine (HasTorusCommutator.eq_torusCommutator (fun k ↦ ?_)).symm
  have hshell : ∀ j : ℕ, torusCommutatorShell χ ϱ j f (g₁ - g₂) h =
      torusCommutatorShell χ ϱ j f g₁ h - torusCommutatorShell χ ϱ j f g₂ h := fun j ↦ by
    rw [torusCommutatorShell_def, torusCommutatorShell_def, torusCommutatorShell_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hv1 := (isSmoothTorusDist_torusBlockMulDist hLP i ((j : ℤ) - 1) g₁ h
      ).memTorusBesovHolder hLP 1
    have hv2 := (isSmoothTorusDist_torusBlockMulDist hLP i ((j : ℤ) - 1) g₂ h
      ).memTorusBesovHolder hLP 1
    rw [torusParaproduct_sub_right hLP hf hg₁ hg₂, torusBlockMulDist_sub_left hLP,
      torusBlockMulDist_sub_left hLP,
      torusProduct_sub_right hLP (by linarith : 0 < α + 1) hf hv1 hv2]
    abel
  simpa only [hshell, Submodule.coe_sub, Pi.sub_apply] using (h1 k).sub (h2 k)

/-- Right subtraction linearity of `torusCommutator` in the GIP commutator regime. -/
theorem torusCommutator_sub_right {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβγ : β + γ < 0) (hαβγ : 0 < α + β + γ)
    {f g h₁ h₂ : TorusDistribution 2}
    (hf : MemTorusBesovHolder χ ϱ α f) (hg : MemTorusBesovHolder χ ϱ β g)
    (hh₁ : MemTorusBesovHolder χ ϱ γ h₁) (hh₂ : MemTorusBesovHolder χ ϱ γ h₂) :
    torusCommutator χ ϱ f g (h₁ - h₂) =
      torusCommutator χ ϱ f g h₁ - torusCommutator χ ϱ f g h₂ := by
  obtain ⟨_, _, hC⟩ := exists_gip_commutator_const hLP hα0 hα1 hβγ hαβγ
  have h1 := (hC hf hg hh₁).1
  have h2 := (hC hf hg hh₂).1
  refine (HasTorusCommutator.eq_torusCommutator (fun k ↦ ?_)).symm
  have hshell : ∀ j : ℕ, torusCommutatorShell χ ϱ j f g (h₁ - h₂) =
      torusCommutatorShell χ ϱ j f g h₁ - torusCommutatorShell χ ϱ j f g h₂ := fun j ↦ by
    rw [torusCommutatorShell_def, torusCommutatorShell_def, torusCommutatorShell_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hv1 := (isSmoothTorusDist_torusBlockMulDist hLP i ((j : ℤ) - 1) g h₁
      ).memTorusBesovHolder hLP 1
    have hv2 := (isSmoothTorusDist_torusBlockMulDist hLP i ((j : ℤ) - 1) g h₂
      ).memTorusBesovHolder hLP 1
    rw [torusBlockMulDist_sub_right hLP, torusBlockMulDist_sub_right hLP,
      torusProduct_sub_right hLP (by linarith : 0 < α + 1) hf hv1 hv2]
    abel
  simpa only [hshell, Submodule.coe_sub, Pi.sub_apply] using (h1 k).sub (h2 k)

/-- Smooth-input identity for the GIP three-term commutator: when $h \in C^\infty(\mathbb{T}^2)$,
$\mathcal{C}(f, g, h) = (f \prec g) \circ h - f \cdot (g \circ h)$. -/
theorem pamComm_eq_smooth {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβγ : β + γ < 0) (hαβγ : 0 < α + β + γ)
    {f g h : TorusDistribution 2}
    (hf : MemTorusBesovHolder χ ϱ α f) (hg : MemTorusBesovHolder χ ϱ β g)
    (hh_sm : IsSmoothTorusDist h) :
    torusCommutator χ ϱ f g h =
      torusResonant χ ϱ (torusParaproduct χ ϱ f g) h -
        torusProduct χ ϱ f (torusResonant χ ϱ g h) := by
  have hhγ : MemTorusBesovHolder χ ϱ γ h := hh_sm.memTorusBesovHolder hLP γ
  have hh2 : MemTorusBesovHolder χ ϱ (2 - β) h := hh_sm.memTorusBesovHolder hLP (2 - β)
  obtain ⟨_, _, hComm⟩ := exists_gip_commutator_const hLP hα0 hα1 hβγ hαβγ
  have hhas_C := (hComm hf hg hhγ).1
  obtain ⟨_, _, hPara⟩ := exists_paraproduct_pos_const hLP hα0 β
  have hfg : MemTorusBesovHolder χ ϱ β (torusParaproduct χ ϱ f g) := (hPara hf hg).1
  have hpos2 : 0 < β + (2 - β) := by linarith
  have hhas_res1 := hasTorusResonantProduct_of_add_pos hLP hpos2 hfg hh2
  obtain ⟨_, _, hRes⟩ := exists_resonant_const hLP hpos2
  have hres2_all := hRes hg hh2
  have hhas_res2 := hres2_all.1
  have hgh_mem1 : MemTorusBesovHolder χ ϱ 1 (torusResonant χ ϱ g h) := by
    have h2 : MemTorusBesovHolder χ ϱ 2 (torusResonant χ ϱ g h) := by
      simpa only [show β + (2 - β) = 2 by ring] using hres2_all.2.1
    exact h2.mono (by norm_num)
  obtain ⟨Cy, hCy, hYoung⟩ := exists_young_product_const hLP (by linarith : 0 < α + 1)
  have hresShell_eq : ∀ (j : ℕ) (u v : TorusDistribution 2),
      torusResShell χ ϱ j u v =
        ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
          torusBlockMulDist χ ϱ i ((j : ℤ) - 1) u v := fun j u v ↦ by
    ext k
    rw [torusResShell_val hLP, Submodule.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦
      (congr_fun (torusBlockMulDist_val hLP i ((j : ℤ) - 1) u v) k).symm
  have hshell_mem1 : ∀ j : ℕ,
      MemTorusBesovHolder χ ϱ 1 (torusResShell χ ϱ j g h) := fun j ↦ by
    rw [hresShell_eq]
    exact Finset.sum_induction _ (fun u ↦ MemTorusBesovHolder χ ϱ 1 u)
      (fun _ _ ha hb ↦ ha.add hb) (MemTorusBesovHolder.zero χ ϱ 1) fun i _ ↦
        (isSmoothTorusDist_torusBlockMulDist hLP i ((j : ℤ) - 1) g h).memTorusBesovHolder hLP 1
  -- Uniform blockwise decay of each resonant shell `torusResShell j g h`
  let Cs : ℝ := 3 * lpKernelConst χ ϱ * (2 : ℝ) ^ (2 * |β| + |2 - β|) *
    torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ (2 - β) h
  have hCs0 : 0 ≤ Cs := by
    have := lpKernelConst_pos χ ϱ
    have := torusBesovNorm_nonneg χ ϱ β g
    have := torusBesovNorm_nonneg χ ϱ (2 - β) h
    positivity
  have hshell_blk_bd : ∀ (j : ℕ) (k₀ : ℤ), -1 ≤ k₀ → ∀ x,
      ‖torusLPBlock χ ϱ k₀ (torusResShell χ ϱ j g h) x‖ ≤ Cs * ((1 / 4 : ℝ) ^ j) :=
    fun j k₀ hk₀ x ↦ by
      have hlin : torusLPBlock χ ϱ k₀ (torusResShell χ ϱ j g h) x =
          ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
            torusLPBlock χ ϱ k₀ (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h) x := by
        rw [torusLPBlock_def]
        simp_rw [torusResShell_val hLP, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [torusLPBlock_def]; simp_rw [torusBlockMulDist_val hLP]
      rw [hlin]
      have hcard : ((Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ)).card : ℝ) ≤ 3 := by
        rw [Int.card_Icc]
        exact_mod_cast (show ((j : ℤ) + 1 - max (-1 : ℤ) ((j : ℤ) - 2)).toNat ≤ 3 by omega)
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
          ‖torusLPBlock χ ϱ k₀ (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h) x‖ ≤
            lpKernelConst χ ϱ * (2 : ℝ) ^ (2 * |β| + |2 - β|) *
              torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ (2 - β) h *
              ((1 / 4 : ℝ) ^ j) := fun i hi ↦ by
        rw [Finset.mem_Icc] at hi
        have hi_lo : -1 ≤ i := (le_max_left _ _).trans hi.1
        have hi_lo2 : (j : ℤ) - 2 ≤ i := (le_max_right _ _).trans hi.1
        have h1 := norm_torusLPBlock_torusBlockMulDist_le hLP hk₀ g h x
          (i := i) (j := (j : ℤ) - 1)
        have hg_sup : torusLPBlockSupNorm χ ϱ i g ≤
            torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(i : ℝ) * β) :=
          (torusLPBlockSupNorm_le_iff _ _ _ _).mpr (hg.norm_torusLPBlock_le hi_lo)
        have hh_sup : torusLPBlockSupNorm χ ϱ ((j : ℤ) - 1) h ≤
            torusBesovNorm χ ϱ (2 - β) h *
              (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℤ) : ℝ) * (2 - β)) :=
          (torusLPBlockSupNorm_le_iff _ _ _ _).mpr (hh2.norm_torusLPBlock_le (by omega))
        have hji : |(j : ℝ) - (i : ℝ)| ≤ 2 := by
          have : (j : ℝ) - 2 ≤ (i : ℝ) := by exact_mod_cast hi_lo2
          have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hi.2
          rw [abs_le]; constructor <;> linarith
        have hpow : (2 : ℝ) ^ (-(i : ℝ) * β) *
            (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℤ) : ℝ) * (2 - β)) ≤
            (2 : ℝ) ^ (2 * |β| + |2 - β|) * ((1 / 4 : ℝ) ^ j) := by
          have hq : ((1 / 4 : ℝ) ^ j) = (2 : ℝ) ^ (-(2 * (j : ℝ))) := by
            rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
              ← Real.rpow_natCast ((2 : ℝ) ^ (-2 : ℝ)), ← Real.rpow_mul two_pos.le]
            congr 1; ring
          rw [hq, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have h1' : ((j : ℝ) - (i : ℝ)) * β ≤ |(j : ℝ) - (i : ℝ)| * |β| :=
            (le_abs_self _).trans_eq (abs_mul _ _)
          have h2' := mul_le_mul_of_nonneg_right hji (abs_nonneg β)
          have h3' := le_abs_self (2 - β)
          push_cast; linarith
        have hK0 := (lpKernelConst_pos χ ϱ).le
        have hg0 := torusBesovNorm_nonneg χ ϱ β g
        have hh0 := torusBesovNorm_nonneg χ ϱ (2 - β) h
        calc ‖torusLPBlock χ ϱ k₀ (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h) x‖
            ≤ lpKernelConst χ ϱ * torusLPBlockSupNorm χ ϱ i g *
                torusLPBlockSupNorm χ ϱ ((j : ℤ) - 1) h := h1
          _ ≤ lpKernelConst χ ϱ * (torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(i : ℝ) * β)) *
                (torusBesovNorm χ ϱ (2 - β) h *
                  (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℤ) : ℝ) * (2 - β))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hg_sup hK0) hh_sup
                (torusLPBlockSupNorm_nonneg _ _ _ _) (by positivity)
          _ = lpKernelConst χ ϱ * torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ (2 - β) h *
                ((2 : ℝ) ^ (-(i : ℝ) * β) *
                  (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℤ) : ℝ) * (2 - β))) := by ring
          _ ≤ lpKernelConst χ ϱ * torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ (2 - β) h *
                ((2 : ℝ) ^ (2 * |β| + |2 - β|) * ((1 / 4 : ℝ) ^ j)) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = _ := by ring
      calc ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ), _
          ≤ ∑ _i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
              lpKernelConst χ ϱ * (2 : ℝ) ^ (2 * |β| + |2 - β|) *
                torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ (2 - β) h * ((1 / 4 : ℝ) ^ j) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ)).card : ℝ) *
              (lpKernelConst χ ϱ * (2 : ℝ) ^ (2 * |β| + |2 - β|) *
                torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ (2 - β) h *
                  ((1 / 4 : ℝ) ^ j)) := by simp
        _ ≤ 3 * (lpKernelConst χ ϱ * (2 : ℝ) ^ (2 * |β| + |2 - β|) *
              torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ (2 - β) h * ((1 / 4 : ℝ) ^ j)) :=
            mul_le_mul_of_nonneg_right hcard (by
              have := lpKernelConst_pos χ ϱ
              have := torusBesovNorm_nonneg χ ϱ β g
              have := torusBesovNorm_nonneg χ ϱ (2 - β) h
              positivity)
        _ = Cs * ((1 / 4 : ℝ) ^ j) := by dsimp only [Cs]; ring
  -- Tail `torusResonant g h - ∑_{j < N} torusResShell j g h` decays as `(1/2)^N` in `C^1`
  let R : ℕ → TorusDistribution 2 := fun N ↦
    ∑ j ∈ Finset.range N, torusResShell χ ϱ j g h
  have hR_mem1 : ∀ N : ℕ, MemTorusBesovHolder χ ϱ 1 (R N) := fun N ↦ by
    dsimp only [R]
    exact Finset.sum_induction _ (fun u ↦ MemTorusBesovHolder χ ϱ 1 u)
      (fun _ _ ha hb ↦ ha.add hb) (MemTorusBesovHolder.zero χ ϱ 1) fun j _ ↦ hshell_mem1 j
  have htail_bd : ∀ N : ℕ,
      torusBesovNorm χ ϱ 1 (torusResonant χ ϱ g h - R N) ≤
        (16 / 3 * Cs) * ((1 / 2 : ℝ) ^ N) :=
    fun N ↦ torusBesovNorm_le_of_bound fun k₀ hk₀ x ↦ by
      have hsum_blk : Summable
          (fun j : ℕ ↦ torusLPBlock χ ϱ k₀ (torusResShell χ ϱ j g h) x) :=
        Summable.of_norm <|
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
            Cs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ hshell_blk_bd j k₀ hk₀ x)
      have hhas_blk : HasSum (fun j : ℕ ↦ torusLPBlock χ ϱ k₀ (torusResShell χ ϱ j g h) x)
          (torusLPBlock χ ϱ k₀ (torusResonant χ ϱ g h) x) := by
        rw [torusLPBlock_def]
        have h1 := hasSum_sum (s := torusFreqCube 2 k₀) fun k _ ↦ by
          have hk := ((hhas_res2 k).mul_left (lpSymbol χ ϱ k₀ (torusFreqVec k) : ℂ)).mul_right
            (mFourier k x)
          simpa only [torusResShell_val hLP] using hk
        exact h1.congr_fun fun j ↦ by
          rw [torusLPBlock_def]; simp_rw [torusResShell_val hLP]
      have hR_blk : torusLPBlock χ ϱ k₀ (R N) x =
          ∑ j ∈ Finset.range N, torusLPBlock χ ϱ k₀ (torusResShell χ ϱ j g h) x := by
        dsimp only [R]
        rw [torusLPBlock_def]
        simp_rw [Submodule.coe_sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (torusLPBlock_def _ _ _ _ _).symm
      have hdiff_eq : torusLPBlock χ ϱ k₀ (torusResonant χ ϱ g h - R N) x =
          ∑' j : ℕ, torusLPBlock χ ϱ k₀ (torusResShell χ ϱ (j + N) g h) x := by
        rw [torusLPBlock_sub, Pi.sub_apply, hR_blk, ← hhas_blk.tsum_eq]
        have hsplit := hsum_blk.sum_add_tsum_nat_add N
        exact sub_eq_of_eq_add' hsplit.symm
      rw [hdiff_eq]
      let M : ℕ := max N (k₀ - 2).toNat
      have hshift : (∑' j : ℕ, torusLPBlock χ ϱ k₀ (torusResShell χ ϱ (j + N) g h) x) =
          ∑' m : ℕ, torusLPBlock χ ϱ k₀ (torusResShell χ ϱ (m + M) g h) x := by
        have hsum_N := hsum_blk.comp_injective (add_left_injective N)
        have hsp := hsum_N.sum_add_tsum_nat_add (M - N)
        dsimp only [Function.comp_def] at hsp
        have hzero : ∑ j ∈ Finset.range (M - N),
            torusLPBlock χ ϱ k₀ (torusResShell χ ϱ (j + N) g h) x = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [Finset.mem_range] at hj
            rw [torusLPBlock_def]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            have hlt : j + N < (k₀ - 2).toNat := by omega
            rw [lpSymbol_mul_torusResShell_val_eq_zero hLP (by omega) g h k, zero_mul]
        rw [hzero, zero_add] at hsp
        rw [← hsp]
        exact tsum_congr fun m ↦ by congr 2; omega
      rw [hshift]
      have hsum_M : Summable (fun m : ℕ ↦
          ‖torusLPBlock χ ϱ k₀ (torusResShell χ ϱ (m + M) g h) x‖) :=
        (((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
          (Cs * ((1 / 4 : ℝ) ^ M)))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦
            (hshell_blk_bd (m + M) k₀ hk₀ x).trans_eq (by rw [pow_add]; ring)
      have hnorm_le := (norm_tsum_le_tsum_norm hsum_M).trans <|
        Summable.tsum_le_tsum (fun m ↦ (hshell_blk_bd (m + M) k₀ hk₀ x).trans_eq
          (by rw [pow_add]; ring)) hsum_M
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
            (Cs * ((1 / 4 : ℝ) ^ M)))
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hnorm_le
      have h14 : ((1 / 4 : ℝ) ^ M) = ((1 / 2 : ℝ) ^ M) * ((1 / 2 : ℝ) ^ M) := by
        rw [← mul_pow]; norm_num
      have hM_N : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
      have hM_k₀ : (1 / 2 : ℝ) ^ M ≤ 4 * (2 : ℝ) ^ (-(k₀ : ℝ) * 1) := by
        have hkM : (k₀ : ℝ) - 2 ≤ (M : ℝ) := by
          have : k₀ - 2 ≤ ((k₀ - 2).toNat : ℤ) := Int.self_le_toNat _
          have : ((k₀ - 2).toNat : ℤ) ≤ (M : ℤ) := by
            exact_mod_cast le_max_right N (k₀ - 2).toNat
          exact_mod_cast this.trans' (Int.self_le_toNat _)
        rw [show (1 / 2 : ℝ) ^ M = (2 : ℝ) ^ (-(M : ℝ)) by
          rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]]
        rw [show (4 : ℝ) * (2 : ℝ) ^ (-(k₀ : ℝ) * 1) = (2 : ℝ) ^ (2 - (k₀ : ℝ)) by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos]
          congr 1; ring]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have hprod : (1 / 4 : ℝ) ^ M ≤
          ((1 / 2 : ℝ) ^ N) * (4 * (2 : ℝ) ^ (-(k₀ : ℝ) * 1)) := by
        rw [h14]
        exact mul_le_mul hM_N hM_k₀ (by positivity) (by positivity)
      calc ‖∑' m : ℕ, torusLPBlock χ ϱ k₀ (torusResShell χ ϱ (m + M) g h) x‖
          ≤ Cs * (1 / 4 : ℝ) ^ M * (1 - 1 / 4)⁻¹ := hnorm_le
        _ ≤ Cs * (((1 / 2 : ℝ) ^ N) * (4 * (2 : ℝ) ^ (-(k₀ : ℝ) * 1))) *
              (1 - 1 / 4)⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hCs0) (by norm_num)
        _ = (16 / 3 * Cs) * (1 / 2 : ℝ) ^ N * (2 : ℝ) ^ (-(k₀ : ℝ) * 1) := by ring
  -- Compare modewise `Finset.range N` partial sums via `tendsto_nhds_unique`
  ext k
  have hLHS : Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (torusCommutatorShell χ ϱ j f g h).val k)
      atTop (𝓝 ((torusCommutator χ ϱ f g h).val k)) := (hhas_C k).tendsto_sum_nat
  have hRHS1 : Tendsto (fun N : ℕ ↦
      ∑ j ∈ Finset.range N, (torusResShell χ ϱ j (torusParaproduct χ ϱ f g) h).val k)
      atTop (𝓝 ((torusResonant χ ϱ (torusParaproduct χ ϱ f g) h).val k)) := by
    simpa only [torusResShell_val hLP] using (hhas_res1 k).tendsto_sum_nat
  have hRHS2 : Tendsto (fun N : ℕ ↦ (torusProduct χ ϱ f (R N)).val k)
      atTop (𝓝 ((torusProduct χ ϱ f (torusResonant χ ϱ g h)).val k)) := by
    obtain ⟨Ck, hCk, hval_le⟩ := norm_val_le_of_memTorusBesovHolder hLP (min α 1) k
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun N ↦ (Ck * Cy * torusBesovNorm χ ϱ α f * (16 / 3 * Cs)) * ((1 / 2 : ℝ) ^ N))
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
    · have hsub_eq : (torusProduct χ ϱ f (R N)).val k -
          (torusProduct χ ϱ f (torusResonant χ ϱ g h)).val k =
          -(torusProduct χ ϱ f (torusResonant χ ϱ g h - R N)).val k := by
        rw [torusProduct_sub_right hLP (by linarith : 0 < α + 1) hf hgh_mem1 (hR_mem1 N)]
        simp
      rw [hsub_eq, norm_neg]
      have hy := hYoung hf (hgh_mem1.sub (hR_mem1 N))
      calc ‖(torusProduct χ ϱ f (torusResonant χ ϱ g h - R N)).val k‖
          ≤ Ck * torusBesovNorm χ ϱ (min α 1)
              (torusProduct χ ϱ f (torusResonant χ ϱ g h - R N)) := hval_le _ hy.1
        _ ≤ Ck * (Cy * torusBesovNorm χ ϱ α f *
              torusBesovNorm χ ϱ 1 (torusResonant χ ϱ g h - R N)) :=
            mul_le_mul_of_nonneg_left hy.2 hCk
        _ ≤ Ck * (Cy * torusBesovNorm χ ϱ α f * ((16 / 3 * Cs) * ((1 / 2 : ℝ) ^ N))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (htail_bd N)
                (mul_nonneg hCy.le (torusBesovNorm_nonneg _ _ _ _))) hCk
        _ = (Ck * Cy * torusBesovNorm χ ϱ α f * (16 / 3 * Cs)) * ((1 / 2 : ℝ) ^ N) := by ring
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
          (Ck * Cy * torusBesovNorm χ ϱ α f * (16 / 3 * Cs))
  have hmatch : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, (torusCommutatorShell χ ϱ j f g h).val k =
        (∑ j ∈ Finset.range N, (torusResShell χ ϱ j (torusParaproduct χ ϱ f g) h).val k) -
          (torusProduct χ ϱ f (R N)).val k := fun N ↦ by
    have hR_prod : torusProduct χ ϱ f (R N) =
        ∑ j ∈ Finset.range N, torusProduct χ ϱ f (torusResShell χ ϱ j g h) := by
      dsimp only [R]
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
        exact torusProduct_add_right hLP (by linarith : 0 < α + 1) hf (hR_mem1 n) (hshell_mem1 n)
    have hj_eq : ∀ j : ℕ, (torusCommutatorShell χ ϱ j f g h).val k =
        (torusResShell χ ϱ j (torusParaproduct χ ϱ f g) h).val k -
          (torusProduct χ ϱ f (torusResShell χ ϱ j g h)).val k := fun j ↦ by
      have hshell_prod : torusProduct χ ϱ f (torusResShell χ ϱ j g h) =
          ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
            torusProduct χ ϱ f (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h) := by
        rw [hresShell_eq]
        have hlin : ∀ (S : Finset ℤ),
            torusProduct χ ϱ f (∑ i ∈ S, torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h) =
              ∑ i ∈ S, torusProduct χ ϱ f (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h) :=
          fun S ↦ by
          induction S using Finset.cons_induction with
          | empty => simp
          | cons a s has ih =>
            rw [Finset.sum_cons, Finset.sum_cons, ← ih]
            have ha := (isSmoothTorusDist_torusBlockMulDist hLP a ((j : ℤ) - 1) g h
              ).memTorusBesovHolder hLP 1
            have hs : MemTorusBesovHolder χ ϱ 1
                (∑ i ∈ s, torusBlockMulDist χ ϱ i ((j : ℤ) - 1) g h) :=
              Finset.sum_induction _ (fun u ↦ MemTorusBesovHolder χ ϱ 1 u)
                (fun _ _ h1 h2 ↦ h1.add h2) (MemTorusBesovHolder.zero χ ϱ 1) fun i _ ↦
                  (isSmoothTorusDist_torusBlockMulDist hLP i ((j : ℤ) - 1) g h
                    ).memTorusBesovHolder hLP 1
            exact torusProduct_add_right hLP (by linarith : 0 < α + 1) hf ha hs
        exact hlin _
      have heq_dist : torusCommutatorShell χ ϱ j f g h =
          torusResShell χ ϱ j (torusParaproduct χ ϱ f g) h -
            torusProduct χ ϱ f (torusResShell χ ϱ j g h) := by
        rw [torusCommutatorShell_def, hshell_prod, hresShell_eq, Finset.sum_sub_distrib]
      rw [heq_dist, Submodule.coe_sub, Pi.sub_apply]
    simp_rw [hj_eq, Finset.sum_sub_distrib, hR_prod, Submodule.coe_sum, Finset.sum_apply]
  rw [Submodule.coe_sub, Pi.sub_apply]
  exact tendsto_nhds_unique hLHS (by simpa only [← hmatch] using hRHS1.sub hRHS2)

end CommutatorAlgebra

/-! ### Section 2: Little-Besov Closure and Laplacian–Paraproduct Commutator -/

section LaplacianCommutator

/-- Little-Besov closure under partial derivatives: $u \in c^\beta \implies \partial_m u \in
c^{\beta - 1}$. -/
theorem memLittleTorusBesovHolder_torusPartialDeriv {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (m : Fin 2) {β : ℝ} {u : TorusDistribution 2}
    (hu : MemLittleTorusBesovHolder χ ϱ β u) :
    MemLittleTorusBesovHolder χ ϱ (β - 1) (pamPartialDeriv m u) := by
  obtain ⟨C, hC, hBern⟩ := exists_bernstein_partialDeriv_const
  obtain ⟨_, _, hPD⟩ := exists_memTorusBesovHolder_partialDeriv_const
  rw [memLittleTorusBesovHolder_iff_tendsto] at hu ⊢
  refine ⟨(hPD hLP m β hu.1).1, squeeze_zero
    (fun _ ↦ mul_nonneg (by positivity) (torusLPBlockSupNorm_nonneg _ _ _ _)) (fun j ↦ ?_)
    (by simpa using hu.2.const_mul C)⟩
  have hsup : torusLPBlockSupNorm χ ϱ (j : ℤ) (pamPartialDeriv m u) ≤
      C * (2 : ℝ) ^ (j : ℤ) * torusLPBlockSupNorm χ ϱ (j : ℤ) u :=
    (torusLPBlockSupNorm_le_iff _ _ _ _).mpr fun x ↦ hBern hLP m (by omega) u x
  calc (2 : ℝ) ^ ((j : ℝ) * (β - 1)) *
        torusLPBlockSupNorm χ ϱ (j : ℤ) (pamPartialDeriv m u)
      ≤ (2 : ℝ) ^ ((j : ℝ) * (β - 1)) *
          (C * (2 : ℝ) ^ (j : ℤ) * torusLPBlockSupNorm χ ϱ (j : ℤ) u) :=
        mul_le_mul_of_nonneg_left hsup (by positivity)
    _ = C * (((2 : ℝ) ^ ((j : ℝ) * (β - 1)) * (2 : ℝ) ^ (j : ℝ)) *
          torusLPBlockSupNorm χ ϱ (j : ℤ) u) := by
        rw [zpow_natCast, Real.rpow_natCast]; ring
    _ = C * ((2 : ℝ) ^ ((j : ℝ) * β) * torusLPBlockSupNorm χ ϱ (j : ℤ) u) := by
        rw [← Real.rpow_add two_pos]; congr 3; ring

/-- Little-Besov closure under the periodic Laplacian: $u \in c^\beta \implies \Delta u \in
c^{\beta - 2}$. -/
theorem memLittleTorusBesovHolder_torusLaplacian {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {β : ℝ} {u : TorusDistribution 2}
    (hu : MemLittleTorusBesovHolder χ ϱ β u) :
    MemLittleTorusBesovHolder χ ϱ (β - 2) (torusLaplacian u) := by
  rw [torusLaplacian_eq_sum_partialDeriv, Fin.sum_univ_two, show β - 2 = (β - 1) - 1 by ring]
  exact (memLittleTorusBesovHolder_torusPartialDeriv hLP 0
    (memLittleTorusBesovHolder_torusPartialDeriv hLP 0 hu)).add
    (memLittleTorusBesovHolder_torusPartialDeriv hLP 1
      (memLittleTorusBesovHolder_torusPartialDeriv hLP 1 hu))

/-- Converse Bessel-inverse little-Besov regularity: $(1 - \Delta)^{-1} \xi \in c^\alpha
\implies \xi \in c^{\alpha - 2}$. -/
theorem memLittleTorusBesovHolder_of_besselInv {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α : ℝ} {ξ : TorusDistribution 2}
    (hX : MemLittleTorusBesovHolder χ ϱ α (torusBesselInv ξ)) :
    MemLittleTorusBesovHolder χ ϱ (α - 2) ξ := by
  have hsub : ξ = torusBesselInv ξ + (-1 : ℂ) • torusLaplacian (torusBesselInv ξ) := by
    rw [neg_one_smul, ← sub_eq_add_neg, torusBesselInv_sub_torusLaplacian]
  rw [hsub]
  exact (hX.1.memLittleTorusBesovHolder_of_lt (by linarith : α - 2 < α)).add
    ((memLittleTorusBesovHolder_torusLaplacian hLP hX).smul (-1 : ℂ))

/-- Exact Fourier-mode **Laplacian–paraproduct commutator identity**:
$\Delta(u \prec X) - u \prec \Delta X = (\Delta u) \prec X + 2 \sum_{m=0}^1
(\partial_m u) \prec (\partial_m X)$. -/
theorem torusLaplacian_torusParaproduct_sub {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {β₁ β₂ : ℝ} {u X : TorusDistribution 2}
    (hu : MemTorusBesovHolder χ ϱ β₁ u) (hX : MemTorusBesovHolder χ ϱ β₂ X) :
    torusLaplacian (torusParaproduct χ ϱ u X) - torusParaproduct χ ϱ u (torusLaplacian X) =
      torusParaproduct χ ϱ (torusLaplacian u) X +
        (2 : ℂ) • (torusParaproduct χ ϱ (pamPartialDeriv 0 u) (pamPartialDeriv 0 X) +
          torusParaproduct χ ϱ (pamPartialDeriv 1 u) (pamPartialDeriv 1 X)) := by
  obtain ⟨_, _, hPD⟩ := exists_memTorusBesovHolder_partialDeriv_const
  obtain ⟨_, _, hLap⟩ := exists_memTorusBesovHolder_laplacian_const
  have huL := (hLap hLP β₁ hu).1
  have hXL := (hLap hLP β₂ hX).1
  have hu0 := (hPD hLP 0 β₁ hu).1
  have hu1 := (hPD hLP 1 β₁ hu).1
  have hX0 := (hPD hLP 0 β₂ hX).1
  have hX1 := (hPD hLP 1 β₂ hX).1
  ext k
  simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, torusLaplacian_val]
  rw [torusParaproduct_val_of_mem hLP hu hX, torusParaproduct_val_of_mem hLP hu hXL,
    torusParaproduct_val_of_mem hLP huL hX, torusParaproduct_val_of_mem hLP hu0 hX0,
    torusParaproduct_val_of_mem hLP hu1 hX1]
  have hs0 := summable_torusParaShell_val hLP u X k
  have hs1 := summable_torusParaShell_val hLP u (torusLaplacian X) k
  have hs2 := summable_torusParaShell_val hLP (torusLaplacian u) X k
  have hs3 := summable_torusParaShell_val hLP (pamPartialDeriv 0 u) (pamPartialDeriv 0 X) k
  have hs4 := summable_torusParaShell_val hLP (pamPartialDeriv 1 u) (pamPartialDeriv 1 X) k
  simp_rw [torusParaShell_val hLP] at hs0 hs1 hs2 hs3 hs4
  rw [← tsum_mul_left, ← (hs0.mul_left _).tsum_sub hs1, ← hs3.tsum_add hs4, ← tsum_mul_left,
    ← hs2.tsum_add ((hs3.add hs4).mul_left (2 : ℂ))]
  refine tsum_congr fun j ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [torusBlockMulHat_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  simp only [torusLaplacian_val, torusPartialDeriv_val]
  have hsq : ∀ m : Fin 2 → ℤ,
      ‖torusFreqVec m‖ ^ 2 = (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 := fun m ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusFreqVec_apply]
  have hk_sq := hsq k
  have hk1_sq := hsq k₁
  have hk2_sq := hsq (k - k₁)
  simp only [Pi.sub_apply, Int.cast_sub] at hk2_sq
  rw [hk_sq, hk1_sq, hk2_sq]
  simp only [Pi.sub_apply, Int.cast_sub]
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination
    -(8 * (Real.pi : ℂ) ^ 2 * ((k₁ 0 : ℂ) * ((k 0 : ℂ) - (k₁ 0 : ℂ)) +
      (k₁ 1 : ℂ) * ((k 1 : ℂ) - (k₁ 1 : ℂ))) *
      ((lpSymbol χ ϱ i (torusFreqVec k₁) : ℂ) * u.val k₁ *
        ((lpSymbol χ ϱ ((j : ℤ) + 1) (torusFreqVec (k - k₁)) : ℂ) * X.val (k - k₁)))) * hI

/-- Besov–Hölder bound for the Laplacian–paraproduct commutator: for $0 < \alpha < 1$,
$\|\Delta(u \prec X) - u \prec \Delta X\|_{\mathcal{C}^{2\alpha - 2}} \le
C \|u\|_{\mathcal{C}^\alpha} \|X\|_{\mathcal{C}^\alpha}$. -/
theorem exists_laplacian_paraproduct_comm_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α : ℝ} (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u X : TorusDistribution 2},
      MemTorusBesovHolder χ ϱ α u → MemTorusBesovHolder χ ϱ α X →
        MemTorusBesovHolder χ ϱ (2 * α - 2)
          (torusLaplacian (torusParaproduct χ ϱ u X) -
            torusParaproduct χ ϱ u (torusLaplacian X)) ∧
        torusBesovNorm χ ϱ (2 * α - 2)
          (torusLaplacian (torusParaproduct χ ϱ u X) -
            torusParaproduct χ ϱ u (torusLaplacian X)) ≤
          C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ α X := by
  obtain ⟨Cp, hCp, hPD⟩ := exists_memTorusBesovHolder_partialDeriv_const
  obtain ⟨Cl, hCl, hLap⟩ := exists_memTorusBesovHolder_laplacian_const
  obtain ⟨C1, hC1, hP1⟩ := exists_paraproduct_neg_const hLP (by linarith : α - 2 < 0) α
  obtain ⟨C2, hC2, hP2⟩ := exists_paraproduct_neg_const hLP (by linarith : α - 1 < 0) (α - 1)
  refine ⟨C1 * Cl + 4 * C2 * Cp ^ 2, by positivity, fun {u X} hu hX ↦ ?_⟩
  rw [torusLaplacian_torusParaproduct_sub hLP hu hX]
  have huL := hLap hLP α hu
  have hu0 := hPD hLP 0 α hu
  have hu1 := hPD hLP 1 α hu
  have hX0 := hPD hLP 0 α hX
  have hX1 := hPD hLP 1 α hX
  have h1 := hP1 huL.1 hX
  have h2 := hP2 hu0.1 hX0.1
  have h3 := hP2 hu1.1 hX1.1
  have heq1 : (α - 2) + α = 2 * α - 2 := by ring
  have heq2 : (α - 1) + (α - 1) = 2 * α - 2 := by ring
  rw [heq1] at h1
  rw [heq2] at h2 h3
  have hsum_m := (h2.1.add h3.1).smul (2 : ℂ)
  refine ⟨h1.1.add hsum_m, ?_⟩
  have htri1 := torusBesovNorm_add_le (2 * α - 2) h1.1 hsum_m
  have hsm := torusBesovNorm_smul_le (2 * α - 2) (2 : ℂ) (h2.1.add h3.1)
  have htri2 := torusBesovNorm_add_le (2 * α - 2) h2.1 h3.1
  have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2n] at hsm
  have hu0' := torusBesovNorm_nonneg χ ϱ α u
  have hX0' := torusBesovNorm_nonneg χ ϱ α X
  have hb1 : torusBesovNorm χ ϱ (2 * α - 2) (torusParaproduct χ ϱ (torusLaplacian u) X) ≤
      C1 * Cl * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ α X := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huL.2 hC1.le) hX0'
    linarith [h1.2]
  have hb2 : torusBesovNorm χ ϱ (2 * α - 2)
      (torusParaproduct χ ϱ (pamPartialDeriv 0 u) (pamPartialDeriv 0 X)) ≤
      C2 * Cp ^ 2 * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ α X := by
    have hm := mul_le_mul hu0.2 hX0.2 (torusBesovNorm_nonneg _ _ _ _) (by positivity)
    have := mul_le_mul_of_nonneg_left hm hC2.le
    linarith [h2.2]
  have hb3 : torusBesovNorm χ ϱ (2 * α - 2)
      (torusParaproduct χ ϱ (pamPartialDeriv 1 u) (pamPartialDeriv 1 X)) ≤
      C2 * Cp ^ 2 * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ α X := by
    have hm := mul_le_mul hu1.2 hX1.2 (torusBesovNorm_nonneg _ _ _ _) (by positivity)
    have := mul_le_mul_of_nonneg_left hm hC2.le
    linarith [h3.2]
  linarith

end LaplacianCommutator

/-! ### Section 3: PAM Renormalized Product Split, Bounds, and Smooth Consistency -/

section PamRenormalizedProduct

/-- The regular $\mathcal{C}^{2\alpha - 2}$ part of the PAM renormalized product:
$\mathrm{Rem}_1(X, \xi, \Xi; u) := \xi \prec u + \mathcal{C}(u, X, \xi) + u \cdot \Xi$. -/
noncomputable def pamRem₁ (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (X ξ Ξ u : TorusDistribution 2) : TorusDistribution 2 :=
  torusParaproduct χ ϱ ξ u + torusCommutator χ ϱ u X ξ + torusProduct χ ϱ u Ξ

theorem pamRem₁_apply (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (X ξ Ξ u : TorusDistribution 2) :
    pamRem₁ χ ϱ X ξ Ξ u =
      torusParaproduct χ ϱ ξ u + torusCommutator χ ϱ u X ξ + torusProduct χ ϱ u Ξ := rfl

/-- Algebraic split of `pamRenormalizedProduct` into its singular paraproduct $u \prec \xi$,
its $\mathcal{C}^{2\alpha - 2}$ remainder `pamRem₁`, and the resonant remainder
$u^\sharp \circ \xi \in \mathcal{C}^{3\alpha - 2}$. -/
theorem pamRenormalizedProduct_eq_split (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (X ξ Ξ u uSharp : TorusDistribution 2) :
    pamRenormalizedProduct χ ϱ X ξ Ξ u u uSharp =
      torusParaproduct χ ϱ u ξ + pamRem₁ χ ϱ X ξ Ξ u + torusResonant χ ϱ uSharp ξ := by
  simp only [pamRenormalizedProduct_apply, pamRem₁_apply]; abel

/-- Linearity of `pamRem₁` in $u$ for fixed enhanced noise $(X, \xi, \Xi)$. -/
theorem pamRem₁_sub_u {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α : ℝ} (hα_lo : 2 / 3 < α) (hα_hi : α < 1)
    {X ξ Ξ u₁ u₂ : TorusDistribution 2}
    (hX : MemTorusBesovHolder χ ϱ α X) (hξ : MemTorusBesovHolder χ ϱ (α - 2) ξ)
    (hΞ : MemTorusBesovHolder χ ϱ (2 * α - 2) Ξ)
    (hu₁ : MemTorusBesovHolder χ ϱ α u₁) (hu₂ : MemTorusBesovHolder χ ϱ α u₂) :
    pamRem₁ χ ϱ X ξ Ξ (u₁ - u₂) =
      pamRem₁ χ ϱ X ξ Ξ u₁ - pamRem₁ χ ϱ X ξ Ξ u₂ := by
  simp only [pamRem₁_apply]
  rw [torusParaproduct_sub_right hLP hξ hu₁ hu₂,
    torusCommutator_sub_left hLP (by linarith) hα_hi (by linarith) (by linarith)
      hu₁ hu₂ hX hξ,
    torusProduct_sub_left hLP (by linarith : 0 < α + (2 * α - 2)) hu₁ hu₂ hΞ]
  abel

/-- Uniform $\mathcal{C}^{2\alpha - 2}$ bound on `pamRem₁`. -/
theorem exists_pamRem₁_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α : ℝ} (hα_lo : 2 / 3 < α) (hα_hi : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X ξ Ξ u : TorusDistribution 2},
      MemTorusBesovHolder χ ϱ α X → MemTorusBesovHolder χ ϱ (α - 2) ξ →
      MemTorusBesovHolder χ ϱ (2 * α - 2) Ξ → MemTorusBesovHolder χ ϱ α u →
        MemTorusBesovHolder χ ϱ (2 * α - 2) (pamRem₁ χ ϱ X ξ Ξ u) ∧
        torusBesovNorm χ ϱ (2 * α - 2) (pamRem₁ χ ϱ X ξ Ξ u) ≤
          C * torusBesovNorm χ ϱ α u *
            (torusBesovNorm χ ϱ (α - 2) ξ +
              torusBesovNorm χ ϱ α X * torusBesovNorm χ ϱ (α - 2) ξ +
              torusBesovNorm χ ϱ (2 * α - 2) Ξ) := by
  obtain ⟨Cp, hCp, hPara⟩ := exists_paraproduct_neg_const hLP (by linarith : α - 2 < 0) α
  obtain ⟨Cc, hCc, hComm⟩ := exists_gip_commutator_const hLP (by linarith : 0 < α) hα_hi
    (by linarith : α + (α - 2) < 0) (by linarith : 0 < α + α + (α - 2))
  obtain ⟨Cy, hCy, hYoung⟩ := exists_young_product_const hLP
    (by linarith : 0 < α + (2 * α - 2))
  let C : ℝ := Cp + (2 : ℝ) ^ α * Cc + Cy
  refine ⟨C, by positivity, fun {X ξ Ξ u} hX hξ hΞ hu ↦ ?_⟩
  have h1 := hPara hξ hu
  have heq1 : (α - 2) + α = 2 * α - 2 := by ring
  rw [heq1] at h1
  have h2 := hComm hu hX hξ
  have heq2 : α + α + (α - 2) = 3 * α - 2 := by ring
  rw [heq2] at h2
  have h2_mem : MemTorusBesovHolder χ ϱ (2 * α - 2) (torusCommutator χ ϱ u X ξ) :=
    h2.2.1.mono (by linarith)
  have h2_bd : torusBesovNorm χ ϱ (2 * α - 2) (torusCommutator χ ϱ u X ξ) ≤
      (2 : ℝ) ^ α * Cc * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ α X *
        torusBesovNorm χ ϱ (α - 2) ξ := by
    have hm := torusBesovNorm_le_of_le (by linarith : 2 * α - 2 ≤ 3 * α - 2) h2.2.1
    rw [show (3 * α - 2) - (2 * α - 2) = α by ring] at hm
    have := mul_le_mul_of_nonneg_left h2.2.2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ α)
    linarith
  have h3 := hYoung hu hΞ
  have hmin : min α (2 * α - 2) = 2 * α - 2 := min_eq_right (by linarith)
  rw [hmin] at h3
  refine ⟨(h1.1.add h2_mem).add h3.1, ?_⟩
  have htri1 := torusBesovNorm_add_le (2 * α - 2) (h1.1.add h2_mem) h3.1
  have htri2 := torusBesovNorm_add_le (2 * α - 2) h1.1 h2_mem
  have hu0 := torusBesovNorm_nonneg χ ϱ α u
  have hX0 := torusBesovNorm_nonneg χ ϱ α X
  have hξ0 := torusBesovNorm_nonneg χ ϱ (α - 2) ξ
  have hΞ0 := torusBesovNorm_nonneg χ ϱ (2 * α - 2) Ξ
  have h2a0 : (0 : ℝ) ≤ (2 : ℝ) ^ α := by positivity
  have hC1 : Cp * torusBesovNorm χ ϱ (α - 2) ξ * torusBesovNorm χ ϱ α u ≤
      C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ (α - 2) ξ := by
    have : Cp ≤ C := by dsimp only [C]; linarith [mul_nonneg h2a0 hCc.le]
    nlinarith [mul_nonneg hu0 hξ0]
  have hC2 : (2 : ℝ) ^ α * Cc * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ α X *
      torusBesovNorm χ ϱ (α - 2) ξ ≤
      C * torusBesovNorm χ ϱ α u *
        (torusBesovNorm χ ϱ α X * torusBesovNorm χ ϱ (α - 2) ξ) := by
    have : (2 : ℝ) ^ α * Cc ≤ C := by dsimp only [C]; linarith
    have hnn : 0 ≤ torusBesovNorm χ ϱ α u *
        (torusBesovNorm χ ϱ α X * torusBesovNorm χ ϱ (α - 2) ξ) := by positivity
    nlinarith
  have hC3 : Cy * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ (2 * α - 2) Ξ ≤
      C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ (2 * α - 2) Ξ := by
    have : Cy ≤ C := by dsimp only [C]; linarith [mul_nonneg h2a0 hCc.le]
    nlinarith [mul_nonneg hu0 hΞ0]
  dsimp only [pamRem₁]
  linarith [h1.2, h2_bd, h3.2]

/-- Difference bound on `pamRem₁` for two pairs of state and enhanced noise. -/
theorem exists_pamRem₁_diff_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α : ℝ} (hα_lo : 2 / 3 < α) (hα_hi : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 0 ≤ R →
      ∀ {X₁ ξ₁ Ξ₁ u₁ X₂ ξ₂ Ξ₂ u₂ : TorusDistribution 2},
        MemTorusBesovHolder χ ϱ α X₁ → MemTorusBesovHolder χ ϱ (α - 2) ξ₁ →
        MemTorusBesovHolder χ ϱ (2 * α - 2) Ξ₁ → MemTorusBesovHolder χ ϱ α u₁ →
        MemTorusBesovHolder χ ϱ α X₂ → MemTorusBesovHolder χ ϱ (α - 2) ξ₂ →
        MemTorusBesovHolder χ ϱ (2 * α - 2) Ξ₂ → MemTorusBesovHolder χ ϱ α u₂ →
        torusBesovNorm χ ϱ α X₁ ≤ R → torusBesovNorm χ ϱ (α - 2) ξ₁ ≤ R →
        torusBesovNorm χ ϱ (2 * α - 2) Ξ₁ ≤ R → torusBesovNorm χ ϱ α u₁ ≤ R →
        torusBesovNorm χ ϱ α X₂ ≤ R → torusBesovNorm χ ϱ (α - 2) ξ₂ ≤ R →
        torusBesovNorm χ ϱ (2 * α - 2) Ξ₂ ≤ R → torusBesovNorm χ ϱ α u₂ ≤ R →
          torusBesovNorm χ ϱ (2 * α - 2)
            (pamRem₁ χ ϱ X₁ ξ₁ Ξ₁ u₁ - pamRem₁ χ ϱ X₂ ξ₂ Ξ₂ u₂) ≤
            C * (1 + R) ^ 2 *
              (torusBesovNorm χ ϱ α (u₁ - u₂) + torusBesovNorm χ ϱ α (X₁ - X₂) +
                torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) +
                torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂)) := by
  obtain ⟨Cp, hCp, hPara⟩ := exists_paraproduct_neg_const hLP (by linarith : α - 2 < 0) α
  obtain ⟨Cc, hCc, hComm⟩ := exists_gip_commutator_const hLP (by linarith : 0 < α) hα_hi
    (by linarith : α + (α - 2) < 0) (by linarith : 0 < α + α + (α - 2))
  obtain ⟨Cy, hCy, hYoung⟩ := exists_young_product_const hLP
    (by linarith : 0 < α + (2 * α - 2))
  let C : ℝ := 2 * Cp + 3 * (2 : ℝ) ^ α * Cc + 2 * Cy
  refine ⟨C, by positivity, fun {R} hR {X₁ ξ₁ Ξ₁ u₁ X₂ ξ₂ Ξ₂ u₂}
    hX₁ hξ₁ hΞ₁ hu₁ hX₂ hξ₂ hΞ₂ hu₂
    bX₁ bξ₁ bΞ₁ bu₁ bX₂ bξ₂ bΞ₂ bu₂ ↦ ?_⟩
  have h1R : 1 ≤ 1 + R := by linarith
  have hRR : R ≤ (1 + R) ^ 2 := by nlinarith
  have hR2 : R ^ 2 ≤ (1 + R) ^ 2 := by nlinarith
  -- Split each of the three terms in `pamRem₁`
  have hpara_eq : torusParaproduct χ ϱ ξ₁ u₁ - torusParaproduct χ ϱ ξ₂ u₂ =
      torusParaproduct χ ϱ (ξ₁ - ξ₂) u₁ + torusParaproduct χ ϱ ξ₂ (u₁ - u₂) := by
    rw [torusParaproduct_sub_left hLP hξ₁ hξ₂ hu₁,
      torusParaproduct_sub_right hLP hξ₂ hu₁ hu₂]
    abel
  have hcomm_eq : torusCommutator χ ϱ u₁ X₁ ξ₁ - torusCommutator χ ϱ u₂ X₂ ξ₂ =
      torusCommutator χ ϱ (u₁ - u₂) X₁ ξ₁ +
        (torusCommutator χ ϱ u₂ (X₁ - X₂) ξ₁ +
          torusCommutator χ ϱ u₂ X₂ (ξ₁ - ξ₂)) := by
    rw [torusCommutator_sub_left hLP (by linarith) hα_hi (by linarith) (by linarith)
        hu₁ hu₂ hX₁ hξ₁,
      torusCommutator_sub_mid hLP (by linarith) hα_hi (by linarith) (by linarith)
        hu₂ hX₁ hX₂ hξ₁,
      torusCommutator_sub_right hLP (by linarith) hα_hi (by linarith) (by linarith)
        hu₂ hX₂ hξ₁ hξ₂]
    abel
  have hprod_eq : torusProduct χ ϱ u₁ Ξ₁ - torusProduct χ ϱ u₂ Ξ₂ =
      torusProduct χ ϱ (u₁ - u₂) Ξ₁ + torusProduct χ ϱ u₂ (Ξ₁ - Ξ₂) := by
    rw [torusProduct_sub_left hLP (by linarith : 0 < α + (2 * α - 2)) hu₁ hu₂ hΞ₁,
      torusProduct_sub_right hLP (by linarith : 0 < α + (2 * α - 2)) hu₂ hΞ₁ hΞ₂]
    abel
  have hsplit : pamRem₁ χ ϱ X₁ ξ₁ Ξ₁ u₁ - pamRem₁ χ ϱ X₂ ξ₂ Ξ₂ u₂ =
      (torusParaproduct χ ϱ ξ₁ u₁ - torusParaproduct χ ϱ ξ₂ u₂) +
      (torusCommutator χ ϱ u₁ X₁ ξ₁ - torusCommutator χ ϱ u₂ X₂ ξ₂) +
      (torusProduct χ ϱ u₁ Ξ₁ - torusProduct χ ϱ u₂ Ξ₂) := by
    simp only [pamRem₁_apply]; abel
  -- Bound the three parts
  have heq1 : (α - 2) + α = 2 * α - 2 := by ring
  have heq2 : α + α + (α - 2) = 3 * α - 2 := by ring
  have hmin : min α (2 * α - 2) = 2 * α - 2 := min_eq_right (by linarith)
  have hp1 := hPara (hξ₁.sub hξ₂) hu₁; rw [heq1] at hp1
  have hp2 := hPara hξ₂ (hu₁.sub hu₂); rw [heq1] at hp2
  have hc1 := hComm (hu₁.sub hu₂) hX₁ hξ₁; rw [heq2] at hc1
  have hc2 := hComm hu₂ (hX₁.sub hX₂) hξ₁; rw [heq2] at hc2
  have hc3 := hComm hu₂ hX₂ (hξ₁.sub hξ₂); rw [heq2] at hc3
  have hy1 := hYoung (hu₁.sub hu₂) hΞ₁; rw [hmin] at hy1
  have hy2 := hYoung hu₂ (hΞ₁.sub hΞ₂); rw [hmin] at hy2
  have hcm : ∀ {f g h : TorusDistribution 2},
      MemTorusBesovHolder χ ϱ (3 * α - 2) (torusCommutator χ ϱ f g h) →
      torusBesovNorm χ ϱ (3 * α - 2) (torusCommutator χ ϱ f g h) ≤
        Cc * torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ α g *
          torusBesovNorm χ ϱ (α - 2) h →
      MemTorusBesovHolder χ ϱ (2 * α - 2) (torusCommutator χ ϱ f g h) ∧
      torusBesovNorm χ ϱ (2 * α - 2) (torusCommutator χ ϱ f g h) ≤
        (2 : ℝ) ^ α * Cc * torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ α g *
          torusBesovNorm χ ϱ (α - 2) h := fun hm hb ↦ by
    refine ⟨hm.mono (by linarith), ?_⟩
    have hle := torusBesovNorm_le_of_le (by linarith : 2 * α - 2 ≤ 3 * α - 2) hm
    rw [show (3 * α - 2) - (2 * α - 2) = α by ring] at hle
    have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ α)
    linarith
  have hc1' := hcm hc1.2.1 hc1.2.2
  have hc2' := hcm hc2.2.1 hc2.2.2
  have hc3' := hcm hc3.2.1 hc3.2.2
  have hp_mem : MemTorusBesovHolder χ ϱ (2 * α - 2)
      (torusParaproduct χ ϱ ξ₁ u₁ - torusParaproduct χ ϱ ξ₂ u₂) := by
    rw [hpara_eq]; exact hp1.1.add hp2.1
  have hc_mem : MemTorusBesovHolder χ ϱ (2 * α - 2)
      (torusCommutator χ ϱ u₁ X₁ ξ₁ - torusCommutator χ ϱ u₂ X₂ ξ₂) := by
    rw [hcomm_eq]; exact hc1'.1.add (hc2'.1.add hc3'.1)
  have hy_mem : MemTorusBesovHolder χ ϱ (2 * α - 2)
      (torusProduct χ ϱ u₁ Ξ₁ - torusProduct χ ϱ u₂ Ξ₂) := by
    rw [hprod_eq]; exact hy1.1.add hy2.1
  rw [hsplit]
  have ht1 := torusBesovNorm_add_le (2 * α - 2) (hp_mem.add hc_mem) hy_mem
  have ht2 := torusBesovNorm_add_le (2 * α - 2) hp_mem hc_mem
  have htp : torusBesovNorm χ ϱ (2 * α - 2)
      (torusParaproduct χ ϱ ξ₁ u₁ - torusParaproduct χ ϱ ξ₂ u₂) ≤
      Cp * R * (torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) +
        torusBesovNorm χ ϱ α (u₁ - u₂)) := by
    rw [hpara_eq]
    have ht := torusBesovNorm_add_le (2 * α - 2) hp1.1 hp2.1
    have hdu := torusBesovNorm_nonneg χ ϱ α (u₁ - u₂)
    have hdξ := torusBesovNorm_nonneg χ ϱ (α - 2) (ξ₁ - ξ₂)
    have h1 : Cp * torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) * torusBesovNorm χ ϱ α u₁ ≤
        Cp * R * torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) := by
      have := mul_le_mul_of_nonneg_left bu₁ (mul_nonneg hCp.le hdξ); linarith
    have h2 : Cp * torusBesovNorm χ ϱ (α - 2) ξ₂ * torusBesovNorm χ ϱ α (u₁ - u₂) ≤
        Cp * R * torusBesovNorm χ ϱ α (u₁ - u₂) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bξ₂ hCp.le) hdu; linarith
    linarith [hp1.2, hp2.2]
  have htc : torusBesovNorm χ ϱ (2 * α - 2)
      (torusCommutator χ ϱ u₁ X₁ ξ₁ - torusCommutator χ ϱ u₂ X₂ ξ₂) ≤
      (2 : ℝ) ^ α * Cc * R ^ 2 *
        (torusBesovNorm χ ϱ α (u₁ - u₂) + torusBesovNorm χ ϱ α (X₁ - X₂) +
          torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂)) := by
    rw [hcomm_eq]
    have htA := torusBesovNorm_add_le (2 * α - 2) hc1'.1 (hc2'.1.add hc3'.1)
    have htB := torusBesovNorm_add_le (2 * α - 2) hc2'.1 hc3'.1
    have h2aC : 0 ≤ (2 : ℝ) ^ α * Cc := by positivity
    have hdu := torusBesovNorm_nonneg χ ϱ α (u₁ - u₂)
    have hdX := torusBesovNorm_nonneg χ ϱ α (X₁ - X₂)
    have hdξ := torusBesovNorm_nonneg χ ϱ (α - 2) (ξ₁ - ξ₂)
    have hX10 := torusBesovNorm_nonneg χ ϱ α X₁
    have hX20 := torusBesovNorm_nonneg χ ϱ α X₂
    have hu20 := torusBesovNorm_nonneg χ ϱ α u₂
    have hξ10 := torusBesovNorm_nonneg χ ϱ (α - 2) ξ₁
    have h1 : torusBesovNorm χ ϱ α X₁ * torusBesovNorm χ ϱ (α - 2) ξ₁ ≤ R ^ 2 := by
      rw [sq]; exact mul_le_mul bX₁ bξ₁ hξ10 hR
    have h2 : torusBesovNorm χ ϱ α u₂ * torusBesovNorm χ ϱ (α - 2) ξ₁ ≤ R ^ 2 := by
      rw [sq]; exact mul_le_mul bu₂ bξ₁ hξ10 hR
    have h3 : torusBesovNorm χ ϱ α u₂ * torusBesovNorm χ ϱ α X₂ ≤ R ^ 2 := by
      rw [sq]; exact mul_le_mul bu₂ bX₂ hX20 hR
    have hb1 : (2 : ℝ) ^ α * Cc * torusBesovNorm χ ϱ α (u₁ - u₂) *
        torusBesovNorm χ ϱ α X₁ * torusBesovNorm χ ϱ (α - 2) ξ₁ ≤
        (2 : ℝ) ^ α * Cc * R ^ 2 * torusBesovNorm χ ϱ α (u₁ - u₂) := by
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg h2aC hdu); linarith
    have hb2 : (2 : ℝ) ^ α * Cc * torusBesovNorm χ ϱ α u₂ *
        torusBesovNorm χ ϱ α (X₁ - X₂) * torusBesovNorm χ ϱ (α - 2) ξ₁ ≤
        (2 : ℝ) ^ α * Cc * R ^ 2 * torusBesovNorm χ ϱ α (X₁ - X₂) := by
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg h2aC hdX); linarith
    have hb3 : (2 : ℝ) ^ α * Cc * torusBesovNorm χ ϱ α u₂ *
        torusBesovNorm χ ϱ α X₂ * torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) ≤
        (2 : ℝ) ^ α * Cc * R ^ 2 * torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) := by
      have := mul_le_mul_of_nonneg_left h3 (mul_nonneg h2aC hdξ); linarith
    linarith [hc1'.2, hc2'.2, hc3'.2]
  have hty : torusBesovNorm χ ϱ (2 * α - 2)
      (torusProduct χ ϱ u₁ Ξ₁ - torusProduct χ ϱ u₂ Ξ₂) ≤
      Cy * R * (torusBesovNorm χ ϱ α (u₁ - u₂) +
        torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂)) := by
    rw [hprod_eq]
    have ht := torusBesovNorm_add_le (2 * α - 2) hy1.1 hy2.1
    have hdu := torusBesovNorm_nonneg χ ϱ α (u₁ - u₂)
    have hdΞ := torusBesovNorm_nonneg χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂)
    have h1 : Cy * torusBesovNorm χ ϱ α (u₁ - u₂) *
        torusBesovNorm χ ϱ (2 * α - 2) Ξ₁ ≤
        Cy * R * torusBesovNorm χ ϱ α (u₁ - u₂) := by
      have := mul_le_mul_of_nonneg_left bΞ₁ (mul_nonneg hCy.le hdu); linarith
    have h2 : Cy * torusBesovNorm χ ϱ α u₂ *
        torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂) ≤
        Cy * R * torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bu₂ hCy.le) hdΞ; linarith
    linarith [hy1.2, hy2.2]
  set D : ℝ := torusBesovNorm χ ϱ α (u₁ - u₂) + torusBesovNorm χ ϱ α (X₁ - X₂) +
    torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) +
    torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂)
  have hdu := torusBesovNorm_nonneg χ ϱ α (u₁ - u₂)
  have hdX := torusBesovNorm_nonneg χ ϱ α (X₁ - X₂)
  have hdξ := torusBesovNorm_nonneg χ ϱ (α - 2) (ξ₁ - ξ₂)
  have hdΞ := torusBesovNorm_nonneg χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂)
  have hD0 : 0 ≤ D := by positivity
  have h2aC : 0 ≤ (2 : ℝ) ^ α * Cc := by positivity
  have hp_le : Cp * R * (torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂) +
      torusBesovNorm χ ϱ α (u₁ - u₂)) ≤ Cp * (1 + R) ^ 2 * D :=
    mul_le_mul (mul_le_mul_of_nonneg_left hRR hCp.le)
      (by dsimp only [D]; linarith) (by positivity) (by positivity)
  have hc_le : (2 : ℝ) ^ α * Cc * R ^ 2 *
      (torusBesovNorm χ ϱ α (u₁ - u₂) + torusBesovNorm χ ϱ α (X₁ - X₂) +
        torusBesovNorm χ ϱ (α - 2) (ξ₁ - ξ₂)) ≤
      (2 : ℝ) ^ α * Cc * (1 + R) ^ 2 * D :=
    mul_le_mul (mul_le_mul_of_nonneg_left hR2 h2aC)
      (by dsimp only [D]; linarith) (by positivity) (by positivity)
  have hy_le : Cy * R * (torusBesovNorm χ ϱ α (u₁ - u₂) +
      torusBesovNorm χ ϱ (2 * α - 2) (Ξ₁ - Ξ₂)) ≤ Cy * (1 + R) ^ 2 * D :=
    mul_le_mul (mul_le_mul_of_nonneg_left hRR hCy.le)
      (by dsimp only [D]; linarith) (by positivity) (by positivity)
  have hCsum : (Cp + (2 : ℝ) ^ α * Cc + Cy) * (1 + R) ^ 2 * D ≤ C * (1 + R) ^ 2 * D := by
    have hle : Cp + (2 : ℝ) ^ α * Cc + Cy ≤ C := by dsimp only [C]; linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (by positivity)) hD0
  linarith

/-- **Under standard Lean axioms, smooth-noise consistency** of the PAM renormalized product: when
$\xi \in C^\infty(\mathbb{T}^2)$, $X = (1 - \Delta)^{-1}\xi$,
$\Xi = X \circ \xi - c$, and $u = u \prec X + u^\sharp$ with $u \in \mathcal{C}^\alpha$,
$u^\sharp \in \mathcal{C}^{2\alpha}$, we have
$u \diamond \widehat{\xi} = u \cdot (\xi - c)$. -/
theorem pamRenormalizedProduct_eq_smooth_pam {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α : ℝ} (hα_lo : 2 / 3 < α) (hα_hi : α < 1)
    {ξ u uSharp : TorusDistribution 2} (c : ℝ)
    (hξ : IsSmoothTorusDist ξ) (hu : MemTorusBesovHolder χ ϱ α u)
    (huS : MemTorusBesovHolder χ ϱ (2 * α) uSharp)
    (hpara : u = torusParaproduct χ ϱ u (torusBesselInv ξ) + uSharp) :
    pamRenormalizedProduct χ ϱ (torusBesselInv ξ) ξ
      (torusResonant χ ϱ (torusBesselInv ξ) ξ - TorusDistribution.ofRealConst c) u u uSharp =
      torusProduct χ ϱ u (ξ - TorusDistribution.ofRealConst c) := by
  set X := torusBesselInv ξ
  have hX_sm : IsSmoothTorusDist X := isSmoothTorusDist_torusBesselInv hξ
  have hX_α : MemTorusBesovHolder χ ϱ α X := hX_sm.memTorusBesovHolder hLP α
  have hξ_1 : MemTorusBesovHolder χ ϱ 1 ξ := hξ.memTorusBesovHolder hLP 1
  have hξ_pos : MemTorusBesovHolder χ ϱ (1 - α) ξ := hξ.memTorusBesovHolder hLP (1 - α)
  have hc_1 : MemTorusBesovHolder χ ϱ 1 (TorusDistribution.ofRealConst c) :=
    (isSmoothTorusDist_ofRealConst c).memTorusBesovHolder hLP 1
  have hXξ_1 : MemTorusBesovHolder χ ϱ 1 (torusResonant χ ϱ X ξ) := by
    obtain ⟨_, _, hRes⟩ := exists_resonant_const hLP (by linarith : 0 < α + (1 - α))
    simpa only [show α + (1 - α) = 1 by ring] using (hRes hX_α hξ_pos).2.1
  have hcomm := pamComm_eq_smooth hLP (by linarith : 0 < α) hα_hi
    (by linarith : α + (α - 2) < 0) (by linarith : 0 < α + α + (α - 2)) hu hX_α hξ
  obtain ⟨_, _, hP⟩ := exists_paraproduct_pos_const hLP (by linarith : 0 < α) α
  have huX_α : MemTorusBesovHolder χ ϱ α (torusParaproduct χ ϱ u X) := (hP hu hX_α).1
  have hres_add : torusResonant χ ϱ u ξ =
      torusResonant χ ϱ (torusParaproduct χ ϱ u X) ξ + torusResonant χ ϱ uSharp ξ := by
    conv_lhs => rw [hpara]
    exact torusResonant_add_left hLP (by linarith : 0 < α + 1) huX_α
      (huS.mono (by linarith : α ≤ 2 * α)) hξ_1
  have hprod_sub1 := torusProduct_sub_right hLP (by linarith : 0 < α + 1) hu hXξ_1 hc_1
  have hprod_sub2 := torusProduct_sub_right hLP (by linarith : 0 < α + 1) hu hξ_1 hc_1
  rw [pamRenormalizedProduct_apply, hcomm, hprod_sub1, hprod_sub2]
  conv_rhs => rw [torusProduct_def, hres_add]
  abel

end PamRenormalizedProduct

end ProbabilityTheory
