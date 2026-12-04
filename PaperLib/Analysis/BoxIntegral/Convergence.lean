module

public import PaperLib.Analysis.BoxIntegral.Hierarchy

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Monotone, Beppo Levi, and Pratt–Gordon Sandwich Convergence for Box Integrals

This module develops the monotone, series, and dominated convergence theorems for multidimensional
non-Riemann gauge integrals (`l.bRiemann = false`, encompassing McShane, Henstock–Kurzweil, and
generalized Perron `GP` integration) and their oriented one-dimensional Henstock–Kurzweil
counterparts:

1. **Measurability-free monotone, antitone, and Beppo Levi series convergence**: over any global
   nonnegative scalar box-additive volume `v : ι →ᵇᵃ ℝ` (`∀ J, 0 ≤ v J`), if a pointwise
   nondecreasing sequence `f n : (ι → ℝ) → ℝ` on `Box.Icc I` converges pointwise on `Box.Icc I` to
   `g` and each `f n` has `l`-box integral `y n`, then `y` is nondecreasing and `g` is
   `l`-integrable on `I` if and only if `Set.range y` is bounded above; when bounded above,
   `y n → sSup (Set.range y)` and `g` has `l`-box integral `sSup (Set.range y)`. Neither
   measurability nor absolute integrability of `f n` is assumed, and the proof combines a diagonal
   convergence gauge with fiberwise Saks–Henstock subbox estimates. Dualizing yields antitone
   convergence to `sInf (Set.range y)`, and summing partial sums yields Beppo Levi term-by-term
   series integration.
2. **Pratt–Gordon sandwich dominated convergence around conditional baselines**: for any locally
   finite measure `μ` on `ι → ℝ` and any non-Riemann regime `l`, if `α, ω : (ι → ℝ) → ℝ` are
   `l`-box integrable on `I` (not necessarily Lebesgue integrable individually) with `ω - α`
   `μ|_I`-almost everywhere measurable, and a sequence `f n` satisfies `α x ≤ f n x ≤ ω x` on
   `Box.Icc I`, `f n - α` `μ|_I`-almost everywhere measurable, and `f n x → g x` `μ|_I`-almost
   everywhere, then `ω - α` is Lebesgue integrable on `I`, every `f n` and `g` are `l`-box
   integrable on `I`, and `integral I l (f n) → integral I l g`.
3. **Oriented interval specializations and non-Lebesgue sandwich witness**: one-dimensional
   oriented Henstock–Kurzweil monotone and sandwich convergence theorems on arbitrary endpoint
   pairs, together with an explicit conditional witness on `intervalBox 0 1 zero_lt_one` built from
   `oscillatoryDerivBoxFun` ($w'(x_0)$ for $w(t) = t^2 \sin(t^{-2})$) and $x_0^n$, where none of
   the minorant, majorant, approximants, or limit belongs to $L^1((0, 1])$, yet the Henstock
   integrals equal $\sin 1 + (n + 1)^{-1}$ and converge to $\sin 1$.

## Main declarations

- `BoxIntegral.HasIntegral.nonneg_of_forall_nonneg`,
  `BoxIntegral.HasIntegral.le_of_forall_le`,
  `BoxIntegral.integral_le_integral_of_forall_le`: order monotonicity of box integrals over
  arbitrary nonnegative scalar box-additive volumes.
- `BoxIntegral.monotone_of_hasIntegral_monotone`,
  `BoxIntegral.bddAbove_range_of_hasIntegral_monotone`,
  `BoxIntegral.tendsto_sSup_of_hasIntegral_monotone`,
  `BoxIntegral.hasIntegral_sSup_of_monotone`,
  `BoxIntegral.integrable_of_monotone_tendsto_iff_bddAbove`,
  `BoxIntegral.hasIntegral_of_monotone_tendsto`: measurability-free monotone convergence theorem
  and boundedness `iff` criterion for non-Riemann box integrals.
- `BoxIntegral.antitone_of_hasIntegral_antitone`,
  `BoxIntegral.bddBelow_range_of_hasIntegral_antitone`,
  `BoxIntegral.tendsto_sInf_of_hasIntegral_antitone`,
  `BoxIntegral.hasIntegral_sInf_of_antitone`,
  `BoxIntegral.integrable_of_antitone_tendsto_iff_bddBelow`,
  `BoxIntegral.hasIntegral_of_antitone_tendsto`: measurability-free antitone convergence theorem.
- `BoxIntegral.hasIntegral_of_hasSum_nonneg`,
  `BoxIntegral.integrable_tsum_of_nonneg`,
  `BoxIntegral.integral_tsum_of_nonneg`: Beppo Levi nonnegative series integration over nonnegative
  scalar box-additive volumes.
- `BoxIntegral.integrableOn_sub_of_sandwich`,
  `BoxIntegral.integrable_seq_of_sandwich`,
  `BoxIntegral.integrable_limit_of_sandwich`,
  `BoxIntegral.tendsto_integral_of_sandwich`,
  `BoxIntegral.hasIntegral_tendsto_of_sandwich`: Pratt–Gordon sandwich dominated convergence
  theorem around conditionally gauge-integrable minorants and majorants.
- `BoxIntegral.hasHenstockIntervalIntegral_of_monotone_tendsto`,
  `BoxIntegral.hasHenstockIntervalIntegral_tendsto_of_sandwich`: oriented one-dimensional
  Henstock–Kurzweil monotone and sandwich convergence theorems.
- `BoxIntegral.oscillatoryPowBoxSeq`,
  `BoxIntegral.not_integrableOn_oscillatoryDerivBoxFun_add_one`,
  `BoxIntegral.not_integrableOn_oscillatoryPowBoxSeq`,
  `BoxIntegral.hasIntegral_henstock_oscillatoryPowBoxSeq`,
  `BoxIntegral.tendsto_integral_henstock_oscillatoryPowBoxSeq`: explicit non-Lebesgue sandwich
  convergence witness on `(0, 1]`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Finset
open scoped NNReal ENNReal Topology BoxIntegral

namespace BoxIntegral

/-! ### Order monotonicity over nonnegative scalar box-additive volumes -/

section OrderMonotonicity

variable {ι : Type*} [Fintype ι]

/-- Over a global nonnegative scalar box-additive volume `v` (`∀ J, 0 ≤ v J`), any function `f`
that is nonnegative on `Box.Icc I` and has `l`-box integral `y` on `I` satisfies `0 ≤ y`. -/
theorem HasIntegral.nonneg_of_forall_nonneg {l : IntegrationParams} {I : Box ι}
    {v : ι →ᵇᵃ ℝ} {f : (ι → ℝ) → ℝ} {y : ℝ}
    (hf : HasIntegral I l f v.toSMul y) (hv : ∀ J, 0 ≤ v J)
    (hf0 : ∀ x ∈ Box.Icc I, 0 ≤ f x) : 0 ≤ y := by
  refine ge_of_tendsto' hf.tendsto fun π ↦ Finset.sum_nonneg fun J _ ↦ ?_
  rw [BoxAdditiveMap.toSMul_apply, smul_eq_mul]
  exact mul_nonneg (hv J) (hf0 (π.tag J) (π.tag_mem_Icc J))

/-- Over a global nonnegative scalar box-additive volume `v`, pointwise inequality
`f₁ x ≤ f₂ x` on `Box.Icc I` passes to the `l`-box integral values `y₁ ≤ y₂`. -/
theorem HasIntegral.le_of_forall_le {l : IntegrationParams} {I : Box ι}
    {v : ι →ᵇᵃ ℝ} {f₁ f₂ : (ι → ℝ) → ℝ} {y₁ y₂ : ℝ}
    (hf₁ : HasIntegral I l f₁ v.toSMul y₁) (hf₂ : HasIntegral I l f₂ v.toSMul y₂)
    (hv : ∀ J, 0 ≤ v J) (hle : ∀ x ∈ Box.Icc I, f₁ x ≤ f₂ x) : y₁ ≤ y₂ := by
  have hsub : 0 ≤ y₂ - y₁ :=
    (hf₂.sub hf₁).nonneg_of_forall_nonneg hv fun x hx ↦ sub_nonneg.mpr (hle x hx)
  linarith

/-- Over a global nonnegative scalar box-additive volume `v`, if `f₁` and `f₂` are `l`-integrable
on `I` with `f₁ x ≤ f₂ x` on `Box.Icc I`, then
`integral I l f₁ v.toSMul ≤ integral I l f₂ v.toSMul`. -/
theorem integral_le_integral_of_forall_le {l : IntegrationParams} {I : Box ι}
    {v : ι →ᵇᵃ ℝ} {f₁ f₂ : (ι → ℝ) → ℝ}
    (hf₁ : Integrable I l f₁ v.toSMul) (hf₂ : Integrable I l f₂ v.toSMul)
    (hv : ∀ J, 0 ≤ v J) (hle : ∀ x ∈ Box.Icc I, f₁ x ≤ f₂ x) :
    integral I l f₁ v.toSMul ≤ integral I l f₂ v.toSMul :=
  hf₁.hasIntegral.le_of_forall_le hf₂.hasIntegral hv hle

end OrderMonotonicity

/-! ### Monotone, antitone, and Beppo Levi convergence for non-Riemann box integrals -/

section MonotoneConvergence

variable {ι : Type*} [Fintype ι]

/-- Partial dyadic geometric sum bound: for `ε ≥ 0` and any finite set `A : Finset ℕ`,
`∑ k ∈ A, ε / 2 ^ (k + 1) ≤ ε`. -/
private lemma sum_dyadic_le {ε : ℝ} (hε : 0 ≤ ε) (A : Finset ℕ) :
    (∑ k ∈ A, ε / (2 : ℝ) ^ (k + 1)) ≤ ε := by
  have hterm (k : ℕ) : ε / (2 : ℝ) ^ (k + 1) = ε / 2 / (2 : ℝ) ^ k := by
    rw [pow_succ', div_div, mul_comm (2 : ℝ)]
  simp_rw [hterm]
  exact sum_le_hasSum A (fun k _ ↦ by positivity) (hasSum_geometric_two' ε)

/-- If `n ↦ f n x` is monotone nondecreasing for each `x ∈ Box.Icc I` and each `f n` has `l`-box
integral `y n` on `I` with respect to a nonnegative box-additive volume `v`, then `y` is monotone
nondecreasing. -/
theorem monotone_of_hasIntegral_monotone {l : IntegrationParams} {I : Box ι}
    {v : ι →ᵇᵃ ℝ} {f : ℕ → (ι → ℝ) → ℝ} {y : ℕ → ℝ} (hv : ∀ J, 0 ≤ v J)
    (hmono : ∀ x ∈ Box.Icc I, Monotone fun n ↦ f n x)
    (hint : ∀ n, HasIntegral I l (f n) v.toSMul (y n)) :
    Monotone y :=
  fun m n hmn ↦ (hint m).le_of_forall_le (hint n) hv fun x hx ↦ hmono x hx hmn

/-- If `n ↦ f n x` converges pointwise to `g x` from below on `Box.Icc I`, each `f n` has `l`-box
integral `y n`, and `g` has `l`-box integral `Z` over a nonnegative volume `v`, then `y n ≤ Z` for
all `n` and `Set.range y` is bounded above. -/
theorem bddAbove_range_of_hasIntegral_monotone {l : IntegrationParams} {I : Box ι}
    {v : ι →ᵇᵃ ℝ} {f : ℕ → (ι → ℝ) → ℝ} {g : (ι → ℝ) → ℝ} {y : ℕ → ℝ} {Z : ℝ}
    (hv : ∀ J, 0 ≤ v J) (hmono : ∀ x ∈ Box.Icc I, Monotone fun n ↦ f n x)
    (htend : ∀ x ∈ Box.Icc I, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hint : ∀ n, HasIntegral I l (f n) v.toSMul (y n))
    (hg : HasIntegral I l g v.toSMul Z) :
    (∀ n, y n ≤ Z) ∧ BddAbove (Set.range y) := by
  have hle (n : ℕ) : y n ≤ Z := by
    refine (hint n).le_of_forall_le hg hv fun x hx ↦ ?_
    exact ge_of_tendsto (htend x hx)
      ( eventually_ge_atTop n |>.mono fun k hk ↦ hmono x hx hk )
  exact ⟨hle, ⟨Z, by rintro _ ⟨n, rfl⟩; exact hle n⟩⟩

/-- When `y` is the sequence of `l`-box integrals of a pointwise nondecreasing sequence `f n` over
a nonnegative volume `v` and `Set.range y` is bounded above, `y n` converges to
`sSup (Set.range y)`. -/
theorem tendsto_sSup_of_hasIntegral_monotone {l : IntegrationParams} {I : Box ι}
    {v : ι →ᵇᵃ ℝ} {f : ℕ → (ι → ℝ) → ℝ} {y : ℕ → ℝ} (hv : ∀ J, 0 ≤ v J)
    (hmono : ∀ x ∈ Box.Icc I, Monotone fun n ↦ f n x)
    (hint : ∀ n, HasIntegral I l (f n) v.toSMul (y n))
    (hbdd : BddAbove (Set.range y)) :
    Tendsto y atTop (𝓝 (sSup (Set.range y))) := by
  rw [sSup_range]
  exact tendsto_atTop_ciSup (monotone_of_hasIntegral_monotone hv hmono hint) hbdd

/-- **Monotone convergence theorem for non-Riemann box integrals**: for any non-Riemann regime `l`
(`l.bRiemann = false`) and any global nonnegative scalar box-additive volume `v`, if `f n` is
monotone nondecreasing and converges pointwise to `g` on `Box.Icc I`, each `f n` has `l`-box
integral `y n` on `I`, and `Set.range y` is bounded above, then `g` has `l`-box integral
`sSup (Set.range y)` on `I` (with zero measurability or absolute-integrability hypotheses). -/
theorem hasIntegral_sSup_of_monotone {l : IntegrationParams} (hl : l.bRiemann = false)
    {I : Box ι} {v : ι →ᵇᵃ ℝ} {f : ℕ → (ι → ℝ) → ℝ} {g : (ι → ℝ) → ℝ} {y : ℕ → ℝ}
    (hv : ∀ J, 0 ≤ v J)
    (hmono : ∀ x ∈ Box.Icc I, Monotone fun n ↦ f n x)
    (htend : ∀ x ∈ Box.Icc I, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hint : ∀ n, HasIntegral I l (f n) v.toSMul (y n))
    (hbdd : BddAbove (Set.range y)) :
    HasIntegral I l g v.toSMul (sSup (Set.range y)) := by
  set Y : ℝ := sSup (Set.range y)
  have hy_le_Y (n : ℕ) : y n ≤ Y := le_csSup hbdd ⟨n, rfl⟩
  have hfx_le_g {x : ι → ℝ} (hx : x ∈ Box.Icc I) (n : ℕ) : f n x ≤ g x :=
    ge_of_tendsto (htend x hx) ((eventually_ge_atTop n).mono fun k hk ↦ hmono x hx hk)
  let hf : ∀ n, Integrable I l (f n) v.toSMul := fun n ↦ (hint n).integrable
  have hIntEq (n : ℕ) : integral I l (f n) v.toSMul = y n := (hint n).integral_eq
  refine HasIntegral.of_mul (v I + 2) fun ε hε ↦ ?_
  obtain ⟨_, ⟨N₀, rfl⟩, hN₀⟩ : ∃ z ∈ Set.range y, Y - ε < z :=
    exists_lt_of_lt_csSup (Set.range_nonempty y) (by linarith)
  let δ : ℕ → ℝ := fun k ↦ ε / (2 : ℝ) ^ (k + 1)
  have hδ_pos (k : ℕ) : 0 < δ k := div_pos hε (pow_pos zero_lt_two (k + 1))
  have hex_m (x : ι → ℝ) (hx : x ∈ Box.Icc I) : ∃ m ≥ N₀, g x - f m x ≤ ε := by
    have hev : ∀ᶠ m in atTop, m ≥ N₀ ∧ dist (f m x) (g x) ≤ ε :=
      (eventually_ge_atTop N₀).and ((htend x hx).eventually (closedBall_mem_nhds (g x) hε))
    obtain ⟨m, hmN₀, hmd⟩ := hev.exists
    refine ⟨m, hmN₀, ?_⟩
    have habs : |f m x - g x| ≤ ε := by simpa only [Real.dist_eq] using hmd
    linarith [abs_le.mp habs]
  choose! m _ hm_sub using hex_m
  have hm_approx {x : ι → ℝ} (hx : x ∈ Box.Icc I) : g x ≤ f (m x) x + ε := by
    linarith [hm_sub x hx]
  let r : ℝ≥0 → (ι → ℝ) → Ioi (0 : ℝ) := fun c x ↦
    min ((hf N₀).convergenceR ε c x) ((hf (m x)).convergenceR (δ (m x)) c x)
  refine ⟨r, fun _ ↦ l.rCond_of_bRiemann_eq_false hl, fun c π hπ hπp ↦ ?_⟩
  rw [Real.dist_eq, abs_le]
  constructor
  · -- Lower bound via `f N₀ ≤ g` on `Box.Icc I`
    have hπN₀ : l.MemBaseSet I c ((hf N₀).convergenceR ε c) π :=
      hπ.mono I le_rfl le_rfl fun x _ ↦ min_le_left _ _
    have hdistN₀ : |integralSum (f N₀) v.toSMul π - y N₀| ≤ ε := by
      simpa only [Real.dist_eq, hIntEq N₀] using
        (hf N₀).dist_integralSum_integral_le_of_memBaseSet hε hπN₀ hπp
    have hSumLe : integralSum (f N₀) v.toSMul π ≤ integralSum g v.toSMul π := by
      refine Finset.sum_le_sum fun J _ ↦ ?_
      rw [BoxAdditiveMap.toSMul_apply, BoxAdditiveMap.toSMul_apply, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hfx_le_g (π.tag_mem_Icc J) N₀) (hv J)
    have hvI : 0 ≤ v I * ε := mul_nonneg (hv I) hε.le
    linarith [abs_le.mp hdistN₀]
  · -- Upper bound via fiberwise Saks–Henstock over active indices `A = image (m ∘ π.tag)`
    have hStep1 : integralSum g v.toSMul π ≤
        (∑ J ∈ π.boxes, v J * f (m (π.tag J)) (π.tag J)) + v I * ε := by
      have h1 : integralSum g v.toSMul π ≤
          ∑ J ∈ π.boxes, (v J * f (m (π.tag J)) (π.tag J) + v J * ε) := by
        refine Finset.sum_le_sum fun J _ ↦ ?_
        rw [BoxAdditiveMap.toSMul_apply, smul_eq_mul, ← mul_add]
        exact mul_le_mul_of_nonneg_left (hm_approx (π.tag_mem_Icc J)) (hv J)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, v.sum_partition_boxes le_top hπp] at h1
      exact h1
    let A : Finset ℕ := π.boxes.image fun J ↦ m (π.tag J)
    let M : ℕ := A.sup id
    have hk_le_M {k : ℕ} (hk : k ∈ A) : k ≤ M := Finset.le_sup (f := id) hk
    have hFiber (k : ℕ) (hk : k ∈ A) :
        (∑ J ∈ (π.filter fun J ↦ m (π.tag J) = k).boxes, v J * f (m (π.tag J)) (π.tag J)) ≤
          (∑ J ∈ (π.filter fun J ↦ m (π.tag J) = k).boxes, integral J l (f M) v.toSMul) +
            δ k := by
      set πk : TaggedPrepartition I := π.filter fun J ↦ m (π.tag J) = k
      have hm_eq (J : Box ι) (hJ : J ∈ πk) : m (π.tag J) = k :=
        (π.mem_filter.mp hJ).2
      have hπk_base : l.MemBaseSet I c ((hf k).convergenceR (δ k) c) πk := by
        refine (hπ.filter _).mono' I le_rfl le_rfl fun J hJ ↦ ?_
        have hmk : m (π.tag J) = k := hm_eq J hJ
        calc
          (r c (πk.tag J) : ℝ) = (r c (π.tag J) : ℝ) := rfl
          _ ≤ ((hf (m (π.tag J))).convergenceR (δ (m (π.tag J))) c (π.tag J) : ℝ) :=
              min_le_right _ _
          _ = ((hf k).convergenceR (δ k) c (πk.tag J) : ℝ) := by rw [hmk]; rfl
      have hSH : |integralSum (f k) v.toSMul πk -
          ∑ J ∈ πk.boxes, integral J l (f k) v.toSMul| ≤ δ k := by
        simpa only [Real.dist_eq] using
          (hf k).dist_integralSum_sum_integral_le_of_memBaseSet (hδ_pos k) hπk_base
      have hSumEq :
          (∑ J ∈ πk.boxes, v J * f (m (π.tag J)) (π.tag J)) =
            integralSum (f k) v.toSMul πk := by
        refine Finset.sum_congr rfl fun J hJ ↦ ?_
        have hmk : m (π.tag J) = k := hm_eq J hJ
        simp only [BoxAdditiveMap.toSMul_apply, smul_eq_mul, πk,
          TaggedPrepartition.filter_tag, hmk]
      have hMonoSub :
          (∑ J ∈ πk.boxes, integral J l (f k) v.toSMul) ≤
            ∑ J ∈ πk.boxes, integral J l (f M) v.toSMul := by
        refine Finset.sum_le_sum fun J hJ ↦ ?_
        have hJI : J ≤ I := πk.le_of_mem' J hJ
        exact integral_le_integral_of_forall_le ((hf k).to_subbox hJI) ((hf M).to_subbox hJI) hv
          fun x hx ↦ hmono x (Box.le_iff_Icc.mp hJI hx) (hk_le_M hk)
      rw [hSumEq]
      linarith [(abs_le.mp hSH).2]
    have hDiagSum :
        (∑ J ∈ π.boxes, v J * f (m (π.tag J)) (π.tag J)) ≤ Y + ε := by
      have hFib1 : (∑ J ∈ π.boxes, v J * f (m (π.tag J)) (π.tag J)) =
          ∑ k ∈ A, ∑ J ∈ (π.filter fun J ↦ m (π.tag J) = k).boxes,
            v J * f (m (π.tag J)) (π.tag J) := by
        have hraw := (π.toPrepartition.sum_fiberwise (fun J ↦ m (π.tag J))
          (fun J ↦ v J * f (m (π.tag J)) (π.tag J))).symm
        refine hraw.trans
          (Finset.sum_congr (by ext k; simp only [A, Finset.mem_image]) fun k _ ↦ rfl)
      have hFib2 : (∑ k ∈ A, ∑ J ∈ (π.filter fun J ↦ m (π.tag J) = k).boxes,
          integral J l (f M) v.toSMul) =
          ∑ J ∈ π.boxes, integral J l (f M) v.toSMul := by
        have hraw := π.toPrepartition.sum_fiberwise (fun J ↦ m (π.tag J))
          (fun J ↦ integral J l (f M) v.toSMul)
        refine (Finset.sum_congr (by ext k; simp only [A, Finset.mem_image]) fun k _ ↦ rfl).trans
          hraw
      calc
        (∑ J ∈ π.boxes, v J * f (m (π.tag J)) (π.tag J))
          = ∑ k ∈ A, ∑ J ∈ (π.filter fun J ↦ m (π.tag J) = k).boxes,
              v J * f (m (π.tag J)) (π.tag J) := hFib1
        _ ≤ ∑ k ∈ A,
              ((∑ J ∈ (π.filter fun J ↦ m (π.tag J) = k).boxes,
                integral J l (f M) v.toSMul) + δ k) := Finset.sum_le_sum hFiber
        _ = (∑ k ∈ A, ∑ J ∈ (π.filter fun J ↦ m (π.tag J) = k).boxes,
              integral J l (f M) v.toSMul) + ∑ k ∈ A, δ k := Finset.sum_add_distrib
        _ = (∑ J ∈ π.boxes, integral J l (f M) v.toSMul) + ∑ k ∈ A, δ k := by rw [hFib2]
        _ = y M + ∑ k ∈ A, δ k := by
            have hPartSum : (∑ J ∈ π.boxes, integral J l (f M) v.toSMul) =
                integral I l (f M) v.toSMul :=
              (hf M).toBoxAdditive.sum_partition_boxes le_rfl hπp
            rw [hPartSum, hIntEq M]
        _ ≤ Y + ε := add_le_add (hy_le_Y M) (sum_dyadic_le hε.le A)
    linarith

/-- **Monotone integrability characterization**: for any non-Riemann regime `l` and any global
nonnegative scalar box-additive volume `v`, if `f n` is monotone nondecreasing and converges
pointwise to `g` on `Box.Icc I` with `l`-box integrals `y n`, then `g` is `l`-integrable on `I`
if and only if `Set.range y` is bounded above. -/
theorem integrable_of_monotone_tendsto_iff_bddAbove {l : IntegrationParams}
    (hl : l.bRiemann = false) {I : Box ι} {v : ι →ᵇᵃ ℝ}
    {f : ℕ → (ι → ℝ) → ℝ} {g : (ι → ℝ) → ℝ} {y : ℕ → ℝ} (hv : ∀ J, 0 ≤ v J)
    (hmono : ∀ x ∈ Box.Icc I, Monotone fun n ↦ f n x)
    (htend : ∀ x ∈ Box.Icc I, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hint : ∀ n, HasIntegral I l (f n) v.toSMul (y n)) :
    Integrable I l g v.toSMul ↔ BddAbove (Set.range y) :=
  ⟨fun ⟨_, hZ⟩ ↦ (bddAbove_range_of_hasIntegral_monotone hv hmono htend hint hZ).2,
    fun hbdd ↦ ⟨_, hasIntegral_sSup_of_monotone hl hv hmono htend hint hbdd⟩⟩

/-- Monotone convergence theorem with explicit limit value `Y`: if `f n` increases pointwise to
`g` on `Box.Icc I`, each `f n` has `l`-box integral `y n`, and `y n → Y`, then `g` has `l`-box
integral `Y` on `I`. -/
theorem hasIntegral_of_monotone_tendsto {l : IntegrationParams} (hl : l.bRiemann = false)
    {I : Box ι} {v : ι →ᵇᵃ ℝ} {f : ℕ → (ι → ℝ) → ℝ} {g : (ι → ℝ) → ℝ} {y : ℕ → ℝ} {Y : ℝ}
    (hv : ∀ J, 0 ≤ v J)
    (hmono : ∀ x ∈ Box.Icc I, Monotone fun n ↦ f n x)
    (htend : ∀ x ∈ Box.Icc I, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hint : ∀ n, HasIntegral I l (f n) v.toSMul (y n))
    (hy : Tendsto y atTop (𝓝 Y)) :
    HasIntegral I l g v.toSMul Y := by
  have hymono : Monotone y := monotone_of_hasIntegral_monotone hv hmono hint
  have hbdd : BddAbove (Set.range y) :=
    ⟨Y, by
      rintro _ ⟨n, rfl⟩
      exact ge_of_tendsto hy ((eventually_ge_atTop n).mono fun k hk ↦ hymono hk)⟩
  have hYS : sSup (Set.range y) = Y :=
    tendsto_nhds_unique (tendsto_sSup_of_hasIntegral_monotone hv hmono hint hbdd) hy
  exact hYS ▸ hasIntegral_sSup_of_monotone hl hv hmono htend hint hbdd

/-! #### Antitone convergence -/

/-- If `n ↦ f n x` is antitone (monotone nonincreasing) on `Box.Icc I` and each `f n` has `l`-box
integral `y n` over a nonnegative volume `v`, then `y` is antitone. -/
theorem antitone_of_hasIntegral_antitone {l : IntegrationParams} {I : Box ι}
    {v : ι →ᵇᵃ ℝ} {f : ℕ → (ι → ℝ) → ℝ} {y : ℕ → ℝ} (hv : ∀ J, 0 ≤ v J)
    (hanti : ∀ x ∈ Box.Icc I, Antitone fun n ↦ f n x)
    (hint : ∀ n, HasIntegral I l (f n) v.toSMul (y n)) :
    Antitone y :=
  fun m n hmn ↦ (hint n).le_of_forall_le (hint m) hv fun x hx ↦ hanti x hx hmn

/-- If `n ↦ f n x` decreases pointwise to `g x` on `Box.Icc I`, each `f n` has `l`-box integral
`y n`, and `g` has `l`-box integral `Z` over a nonnegative volume `v`, then `Z ≤ y n` for all `n`
and `Set.range y` is bounded below. -/
theorem bddBelow_range_of_hasIntegral_antitone {l : IntegrationParams} {I : Box ι}
    {v : ι →ᵇᵃ ℝ} {f : ℕ → (ι → ℝ) → ℝ} {g : (ι → ℝ) → ℝ} {y : ℕ → ℝ} {Z : ℝ}
    (hv : ∀ J, 0 ≤ v J) (hanti : ∀ x ∈ Box.Icc I, Antitone fun n ↦ f n x)
    (htend : ∀ x ∈ Box.Icc I, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hint : ∀ n, HasIntegral I l (f n) v.toSMul (y n))
    (hg : HasIntegral I l g v.toSMul Z) :
    (∀ n, Z ≤ y n) ∧ BddBelow (Set.range y) := by
  have hneg := bddAbove_range_of_hasIntegral_monotone (f := fun n ↦ -f n) (g := -g)
    (y := fun n ↦ -y n) (Z := -Z) hv (fun x hx m n hmn ↦ neg_le_neg (hanti x hx hmn))
    (fun x hx ↦ (htend x hx).neg) (fun n ↦ (hint n).neg) hg.neg
  refine ⟨fun n ↦ neg_le_neg_iff.mp (hneg.1 n), ⟨Z, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  exact neg_le_neg_iff.mp (hneg.1 n)

/-- When `y` is the sequence of `l`-box integrals of a pointwise antitone sequence `f n` over a
nonnegative volume `v` and `Set.range y` is bounded below, `y n` converges to
`sInf (Set.range y)`. -/
theorem tendsto_sInf_of_hasIntegral_antitone {l : IntegrationParams} {I : Box ι}
    {v : ι →ᵇᵃ ℝ} {f : ℕ → (ι → ℝ) → ℝ} {y : ℕ → ℝ} (hv : ∀ J, 0 ≤ v J)
    (hanti : ∀ x ∈ Box.Icc I, Antitone fun n ↦ f n x)
    (hint : ∀ n, HasIntegral I l (f n) v.toSMul (y n))
    (hbdd : BddBelow (Set.range y)) :
    Tendsto y atTop (𝓝 (sInf (Set.range y))) := by
  rw [sInf_range]
  exact tendsto_atTop_ciInf (antitone_of_hasIntegral_antitone hv hanti hint) hbdd

/-- **Antitone convergence theorem for non-Riemann box integrals**: if `f n` decreases pointwise
to `g` on `Box.Icc I` with `l`-box integrals `y n` (`l.bRiemann = false`) over a nonnegative
scalar box-additive volume `v` and `Set.range y` is bounded below, then `g` has `l`-box integral
`sInf (Set.range y)` on `I`. -/
theorem hasIntegral_sInf_of_antitone {l : IntegrationParams} (hl : l.bRiemann = false)
    {I : Box ι} {v : ι →ᵇᵃ ℝ} {f : ℕ → (ι → ℝ) → ℝ} {g : (ι → ℝ) → ℝ} {y : ℕ → ℝ}
    (hv : ∀ J, 0 ≤ v J)
    (hanti : ∀ x ∈ Box.Icc I, Antitone fun n ↦ f n x)
    (htend : ∀ x ∈ Box.Icc I, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hint : ∀ n, HasIntegral I l (f n) v.toSMul (y n))
    (hbdd : BddBelow (Set.range y)) :
    HasIntegral I l g v.toSMul (sInf (Set.range y)) := by
  have hy_lim : Tendsto (fun n ↦ -y n) atTop (𝓝 (-sInf (Set.range y))) :=
    (tendsto_sInf_of_hasIntegral_antitone hv hanti hint hbdd).neg
  have hneg : HasIntegral I l (-g) v.toSMul (-sInf (Set.range y)) :=
    hasIntegral_of_monotone_tendsto hl hv (fun x hx m n hmn ↦ neg_le_neg (hanti x hx hmn))
      (fun x hx ↦ (htend x hx).neg) (fun n ↦ (hint n).neg) hy_lim
  simpa only [Pi.neg_def, neg_neg] using hneg.neg

/-- **Antitone integrability characterization**: for any non-Riemann regime `l` and any
nonnegative scalar box-additive volume `v`, if `f n` decreases pointwise to `g` on `Box.Icc I`
with `l`-box integrals `y n`, then `g` is `l`-integrable on `I` if and only if `Set.range y` is
bounded below. -/
theorem integrable_of_antitone_tendsto_iff_bddBelow {l : IntegrationParams}
    (hl : l.bRiemann = false) {I : Box ι} {v : ι →ᵇᵃ ℝ}
    {f : ℕ → (ι → ℝ) → ℝ} {g : (ι → ℝ) → ℝ} {y : ℕ → ℝ} (hv : ∀ J, 0 ≤ v J)
    (hanti : ∀ x ∈ Box.Icc I, Antitone fun n ↦ f n x)
    (htend : ∀ x ∈ Box.Icc I, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hint : ∀ n, HasIntegral I l (f n) v.toSMul (y n)) :
    Integrable I l g v.toSMul ↔ BddBelow (Set.range y) :=
  ⟨fun ⟨_, hZ⟩ ↦ (bddBelow_range_of_hasIntegral_antitone hv hanti htend hint hZ).2,
    fun hbdd ↦ ⟨_, hasIntegral_sInf_of_antitone hl hv hanti htend hint hbdd⟩⟩

/-- Antitone convergence theorem with explicit limit value `Y`: if `f n` decreases pointwise to
`g` on `Box.Icc I`, each `f n` has `l`-box integral `y n`, and `y n → Y`, then `g` has `l`-box
integral `Y` on `I`. -/
theorem hasIntegral_of_antitone_tendsto {l : IntegrationParams} (hl : l.bRiemann = false)
    {I : Box ι} {v : ι →ᵇᵃ ℝ} {f : ℕ → (ι → ℝ) → ℝ} {g : (ι → ℝ) → ℝ} {y : ℕ → ℝ} {Y : ℝ}
    (hv : ∀ J, 0 ≤ v J)
    (hanti : ∀ x ∈ Box.Icc I, Antitone fun n ↦ f n x)
    (htend : ∀ x ∈ Box.Icc I, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hint : ∀ n, HasIntegral I l (f n) v.toSMul (y n))
    (hy : Tendsto y atTop (𝓝 Y)) :
    HasIntegral I l g v.toSMul Y := by
  have hneg := hasIntegral_of_monotone_tendsto hl hv
    (fun x hx m n hmn ↦ neg_le_neg (hanti x hx hmn))
    (fun x hx ↦ (htend x hx).neg) (fun n ↦ (hint n).neg) hy.neg
  simpa only [Pi.neg_def, neg_neg] using hneg.neg

/-! #### Beppo Levi series integration -/

/-- **Beppo Levi nonnegative series integration** for non-Riemann box integrals: if each `u k` is
nonnegative on `Box.Icc I` with `l`-box integral `c k` over a nonnegative volume `v`,
`∑' k, u k x = g x` converges at every `x ∈ Box.Icc I`, and `∑' k, c k = S` converges in `ℝ`,
then `g` has `l`-box integral `S` on `I` (with zero measurability assumptions). -/
theorem hasIntegral_of_hasSum_nonneg {l : IntegrationParams} (hl : l.bRiemann = false)
    {I : Box ι} {v : ι →ᵇᵃ ℝ} {u : ℕ → (ι → ℝ) → ℝ} {g : (ι → ℝ) → ℝ}
    {c : ℕ → ℝ} {S : ℝ} (hv : ∀ J, 0 ≤ v J)
    (hu0 : ∀ k, ∀ x ∈ Box.Icc I, 0 ≤ u k x)
    (hsum_x : ∀ x ∈ Box.Icc I, HasSum (fun k ↦ u k x) (g x))
    (hint : ∀ k, HasIntegral I l (u k) v.toSMul (c k))
    (hsum_c : HasSum c S) :
    HasIntegral I l g v.toSMul S := by
  let F : ℕ → (ι → ℝ) → ℝ := fun n x ↦ ∑ k ∈ Finset.range n, u k x
  let Yseq : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, c k
  have hF_mono : ∀ x ∈ Box.Icc I, Monotone fun n ↦ F n x :=
    fun x hx m n hmn ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      fun k _ _ ↦ hu0 k x hx
  have hF_tend : ∀ x ∈ Box.Icc I, Tendsto (fun n ↦ F n x) atTop (𝓝 (g x)) :=
    fun x hx ↦ (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ hu0 k x hx) (g x)).mp (hsum_x x hx)
  have hF_int (n : ℕ) : HasIntegral I l (F n) v.toSMul (Yseq n) :=
    HasIntegral.sum fun k _ ↦ hint k
  have hc_nonneg (k : ℕ) : 0 ≤ c k :=
    (hint k).nonneg_of_forall_nonneg hv (hu0 k)
  have hY_tend : Tendsto Yseq atTop (𝓝 S) :=
    (hasSum_iff_tendsto_nat_of_nonneg hc_nonneg S).mp hsum_c
  exact hasIntegral_of_monotone_tendsto hl hv hF_mono hF_tend hF_int hY_tend

/-- `Summable` form of Beppo Levi series integration: if `u k ≥ 0` on `Box.Icc I` are
`l`-integrable (`l.bRiemann = false`), `Summable fun k ↦ u k x` for every `x ∈ Box.Icc I`, and
`Summable fun k ↦ integral I l (u k) v.toSMul`, then `x ↦ ∑' k, u k x` is `l`-integrable on `I`. -/
theorem integrable_tsum_of_nonneg {l : IntegrationParams} (hl : l.bRiemann = false)
    {I : Box ι} {v : ι →ᵇᵃ ℝ} {u : ℕ → (ι → ℝ) → ℝ} (hv : ∀ J, 0 ≤ v J)
    (hu0 : ∀ k, ∀ x ∈ Box.Icc I, 0 ≤ u k x)
    (hsum_x : ∀ x ∈ Box.Icc I, Summable fun k ↦ u k x)
    (hint : ∀ k, Integrable I l (u k) v.toSMul)
    (hsum_int : Summable fun k ↦ integral I l (u k) v.toSMul) :
    Integrable I l (fun x ↦ ∑' k, u k x) v.toSMul := by
  let g : (ι → ℝ) → ℝ := fun x ↦ ∑' k, u k x
  have hhas : HasIntegral I l g v.toSMul (∑' k, integral I l (u k) v.toSMul) :=
    hasIntegral_of_hasSum_nonneg hl hv hu0 (fun x hx ↦ (hsum_x x hx).hasSum)
      (fun k ↦ (hint k).hasIntegral) hsum_int.hasSum
  exact hhas.integrable

/-- Under the hypotheses of `integrable_tsum_of_nonneg`, the non-Riemann box integral commutes
with `∑'`: `integral I l (fun x ↦ ∑' k, u k x) v.toSMul = ∑' k, integral I l (u k) v.toSMul`. -/
theorem integral_tsum_of_nonneg {l : IntegrationParams} (hl : l.bRiemann = false)
    {I : Box ι} {v : ι →ᵇᵃ ℝ} {u : ℕ → (ι → ℝ) → ℝ} (hv : ∀ J, 0 ≤ v J)
    (hu0 : ∀ k, ∀ x ∈ Box.Icc I, 0 ≤ u k x)
    (hsum_x : ∀ x ∈ Box.Icc I, Summable fun k ↦ u k x)
    (hint : ∀ k, Integrable I l (u k) v.toSMul)
    (hsum_int : Summable fun k ↦ integral I l (u k) v.toSMul) :
    integral I l (fun x ↦ ∑' k, u k x) v.toSMul = ∑' k, integral I l (u k) v.toSMul :=
  (hasIntegral_of_hasSum_nonneg hl hv hu0 (fun x hx ↦ (hsum_x x hx).hasSum)
    (fun k ↦ (hint k).hasIntegral) hsum_int.hasSum).integral_eq

end MonotoneConvergence

/-! ### Pratt–Gordon sandwich dominated convergence theorem -/

section SandwichDCT

variable {ι : Type*} [Fintype ι]

/-- In a Pratt–Gordon gauge sandwich `α x ≤ f₀ x ≤ ω x` on `Box.Icc I`, if `α` and `ω` are
`l`-box integrable (`l.bRiemann = false`) with respect to a locally finite measure `μ` and
`ω - α` is `μ|_I`-almost everywhere measurable, then the gap `ω - α` is Lebesgue integrable on
`I` (even when neither `α` nor `ω` is Lebesgue integrable). -/
theorem integrableOn_sub_of_sandwich {l : IntegrationParams} (hl : l.bRiemann = false)
    {I : Box ι} {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ]
    {α ω : (ι → ℝ) → ℝ}
    (hα : Integrable I l α μ.toBoxAdditive.toSMul)
    (hω : Integrable I l ω μ.toBoxAdditive.toSMul)
    (hmeas_ωα : AEMeasurable (fun x ↦ ω x - α x) (μ.restrict I))
    (hle : ∀ x ∈ Box.Icc I, α x ≤ ω x) :
    IntegrableOn (fun x ↦ ω x - α x) I μ := by
  have hsub : Integrable I l (ω - α) μ.toBoxAdditive.toSMul := hω.sub hα
  exact (integrable_iff_integrableOn_of_nonneg hl hmeas_ωα
    fun x hx ↦ sub_nonneg.mpr (hle x hx)).mp hsub

/-- Under the Pratt–Gordon sandwich hypotheses, every approximant `f n` is `l`-box integrable on
`I` with respect to `μ`. -/
theorem integrable_seq_of_sandwich {l : IntegrationParams} (hl : l.bRiemann = false)
    {I : Box ι} {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ]
    {α ω : (ι → ℝ) → ℝ} {f : ℕ → (ι → ℝ) → ℝ}
    (hα : Integrable I l α μ.toBoxAdditive.toSMul)
    (hω : Integrable I l ω μ.toBoxAdditive.toSMul)
    (hmeas_ωα : AEMeasurable (fun x ↦ ω x - α x) (μ.restrict I))
    (hbound : ∀ n, ∀ x ∈ Box.Icc I, α x ≤ f n x ∧ f n x ≤ ω x)
    (hmeas_f : ∀ n, AEMeasurable (fun x ↦ f n x - α x) (μ.restrict I))
    (n : ℕ) :
    Integrable I l (f n) μ.toBoxAdditive.toSMul := by
  have hW : IntegrableOn (fun x ↦ ω x - α x) I μ :=
    integrableOn_sub_of_sandwich hl hα hω hmeas_ωα
      fun x hx ↦ (hbound 0 x hx).1.trans (hbound 0 x hx).2
  have hu_int : IntegrableOn (fun x ↦ f n x - α x) I μ := by
    refine hW.mono' (hmeas_f n).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem I.measurableSet_coe] with x hx
    have hbx := hbound n x (I.coe_subset_Icc hx)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hbx.1)]
    exact sub_le_sub_right hbx.2 (α x)
  have hsum : Integrable I l (α + fun x ↦ f n x - α x) μ.toBoxAdditive.toSMul :=
    hα.add (hu_int.hasBoxIntegral l hl).integrable
  convert hsum using 1
  ext x
  simp only [Pi.add_apply, add_sub_cancel]

/-- Core helper for the Pratt–Gordon sandwich dominated convergence theorem, returning the exact
`HasIntegral` decomposition of the limit `g`. -/
private lemma hasIntegral_limit_of_sandwich_aux {l : IntegrationParams} (hl : l.bRiemann = false)
    {I : Box ι} {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ]
    {α ω : (ι → ℝ) → ℝ} {f : ℕ → (ι → ℝ) → ℝ} {g : (ι → ℝ) → ℝ}
    (hα : Integrable I l α μ.toBoxAdditive.toSMul)
    (hω : Integrable I l ω μ.toBoxAdditive.toSMul)
    (hmeas_ωα : AEMeasurable (fun x ↦ ω x - α x) (μ.restrict I))
    (hbound : ∀ n, ∀ x ∈ Box.Icc I, α x ≤ f n x ∧ f n x ≤ ω x)
    (hmeas_f : ∀ n, AEMeasurable (fun x ↦ f n x - α x) (μ.restrict I))
    (htend : ∀ᵐ x ∂μ.restrict I, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    HasIntegral I l g μ.toBoxAdditive.toSMul
      (integral I l α μ.toBoxAdditive.toSMul + ∫ x in I, (g x - α x) ∂μ) ∧
    Tendsto (fun n ↦ integral I l α μ.toBoxAdditive.toSMul + ∫ x in I, (f n x - α x) ∂μ)
      atTop (𝓝 (integral I l α μ.toBoxAdditive.toSMul + ∫ x in I, (g x - α x) ∂μ)) := by
  let W : (ι → ℝ) → ℝ := fun x ↦ ω x - α x
  let u : ℕ → (ι → ℝ) → ℝ := fun n x ↦ f n x - α x
  let uLim : (ι → ℝ) → ℝ := fun x ↦ g x - α x
  have hW : IntegrableOn W I μ :=
    integrableOn_sub_of_sandwich hl hα hω hmeas_ωα
      fun x hx ↦ (hbound 0 x hx).1.trans (hbound 0 x hx).2
  have hu_bound (n : ℕ) : ∀ᵐ x ∂μ.restrict I, ‖u n x‖ ≤ W x := by
    filter_upwards [ae_restrict_mem I.measurableSet_coe] with x hx
    have hbx := hbound n x (I.coe_subset_Icc hx)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hbx.1)]
    exact sub_le_sub_right hbx.2 (α x)
  have hu_tend : ∀ᵐ x ∂μ.restrict I, Tendsto (fun n ↦ u n x) atTop (𝓝 (uLim x)) := by
    filter_upwards [htend] with x hx
    exact hx.sub tendsto_const_nhds
  have huLim_meas : AEStronglyMeasurable uLim (μ.restrict I) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hmeas_f n).aestronglyMeasurable) hu_tend
  have huLim_bound : ∀ᵐ x ∂μ.restrict I, ‖uLim x‖ ≤ W x := by
    filter_upwards [ae_all_iff.mpr hu_bound, hu_tend] with x hxb hxt
    exact le_of_tendsto hxt.norm (Eventually.of_forall hxb)
  have huLim_int : IntegrableOn uLim I μ := hW.mono' huLim_meas huLim_bound
  have hBochnerTend :
      Tendsto (fun n ↦ ∫ x in I, u n x ∂μ) atTop (𝓝 (∫ x in I, uLim x ∂μ)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence W
      (fun n ↦ (hmeas_f n).aestronglyMeasurable) hW hu_bound hu_tend
  have hg_has : HasIntegral I l g μ.toBoxAdditive.toSMul
      (integral I l α μ.toBoxAdditive.toSMul + ∫ x in I, uLim x ∂μ) := by
    have hsum := hα.hasIntegral.add (huLim_int.hasBoxIntegral l hl)
    convert hsum using 1
    ext x
    simp only [uLim, Pi.add_apply, add_sub_cancel]
  exact ⟨hg_has, tendsto_const_nhds.add hBochnerTend⟩

/-- Under the Pratt–Gordon sandwich hypotheses, the almost-everywhere limit `g` is `l`-box
integrable on `I` with respect to `μ`. -/
theorem integrable_limit_of_sandwich {l : IntegrationParams} (hl : l.bRiemann = false)
    {I : Box ι} {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ]
    {α ω : (ι → ℝ) → ℝ} {f : ℕ → (ι → ℝ) → ℝ} {g : (ι → ℝ) → ℝ}
    (hα : Integrable I l α μ.toBoxAdditive.toSMul)
    (hω : Integrable I l ω μ.toBoxAdditive.toSMul)
    (hmeas_ωα : AEMeasurable (fun x ↦ ω x - α x) (μ.restrict I))
    (hbound : ∀ n, ∀ x ∈ Box.Icc I, α x ≤ f n x ∧ f n x ≤ ω x)
    (hmeas_f : ∀ n, AEMeasurable (fun x ↦ f n x - α x) (μ.restrict I))
    (htend : ∀ᵐ x ∂μ.restrict I, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Integrable I l g μ.toBoxAdditive.toSMul :=
  (hasIntegral_limit_of_sandwich_aux hl hα hω hmeas_ωα hbound hmeas_f htend).1.integrable

/-- **Pratt–Gordon sandwich dominated convergence theorem** (`HasIntegral` formulation): if `f n`
is sandwiched between conditionally `l`-integrable functions `α` and `ω` (`l.bRiemann = false`)
with `ω - α` and `f n - α` `μ|_I`-almost everywhere measurable, `f n → g` `μ|_I`-almost
everywhere, and each `f n` has `l`-box integral `y n`, then `g` has an `l`-box integral `Y` to
which `y n` converges. -/
theorem hasIntegral_tendsto_of_sandwich {l : IntegrationParams} (hl : l.bRiemann = false)
    {I : Box ι} {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ]
    {α ω : (ι → ℝ) → ℝ} {f : ℕ → (ι → ℝ) → ℝ} {g : (ι → ℝ) → ℝ} {y : ℕ → ℝ}
    (hα : Integrable I l α μ.toBoxAdditive.toSMul)
    (hω : Integrable I l ω μ.toBoxAdditive.toSMul)
    (hmeas_ωα : AEMeasurable (fun x ↦ ω x - α x) (μ.restrict I))
    (hbound : ∀ n, ∀ x ∈ Box.Icc I, α x ≤ f n x ∧ f n x ≤ ω x)
    (hmeas_f : ∀ n, AEMeasurable (fun x ↦ f n x - α x) (μ.restrict I))
    (htend : ∀ᵐ x ∂μ.restrict I, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hy : ∀ n, HasIntegral I l (f n) μ.toBoxAdditive.toSMul (y n)) :
    ∃ Y : ℝ, HasIntegral I l g μ.toBoxAdditive.toSMul Y ∧ Tendsto y atTop (𝓝 Y) := by
  obtain ⟨hg_has, hlim⟩ :=
    hasIntegral_limit_of_sandwich_aux hl hα hω hmeas_ωα hbound hmeas_f htend
  have hW : IntegrableOn (fun x ↦ ω x - α x) I μ :=
    integrableOn_sub_of_sandwich hl hα hω hmeas_ωα
      fun x hx ↦ (hbound 0 x hx).1.trans (hbound 0 x hx).2
  have hy_eq (n : ℕ) :
      y n = integral I l α μ.toBoxAdditive.toSMul + ∫ x in I, (f n x - α x) ∂μ := by
    have hu_int : IntegrableOn (fun x ↦ f n x - α x) I μ := by
      refine hW.mono' (hmeas_f n).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem I.measurableSet_coe] with x hx
      have hbx := hbound n x (I.coe_subset_Icc hx)
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hbx.1)]
      exact sub_le_sub_right hbx.2 (α x)
    have hfn_has : HasIntegral I l (f n) μ.toBoxAdditive.toSMul
        (integral I l α μ.toBoxAdditive.toSMul + ∫ x in I, (f n x - α x) ∂μ) := by
      have hsum := hα.hasIntegral.add (hu_int.hasBoxIntegral l hl)
      convert hsum using 1
      ext x
      simp only [Pi.add_apply, add_sub_cancel]
    exact (hy n).unique hfn_has
  refine ⟨_, hg_has, ?_⟩
  simpa only [← hy_eq] using hlim

/-- **Pratt–Gordon sandwich dominated convergence theorem** (`integral` formulation): under the
conditional sandwich hypotheses (`l.bRiemann = false`), `integral I l (f n) μ.toBoxAdditive.toSMul`
converges as `n → ∞` to `integral I l g μ.toBoxAdditive.toSMul`. -/
theorem tendsto_integral_of_sandwich {l : IntegrationParams} (hl : l.bRiemann = false)
    {I : Box ι} {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ]
    {α ω : (ι → ℝ) → ℝ} {f : ℕ → (ι → ℝ) → ℝ} {g : (ι → ℝ) → ℝ}
    (hα : Integrable I l α μ.toBoxAdditive.toSMul)
    (hω : Integrable I l ω μ.toBoxAdditive.toSMul)
    (hmeas_ωα : AEMeasurable (fun x ↦ ω x - α x) (μ.restrict I))
    (hbound : ∀ n, ∀ x ∈ Box.Icc I, α x ≤ f n x ∧ f n x ≤ ω x)
    (hmeas_f : ∀ n, AEMeasurable (fun x ↦ f n x - α x) (μ.restrict I))
    (htend : ∀ᵐ x ∂μ.restrict I, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ integral I l (f n) μ.toBoxAdditive.toSMul) atTop
      (𝓝 (integral I l g μ.toBoxAdditive.toSMul)) := by
  have hfn (n : ℕ) : Integrable I l (f n) μ.toBoxAdditive.toSMul :=
    integrable_seq_of_sandwich hl hα hω hmeas_ωα hbound hmeas_f n
  obtain ⟨Y, hgY, hyY⟩ := hasIntegral_tendsto_of_sandwich hl hα hω hmeas_ωα hbound hmeas_f htend
    fun n ↦ (hfn n).hasIntegral
  rwa [hgY.integral_eq]

end SandwichDCT

/-! ### Explicit non-Lebesgue sandwich witness on `(0, 1]` -/

section NonLebesgueSandwichWitness

/-- The conditional oscillatory sandwich sequence $f_n(x) = w'(x_0) + x_0^n$ on `Fin 1 → ℝ`,
built from `oscillatoryDerivBoxFun` ($w(t) = t^2 \sin(t^{-2})$). -/
def oscillatoryPowBoxSeq (n : ℕ) (x : Fin 1 → ℝ) : ℝ :=
  oscillatoryDerivBoxFun x + x 0 ^ n

/-- Explicit formula for `oscillatoryPowBoxSeq`. -/
theorem oscillatoryPowBoxSeq_def (n : ℕ) :
    oscillatoryPowBoxSeq n = fun x : Fin 1 → ℝ ↦ oscillatoryDerivBoxFun x + x 0 ^ n :=
  (rfl)

/-- Pointwise evaluation of `oscillatoryPowBoxSeq n` at `x : Fin 1 → ℝ`. -/
@[simp, grind =]
theorem oscillatoryPowBoxSeq_apply (n : ℕ) (x : Fin 1 → ℝ) :
    oscillatoryPowBoxSeq n x = oscillatoryDerivBoxFun x + x 0 ^ n :=
  (rfl)

/-- The shifted majorant `x ↦ oscillatoryDerivBoxFun x + 1` is **not** Lebesgue integrable on the
unit interval box `(0, 1]`. -/
theorem not_integrableOn_oscillatoryDerivBoxFun_add_one :
    ¬ IntegrableOn (fun x : Fin 1 → ℝ ↦ oscillatoryDerivBoxFun x + 1)
        (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) volume := by
  let I₁ := TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one
  intro hInt
  have h1 : IntegrableOn (fun _ : Fin 1 → ℝ ↦ (1 : ℝ)) I₁ volume :=
    integrableOn_const (hs := (I₁.measure_coe_lt_top volume).ne)
  have hsub : IntegrableOn (fun x : Fin 1 → ℝ ↦ (oscillatoryDerivBoxFun x + 1) - 1) I₁ volume :=
    hInt.sub h1
  simp only [add_sub_cancel_right] at hsub
  exact not_integrableOn_oscillatoryDerivBoxFun hsub

/-- None of the functions `oscillatoryPowBoxSeq n` ($x \mapsto w'(x_0) + x_0^n$) belongs to
$L^1((0, 1])$ with respect to Lebesgue measure. -/
theorem not_integrableOn_oscillatoryPowBoxSeq (n : ℕ) :
    ¬ IntegrableOn (oscillatoryPowBoxSeq n)
        (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) volume := by
  let I₁ := TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one
  intro hInt
  have hpow : IntegrableOn (fun x : Fin 1 → ℝ ↦ x 0 ^ n) I₁ volume :=
    ((continuous_apply 0).pow n).continuousOn.integrableOn_compact I₁.isCompact_Icc
      |>.mono_set I₁.coe_subset_Icc
  have hsub : IntegrableOn (fun x : Fin 1 → ℝ ↦ oscillatoryPowBoxSeq n x - x 0 ^ n) I₁ volume :=
    hInt.sub hpow
  simp only [oscillatoryPowBoxSeq_apply, add_sub_cancel_right] at hsub
  exact not_integrableOn_oscillatoryDerivBoxFun hsub

/-- Each `oscillatoryPowBoxSeq n` has Henstock–Kurzweil box integral
`Real.sin 1 + ((n : ℝ) + 1)⁻¹` on the unit interval box `(0, 1]`. -/
theorem hasIntegral_henstock_oscillatoryPowBoxSeq (n : ℕ) :
    HasIntegral (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.Henstock
      (oscillatoryPowBoxSeq n) BoxAdditiveMap.volume (Real.sin 1 + ((n : ℝ) + 1)⁻¹) := by
  have hpowInt : IntervalIntegrable (fun t : ℝ ↦ t ^ n) volume 0 1 :=
    (continuous_pow n).intervalIntegrable 0 1
  have hpowBox : HasIntegral (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one)
      IntegrationParams.Henstock (fun x : Fin 1 → ℝ ↦ x 0 ^ n) BoxAdditiveMap.volume
      (((n : ℝ) + 1)⁻¹) := by
    have hb := hpowInt.hasBoxIntegral zero_lt_one IntegrationParams.Henstock rfl
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, one_div] at hb
    exact hb
  rw [oscillatoryPowBoxSeq_def]
  exact hasIntegral_henstock_oscillatoryDerivBoxFun.add hpowBox

/-- Non-vacuous execution of `tendsto_integral_of_sandwich` on the non-Lebesgue sandwich
`oscillatoryDerivBoxFun ≤ oscillatoryPowBoxSeq n ≤ oscillatoryDerivBoxFun + 1` on `(0, 1]`: the
Henstock–Kurzweil box integrals converge to `Real.sin 1`. -/
theorem tendsto_integral_henstock_oscillatoryPowBoxSeq :
    Tendsto (fun n : ℕ ↦
      integral (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one) IntegrationParams.Henstock
        (oscillatoryPowBoxSeq n) BoxAdditiveMap.volume)
      atTop (𝓝 (Real.sin 1)) := by
  let I₁ := TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one
  let α : (Fin 1 → ℝ) → ℝ := oscillatoryDerivBoxFun
  let ω : (Fin 1 → ℝ) → ℝ := fun x ↦ oscillatoryDerivBoxFun x + 1
  have hα : Integrable I₁ IntegrationParams.Henstock α BoxAdditiveMap.volume :=
    hasIntegral_henstock_oscillatoryDerivBoxFun.integrable
  have hω : Integrable I₁ IntegrationParams.Henstock ω BoxAdditiveMap.volume :=
    hα.add (integrable_const 1)
  have hmeas_ωα : AEMeasurable (fun x ↦ ω x - α x) (volume.restrict I₁) := by
    simp only [ω, α, add_sub_cancel_left]
    exact aemeasurable_const
  have hbound (n : ℕ) : ∀ x ∈ Box.Icc I₁, α x ≤ oscillatoryPowBoxSeq n x ∧
      oscillatoryPowBoxSeq n x ≤ ω x := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := TauCeti.BoxIntegral.mem_Icc_intervalBox.mp hx
    simp only [α, ω, oscillatoryPowBoxSeq_apply]
    exact ⟨le_add_of_nonneg_right (pow_nonneg hx0 n),
      add_le_add_right (pow_le_one₀ hx0 hx1) _⟩
  have hmeas_f (n : ℕ) :
      AEMeasurable (fun x ↦ oscillatoryPowBoxSeq n x - α x) (volume.restrict I₁) := by
    simp only [α, oscillatoryPowBoxSeq_apply, add_sub_cancel_left]
    exact ((measurable_pi_apply 0).pow_const n).aemeasurable
  classical
  have htend : ∀ᵐ x ∂volume.restrict I₁,
      Tendsto (fun n ↦ oscillatoryPowBoxSeq n x) atTop (𝓝 (α x)) := by
    have h1d : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
        Tendsto (fun n : ℕ ↦ t ^ n) atTop (𝓝 (0 : ℝ)) := by
      have hae_ne : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), t ≠ 1 := by
        refine ae_restrict_of_ae ?_
        rw [ae_iff]
        have hset : {t : ℝ | ¬ t ≠ 1} = ({1} : Set ℝ) := by
          ext t
          simp only [Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff]
        rw [hset]
        exact measure_singleton (1 : ℝ)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne] with t ht ht1
      exact tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le (lt_of_le_of_ne ht.2 ht1)
    have hpull : (fun x : Fin 1 → ℝ ↦
        if Tendsto (fun n : ℕ ↦ x 0 ^ n) atTop (𝓝 (0 : ℝ)) then (0 : ℝ) else 1) =ᵐ[
          volume.restrict I₁] (fun _ ↦ 0) :=
      TauCeti.BoxIntegral.ae_eq_intervalBox zero_lt_one
        (f := fun t : ℝ ↦ if Tendsto (fun n : ℕ ↦ t ^ n) atTop (𝓝 (0 : ℝ)) then (0 : ℝ) else 1)
        (g := fun _ ↦ (0 : ℝ))
        (h1d.mono fun t ht ↦ ite_eq_left ht)
    filter_upwards [hpull] with x hx
    have hx0 : Tendsto (fun n : ℕ ↦ x 0 ^ n) atTop (𝓝 (0 : ℝ)) := by
      by_contra hnot
      have h10 : (1 : ℝ) = 0 := by simpa only [ite_eq_right hnot] using hx
      exact one_ne_zero h10
    simpa only [α, oscillatoryPowBoxSeq_apply, add_zero] using
      tendsto_const_nhds.add hx0
  have hDCT : Tendsto (fun n : ℕ ↦
      integral I₁ IntegrationParams.Henstock (oscillatoryPowBoxSeq n) BoxAdditiveMap.volume)
      atTop (𝓝 (integral I₁ IntegrationParams.Henstock α BoxAdditiveMap.volume)) :=
    tendsto_integral_of_sandwich (l := IntegrationParams.Henstock) rfl
      hα hω hmeas_ωα hbound hmeas_f htend
  rwa [hasIntegral_henstock_oscillatoryDerivBoxFun.integral_eq] at hDCT

end NonLebesgueSandwichWitness

/-! ### Oriented one-dimensional Henstock–Kurzweil convergence specializations -/

section OrientedIntervalConvergence

open TauCeti.BoxIntegral

/-- Oriented Henstock–Kurzweil monotone convergence theorem on a positively oriented parameter
interval `a ≤ b`: if `f n` increases pointwise to `g` on `[a, b]`, each `f n` has oriented
Henstock–Kurzweil integral `y n` from `a` to `b`, and `y n → Y`, then `g` has oriented
Henstock–Kurzweil integral `Y` from `a` to `b` (without measurability assumptions). -/
theorem hasHenstockIntervalIntegral_of_monotone_tendsto {a b : ℝ} (hab : a ≤ b)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {y : ℕ → ℝ} {Y : ℝ}
    (hmono : ∀ t ∈ Icc a b, Monotone fun n ↦ f n t)
    (htend : ∀ t ∈ Icc a b, Tendsto (fun n ↦ f n t) atTop (𝓝 (g t)))
    (hint : ∀ n, HasHenstockIntervalIntegral (f n) a b (y n))
    (hy : Tendsto y atTop (𝓝 Y)) :
    HasHenstockIntervalIntegral g a b Y := by
  rcases hab.eq_or_lt with rfl | hlt
  · have hy0 : ∀ n, y n = 0 := fun n ↦ hasHenstockIntervalIntegral_same.mp (hint n)
    have hY0 : Y = 0 := tendsto_nhds_unique (hy.congr hy0) tendsto_const_nhds
    simp only [hY0, hasHenstockIntervalIntegral_same]
  · rw [hasHenstockIntervalIntegral_iff_of_lt hlt]
    exact hasIntegral_of_monotone_tendsto
      (l := IntegrationParams.Henstock)
      (v := (volume : Measure (Fin 1 → ℝ)).toBoxAdditive) rfl
      (fun _ ↦ measureReal_nonneg)
      (fun x hx ↦ hmono (x 0) (mem_Icc_intervalBox.mp hx))
      (fun x hx ↦ htend (x 0) (mem_Icc_intervalBox.mp hx))
      (fun n ↦ (hasHenstockIntervalIntegral_iff_of_lt hlt).mp (hint n)) hy

/-- Helper for the positively oriented 1D Pratt–Gordon sandwich convergence theorem (`a < b`). -/
private lemma hasHenstockIntervalIntegral_tendsto_of_sandwich_of_lt {a b : ℝ} (hab : a < b)
    {α ω : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {y : ℕ → ℝ}
    (hα : HenstockIntervalIntegrable α a b)
    (hω : HenstockIntervalIntegrable ω a b)
    (hmeas_ωα : AEMeasurable (fun t ↦ ω t - α t) (volume.restrict (Ioc a b)))
    (hbound : ∀ n, ∀ t ∈ Icc a b, α t ≤ f n t ∧ f n t ≤ ω t)
    (hmeas_f : ∀ n, AEMeasurable (fun t ↦ f n t - α t) (volume.restrict (Ioc a b)))
    (htend : ∀ᵐ t ∂volume.restrict (Ioc a b), Tendsto (fun n ↦ f n t) atTop (𝓝 (g t)))
    (hy : ∀ n, HasHenstockIntervalIntegral (f n) a b (y n)) :
    ∃ Y : ℝ, HasHenstockIntervalIntegral g a b Y ∧ Tendsto y atTop (𝓝 Y) := by
  classical
  let I := intervalBox a b hab
  have hpres := (MeasureTheory.volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).restrict_preimage
    (s := Ioc a b) measurableSet_Ioc
  have hmeas_ωα' :
      AEMeasurable (fun x : Fin 1 → ℝ ↦ ω (x 0) - α (x 0))
        (volume.restrict (I : Set (Fin 1 → ℝ))) := by
    rw [coe_intervalBox]
    exact hmeas_ωα.comp_quasiMeasurePreserving hpres.quasiMeasurePreserving
  have hmeas_f' (n : ℕ) :
      AEMeasurable (fun x : Fin 1 → ℝ ↦ f n (x 0) - α (x 0))
        (volume.restrict (I : Set (Fin 1 → ℝ))) := by
    rw [coe_intervalBox]
    exact (hmeas_f n).comp_quasiMeasurePreserving hpres.quasiMeasurePreserving
  have htend' : ∀ᵐ x : Fin 1 → ℝ ∂volume.restrict (I : Set (Fin 1 → ℝ)),
      Tendsto (fun n ↦ f n (x 0)) atTop (𝓝 (g (x 0))) := by
    have hpull : (fun x : Fin 1 → ℝ ↦
        if Tendsto (fun n ↦ f n (x 0)) atTop (𝓝 (g (x 0))) then (0 : ℝ) else 1) =ᵐ[
          volume.restrict (I : Set (Fin 1 → ℝ))] (fun _ ↦ 0) :=
      ae_eq_intervalBox hab
        (f := fun t : ℝ ↦ if Tendsto (fun n ↦ f n t) atTop (𝓝 (g t)) then (0 : ℝ) else 1)
        (g := fun _ ↦ (0 : ℝ))
        (htend.mono fun t ht ↦ ite_eq_left ht)
    filter_upwards [hpull] with x hx
    by_contra hnot
    have h10 : (1 : ℝ) = 0 := by simpa only [ite_eq_right hnot] using hx
    exact one_ne_zero h10
  obtain ⟨Y, hgY, hyY⟩ := hasIntegral_tendsto_of_sandwich
    (l := IntegrationParams.Henstock) rfl
    ((henstockIntervalIntegrable_iff_of_lt hab).mp hα)
    ((henstockIntervalIntegrable_iff_of_lt hab).mp hω)
    hmeas_ωα'
    (fun n x hx ↦ hbound n (x 0) (mem_Icc_intervalBox.mp hx))
    hmeas_f' htend'
    (fun n ↦ (hasHenstockIntervalIntegral_iff_of_lt hab).mp (hy n))
  exact ⟨Y, (hasHenstockIntervalIntegral_iff_of_lt hab).mpr hgY, hyY⟩

/-- Oriented Henstock–Kurzweil Pratt–Gordon sandwich dominated convergence theorem for arbitrary
endpoints `a, b ∈ ℝ`: if `α` and `ω` are oriented Henstock–Kurzweil integrable from `a` to `b`
with `ω - α` almost everywhere measurable on `uIoc a b`, `α ≤ f n ≤ ω` on `uIcc a b`, `f n - α`
almost everywhere measurable on `uIoc a b`, `f n → g` almost everywhere on `uIoc a b`, and each
`f n` has oriented Henstock–Kurzweil integral `y n` from `a` to `b`, then `g` has an oriented
Henstock–Kurzweil integral `Y` from `a` to `b` with `y n → Y`. -/
theorem hasHenstockIntervalIntegral_tendsto_of_sandwich {a b : ℝ}
    {α ω : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {y : ℕ → ℝ}
    (hα : HenstockIntervalIntegrable α a b)
    (hω : HenstockIntervalIntegrable ω a b)
    (hmeas_ωα : AEMeasurable (fun t ↦ ω t - α t) (volume.restrict (uIoc a b)))
    (hbound : ∀ n, ∀ t ∈ uIcc a b, α t ≤ f n t ∧ f n t ≤ ω t)
    (hmeas_f : ∀ n, AEMeasurable (fun t ↦ f n t - α t) (volume.restrict (uIoc a b)))
    (htend : ∀ᵐ t ∂volume.restrict (uIoc a b), Tendsto (fun n ↦ f n t) atTop (𝓝 (g t)))
    (hy : ∀ n, HasHenstockIntervalIntegral (f n) a b (y n)) :
    ∃ Y : ℝ, HasHenstockIntervalIntegral g a b Y ∧ Tendsto y atTop (𝓝 Y) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [uIoc_of_le hab.le] at hmeas_ωα hmeas_f htend
    rw [uIcc_of_le hab.le] at hbound
    exact hasHenstockIntervalIntegral_tendsto_of_sandwich_of_lt hab hα hω
      hmeas_ωα hbound hmeas_f htend hy
  · refine ⟨0, hasHenstockIntervalIntegral_refl g a, ?_⟩
    exact tendsto_const_nhds.congr fun n ↦ (hasHenstockIntervalIntegral_same.mp (hy n)).symm
  · rw [uIoc_of_ge hba.le] at hmeas_ωα hmeas_f htend
    rw [uIcc_of_ge hba.le] at hbound
    obtain ⟨Y, hgY, hyY⟩ := hasHenstockIntervalIntegral_tendsto_of_sandwich_of_lt hba
      hα.symm hω.symm hmeas_ωα hbound hmeas_f htend (fun n ↦ (hy n).symm)
    refine ⟨-Y, hgY.symm, ?_⟩
    simpa only [neg_neg] using hyY.neg

end OrientedIntervalConvergence

end BoxIntegral

end
