module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.Compact

/-!
# Gap Spectrum Geometry, Craig Interaction Factors, and Finite-Gap Endpoint Residues

Geometric and analytic infrastructure for compact gap spectra
$\Sigma = [b_0, a_0] \setminus \bigcup_{k \in \mathcal{K}} (a_k, b_k) \subset \mathbb{R}$,
Craig gap-interaction factors $\mathcal{C}_j$, the summable square-root Craig condition,
finite-gap canonical products $g_J(z)$, exact rational partial-fraction expansions in terms of
endpoint residues $\beta_{k,\pm}^J$, uniform square-root envelopes, and convergence to
infinite-gap endpoint residues $\beta_{k,\pm}$ along finite exhaustions.

## Main declarations

- `Reflectionless.gapSet`, `Reflectionless.gapSpectrum`, `Reflectionless.gapIndexSet`,
  `Reflectionless.gapLength`, `Reflectionless.gapEndpointL`, `Reflectionless.gapEndpointR`,
  `Reflectionless.gapDist`, `Reflectionless.IsGapConfig`: gap spectrum geometry.
- `Reflectionless.craigLogSum`, `Reflectionless.craigFactor`,
  `Reflectionless.SummableSqrtCraig`, `Reflectionless.one_le_craigFactor`,
  `Reflectionless.prod_sqrt_one_add_le_craigFactor`,
  `Reflectionless.summable_gapLength_div_gapDist`: Craig factors and summability.
- `Reflectionless.IsDirichletData`, `Reflectionless.one_gap_ratio_bounds`,
  `Reflectionless.exterior_denom_bound`: one-gap ratio and exterior denominator bounds.
- `Reflectionless.principalSqrt`, `Reflectionless.finiteGapTransform`,
  `Reflectionless.finiteBetaL`, `Reflectionless.finiteBetaR`,
  `Reflectionless.finiteGapTransform_sq_eq_sum`, `Reflectionless.norm_finiteGapTransform_le`:
  finite-gap product, partial-fraction identity, and uniform square-root envelope.
- `Reflectionless.endpointBetaL`, `Reflectionless.endpointBetaR`,
  `Reflectionless.tendsto_finiteBetaL_of_exhaustion`,
  `Reflectionless.tendsto_finiteBetaR_of_exhaustion`: infinite-gap endpoint residues and bounds.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Filter Set Topology

namespace Reflectionless

/-! ### Gap Spectrum Geometry -/

/-- The open spectral gap $G_k = (a_k, b_k)$ indexed by $k \in \mathbb{Z}$. -/
def gapSet (a b : ℤ → ℝ) (k : ℤ) : Set ℝ := Set.Ioo (a k) (b k)

lemma gapSet_def (a b : ℤ → ℝ) (k : ℤ) : gapSet a b k = Set.Ioo (a k) (b k) := rfl

/-- Compact gap spectrum $\Sigma = [b_0, a_0] \setminus \bigcup_{k \in \mathcal{K}} (a_k, b_k)$. -/
def gapSpectrum (b₀ a₀ : ℝ) (K : Set ℤ) (a b : ℤ → ℝ) : Set ℝ :=
  Set.Icc b₀ a₀ \ ⋃ k ∈ K, Set.Ioo (a k) (b k)

lemma gapSpectrum_def (b₀ a₀ : ℝ) (K : Set ℤ) (a b : ℤ → ℝ) :
    gapSpectrum b₀ a₀ K a b = Set.Icc b₀ a₀ \ ⋃ k ∈ K, Set.Ioo (a k) (b k) := rfl

/-- The extended gap index set $\mathcal{K}_0 = \mathcal{K} \cup \{0\}$. -/
def gapIndexSet (K : Set ℤ) : Set ℤ := insert 0 K

lemma gapIndexSet_def (K : Set ℤ) : gapIndexSet K = insert 0 K := rfl

/-- Gap length $\gamma_k = b_k - a_k$ for $k \ne 0$ and outer span $\gamma_0 = a_0 - b_0$. -/
def gapLength (b₀ a₀ : ℝ) (a b : ℤ → ℝ) (k : ℤ) : ℝ :=
  if k = 0 then a₀ - b₀ else b k - a k

lemma gapLength_def (b₀ a₀ : ℝ) (a b : ℤ → ℝ) (k : ℤ) :
    gapLength b₀ a₀ a b k = if k = 0 then a₀ - b₀ else b k - a k := rfl

@[simp, grind =] lemma gapLength_zero (b₀ a₀ : ℝ) (a b : ℤ → ℝ) :
    gapLength b₀ a₀ a b 0 = a₀ - b₀ := by simp [gapLength]

@[simp, grind =] lemma gapLength_of_ne_zero (b₀ a₀ : ℝ) (a b : ℤ → ℝ) {k : ℤ} (hk : k ≠ 0) :
    gapLength b₀ a₀ a b k = b k - a k := by simp [gapLength, hk]

/-- Left gap endpoint $a_k$ for $k \ne 0$, and outer upper edge $a_0$ for $k = 0$. -/
def gapEndpointL (_b₀ a₀ : ℝ) (a : ℤ → ℝ) (k : ℤ) : ℝ := if k = 0 then a₀ else a k

lemma gapEndpointL_def (b₀ a₀ : ℝ) (a : ℤ → ℝ) (k : ℤ) :
    gapEndpointL b₀ a₀ a k = if k = 0 then a₀ else a k := rfl

@[simp, grind =] lemma gapEndpointL_zero (b₀ a₀ : ℝ) (a : ℤ → ℝ) :
    gapEndpointL b₀ a₀ a 0 = a₀ := by simp [gapEndpointL]

@[simp, grind =] lemma gapEndpointL_of_ne_zero (b₀ a₀ : ℝ) (a : ℤ → ℝ) {k : ℤ} (hk : k ≠ 0) :
    gapEndpointL b₀ a₀ a k = a k := by simp [gapEndpointL, hk]

/-- Right gap endpoint $b_k$ for $k \ne 0$, and outer lower edge $b_0$ for $k = 0$. -/
def gapEndpointR (b₀ _a₀ : ℝ) (b : ℤ → ℝ) (k : ℤ) : ℝ := if k = 0 then b₀ else b k

lemma gapEndpointR_def (b₀ a₀ : ℝ) (b : ℤ → ℝ) (k : ℤ) :
    gapEndpointR b₀ a₀ b k = if k = 0 then b₀ else b k := rfl

@[simp, grind =] lemma gapEndpointR_zero (b₀ a₀ : ℝ) (b : ℤ → ℝ) :
    gapEndpointR b₀ a₀ b 0 = b₀ := by simp [gapEndpointR]

@[simp, grind =] lemma gapEndpointR_of_ne_zero (b₀ a₀ : ℝ) (b : ℤ → ℝ) {k : ℤ} (hk : k ≠ 0) :
    gapEndpointR b₀ a₀ b k = b k := by simp [gapEndpointR, hk]

/-- Inter-gap distance $\eta_{jl}$ between gaps indexed by $j, l \in \mathcal{K}_0$. -/
def gapDist (b₀ a₀ : ℝ) (a b : ℤ → ℝ) (j l : ℤ) : ℝ :=
  if j = l then 0 else if j = 0 then min (a l - b₀) (a₀ - b l)
  else if l = 0 then min (a j - b₀) (a₀ - b j) else max (a l - b j) (a j - b l)

lemma gapDist_def (b₀ a₀ : ℝ) (a b : ℤ → ℝ) (j l : ℤ) :
    gapDist b₀ a₀ a b j l =
      if j = l then 0 else if j = 0 then min (a l - b₀) (a₀ - b l)
      else if l = 0 then min (a j - b₀) (a₀ - b j) else max (a l - b j) (a j - b l) := rfl

@[simp, grind =] lemma gapDist_self (b₀ a₀ : ℝ) (a b : ℤ → ℝ) (j : ℤ) :
    gapDist b₀ a₀ a b j j = 0 := by simp [gapDist]

lemma gapDist_symm (b₀ a₀ : ℝ) (a b : ℤ → ℝ) (j l : ℤ) :
    gapDist b₀ a₀ a b j l = gapDist b₀ a₀ a b l j := by
  by_cases hjl : j = l
  · subst hjl; simp [gapDist]
  · by_cases hj : j = 0
    · subst hj; simp [gapDist, hjl, Ne.symm hjl]
    · by_cases hl : l = 0
      · subst hl; simp [gapDist, hjl, Ne.symm hjl]
      · simp [gapDist, hjl, Ne.symm hjl, hj, hl, max_comm]

/-- A separated gap configuration on $[b_0, a_0]$. -/
def IsGapConfig (b₀ a₀ : ℝ) (K : Set ℤ) (a b : ℤ → ℝ) : Prop :=
  b₀ < a₀ ∧ 0 ∉ K ∧ (∀ k ∈ K, b₀ < a k ∧ a k < b k ∧ b k < a₀) ∧
    (∀ j ∈ K, ∀ l ∈ K, j ≠ l → b j < a l ∨ b l < a j)

@[simp, grind =] lemma isGapConfig_iff (b₀ a₀ : ℝ) (K : Set ℤ) (a b : ℤ → ℝ) :
    IsGapConfig b₀ a₀ K a b ↔ b₀ < a₀ ∧ 0 ∉ K ∧
      (∀ k ∈ K, b₀ < a k ∧ a k < b k ∧ b k < a₀) ∧
      (∀ j ∈ K, ∀ l ∈ K, j ≠ l → b j < a l ∨ b l < a j) := Iff.rfl

section GapGeometry
variable {b₀ a₀ : ℝ} {K : Set ℤ} {a b : ℤ → ℝ}

lemma gapSpectrum_subset_Icc (b₀ a₀ : ℝ) (K : Set ℤ) (a b : ℤ → ℝ) :
    gapSpectrum b₀ a₀ K a b ⊆ Set.Icc b₀ a₀ := Set.sdiff_subset

lemma isClosed_gapSpectrum (b₀ a₀ : ℝ) (K : Set ℤ) (a b : ℤ → ℝ) :
    IsClosed (gapSpectrum b₀ a₀ K a b) := isClosed_Icc.sdiff (isOpen_biUnion fun _ _ ↦ isOpen_Ioo)

lemma isCompact_gapSpectrum (b₀ a₀ : ℝ) (K : Set ℤ) (a b : ℤ → ℝ) :
    IsCompact (gapSpectrum b₀ a₀ K a b) :=
  isCompact_Icc.of_isClosed_subset (isClosed_gapSpectrum b₀ a₀ K a b) Set.sdiff_subset

lemma gapLength_pos (hcfg : IsGapConfig b₀ a₀ K a b) {k : ℤ} (hk : k ∈ gapIndexSet K) :
    0 < gapLength b₀ a₀ a b k := by
  rcases Set.mem_insert_iff.mp hk with rfl | hkK
  · simp [sub_pos, hcfg.1]
  · rw [gapLength_of_ne_zero _ _ _ _ (fun h ↦ hcfg.2.1 (h ▸ hkK))]
    linarith [(hcfg.2.2.1 k hkK).2.1]

lemma gapDist_pos (hcfg : IsGapConfig b₀ a₀ K a b) {j l : ℤ}
    (hj : j ∈ gapIndexSet K) (hl : l ∈ gapIndexSet K) (hjl : j ≠ l) :
    0 < gapDist b₀ a₀ a b j l := by
  rcases hcfg with ⟨_, h0K, hbounds, hsep⟩
  rcases Set.mem_insert_iff.mp hj with rfl | hjK <;>
    rcases Set.mem_insert_iff.mp hl with rfl | hlK
  · exact absurd rfl hjl
  · simp only [gapDist_def, hjl, ↓reduceIte]
    rcases hbounds l hlK with ⟨h1, _, h3⟩; exact lt_min (sub_pos.mpr h1) (sub_pos.mpr h3)
  · simp only [gapDist_def, hjl, ↓reduceIte]
    rcases hbounds j hjK with ⟨h1, _, h3⟩; exact lt_min (sub_pos.mpr h1) (sub_pos.mpr h3)
  · have hj0 : j ≠ 0 := fun h ↦ h0K (h ▸ hjK); have hl0 : l ≠ 0 := fun h ↦ h0K (h ▸ hlK)
    simp only [gapDist_def, hjl, hj0, hl0, ↓reduceIte]
    rcases hsep j hjK l hlK hjl with h | h
    · exact lt_max_of_lt_left (sub_pos.mpr h)
    · exact lt_max_of_lt_right (sub_pos.mpr h)

lemma gapEndpointL_mem_Icc (hcfg : IsGapConfig b₀ a₀ K a b) {k : ℤ} (hk : k ∈ gapIndexSet K) :
    gapEndpointL b₀ a₀ a k ∈ Set.Icc b₀ a₀ := by
  rcases Set.mem_insert_iff.mp hk with rfl | hkK
  · exact ⟨le_of_lt hcfg.1, le_rfl⟩
  · rw [gapEndpointL_of_ne_zero _ _ _ (fun h ↦ hcfg.2.1 (h ▸ hkK))]
    rcases hcfg.2.2.1 k hkK with ⟨h1, h2, h3⟩; exact ⟨le_of_lt h1, le_of_lt (h2.trans h3)⟩

lemma gapEndpointR_mem_Icc (hcfg : IsGapConfig b₀ a₀ K a b) {k : ℤ} (hk : k ∈ gapIndexSet K) :
    gapEndpointR b₀ a₀ b k ∈ Set.Icc b₀ a₀ := by
  rcases Set.mem_insert_iff.mp hk with rfl | hkK
  · exact ⟨le_rfl, le_of_lt hcfg.1⟩
  · rw [gapEndpointR_of_ne_zero _ _ _ (fun h ↦ hcfg.2.1 (h ▸ hkK))]
    rcases hcfg.2.2.1 k hkK with ⟨h1, h2, h3⟩; exact ⟨le_of_lt (h1.trans h2), le_of_lt h3⟩

lemma gapEndpoints_pairwise_distinct (hcfg : IsGapConfig b₀ a₀ K a b) {j l : ℤ}
    (hj : j ∈ gapIndexSet K) (hl : l ∈ gapIndexSet K) :
    gapEndpointL b₀ a₀ a j ≠ gapEndpointR b₀ a₀ b l ∧
      (j ≠ l → gapEndpointL b₀ a₀ a j ≠ gapEndpointL b₀ a₀ a l ∧
        gapEndpointR b₀ a₀ b j ≠ gapEndpointR b₀ a₀ b l) := by
  rcases hcfg with ⟨hb0a0, h0K, hbounds, hsep⟩
  rcases Set.mem_insert_iff.mp hj with rfl | hjK <;>
    rcases Set.mem_insert_iff.mp hl with rfl | hlK
  · exact ⟨ne_of_gt hb0a0, fun h ↦ absurd rfl h⟩
  · have hl0 : l ≠ 0 := fun h ↦ h0K (h ▸ hlK); rcases hbounds l hlK with ⟨h1, h2, h3⟩
    simp only [gapEndpointL_zero, gapEndpointR_zero, gapEndpointL_of_ne_zero _ _ _ hl0,
      gapEndpointR_of_ne_zero _ _ _ hl0]
    exact ⟨ne_of_gt h3, fun _ ↦ ⟨ne_of_gt (h2.trans h3), ne_of_lt (h1.trans h2)⟩⟩
  · have hj0 : j ≠ 0 := fun h ↦ h0K (h ▸ hjK); rcases hbounds j hjK with ⟨h1, h2, h3⟩
    simp only [gapEndpointL_zero, gapEndpointR_zero, gapEndpointL_of_ne_zero _ _ _ hj0,
      gapEndpointR_of_ne_zero _ _ _ hj0]
    exact ⟨ne_of_gt h1, fun _ ↦ ⟨ne_of_lt (h2.trans h3), ne_of_gt (h1.trans h2)⟩⟩
  · have hj0 : j ≠ 0 := fun h ↦ h0K (h ▸ hjK); have hl0 : l ≠ 0 := fun h ↦ h0K (h ▸ hlK)
    simp only [gapEndpointL_of_ne_zero _ _ _ hj0, gapEndpointR_of_ne_zero _ _ _ hl0,
      gapEndpointL_of_ne_zero _ _ _ hl0, gapEndpointR_of_ne_zero _ _ _ hj0]
    rcases hbounds j hjK with ⟨_, hj2, _⟩; rcases hbounds l hlK with ⟨_, hl2, _⟩
    refine ⟨?_, fun hjl ↦ ?_⟩
    · by_cases hjl : j = l
      · subst hjl; exact ne_of_lt hj2
      · rcases hsep j hjK l hlK hjl with h | h
        · exact ne_of_lt (hj2.trans (h.trans hl2))
        · exact ne_of_gt h
    · rcases hsep j hjK l hlK hjl with h | h
      · exact ⟨ne_of_lt (hj2.trans h), ne_of_lt (h.trans hl2)⟩
      · exact ⟨ne_of_gt (hl2.trans h), ne_of_gt (h.trans hj2)⟩

/-! ### Craig Interaction Factors and Summable Square-Root Craig Condition -/

/-- Logarithmic Craig sum
$\frac{1}{2} \sum_{l \in \mathcal{K}_0 \setminus \{j\}} \log(1 + \gamma_l / \eta_{jl})$. -/
def craigLogSum (b₀ a₀ : ℝ) (K : Set ℤ) (a b : ℤ → ℝ) (j : ℤ) : ℝ :=
  ∑' l : {l : ℤ // l ∈ insert 0 K ∧ l ≠ j},
    (1 / 2 : ℝ) * Real.log (1 + gapLength b₀ a₀ a b l.1 / gapDist b₀ a₀ a b j l.1)

lemma craigLogSum_def (b₀ a₀ : ℝ) (K : Set ℤ) (a b : ℤ → ℝ) (j : ℤ) :
    craigLogSum b₀ a₀ K a b j = ∑' l : {l : ℤ // l ∈ insert 0 K ∧ l ≠ j},
      (1 / 2 : ℝ) * Real.log (1 + gapLength b₀ a₀ a b l.1 / gapDist b₀ a₀ a b j l.1) := rfl

/-- Craig gap-interaction factor
$\mathcal{C}_j = \prod_{l \in \mathcal{K}_0 \setminus \{j\}} (1 + \gamma_l / \eta_{jl})^{1/2}$. -/
def craigFactor (b₀ a₀ : ℝ) (K : Set ℤ) (a b : ℤ → ℝ) (j : ℤ) : ℝ :=
  Real.exp (craigLogSum b₀ a₀ K a b j)

lemma craigFactor_def (b₀ a₀ : ℝ) (K : Set ℤ) (a b : ℤ → ℝ) (j : ℤ) :
    craigFactor b₀ a₀ K a b j = Real.exp (craigLogSum b₀ a₀ K a b j) := rfl

lemma craigFactor_pos (b₀ a₀ : ℝ) (K : Set ℤ) (a b : ℤ → ℝ) (j : ℤ) :
    0 < craigFactor b₀ a₀ K a b j := Real.exp_pos _

/-- The summable square-root Craig condition. -/
def SummableSqrtCraig (b₀ a₀ : ℝ) (K : Set ℤ) (a b : ℤ → ℝ) : Prop :=
  (∀ j ∈ insert 0 K, Summable fun l : {l : ℤ // l ∈ insert 0 K ∧ l ≠ j} ↦
      Real.log (1 + gapLength b₀ a₀ a b l.1 / gapDist b₀ a₀ a b j l.1)) ∧
  Summable fun j : {j : ℤ // j ∈ insert 0 K} ↦
    Real.sqrt (gapLength b₀ a₀ a b j.1) * craigFactor b₀ a₀ K a b j.1

@[simp, grind =] lemma summableSqrtCraig_iff (b₀ a₀ : ℝ) (K : Set ℤ) (a b : ℤ → ℝ) :
    SummableSqrtCraig b₀ a₀ K a b ↔
      (∀ j ∈ insert 0 K, Summable fun l : {l : ℤ // l ∈ insert 0 K ∧ l ≠ j} ↦
        Real.log (1 + gapLength b₀ a₀ a b l.1 / gapDist b₀ a₀ a b j l.1)) ∧
      Summable fun j : {j : ℤ // j ∈ insert 0 K} ↦
        Real.sqrt (gapLength b₀ a₀ a b j.1) * craigFactor b₀ a₀ K a b j.1 := Iff.rfl

private lemma log_one_add_gapLength_div_nonneg (hcfg : IsGapConfig b₀ a₀ K a b) {j l : ℤ}
    (hj : j ∈ insert 0 K) (hl : l ∈ insert 0 K) (hlj : l ≠ j) :
    0 ≤ Real.log (1 + gapLength b₀ a₀ a b l / gapDist b₀ a₀ a b j l) :=
  Real.log_nonneg (by linarith [div_pos (gapLength_pos hcfg hl) (gapDist_pos hcfg hj hl hlj.symm)])

private lemma sqrt_eq_exp_half_log {x : ℝ} (hx : 0 < x) :
    Real.sqrt x = Real.exp ((1 / 2 : ℝ) * Real.log x) := by
  have hsq : Real.exp ((1 / 2 : ℝ) * Real.log x) ^ 2 = x := by
    rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log x =
      Real.log x by ring, Real.exp_log hx]
  calc Real.sqrt x = Real.sqrt (Real.exp ((1 / 2 : ℝ) * Real.log x) ^ 2) := by rw [hsq]
    _ = Real.exp ((1 / 2 : ℝ) * Real.log x) := Real.sqrt_sq (le_of_lt (Real.exp_pos _))

lemma one_le_craigFactor (hcfg : IsGapConfig b₀ a₀ K a b) {j : ℤ} (hj : j ∈ insert 0 K) :
    1 ≤ craigFactor b₀ a₀ K a b j := by
  rw [craigFactor_def, Real.one_le_exp_iff]
  exact tsum_nonneg fun l ↦
    mul_nonneg (by norm_num) (log_one_add_gapLength_div_nonneg hcfg hj l.2.1 l.2.2)

lemma prod_sqrt_one_add_le_craigFactor (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) {J : Finset ℤ} (hJ : (J : Set ℤ) ⊆ K)
    {j : ℤ} (hj : j ∈ insert 0 K) :
    ∏ l ∈ (insert 0 J).erase j,
      Real.sqrt (1 + gapLength b₀ a₀ a b l / gapDist b₀ a₀ a b j l) ≤
      craigFactor b₀ a₀ K a b j := by
  have hmem : ∀ l ∈ (insert 0 J).erase j, l ∈ insert 0 K ∧ l ≠ j := fun l hl ↦ by
    rcases Finset.mem_erase.mp hl with ⟨hlj, hl0J⟩
    rcases Finset.mem_insert.mp hl0J with rfl | hlJ
    · exact ⟨Set.mem_insert 0 K, hlj⟩
    · exact ⟨Set.mem_insert_of_mem 0 (hJ hlJ), hlj⟩
  have hprod : ∏ l ∈ (insert 0 J).erase j,
        Real.sqrt (1 + gapLength b₀ a₀ a b l / gapDist b₀ a₀ a b j l) =
      Real.exp (∑ l ∈ (insert 0 J).erase j,
        (1 / 2 : ℝ) * Real.log (1 + gapLength b₀ a₀ a b l / gapDist b₀ a₀ a b j l)) := by
    rw [Real.exp_sum]; refine Finset.prod_congr rfl fun l hl ↦ ?_
    have ⟨hlK, hlj⟩ := hmem l hl
    have hγ := gapLength_pos hcfg hlK; have hη := gapDist_pos hcfg hj hlK hlj.symm
    exact sqrt_eq_exp_half_log (by positivity)
  rw [hprod, craigFactor_def]; apply Real.exp_le_exp.mpr
  let f : {l : ℤ // l ∈ insert 0 K ∧ l ≠ j} → ℝ := fun l ↦
    (1 / 2 : ℝ) * Real.log (1 + gapLength b₀ a₀ a b l.1 / gapDist b₀ a₀ a b j l.1)
  let emb : {l // l ∈ (insert 0 J).erase j} ↪ {l : ℤ // l ∈ insert 0 K ∧ l ≠ j} :=
    ⟨fun x ↦ ⟨x.1, hmem x.1 x.2⟩, fun x y h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let S := ((insert 0 J).erase j).attach.map emb
  have hsum_eq : ∑ l ∈ (insert 0 J).erase j,
      (1 / 2 : ℝ) * Real.log (1 + gapLength b₀ a₀ a b l / gapDist b₀ a₀ a b j l) =
      ∑ l ∈ S, f l := by rw [Finset.sum_map, ← Finset.sum_attach ((insert 0 J).erase j)]; rfl
  rw [hsum_eq]
  exact ((hcraig.1 j hj).mul_left (1 / 2 : ℝ)).sum_le_tsum S fun l _ ↦
    mul_nonneg (by norm_num) (log_one_add_gapLength_div_nonneg hcfg hj l.2.1 l.2.2)

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn := Finset.sum_nonneg hfs; have hih := ih hfs; nlinarith

/-- Under `SummableSqrtCraig`, $\sum_{l \in \mathcal{K}_0 \setminus \{j\}} \gamma_l / \eta_{jl}$
converges for every $j \in \mathcal{K}_0$. -/
lemma summable_gapLength_div_gapDist (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) {j : ℤ} (hj : j ∈ insert 0 K) :
    Summable fun l : {l : ℤ // l ∈ insert 0 K ∧ l ≠ j} ↦
      gapLength b₀ a₀ a b l.1 / gapDist b₀ a₀ a b j l.1 := by
  let x : {l : ℤ // l ∈ insert 0 K ∧ l ≠ j} → ℝ := fun l ↦
    gapLength b₀ a₀ a b l.1 / gapDist b₀ a₀ a b j l.1
  have hx_pos : ∀ l, 0 < x l := fun l ↦
    div_pos (gapLength_pos hcfg l.2.1) (gapDist_pos hcfg hj l.2.1 l.2.2.symm)
  refine summable_of_sum_le (fun l ↦ le_of_lt (hx_pos l)) (c := Real.exp (∑' l, Real.log (1 + x l)))
    fun F ↦ ?_
  have h1 := one_add_sum_le_prod_one_add F fun l _ ↦ le_of_lt (hx_pos l)
  have h2 : ∏ l ∈ F, (1 + x l) = Real.exp (∑ l ∈ F, Real.log (1 + x l)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun l _ ↦ (Real.exp_log (by linarith [hx_pos l])).symm
  have h3 := (hcraig.1 j hj).sum_le_tsum F fun l _ ↦
    log_one_add_gapLength_div_nonneg hcfg hj l.2.1 l.2.2
  linarith [Real.exp_le_exp.mpr h3]

/-! ### One-Gap Ratio and Exterior Denominator Estimates -/

/-- Valid Dirichlet data $\xi_k \in [a_k, b_k]$ for all $k \in \mathcal{K}$. -/
def IsDirichletData (K : Set ℤ) (a b ξ : ℤ → ℝ) : Prop := ∀ k ∈ K, ξ k ∈ Set.Icc (a k) (b k)

@[simp, grind =] lemma isDirichletData_iff (K : Set ℤ) (a b ξ : ℤ → ℝ) :
    IsDirichletData K a b ξ ↔ ∀ k ∈ K, ξ k ∈ Set.Icc (a k) (b k) := Iff.rfl

private lemma div_sqrt_self_eq {x : ℝ} (hx : 0 < x) : x / Real.sqrt x = Real.sqrt x := by
  rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hx)), Real.mul_self_sqrt (le_of_lt hx)]

private lemma ratio_bounds_of_sep {η d γ u : ℝ} (hη : 0 < η) (hηd : η ≤ d) (hγ : 0 < γ)
    (hu_lo : d ≤ u) (hu_hi : u ≤ d + γ) :
    (Real.sqrt (1 + γ / η))⁻¹ ≤ u / Real.sqrt (d * (d + γ)) ∧
      u / Real.sqrt (d * (d + γ)) ≤ Real.sqrt (1 + γ / η) := by
  have hd : 0 < d := lt_of_lt_of_le hη hηd; have hdγ : 0 < d + γ := by linarith
  have hsqrt_le : Real.sqrt (1 + γ / d) ≤ Real.sqrt (1 + γ / η) :=
    Real.sqrt_le_sqrt (by linarith [div_le_div_of_nonneg_left (le_of_lt hγ) hη hηd])
  have hprod_pos : 0 < Real.sqrt (d * (d + γ)) := Real.sqrt_pos.mpr (mul_pos hd hdγ)
  have hrat : (d + γ) / d = 1 + γ / d := by field_simp
  have hhi_eq : (d + γ) / Real.sqrt (d * (d + γ)) = Real.sqrt (1 + γ / d) := by
    rw [← hrat, Real.sqrt_div (le_of_lt hdγ), Real.sqrt_mul (le_of_lt hd), mul_comm (Real.sqrt d),
      div_mul_eq_div_div, div_sqrt_self_eq hdγ]
  have hlo_eq : d / Real.sqrt (d * (d + γ)) = (Real.sqrt (1 + γ / d))⁻¹ := by
    rw [← hrat, Real.sqrt_div (le_of_lt hdγ), inv_div, Real.sqrt_mul (le_of_lt hd),
      div_mul_eq_div_div, div_sqrt_self_eq hd]
  exact ⟨(inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_le).trans <|
      hlo_eq.symm ▸ div_le_div_of_nonneg_right hu_lo (le_of_lt hprod_pos),
    (div_le_div_of_nonneg_right hu_hi (le_of_lt hprod_pos)).trans <| hhi_eq.symm ▸ hsqrt_le⟩

private lemma endpoint_gap_separation (hcfg : IsGapConfig b₀ a₀ K a b) {k l : ℤ}
    (hk : k ∈ insert 0 K) (hl : l ∈ K) (hkl : k ≠ l) {e : ℝ}
    (he : e = gapEndpointL b₀ a₀ a k ∨ e = gapEndpointR b₀ a₀ b k) :
    (e < a l ∧ gapDist b₀ a₀ a b k l ≤ a l - e) ∨
      (b l < e ∧ gapDist b₀ a₀ a b k l ≤ e - b l) := by
  rcases hcfg with ⟨_, h0K, hbounds, hsep⟩
  have hl0 : l ≠ 0 := fun h ↦ h0K (h ▸ hl); rcases hbounds l hl with ⟨hl1, _, hl3⟩
  rcases Set.mem_insert_iff.mp hk with rfl | hkK
  · simp only [gapDist_def, hkl, ↓reduceIte]
    rcases he with rfl | rfl
    · exact Or.inr ⟨by simpa using hl3, min_le_right _ _⟩
    · exact Or.inl ⟨by simpa using hl1, min_le_left _ _⟩
  · have hk0 : k ≠ 0 := fun h ↦ h0K (h ▸ hkK); rcases hbounds k hkK with ⟨_, hk2, _⟩
    simp only [gapDist_def, hkl, hk0, hl0, ↓reduceIte]
    rcases hsep k hkK l hl hkl with h | h
    · left; rw [max_eq_left (by linarith)]
      rcases he with rfl | rfl
      · rw [gapEndpointL_of_ne_zero _ _ _ hk0]; constructor <;> linarith
      · rw [gapEndpointR_of_ne_zero _ _ _ hk0]; constructor <;> linarith
    · right; rw [max_eq_right (by linarith)]
      rcases he with rfl | rfl
      · rw [gapEndpointL_of_ne_zero _ _ _ hk0]; constructor <;> linarith
      · rw [gapEndpointR_of_ne_zero _ _ _ hk0]; constructor <;> linarith

/-- One-gap ratio estimate. -/
lemma one_gap_ratio_bounds (hcfg : IsGapConfig b₀ a₀ K a b) {k l : ℤ}
    (hk : k ∈ insert 0 K) (hl : l ∈ K) (hkl : k ≠ l) {e ξl : ℝ}
    (he : e = gapEndpointL b₀ a₀ a k ∨ e = gapEndpointR b₀ a₀ b k)
    (hξ : ξl ∈ Set.Icc (a l) (b l)) :
    (Real.sqrt (1 + gapLength b₀ a₀ a b l / gapDist b₀ a₀ a b k l))⁻¹ ≤
        |e - ξl| / Real.sqrt (|e - a l| * |e - b l|) ∧
      |e - ξl| / Real.sqrt (|e - a l| * |e - b l|) ≤
        Real.sqrt (1 + gapLength b₀ a₀ a b l / gapDist b₀ a₀ a b k l) := by
  have hl0 : l ≠ 0 := fun h ↦ hcfg.2.1 (h ▸ hl)
  have hη := gapDist_pos hcfg hk (Set.mem_insert_of_mem 0 hl) hkl
  have hγ := gapLength_pos hcfg (Set.mem_insert_of_mem 0 hl)
  have hγ_eq := gapLength_of_ne_zero b₀ a₀ a b hl0; rcases hξ with ⟨haξ, hξb⟩
  rcases endpoint_gap_separation hcfg hk hl hkl he with ⟨he_lt, hη_le⟩ | ⟨he_gt, hη_le⟩
  · rw [show |e - a l| = a l - e by rw [abs_of_neg (by linarith)]; ring,
      show |e - b l| = (a l - e) + gapLength b₀ a₀ a b l by
        rw [hγ_eq, abs_of_neg (by linarith)]; ring,
      show |e - ξl| = ξl - e by rw [abs_of_nonpos (by linarith)]; ring]
    exact ratio_bounds_of_sep hη hη_le hγ (by linarith) (by linarith [hγ_eq])
  · rw [show |e - b l| = e - b l from abs_of_pos (by linarith),
      show |e - a l| = (e - b l) + gapLength b₀ a₀ a b l by
        rw [hγ_eq, abs_of_pos (by linarith)]; ring,
      show |e - ξl| = e - ξl from abs_of_nonneg (by linarith), mul_comm ((e - b l) + _)]
    exact ratio_bounds_of_sep hη hη_le hγ (by linarith) (by linarith [hγ_eq])

/-- Exterior denominator bound for $k \in \mathcal{K}$ and $e \in \{a_k, b_k\}$. -/
lemma exterior_denom_bound (hcfg : IsGapConfig b₀ a₀ K a b) {k : ℤ} (hk : k ∈ K) {e : ℝ}
    (he : e = a k ∨ e = b k) :
    1 / Real.sqrt ((e - b₀) * (a₀ - e)) ≤
      (Real.sqrt 2 / (a₀ - b₀)) * Real.sqrt (1 + (a₀ - b₀) / gapDist b₀ a₀ a b k 0) := by
  have hk0 : k ≠ 0 := fun h ↦ hcfg.2.1 (h ▸ hk)
  rcases hcfg.2.2.1 k hk with ⟨h1, h2, h3⟩; have hγ0 : 0 < a₀ - b₀ := sub_pos.mpr hcfg.1
  have hη_eq : gapDist b₀ a₀ a b k 0 = min (a k - b₀) (a₀ - b k) := by simp [gapDist_def, hk0]
  have hη : 0 < gapDist b₀ a₀ a b k 0 := by
    rw [hη_eq]; exact lt_min (sub_pos.mpr h1) (sub_pos.mpr h3)
  have hx_ge : gapDist b₀ a₀ a b k 0 ≤ e - b₀ := by
    rw [hη_eq]; rcases he with rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_left _ _).trans (by linarith)
  have hy_ge : gapDist b₀ a₀ a b k 0 ≤ a₀ - e := by
    rw [hη_eq]; rcases he with rfl | rfl
    · exact (min_le_right _ _).trans (by linarith)
    · exact min_le_right _ _
  have hxy_ge : (a₀ - b₀) * gapDist b₀ a₀ a b k 0 ≤ 2 * ((e - b₀) * (a₀ - e)) := by
    rcases le_total (e - b₀) (a₀ - e) with h | h <;> nlinarith
  refine le_of_sq_le_sq ?_ (by positivity)
  have hx_pos := lt_of_lt_of_le hη hx_ge; have hy_pos := lt_of_lt_of_le hη hy_ge
  rw [div_pow, one_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hinv : 1 / ((e - b₀) * (a₀ - e)) ≤ 2 / ((a₀ - b₀) * gapDist b₀ a₀ a b k 0) := by
    rw [div_le_div_iff₀ (mul_pos hx_pos hy_pos) (mul_pos hγ0 hη)]; linarith
  rw [show 2 / (a₀ - b₀) ^ 2 * (1 + (a₀ - b₀) / gapDist b₀ a₀ a b k 0) =
      2 / (a₀ - b₀) ^ 2 + 2 / ((a₀ - b₀) * gapDist b₀ a₀ a b k 0) by field_simp]
  linarith [div_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hγ0)]

/-! ### Principal Square Root, Finite-Gap Product, and Partial-Fraction Expansion -/

/-- Principal complex square root $\exp(\log(w)/2)$. -/
def principalSqrt (w : ℂ) : ℂ := Complex.exp (Complex.log w / 2)

lemma principalSqrt_def (w : ℂ) : principalSqrt w = Complex.exp (Complex.log w / 2) := rfl

lemma principalSqrt_ne_zero (w : ℂ) : principalSqrt w ≠ 0 := Complex.exp_ne_zero _

lemma principalSqrt_sq {w : ℂ} (hw : w ≠ 0) : principalSqrt w ^ 2 = w := by
  rw [principalSqrt, sq, ← Complex.exp_add, add_halves, Complex.exp_log hw]

lemma norm_principalSqrt {w : ℂ} (hw : w ≠ 0) : ‖principalSqrt w‖ = Real.sqrt ‖w‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← norm_pow, principalSqrt_sq hw]

lemma tendsto_principalSqrt_ofReal_pos {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ principalSqrt ((x : ℂ) + Complex.I * (y : ℂ)))
      (𝓝[>] 0) (𝓝 (Real.sqrt x : ℂ)) := by
  have hmem : (x : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa))
  have hcont : ContinuousAt (fun z : ℂ ↦ principalSqrt z) (x : ℂ) :=
    Complex.continuous_exp.continuousAt.comp
      ((continuousAt_clog hmem).div_const 2)
  have hev : principalSqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
    rw [principalSqrt_def, ← Complex.ofReal_log hx.le, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_div, ← Complex.ofReal_exp, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hx, div_eq_mul_one_div]
  rw [← hev]
  refine hcont.tendsto.comp ?_
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
    ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds))

lemma tendsto_principalSqrt_ofReal_neg {x : ℝ} (hx : x < 0) :
    Tendsto (fun y : ℝ ↦ principalSqrt ((x : ℂ) + Complex.I * (y : ℂ)))
      (𝓝[>] 0) (𝓝 (Complex.I * (Real.sqrt (-x) : ℂ))) := by
  have harg : Tendsto (fun y : ℝ ↦ (x : ℂ) + Complex.I * (y : ℂ)) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
      ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds))
  have hre : Tendsto (fun y : ℝ ↦ (Complex.log ((x : ℂ) + Complex.I * (y : ℂ))).re / 2)
      (𝓝[>] 0) (𝓝 (Real.log (-x) / 2)) := by
    have hcont : ContinuousAt (fun z : ℂ ↦ Real.log ‖z‖ / 2) (x : ℂ) :=
      ((Real.continuousAt_log (by simpa [Complex.norm_real] using hx.ne)).comp
        continuous_norm.continuousAt).div_const 2
    refine (hcont.tendsto.comp harg).congr (fun y ↦ by simp [Complex.log_re]) |>.trans ?_
    simp [Real.norm_eq_abs, abs_of_neg hx]
  have him : Tendsto (fun y : ℝ ↦ (Complex.log ((x : ℂ) + Complex.I * (y : ℂ))).im / 2)
      (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    have harg_im : Tendsto (fun y : ℝ ↦ ((x : ℂ) + Complex.I * (y : ℂ)).arg)
        (𝓝[>] 0) (𝓝 Real.pi) := by
      have ht : Tendsto (fun y : ℝ ↦ (x : ℂ) + Complex.I * (y : ℂ))
          (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.im}] (x : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg <| by
          filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
          simp [hy.le]
      exact (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
        (by simpa using hx) (by simp)).comp ht
    simpa [Complex.log_im] using harg_im.div_const 2
  have hlog : Tendsto (fun y : ℝ ↦ Complex.log ((x : ℂ) + Complex.I * (y : ℂ)) / 2)
      (𝓝[>] 0) (𝓝 (((Real.log (-x) / 2 : ℝ) : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) := by
    have hsum := ((Complex.continuous_ofReal.tendsto _).comp hre).add
      ((tendsto_const_nhds (x := Complex.I)).mul ((Complex.continuous_ofReal.tendsto _).comp him))
    refine hsum.congr fun y ↦ ?_
    rw [← Complex.re_add_im (Complex.log _ / 2)]
    simp [mul_comm Complex.I]
  have hexp : Complex.exp (((Real.log (-x) / 2 : ℝ) : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) =
      Complex.I * (Real.sqrt (-x) : ℂ) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, mul_comm Complex.I, Complex.exp_mul_I,
      show Real.exp (Real.log (-x) / 2) = Real.sqrt (-x) by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (neg_pos.mpr hx), div_eq_mul_one_div]]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two, mul_comm Complex.I]
  exact hexp ▸ ((Complex.continuous_exp.tendsto _).comp hlog)

/-- Finite-gap canonical Borel transform $g_J(z)$. -/
def finiteGapTransform (b₀ a₀ : ℝ) (a b ξ : ℤ → ℝ) (J : Finset ℤ) (z : ℂ) : ℂ :=
  -(principalSqrt (z - b₀) * principalSqrt (z - a₀))⁻¹ *
    ∏ k ∈ J, ((z - ξ k) / (principalSqrt (z - a k) * principalSqrt (z - b k)))

lemma finiteGapTransform_def (b₀ a₀ : ℝ) (a b ξ : ℤ → ℝ) (J : Finset ℤ) (z : ℂ) :
    finiteGapTransform b₀ a₀ a b ξ J z =
      -(principalSqrt (z - b₀) * principalSqrt (z - a₀))⁻¹ *
        ∏ k ∈ J, ((z - ξ k) / (principalSqrt (z - a k) * principalSqrt (z - b k))) := rfl

lemma finiteGapTransform_sq {ξ : ℤ → ℝ} {J : Finset ℤ} {z : ℂ}
    (hz0 : z ≠ b₀ ∧ z ≠ a₀) (hzJ : ∀ k ∈ J, z ≠ a k ∧ z ≠ b k) :
    finiteGapTransform b₀ a₀ a b ξ J z ^ 2 =
      ((z - b₀) * (z - a₀))⁻¹ * ∏ k ∈ J, ((z - ξ k) ^ 2 / ((z - a k) * (z - b k))) := by
  rw [finiteGapTransform_def, mul_pow, neg_sq, inv_pow, mul_pow,
    principalSqrt_sq (sub_ne_zero.mpr hz0.1), principalSqrt_sq (sub_ne_zero.mpr hz0.2),
    ← Finset.prod_pow]
  congr 1; refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [div_pow, mul_pow, principalSqrt_sq (sub_ne_zero.mpr (hzJ k hk).1),
    principalSqrt_sq (sub_ne_zero.mpr (hzJ k hk).2)]

/-- Finite-gap left endpoint residue $\beta_{k,-}^J$. -/
def finiteBetaL (b₀ a₀ : ℝ) (a b ξ : ℤ → ℝ) (J : Finset ℤ) (k : ℤ) : ℝ :=
  (if k = 0 then (Real.sqrt (a₀ - b₀))⁻¹
   else (ξ k - a k) / (Real.sqrt (b k - a k) * Real.sqrt ((a k - b₀) * (a₀ - a k)))) *
    ∏ l ∈ J.erase k, (|gapEndpointL b₀ a₀ a k - ξ l| /
      Real.sqrt (|gapEndpointL b₀ a₀ a k - a l| * |gapEndpointL b₀ a₀ a k - b l|))

lemma finiteBetaL_def (b₀ a₀ : ℝ) (a b ξ : ℤ → ℝ) (J : Finset ℤ) (k : ℤ) :
    finiteBetaL b₀ a₀ a b ξ J k =
      (if k = 0 then (Real.sqrt (a₀ - b₀))⁻¹
       else (ξ k - a k) / (Real.sqrt (b k - a k) * Real.sqrt ((a k - b₀) * (a₀ - a k)))) *
        ∏ l ∈ J.erase k, (|gapEndpointL b₀ a₀ a k - ξ l| /
          Real.sqrt (|gapEndpointL b₀ a₀ a k - a l| * |gapEndpointL b₀ a₀ a k - b l|)) := rfl

/-- Finite-gap right endpoint residue $\beta_{k,+}^J$. -/
def finiteBetaR (b₀ a₀ : ℝ) (a b ξ : ℤ → ℝ) (J : Finset ℤ) (k : ℤ) : ℝ :=
  (if k = 0 then (Real.sqrt (a₀ - b₀))⁻¹
   else (b k - ξ k) / (Real.sqrt (b k - a k) * Real.sqrt ((b k - b₀) * (a₀ - b k)))) *
    ∏ l ∈ J.erase k, (|gapEndpointR b₀ a₀ b k - ξ l| /
      Real.sqrt (|gapEndpointR b₀ a₀ b k - a l| * |gapEndpointR b₀ a₀ b k - b l|))

lemma finiteBetaR_def (b₀ a₀ : ℝ) (a b ξ : ℤ → ℝ) (J : Finset ℤ) (k : ℤ) :
    finiteBetaR b₀ a₀ a b ξ J k =
      (if k = 0 then (Real.sqrt (a₀ - b₀))⁻¹
       else (b k - ξ k) / (Real.sqrt (b k - a k) * Real.sqrt ((b k - b₀) * (a₀ - b k)))) *
        ∏ l ∈ J.erase k, (|gapEndpointR b₀ a₀ b k - ξ l| /
          Real.sqrt (|gapEndpointR b₀ a₀ b k - a l| * |gapEndpointR b₀ a₀ b k - b l|)) := rfl

private lemma finite_residue_eval_eq {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    {J : Finset ℤ} (hJ : (J : Set ℤ) ⊆ K) {k : ℤ} (hk : k ∈ insert 0 J) (side : Bool) :
    (if side then (finiteBetaL b₀ a₀ a b ξ J k) ^ 2
     else -((finiteBetaR b₀ a₀ a b ξ J k) ^ 2)) *
      (((if side then gapEndpointL b₀ a₀ a k else gapEndpointR b₀ a₀ b k) -
        (if side then gapEndpointR b₀ a₀ b k else gapEndpointL b₀ a₀ a k)) *
        ∏ l ∈ (insert 0 J).erase k,
          (((if side then gapEndpointL b₀ a₀ a k else gapEndpointR b₀ a₀ b k) -
              gapEndpointL b₀ a₀ a l) *
           ((if side then gapEndpointL b₀ a₀ a k else gapEndpointR b₀ a₀ b k) -
              gapEndpointR b₀ a₀ b l))) =
      ∏ l ∈ J, ((if side then gapEndpointL b₀ a₀ a k else gapEndpointR b₀ a₀ b k) - ξ l) ^ 2 := by
  have h0J : (0 : ℤ) ∉ J := fun h ↦ hcfg.2.1 (hJ h)
  have hpc : ∀ (e : ℝ), (e = gapEndpointL b₀ a₀ a k ∨ e = gapEndpointR b₀ a₀ b k) →
      k ∈ insert 0 K → (∏ l ∈ J.erase k, (|e - ξ l| / Real.sqrt (|e - a l| * |e - b l|))) ^ 2 *
        ∏ l ∈ J.erase k, ((e - gapEndpointL b₀ a₀ a l) * (e - gapEndpointR b₀ a₀ b l)) =
        ∏ l ∈ J.erase k, (e - ξ l) ^ 2 := fun e he hkK ↦ by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    rcases Finset.mem_erase.mp hl with ⟨hlk, hlJ⟩
    have hlK := hJ hlJ; have hl0 : l ≠ 0 := fun h ↦ hcfg.2.1 (h ▸ hlK)
    have hl2 : a l < b l := (hcfg.2.2.1 l hlK).2.1
    rw [gapEndpointL_of_ne_zero _ _ _ hl0, gapEndpointR_of_ne_zero _ _ _ hl0]
    have ⟨habs, hpos⟩ :
        (e - a l) * (e - b l) = |e - a l| * |e - b l| ∧ 0 < |e - a l| * |e - b l| := by
      rcases endpoint_gap_separation hcfg hkK hlK hlk.symm he with ⟨hlt, _⟩ | ⟨hgt, _⟩
      · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
        exact ⟨by ring, mul_pos (by linarith) (by linarith)⟩
      · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
        exact ⟨rfl, mul_pos (by linarith) (by linarith)⟩
    rw [div_pow, sq_abs, Real.sq_sqrt (le_of_lt hpos), habs, div_mul_cancel₀ _ (ne_of_gt hpos)]
  rcases Finset.mem_insert.mp hk with rfl | hkJ
  · have her := Finset.erase_insert h0J; have hJer := Finset.erase_eq_of_notMem h0J
    have hγ0 : 0 < a₀ - b₀ := sub_pos.mpr hcfg.1
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, gapEndpointL_zero, gapEndpointR_zero,
      her, finiteBetaL_def, finiteBetaR_def, hJer]
    · have hc := hpc b₀ (Or.inr (gapEndpointR_zero b₀ a₀ b).symm) (Set.mem_insert 0 K)
      rw [hJer] at hc; rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hγ0)]
      have hf : -(a₀ - b₀)⁻¹ * (b₀ - a₀) = 1 := by field_simp [ne_of_gt hγ0]; ring
      linear_combination hc + (∏ l ∈ J, (|b₀ - ξ l| / Real.sqrt (|b₀ - a l| * |b₀ - b l|))) ^ 2 *
        (∏ l ∈ J, ((b₀ - gapEndpointL b₀ a₀ a l) * (b₀ - gapEndpointR b₀ a₀ b l))) * hf
    · have hc := hpc a₀ (Or.inl (gapEndpointL_zero b₀ a₀ a).symm) (Set.mem_insert 0 K)
      rw [hJer] at hc; rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hγ0)]
      have hf : (a₀ - b₀)⁻¹ * (a₀ - b₀) = 1 := inv_mul_cancel₀ (ne_of_gt hγ0)
      linear_combination hc + (∏ l ∈ J, (|a₀ - ξ l| / Real.sqrt (|a₀ - a l| * |a₀ - b l|))) ^ 2 *
        (∏ l ∈ J, ((a₀ - gapEndpointL b₀ a₀ a l) * (a₀ - gapEndpointR b₀ a₀ b l))) * hf
  · have hkK := hJ hkJ; have hk0 : k ≠ 0 := fun h ↦ hcfg.2.1 (h ▸ hkK)
    rcases hcfg.2.2.1 k hkK with ⟨hk1, hk2, hk3⟩
    have her : (insert 0 J).erase k = insert 0 (J.erase k) := Finset.erase_insert_of_ne hk0.symm
    have h0ne : (0 : ℤ) ∉ J.erase k := fun h ↦ h0J (Finset.mem_of_mem_erase h)
    have hγk : 0 < b k - a k := sub_pos.mpr hk2
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, gapEndpointL_of_ne_zero _ _ _ hk0,
      gapEndpointR_of_ne_zero _ _ _ hk0, her, Finset.prod_insert h0ne, gapEndpointL_zero,
      gapEndpointR_zero, finiteBetaL_def, finiteBetaR_def, hk0]
    · have hc := hpc (b k) (Or.inr (gapEndpointR_of_ne_zero b₀ a₀ b hk0).symm)
        (Set.mem_insert_of_mem 0 hkK)
      have hp : 0 < (b k - b₀) * (a₀ - b k) :=
        mul_pos (sub_pos.mpr (hk1.trans hk2)) (sub_pos.mpr hk3)
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hγk), Real.sq_sqrt (le_of_lt hp)]
      have hf : -((b k - ξ k) ^ 2 / ((b k - a k) * ((b k - b₀) * (a₀ - b k)))) *
          ((b k - a k) * ((b k - a₀) * (b k - b₀))) = (b k - ξ k) ^ 2 := by
        have hne1 : b k - b₀ ≠ 0 := ne_of_gt (sub_pos.mpr (hk1.trans hk2))
        field_simp [ne_of_gt hγk, hne1, ne_of_gt (sub_pos.mpr hk3)]; ring
      rw [← Finset.mul_prod_erase J (fun l ↦ (b k - ξ l) ^ 2) hkJ]
      linear_combination (b k - ξ k) ^ 2 * hc +
        (∏ l ∈ J.erase k, (|b k - ξ l| / Real.sqrt (|b k - a l| * |b k - b l|))) ^ 2 *
          (∏ l ∈ J.erase k, ((b k - gapEndpointL b₀ a₀ a l) * (b k - gapEndpointR b₀ a₀ b l))) * hf
    · have hc := hpc (a k) (Or.inl (gapEndpointL_of_ne_zero b₀ a₀ a hk0).symm)
        (Set.mem_insert_of_mem 0 hkK)
      have hp : 0 < (a k - b₀) * (a₀ - a k) :=
        mul_pos (sub_pos.mpr hk1) (sub_pos.mpr (hk2.trans hk3))
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hγk), Real.sq_sqrt (le_of_lt hp)]
      have hf : ((ξ k - a k) ^ 2 / ((b k - a k) * ((a k - b₀) * (a₀ - a k)))) *
          ((a k - b k) * ((a k - a₀) * (a k - b₀))) = (a k - ξ k) ^ 2 := by
        have hne1 : a₀ - a k ≠ 0 := ne_of_gt (sub_pos.mpr (hk2.trans hk3))
        field_simp [ne_of_gt hγk, ne_of_gt (sub_pos.mpr hk1), hne1]; ring
      rw [← Finset.mul_prod_erase J (fun l ↦ (a k - ξ l) ^ 2) hkJ]
      linear_combination (a k - ξ k) ^ 2 * hc +
        (∏ l ∈ J.erase k, (|a k - ξ l| / Real.sqrt (|a k - a l| * |a k - b l|))) ^ 2 *
          (∏ l ∈ J.erase k, ((a k - gapEndpointL b₀ a₀ a l) * (a k - gapEndpointR b₀ a₀ b l))) * hf

private lemma root_injOn (hcfg : IsGapConfig b₀ a₀ K a b) {J : Finset ℤ} (hJ : (J : Set ℤ) ⊆ K) :
    Set.InjOn (fun p : ℤ × Bool ↦
      ((if p.2 then gapEndpointL b₀ a₀ a p.1 else gapEndpointR b₀ a₀ b p.1 : ℝ) : ℂ))
      (((insert 0 J) ×ˢ ({true, false} : Finset Bool) : Finset (ℤ × Bool)) : Set (ℤ × Bool)) := by
  intro p hp q hq hpq
  have hmem : ∀ r ∈ (insert 0 J) ×ˢ ({true, false} : Finset Bool), r.1 ∈ gapIndexSet K := fun r hr ↦
    (Finset.mem_insert.mp (Finset.mem_product.mp hr).1).elim (fun h ↦ h ▸ Set.mem_insert 0 K)
      (fun h ↦ Set.mem_insert_of_mem 0 (hJ h))
  have hpK := hmem p hp; have hqK := hmem q hq; have hpqR := Complex.ofReal_injective hpq
  rcases gapEndpoints_pairwise_distinct hcfg hpK hqK with ⟨hLR, hneq⟩
  cases hp2 : p.2 <;> cases hq2 : q.2
  · by_cases h1 : p.1 = q.1
    · exact Prod.ext h1 (hp2.trans hq2.symm)
    · simp only [hp2, hq2, Bool.false_eq_true, ↓reduceIte] at hpqR; exact absurd hpqR (hneq h1).2
  · simp only [hp2, hq2, Bool.false_eq_true, ↓reduceIte] at hpqR
    exact absurd hpqR.symm (gapEndpoints_pairwise_distinct hcfg hqK hpK).1
  · simp only [hp2, hq2, Bool.false_eq_true, ↓reduceIte] at hpqR; exact absurd hpqR hLR
  · by_cases h1 : p.1 = q.1
    · exact Prod.ext h1 (hp2.trans hq2.symm)
    · simp only [hp2, hq2, ↓reduceIte] at hpqR; exact absurd hpqR (hneq h1).1

/-- Exact finite-gap partial-fraction identity. -/
theorem finiteGapTransform_sq_eq_sum {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    {J : Finset ℤ} (hJ : (J : Set ℤ) ⊆ K) {z : ℂ}
    (hz : ∀ k ∈ insert 0 J,
      z ≠ (gapEndpointL b₀ a₀ a k : ℂ) ∧ z ≠ (gapEndpointR b₀ a₀ b k : ℂ)) :
    finiteGapTransform b₀ a₀ a b ξ J z ^ 2 =
      ∑ k ∈ insert 0 J,
        ((finiteBetaL b₀ a₀ a b ξ J k : ℂ) ^ 2 / (z - gapEndpointL b₀ a₀ a k) -
         (finiteBetaR b₀ a₀ a b ξ J k : ℂ) ^ 2 / (z - gapEndpointR b₀ a₀ b k)) := by
  classical
  have h0J : (0 : ℤ) ∉ J := fun h ↦ hcfg.2.1 (hJ h)
  let idx : Finset (ℤ × Bool) := (insert 0 J) ×ˢ ({true, false} : Finset Bool)
  let rootR : ℤ × Bool → ℝ := fun p ↦
    if p.2 then gapEndpointL b₀ a₀ a p.1 else gapEndpointR b₀ a₀ b p.1
  let root : ℤ × Bool → ℂ := fun p ↦ (rootR p : ℂ)
  let coeffR : ℤ × Bool → ℝ := fun p ↦
    if p.2 then (finiteBetaL b₀ a₀ a b ξ J p.1) ^ 2 else -((finiteBetaR b₀ a₀ a b ξ J p.1) ^ 2)
  let P : Polynomial ℂ := ∏ k ∈ J, (Polynomial.X - Polynomial.C (ξ k : ℂ)) ^ 2
  let R : Polynomial ℂ := ∑ p ∈ idx, Polynomial.C (coeffR p : ℂ) *
      ∏ q ∈ idx.erase p, (Polynomial.X - Polynomial.C (root q))
  have hidx_card : idx.card = 2 * J.card + 2 := by
    simp [idx, Finset.card_product, Finset.card_insert_of_notMem h0J]; ring
  have hP_deg : P.natDegree < idx.card := by
    have hle : P.natDegree ≤ ∑ k ∈ J, ((Polynomial.X - Polynomial.C (ξ k : ℂ)) ^ 2).natDegree :=
      Polynomial.natDegree_prod_le J _
    have hterm : ∀ k ∈ J, ((Polynomial.X - Polynomial.C (ξ k : ℂ)) ^ 2).natDegree ≤ 2 := fun k _ ↦
      (Polynomial.natDegree_pow_le).trans (by simp)
    have hsum : ∑ k ∈ J, ((Polynomial.X - Polynomial.C (ξ k : ℂ)) ^ 2).natDegree ≤ 2 * J.card :=
      (Finset.sum_le_sum hterm).trans (by simp [mul_comm])
    omega
  have hR_deg : R.natDegree < idx.card := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le idx _) ?_
    rw [Finset.fold_max_lt]; refine ⟨by omega, fun p hp ↦ ?_⟩
    calc (Polynomial.C (coeffR p : ℂ) *
            ∏ q ∈ idx.erase p, (Polynomial.X - Polynomial.C (root q))).natDegree
        ≤ (Polynomial.C (coeffR p : ℂ)).natDegree +
            (∏ q ∈ idx.erase p, (Polynomial.X - Polynomial.C (root q))).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + ∑ q ∈ idx.erase p, (Polynomial.X - Polynomial.C (root q)).natDegree := by
          simp only [Polynomial.natDegree_C, add_le_add_iff_left]
          exact Polynomial.natDegree_prod_le _ _
      _ = (idx.erase p).card := by simp
      _ < idx.card := Finset.card_erase_lt_of_mem hp
  have hReval_all : ∀ w : ℂ,
      R.eval w = ∑ p ∈ idx, (coeffR p : ℂ) * ∏ q ∈ idx.erase p, (w - root q) := fun w ↦ by
    change (Polynomial.evalRingHom w) R = _; simp [R, map_sum, Polynomial.eval_prod]
  have heval_zero : ∀ p ∈ idx, (P - R).eval (root p) = 0 := by
    intro ⟨k, s⟩ hp; rw [Polynomial.eval_sub, sub_eq_zero, hReval_all]
    have hPeval : P.eval (root (k, s)) = ((∏ l ∈ J, (rootR (k, s) - ξ l) ^ 2 : ℝ) : ℂ) := by
      simp [P, root, Polynomial.eval_prod]
    have hReval : ∑ r ∈ idx, (coeffR r : ℂ) * ∏ q ∈ idx.erase r, (root (k, s) - root q) =
        (coeffR (k, s) : ℂ) * ∏ q ∈ idx.erase (k, s), (root (k, s) - root q) := by
      rw [Finset.sum_eq_single (k, s)]
      · intro r _ hrp
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrp.symm, hp⟩) (sub_self _), mul_zero]
      · intro hp'; exact absurd hp hp'
    have hprodC : (∏ q ∈ idx.erase (k, s), (root (k, s) - root q)) =
        ((∏ q ∈ idx.erase (k, s), (rootR (k, s) - rootR q) : ℝ) : ℂ) := by simp [root]
    have hk_or : k = 0 ∨ k ∈ J := Finset.mem_insert.mp (Finset.mem_product.mp hp).1
    have hsplit : idx.erase (k, s) =
        insert (k, !s) (((insert 0 J).erase k) ×ˢ ({true, false} : Finset Bool)) := by
      ext ⟨l, t⟩
      simp only [idx, Finset.mem_erase, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      cases s <;> cases t <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
        Bool.true_eq_false, true_or, or_true, and_true, and_false, false_or] <;>
        by_cases hlk : l = k <;> simp [hlk, hk_or]
    rw [hPeval, hReval, hprodC, ← Complex.ofReal_mul]
    congr 1; rw [hsplit, Finset.prod_insert (by simp), Finset.prod_product]
    have h1 : rootR (k, !s) = if s then gapEndpointR b₀ a₀ b k else gapEndpointL b₀ a₀ a k := by
      cases s <;> simp [rootR]
    have h2 : ∏ l ∈ (insert 0 J).erase k, ∏ t ∈ ({true, false} : Finset Bool),
        (rootR (k, s) - rootR (l, t)) = ∏ l ∈ (insert 0 J).erase k,
          ((rootR (k, s) - gapEndpointL b₀ a₀ a l) * (rootR (k, s) - gapEndpointR b₀ a₀ b l)) :=
      Finset.prod_congr rfl fun l _ ↦ by simp [rootR]
    rw [h1, h2]; exact (finite_residue_eval_eq hcfg hJ (Finset.mem_product.mp hp).1 s).symm
  have hPR_zero : P - R = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (P - R) (idx.image root)
      (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩; exact heval_zero p hp)
      (by rw [Finset.card_image_of_injOn (root_injOn hcfg hJ)]
          exact lt_of_le_of_lt (Polynomial.natDegree_sub_le P R) (max_lt hP_deg hR_deg))
  have hPR : P.eval z = R.eval z := sub_eq_zero.mp (by rw [← Polynomial.eval_sub, hPR_zero]; simp)
  have hQ_ne : ∀ p ∈ idx, z - root p ≠ 0 := fun p hp ↦ by
    have hk := (Finset.mem_product.mp hp).1
    cases hp2 : p.2
    · exact sub_ne_zero.mpr (by simpa [root, rootR, hp2] using (hz p.1 hk).2)
    · exact sub_ne_zero.mpr (by simpa [root, rootR, hp2] using (hz p.1 hk).1)
  have hQ_prod : (∏ p ∈ idx, (z - root p)) =
      ((z - b₀) * (z - a₀)) * ∏ k ∈ J, ((z - a k) * (z - b k)) := by
    rw [Finset.prod_product, Finset.prod_insert h0J,
      show ∏ t ∈ ({true, false} : Finset Bool), (z - root (0, t)) = (z - b₀) * (z - a₀) by
        simp [root, rootR, mul_comm]]
    congr 1; refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := fun h ↦ h0J (h ▸ hk); simp [root, rootR, hk0]
  have hz0 : z ≠ (b₀ : ℂ) ∧ z ≠ (a₀ : ℂ) := by
    simpa [gapEndpointL_zero, gapEndpointR_zero] using And.symm (hz 0 (Finset.mem_insert_self 0 J))
  have hzJ : ∀ k ∈ J, z ≠ (a k : ℂ) ∧ z ≠ (b k : ℂ) := fun k hk ↦ by
    have hk0 : k ≠ 0 := fun h ↦ h0J (h ▸ hk)
    simpa [gapEndpointL_of_ne_zero _ _ _ hk0, gapEndpointR_of_ne_zero _ _ _ hk0] using
      hz k (Finset.mem_insert_of_mem hk)
  have hLHS : finiteGapTransform b₀ a₀ a b ξ J z ^ 2 = P.eval z / ∏ p ∈ idx, (z - root p) := by
    rw [finiteGapTransform_sq hz0 hzJ, hQ_prod]
    simp only [P, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Finset.prod_div_distrib]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv ((z - b₀) * (z - a₀))]; ring
  have hRHS : R.eval z / ∏ p ∈ idx, (z - root p) = ∑ k ∈ insert 0 J,
        ((finiteBetaL b₀ a₀ a b ξ J k : ℂ) ^ 2 / (z - gapEndpointL b₀ a₀ a k) -
         (finiteBetaR b₀ a₀ a b ξ J k : ℂ) ^ 2 / (z - gapEndpointR b₀ a₀ b k)) := by
    rw [hReval_all, Finset.sum_div]
    have hterm : ∑ p ∈ idx,
          (coeffR p : ℂ) * (∏ q ∈ idx.erase p, (z - root q)) / (∏ q ∈ idx, (z - root q)) =
        ∑ p ∈ idx, (coeffR p : ℂ) / (z - root p) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hprod_ne : ∏ q ∈ idx.erase p, (z - root q) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q hq ↦ hQ_ne q (Finset.mem_of_mem_erase hq)
      rw [(Finset.mul_prod_erase idx (fun q ↦ z - root q) hp).symm]
      field_simp [hQ_ne p hp, hprod_ne]
    rw [hterm, Finset.sum_product]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [coeffR, root, rootR, sub_eq_add_neg, neg_div]
  rw [hLHS, hPR, hRHS]

/-! ### Bounds on Finite-Gap Residues and Uniform Square-Root Envelope -/

lemma finiteBetaL_nonneg {ξ : ℤ → ℝ} (hξ : IsDirichletData K a b ξ)
    {J : Finset ℤ} {k : ℤ} (hk : k ∈ insert 0 K) : 0 ≤ finiteBetaL b₀ a₀ a b ξ J k := by
  rw [finiteBetaL_def]; refine mul_nonneg ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity)
  split_ifs with hk0
  · positivity
  · have := sub_nonneg.mpr (hξ k ((Set.mem_insert_iff.mp hk).resolve_left hk0)).1; positivity

lemma finiteBetaR_nonneg {ξ : ℤ → ℝ} (hξ : IsDirichletData K a b ξ)
    {J : Finset ℤ} {k : ℤ} (hk : k ∈ insert 0 K) : 0 ≤ finiteBetaR b₀ a₀ a b ξ J k := by
  rw [finiteBetaR_def]; refine mul_nonneg ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity)
  split_ifs with hk0
  · positivity
  · have := sub_nonneg.mpr (hξ k ((Set.mem_insert_iff.mp hk).resolve_left hk0)).2; positivity

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih hfs fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)) (Finset.prod_nonneg hfs)
      (hfa.trans (hfg a (Finset.mem_insert_self a s)))

private lemma finite_prod_ratio_bounds {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    (hξ : IsDirichletData K a b ξ) {J : Finset ℤ} (hJ : (J : Set ℤ) ⊆ K)
    {k : ℤ} (hk : k ∈ insert 0 K) {e : ℝ}
    (he : e = gapEndpointL b₀ a₀ a k ∨ e = gapEndpointR b₀ a₀ b k) :
    (∏ l ∈ J.erase k, Real.sqrt (1 + gapLength b₀ a₀ a b l / gapDist b₀ a₀ a b k l))⁻¹ ≤
        ∏ l ∈ J.erase k, (|e - ξ l| / Real.sqrt (|e - a l| * |e - b l|)) ∧
      ∏ l ∈ J.erase k, (|e - ξ l| / Real.sqrt (|e - a l| * |e - b l|)) ≤
        ∏ l ∈ J.erase k, Real.sqrt (1 + gapLength b₀ a₀ a b l / gapDist b₀ a₀ a b k l) := by
  rw [← Finset.prod_inv_distrib]
  refine ⟨prod_le_prod_real _ (fun _ _ ↦ by positivity) fun l hl ↦ ?_,
    prod_le_prod_real _ (fun _ _ ↦ by positivity) fun l hl ↦ ?_⟩
  · rcases Finset.mem_erase.mp hl with ⟨hlk, hlJ⟩
    exact (one_gap_ratio_bounds hcfg hk (hJ hlJ) hlk.symm he (hξ l (hJ hlJ))).1
  · rcases Finset.mem_erase.mp hl with ⟨hlk, hlJ⟩
    exact (one_gap_ratio_bounds hcfg hk (hJ hlJ) hlk.symm he (hξ l (hJ hlJ))).2

private lemma prod_erase_le_craigFactor (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) {J : Finset ℤ} (hJ : (J : Set ℤ) ⊆ K)
    {k : ℤ} (hk : k ∈ insert 0 K) :
    ∏ l ∈ J.erase k, Real.sqrt (1 + gapLength b₀ a₀ a b l / gapDist b₀ a₀ a b k l) ≤
      craigFactor b₀ a₀ K a b k := by
  have hsub : J.erase k ⊆ (insert 0 J).erase k :=
    Finset.erase_subset_erase k (Finset.subset_insert 0 J)
  have h1 : 1 ≤ ∏ l ∈ (insert 0 J).erase k \ J.erase k,
      Real.sqrt (1 + gapLength b₀ a₀ a b l / gapDist b₀ a₀ a b k l) := by
    simpa using prod_le_prod_real ((insert 0 J).erase k \ J.erase k) (f := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ zero_le_one) fun l hl ↦ by
        rcases Finset.mem_erase.mp (Finset.mem_sdiff.mp hl).1 with ⟨hlk, hl0J⟩
        have hlK : l ∈ insert 0 K := (Finset.mem_insert.mp hl0J).elim
          (fun h ↦ h ▸ Set.mem_insert 0 K) (fun h ↦ Set.mem_insert_of_mem 0 (hJ h))
        rw [Real.one_le_sqrt]
        linarith [div_pos (gapLength_pos hcfg hlK) (gapDist_pos hcfg hk hlK hlk.symm)]
  have hstep : ∏ l ∈ J.erase k, Real.sqrt (1 + gapLength b₀ a₀ a b l / gapDist b₀ a₀ a b k l) ≤
      ∏ l ∈ (insert 0 J).erase k,
        Real.sqrt (1 + gapLength b₀ a₀ a b l / gapDist b₀ a₀ a b k l) := by
    rw [← Finset.prod_sdiff hsub]
    have hnn := Finset.prod_nonneg (s := J.erase k)
      (f := fun l ↦ Real.sqrt (1 + gapLength b₀ a₀ a b l / gapDist b₀ a₀ a b k l))
      fun _ _ ↦ Real.sqrt_nonneg _
    nlinarith
  exact hstep.trans (prod_sqrt_one_add_le_craigFactor hcfg hcraig hJ hk)

private lemma finiteBeta_le_aux {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {J : Finset ℤ} (hJ : (J : Set ℤ) ⊆ K) {k : ℤ} (hk : k ∈ insert 0 K) {e d : ℝ}
    (he : e = gapEndpointL b₀ a₀ a k ∨ e = gapEndpointR b₀ a₀ b k)
    (he_int : k ≠ 0 → e = a k ∨ e = b k) (hd_le : k ∈ K → d ≤ b k - a k) :
    (if k = 0 then (Real.sqrt (a₀ - b₀))⁻¹
     else d / (Real.sqrt (b k - a k) * Real.sqrt ((e - b₀) * (a₀ - e)))) *
      ∏ l ∈ J.erase k, (|e - ξ l| / Real.sqrt (|e - a l| * |e - b l|)) ≤
      (Real.sqrt 2 / (a₀ - b₀)) * Real.sqrt (gapLength b₀ a₀ a b k) *
        craigFactor b₀ a₀ K a b k := by
  have hγ0 : 0 < a₀ - b₀ := sub_pos.mpr hcfg.1
  have h0J : (0 : ℤ) ∉ J := fun h ↦ hcfg.2.1 (hJ h)
  have hprod_ub := (finite_prod_ratio_bounds hcfg hξ hJ hk he).2
  by_cases hk0 : k = 0
  · subst hk0; simp only [↓reduceIte, gapLength_zero]
    have hC := prod_erase_le_craigFactor hcfg hcraig hJ hk
    have hpre : (Real.sqrt (a₀ - b₀))⁻¹ ≤ (Real.sqrt 2 / (a₀ - b₀)) * Real.sqrt (a₀ - b₀) := by
      rw [show (Real.sqrt (a₀ - b₀))⁻¹ = (1 / (a₀ - b₀)) * Real.sqrt (a₀ - b₀) by
        rw [one_div, inv_mul_eq_div, eq_div_iff (ne_of_gt hγ0),
          inv_mul_eq_div, div_sqrt_self_eq hγ0]]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by rw [Real.one_le_sqrt]; norm_num) (le_of_lt hγ0))
        (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_left (hprod_ub.trans hC) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hpre (le_of_lt (craigFactor_pos _ _ _ _ _ _)))
  · simp only [hk0, ↓reduceIte, gapLength_of_ne_zero _ _ _ _ hk0]
    have hkK : k ∈ K := (Set.mem_insert_iff.mp hk).resolve_left hk0
    have hγk : 0 < b k - a k := sub_pos.mpr (hcfg.2.2.1 k hkK).2.1
    have hpre1 : d / Real.sqrt (b k - a k) ≤ Real.sqrt (b k - a k) :=
      (div_le_div_of_nonneg_right (hd_le hkK) (Real.sqrt_nonneg _)).trans_eq (div_sqrt_self_eq hγk)
    have hpre_ub : d / (Real.sqrt (b k - a k) * Real.sqrt ((e - b₀) * (a₀ - e))) ≤
        (Real.sqrt 2 / (a₀ - b₀)) * Real.sqrt (b k - a k) *
          Real.sqrt (1 + gapLength b₀ a₀ a b 0 / gapDist b₀ a₀ a b k 0) := by
      rw [show d / (Real.sqrt (b k - a k) * Real.sqrt ((e - b₀) * (a₀ - e))) =
          (d / Real.sqrt (b k - a k)) * (1 / Real.sqrt ((e - b₀) * (a₀ - e))) by ring,
        gapLength_zero]
      exact (mul_le_mul hpre1 (exterior_denom_bound hcfg hkK (he_int hk0)) (by positivity)
        (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hcomb : Real.sqrt (1 + gapLength b₀ a₀ a b 0 / gapDist b₀ a₀ a b k 0) *
          ∏ l ∈ J.erase k, Real.sqrt (1 + gapLength b₀ a₀ a b l / gapDist b₀ a₀ a b k l) ≤
        craigFactor b₀ a₀ K a b k := by
      let g : ℤ → ℝ := fun l ↦ Real.sqrt (1 + gapLength b₀ a₀ a b l / gapDist b₀ a₀ a b k l)
      have h0_not : (0 : ℤ) ∉ J.erase k := fun h ↦ h0J (Finset.mem_of_mem_erase h)
      change g 0 * ∏ l ∈ J.erase k, g l ≤ craigFactor b₀ a₀ K a b k
      rw [← Finset.prod_insert h0_not, (Finset.erase_insert_of_ne (Ne.symm hk0)).symm]
      exact prod_sqrt_one_add_le_craigFactor hcfg hcraig hJ hk
    calc (d / (Real.sqrt (b k - a k) * Real.sqrt ((e - b₀) * (a₀ - e)))) *
          ∏ l ∈ J.erase k, (|e - ξ l| / Real.sqrt (|e - a l| * |e - b l|))
        ≤ ((Real.sqrt 2 / (a₀ - b₀)) * Real.sqrt (b k - a k) *
            Real.sqrt (1 + gapLength b₀ a₀ a b 0 / gapDist b₀ a₀ a b k 0)) *
          ∏ l ∈ J.erase k, Real.sqrt (1 + gapLength b₀ a₀ a b l / gapDist b₀ a₀ a b k l) :=
          mul_le_mul hpre_ub hprod_ub (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = ((Real.sqrt 2 / (a₀ - b₀)) * Real.sqrt (b k - a k)) *
          (Real.sqrt (1 + gapLength b₀ a₀ a b 0 / gapDist b₀ a₀ a b k 0) *
            ∏ l ∈ J.erase k, Real.sqrt (1 + gapLength b₀ a₀ a b l / gapDist b₀ a₀ a b k l)) := by
          ring
      _ ≤ (Real.sqrt 2 / (a₀ - b₀)) * Real.sqrt (b k - a k) * craigFactor b₀ a₀ K a b k :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)

/-- Uniform upper bound for the finite-gap left endpoint residue $\beta_{k,-}^J$. -/
lemma finiteBetaL_le {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {J : Finset ℤ} (hJ : (J : Set ℤ) ⊆ K) {k : ℤ} (hk : k ∈ insert 0 K) :
    finiteBetaL b₀ a₀ a b ξ J k ≤ (Real.sqrt 2 / (a₀ - b₀)) *
      Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k := by
  have h := finiteBeta_le_aux hcfg hcraig hξ hJ hk (e := gapEndpointL b₀ a₀ a k)
    (d := ξ k - a k) (Or.inl rfl) (fun hk0 ↦ Or.inl (gapEndpointL_of_ne_zero _ _ _ hk0))
    (fun hkK ↦ by linarith [(hξ k hkK).2])
  by_cases hk0 : k = 0
  · subst hk0; simpa [finiteBetaL_def] using h
  · simpa [finiteBetaL_def, hk0, gapEndpointL_of_ne_zero _ _ _ hk0] using h

/-- Uniform upper bound for the finite-gap right endpoint residue $\beta_{k,+}^J$. -/
lemma finiteBetaR_le {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {J : Finset ℤ} (hJ : (J : Set ℤ) ⊆ K) {k : ℤ} (hk : k ∈ insert 0 K) :
    finiteBetaR b₀ a₀ a b ξ J k ≤ (Real.sqrt 2 / (a₀ - b₀)) *
      Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k := by
  have h := finiteBeta_le_aux hcfg hcraig hξ hJ hk (e := gapEndpointR b₀ a₀ b k)
    (d := b k - ξ k) (Or.inr rfl) (fun hk0 ↦ Or.inr (gapEndpointR_of_ne_zero _ _ _ hk0))
    (fun hkK ↦ by linarith [(hξ k hkK).1])
  by_cases hk0 : k = 0
  · subst hk0; simpa [finiteBetaR_def] using h
  · simpa [finiteBetaR_def, hk0, gapEndpointR_of_ne_zero _ _ _ hk0] using h

private lemma inv_craigFactor_le_finite_prod {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {J : Finset ℤ} (hJ : (J : Set ℤ) ⊆ K) {k : ℤ} (hk : k ∈ insert 0 K) {e : ℝ}
    (he : e = gapEndpointL b₀ a₀ a k ∨ e = gapEndpointR b₀ a₀ b k) :
    (craigFactor b₀ a₀ K a b k)⁻¹ ≤
      ∏ l ∈ J.erase k, (|e - ξ l| / Real.sqrt (|e - a l| * |e - b l|)) := by
  have hprod_pos : 0 < ∏ l ∈ J.erase k,
      Real.sqrt (1 + gapLength b₀ a₀ a b l / gapDist b₀ a₀ a b k l) :=
    Finset.prod_pos fun l hl ↦ by
      rcases Finset.mem_erase.mp hl with ⟨hlk, hlJ⟩
      have hγ := gapLength_pos hcfg (Set.mem_insert_of_mem 0 (hJ hlJ))
      have hη := gapDist_pos hcfg hk (Set.mem_insert_of_mem 0 (hJ hlJ)) hlk.symm
      exact Real.sqrt_pos.mpr (by positivity)
  exact (inv_anti₀ hprod_pos (prod_erase_le_craigFactor hcfg hcraig hJ hk)).trans
    (finite_prod_ratio_bounds hcfg hξ hJ hk he).1

lemma finiteBetaL_zero_ge {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {J : Finset ℤ} (hJ : (J : Set ℤ) ⊆ K) :
    (Real.sqrt (a₀ - b₀) * craigFactor b₀ a₀ K a b 0)⁻¹ ≤ finiteBetaL b₀ a₀ a b ξ J 0 := by
  simp only [finiteBetaL_def, ↓reduceIte, mul_inv]
  exact mul_le_mul_of_nonneg_left
    (inv_craigFactor_le_finite_prod hcfg hcraig hξ hJ (Set.mem_insert 0 K) (Or.inl rfl))
    (by positivity)

lemma finiteBetaR_zero_ge {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {J : Finset ℤ} (hJ : (J : Set ℤ) ⊆ K) :
    (Real.sqrt (a₀ - b₀) * craigFactor b₀ a₀ K a b 0)⁻¹ ≤ finiteBetaR b₀ a₀ a b ξ J 0 := by
  simp only [finiteBetaR_def, ↓reduceIte, mul_inv]
  exact mul_le_mul_of_nonneg_left
    (inv_craigFactor_le_finite_prod hcfg hcraig hξ hJ (Set.mem_insert 0 K) (Or.inr rfl))
    (by positivity)

lemma finiteBetaL_ge {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {J : Finset ℤ} (hJ : (J : Set ℤ) ⊆ K) {k : ℤ} (hk : k ∈ K) :
    ((ξ k - a k) / (Real.sqrt (b k - a k) * Real.sqrt ((a k - b₀) * (a₀ - a k)))) *
        (craigFactor b₀ a₀ K a b k)⁻¹ ≤ finiteBetaL b₀ a₀ a b ξ J k := by
  have hk0 : k ≠ 0 := fun h ↦ hcfg.2.1 (h ▸ hk); simp only [finiteBetaL_def, hk0, ↓reduceIte]
  exact mul_le_mul_of_nonneg_left
    (inv_craigFactor_le_finite_prod hcfg hcraig hξ hJ (Set.mem_insert_of_mem 0 hk) (Or.inl rfl))
    (div_nonneg (sub_nonneg.mpr (hξ k hk).1) (by positivity))

lemma finiteBetaR_ge {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {J : Finset ℤ} (hJ : (J : Set ℤ) ⊆ K) {k : ℤ} (hk : k ∈ K) :
    ((b k - ξ k) / (Real.sqrt (b k - a k) * Real.sqrt ((b k - b₀) * (a₀ - b k)))) *
        (craigFactor b₀ a₀ K a b k)⁻¹ ≤ finiteBetaR b₀ a₀ a b ξ J k := by
  have hk0 : k ≠ 0 := fun h ↦ hcfg.2.1 (h ▸ hk); simp only [finiteBetaR_def, hk0, ↓reduceIte]
  exact mul_le_mul_of_nonneg_left
    (inv_craigFactor_le_finite_prod hcfg hcraig hξ hJ (Set.mem_insert_of_mem 0 hk) (Or.inr rfl))
    (div_nonneg (sub_nonneg.mpr (hξ k hk).2) (by positivity))

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn := Finset.sum_nonneg hfs; have hih := ih hfs; nlinarith

/-- Uniform square-root envelope for the finite-gap Borel transform $g_J(z)$. -/
theorem norm_finiteGapTransform_le {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {J : Finset ℤ} (hJ : (J : Set ℤ) ⊆ K) {z : ℂ}
    (hz : ∀ k ∈ insert 0 J,
      z ≠ (gapEndpointL b₀ a₀ a k : ℂ) ∧ z ≠ (gapEndpointR b₀ a₀ b k : ℂ)) :
    ‖finiteGapTransform b₀ a₀ a b ξ J z‖ ≤ (Real.sqrt 2 / (a₀ - b₀)) *
      ∑ k ∈ insert 0 J, Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k *
        ((Real.sqrt ‖z - gapEndpointL b₀ a₀ a k‖)⁻¹ +
         (Real.sqrt ‖z - gapEndpointR b₀ a₀ b k‖)⁻¹) := by
  have hk_mem : ∀ k ∈ insert 0 J, k ∈ insert 0 K := fun k hk ↦
    (Finset.mem_insert.mp hk).elim (fun h ↦ h ▸ Set.mem_insert 0 K)
      (fun h ↦ Set.mem_insert_of_mem 0 (hJ h))
  let tL : ℤ → ℝ := fun k ↦ finiteBetaL b₀ a₀ a b ξ J k / Real.sqrt ‖z - gapEndpointL b₀ a₀ a k‖
  let tR : ℤ → ℝ := fun k ↦ finiteBetaR b₀ a₀ a b ξ J k / Real.sqrt ‖z - gapEndpointR b₀ a₀ b k‖
  have htL_nn : ∀ k ∈ insert 0 J, 0 ≤ tL k := fun k hk ↦
    div_nonneg (finiteBetaL_nonneg hξ (hk_mem k hk)) (Real.sqrt_nonneg _)
  have htR_nn : ∀ k ∈ insert 0 J, 0 ≤ tR k := fun k hk ↦
    div_nonneg (finiteBetaR_nonneg hξ (hk_mem k hk)) (Real.sqrt_nonneg _)
  have hsq : ‖finiteGapTransform b₀ a₀ a b ξ J z‖ ^ 2 ≤ (∑ k ∈ insert 0 J, (tL k + tR k)) ^ 2 := by
    rw [← norm_pow, finiteGapTransform_sq_eq_sum hcfg hJ hz]
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k hk ↦ ?_).trans
      (sum_sq_le_sq_sum (insert 0 J) fun k hk ↦ add_nonneg (htL_nn k hk) (htR_nn k hk))
    have h1 := norm_sub_le
      ((finiteBetaL b₀ a₀ a b ξ J k : ℂ) ^ 2 / (z - gapEndpointL b₀ a₀ a k))
      ((finiteBetaR b₀ a₀ a b ξ J k : ℂ) ^ 2 / (z - gapEndpointR b₀ a₀ b k))
    simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    have hLsq : tL k ^ 2 = finiteBetaL b₀ a₀ a b ξ J k ^ 2 / ‖z - gapEndpointL b₀ a₀ a k‖ := by
      simp only [tL, div_pow, Real.sq_sqrt (norm_nonneg _)]
    have hRsq : tR k ^ 2 = finiteBetaR b₀ a₀ a b ξ J k ^ 2 / ‖z - gapEndpointR b₀ a₀ b k‖ := by
      simp only [tR, div_pow, Real.sq_sqrt (norm_nonneg _)]
    nlinarith [h1, htL_nn k hk, htR_nn k hk, hLsq, hRsq]
  refine (le_of_sq_le_sq hsq (Finset.sum_nonneg fun k hk ↦
    add_nonneg (htL_nn k hk) (htR_nn k hk))).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
  have h1 : tL k ≤ ((Real.sqrt 2 / (a₀ - b₀)) * Real.sqrt (gapLength b₀ a₀ a b k) *
      craigFactor b₀ a₀ K a b k) * (Real.sqrt ‖z - gapEndpointL b₀ a₀ a k‖)⁻¹ := by
    rw [show tL k = finiteBetaL b₀ a₀ a b ξ J k * (Real.sqrt ‖z - gapEndpointL b₀ a₀ a k‖)⁻¹ from
      div_eq_mul_inv _ _]
    exact mul_le_mul_of_nonneg_right
      (finiteBetaL_le hcfg hcraig hξ hJ (hk_mem k hk)) (by positivity)
  have h2 : tR k ≤ ((Real.sqrt 2 / (a₀ - b₀)) * Real.sqrt (gapLength b₀ a₀ a b k) *
      craigFactor b₀ a₀ K a b k) * (Real.sqrt ‖z - gapEndpointR b₀ a₀ b k‖)⁻¹ := by
    rw [show tR k = finiteBetaR b₀ a₀ a b ξ J k * (Real.sqrt ‖z - gapEndpointR b₀ a₀ b k‖)⁻¹ from
      div_eq_mul_inv _ _]
    exact mul_le_mul_of_nonneg_right
      (finiteBetaR_le hcfg hcraig hξ hJ (hk_mem k hk)) (by positivity)
  linarith

/-! ### Infinite-Gap Limit Residues -/

/-- Infinite-gap left endpoint residue $\beta_{k,-}$. -/
def endpointBetaL (b₀ a₀ : ℝ) (K : Set ℤ) (a b ξ : ℤ → ℝ) (k : ℤ) : ℝ :=
  (if k = 0 then (Real.sqrt (a₀ - b₀))⁻¹
   else (ξ k - a k) / (Real.sqrt (b k - a k) * Real.sqrt ((a k - b₀) * (a₀ - a k)))) *
    Real.exp (∑' l : {l : ℤ // l ∈ K ∧ l ≠ k}, Real.log (|gapEndpointL b₀ a₀ a k - ξ l.1| /
      Real.sqrt (|gapEndpointL b₀ a₀ a k - a l.1| * |gapEndpointL b₀ a₀ a k - b l.1|)))

lemma endpointBetaL_def (b₀ a₀ : ℝ) (K : Set ℤ) (a b ξ : ℤ → ℝ) (k : ℤ) :
    endpointBetaL b₀ a₀ K a b ξ k =
      (if k = 0 then (Real.sqrt (a₀ - b₀))⁻¹
       else (ξ k - a k) / (Real.sqrt (b k - a k) * Real.sqrt ((a k - b₀) * (a₀ - a k)))) *
        Real.exp (∑' l : {l : ℤ // l ∈ K ∧ l ≠ k}, Real.log (|gapEndpointL b₀ a₀ a k - ξ l.1| /
          Real.sqrt (|gapEndpointL b₀ a₀ a k - a l.1| * |gapEndpointL b₀ a₀ a k - b l.1|))) := rfl

/-- Infinite-gap right endpoint residue $\beta_{k,+}$. -/
def endpointBetaR (b₀ a₀ : ℝ) (K : Set ℤ) (a b ξ : ℤ → ℝ) (k : ℤ) : ℝ :=
  (if k = 0 then (Real.sqrt (a₀ - b₀))⁻¹
   else (b k - ξ k) / (Real.sqrt (b k - a k) * Real.sqrt ((b k - b₀) * (a₀ - b k)))) *
    Real.exp (∑' l : {l : ℤ // l ∈ K ∧ l ≠ k}, Real.log (|gapEndpointR b₀ a₀ b k - ξ l.1| /
      Real.sqrt (|gapEndpointR b₀ a₀ b k - a l.1| * |gapEndpointR b₀ a₀ b k - b l.1|)))

lemma endpointBetaR_def (b₀ a₀ : ℝ) (K : Set ℤ) (a b ξ : ℤ → ℝ) (k : ℤ) :
    endpointBetaR b₀ a₀ K a b ξ k =
      (if k = 0 then (Real.sqrt (a₀ - b₀))⁻¹
       else (b k - ξ k) / (Real.sqrt (b k - a k) * Real.sqrt ((b k - b₀) * (a₀ - b k)))) *
        Real.exp (∑' l : {l : ℤ // l ∈ K ∧ l ≠ k}, Real.log (|gapEndpointR b₀ a₀ b k - ξ l.1| /
          Real.sqrt (|gapEndpointR b₀ a₀ b k - a l.1| * |gapEndpointR b₀ a₀ b k - b l.1|))) := rfl

private lemma tendsto_finite_prod_of_exhaustion {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {k : ℤ} (hk : k ∈ insert 0 K) {e : ℝ}
    (he : e = gapEndpointL b₀ a₀ a k ∨ e = gapEndpointR b₀ a₀ b k)
    {J : ℕ → Finset ℤ} (hJ_sub : ∀ n, (J n : Set ℤ) ⊆ K)
    (hJ_ev : ∀ l ∈ K, ∀ᶠ n in atTop, l ∈ J n) :
    Tendsto (fun n ↦ ∏ l ∈ (J n).erase k, (|e - ξ l| / Real.sqrt (|e - a l| * |e - b l|))) atTop
      (𝓝 (Real.exp (∑' l : {l : ℤ // l ∈ K ∧ l ≠ k},
        Real.log (|e - ξ l.1| / Real.sqrt (|e - a l.1| * |e - b l.1|))))) := by
  let f : {l : ℤ // l ∈ K ∧ l ≠ k} → ℝ := fun l ↦
    Real.log (|e - ξ l.1| / Real.sqrt (|e - a l.1| * |e - b l.1|))
  have hf_sum : Summable f := by
    let ι : {l : ℤ // l ∈ K ∧ l ≠ k} → {l : ℤ // l ∈ insert 0 K ∧ l ≠ k} :=
      fun l ↦ ⟨l.1, Set.mem_insert_of_mem 0 l.2.1, l.2.2⟩
    have hι : Function.Injective ι := fun x y h ↦ Subtype.ext (congrArg (·.1) h)
    refine (((hcraig.1 k hk).mul_left (1 / 2 : ℝ)).comp_injective hι).of_norm_bounded fun l ↦ ?_
    dsimp only [f, ι, Function.comp_apply]
    rw [Real.norm_eq_abs, abs_le]
    have hγ := gapLength_pos hcfg (Set.mem_insert_of_mem 0 l.2.1)
    have hη := gapDist_pos hcfg hk (Set.mem_insert_of_mem 0 l.2.1) l.2.2.symm
    have h1pos : 0 < 1 + gapLength b₀ a₀ a b l.1 / gapDist b₀ a₀ a b k l.1 := by positivity
    have hbounds := one_gap_ratio_bounds hcfg hk l.2.1 l.2.2.symm he (hξ l.1 l.2.1)
    have hsqrt_pos := Real.sqrt_pos.mpr h1pos
    have hlog_sqrt : Real.log (Real.sqrt (1 + gapLength b₀ a₀ a b l.1 / gapDist b₀ a₀ a b k l.1)) =
        (1 / 2 : ℝ) * Real.log (1 + gapLength b₀ a₀ a b l.1 / gapDist b₀ a₀ a b k l.1) := by
      rw [sqrt_eq_exp_half_log h1pos, Real.log_exp]
    exact ⟨by have := Real.log_le_log (inv_pos.mpr hsqrt_pos) hbounds.1
              rw [Real.log_inv, hlog_sqrt] at this; linarith,
      by have := Real.log_le_log (lt_of_lt_of_le (inv_pos.mpr hsqrt_pos) hbounds.1) hbounds.2
         rwa [hlog_sqrt] at this⟩
  let emb (n : ℕ) : {x // x ∈ (J n).erase k} ↪ {l : ℤ // l ∈ K ∧ l ≠ k} :=
    ⟨fun x ↦ ⟨x.1, hJ_sub n (Finset.mem_of_mem_erase x.2), (Finset.mem_erase.mp x.2).1⟩,
     fun x y h ↦ Subtype.ext (congrArg (·.1) h)⟩
  let S : ℕ → Finset {l : ℤ // l ∈ K ∧ l ≠ k} := fun n ↦ ((J n).erase k).attach.map (emb n)
  have hS_tendsto : Tendsto S atTop atTop := by
    rw [tendsto_atTop_atTop]; intro F
    rcases eventually_atTop.mp ((eventually_all_finset F).mpr fun x _ ↦ hJ_ev x.1 x.2.1)
      with ⟨N, hN⟩
    exact ⟨N, fun n hn x hx ↦ Finset.mem_map.mpr
      ⟨⟨x.1, Finset.mem_erase.mpr ⟨x.2.2, hN n hn x hx⟩⟩, Finset.mem_attach _ _, rfl⟩⟩
  refine ((Real.continuous_exp.tendsto _).comp (hf_sum.hasSum.comp hS_tendsto)).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]; rw [Real.exp_sum]
  simp only [S, emb, Finset.prod_map, f]; rw [← Finset.prod_attach ((J n).erase k)]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rcases Finset.mem_erase.mp x.2 with ⟨hlk, hlJ⟩
  have hbounds := one_gap_ratio_bounds hcfg hk (hJ_sub n hlJ) hlk.symm he (hξ x.1 (hJ_sub n hlJ))
  have hγ := gapLength_pos hcfg (Set.mem_insert_of_mem 0 (hJ_sub n hlJ))
  have hη := gapDist_pos hcfg hk (Set.mem_insert_of_mem 0 (hJ_sub n hlJ)) hlk.symm
  exact Real.exp_log (lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) hbounds.1)

/-- Convergence of finite-gap left endpoint residues $\beta_{k,-}^{J_n} \to \beta_{k,-}$. -/
theorem tendsto_finiteBetaL_of_exhaustion {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {k : ℤ} (hk : k ∈ insert 0 K) {J : ℕ → Finset ℤ}
    (hJ_sub : ∀ n, (J n : Set ℤ) ⊆ K) (hJ_ev : ∀ l ∈ K, ∀ᶠ n in atTop, l ∈ J n) :
    Tendsto (fun n ↦ finiteBetaL b₀ a₀ a b ξ (J n) k) atTop
      (𝓝 (endpointBetaL b₀ a₀ K a b ξ k)) := by
  simp only [finiteBetaL_def, endpointBetaL_def]
  exact (tendsto_finite_prod_of_exhaustion hcfg hcraig hξ hk (Or.inl rfl) hJ_sub hJ_ev).const_mul _

/-- Convergence of finite-gap right endpoint residues $\beta_{k,+}^{J_n} \to \beta_{k,+}$. -/
theorem tendsto_finiteBetaR_of_exhaustion {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {k : ℤ} (hk : k ∈ insert 0 K) {J : ℕ → Finset ℤ}
    (hJ_sub : ∀ n, (J n : Set ℤ) ⊆ K) (hJ_ev : ∀ l ∈ K, ∀ᶠ n in atTop, l ∈ J n) :
    Tendsto (fun n ↦ finiteBetaR b₀ a₀ a b ξ (J n) k) atTop
      (𝓝 (endpointBetaR b₀ a₀ K a b ξ k)) := by
  simp only [finiteBetaR_def, endpointBetaR_def]
  exact (tendsto_finite_prod_of_exhaustion hcfg hcraig hξ hk (Or.inr rfl) hJ_sub hJ_ev).const_mul _

lemma endpointBetaL_nonneg {ξ : ℤ → ℝ} (hξ : IsDirichletData K a b ξ)
    {k : ℤ} (hk : k ∈ insert 0 K) : 0 ≤ endpointBetaL b₀ a₀ K a b ξ k := by
  rw [endpointBetaL_def]; refine mul_nonneg ?_ (le_of_lt (Real.exp_pos _))
  split_ifs with hk0
  · positivity
  · exact div_nonneg (sub_nonneg.mpr (hξ k ((Set.mem_insert_iff.mp hk).resolve_left hk0)).1)
      (by positivity)

lemma endpointBetaR_nonneg {ξ : ℤ → ℝ} (hξ : IsDirichletData K a b ξ)
    {k : ℤ} (hk : k ∈ insert 0 K) : 0 ≤ endpointBetaR b₀ a₀ K a b ξ k := by
  rw [endpointBetaR_def]; refine mul_nonneg ?_ (le_of_lt (Real.exp_pos _))
  split_ifs with hk0
  · positivity
  · exact div_nonneg (sub_nonneg.mpr (hξ k ((Set.mem_insert_iff.mp hk).resolve_left hk0)).2)
      (by positivity)

private lemma exists_exhaustion_of_set (K : Set ℤ) :
    ∃ J : ℕ → Finset ℤ, (∀ n, (J n : Set ℤ) ⊆ K) ∧ (∀ l ∈ K, ∀ᶠ n in atTop, l ∈ J n) := by
  classical
  refine ⟨fun n ↦ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun l ↦ l ∈ K),
    fun n l hl ↦ (Finset.mem_filter.mp hl).2, fun l hl ↦ eventually_atTop.mpr
      ⟨l.natAbs, fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hl⟩⟩⟩ <;>
    have : (l.natAbs : ℤ) ≤ n := Int.ofNat_le.mpr hn
  · linarith [neg_abs_le l, Int.natCast_natAbs l]
  · linarith [le_abs_self l, Int.natCast_natAbs l]

/-- Uniform upper bound for $\beta_{k,-}$. -/
lemma endpointBetaL_le {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {k : ℤ} (hk : k ∈ insert 0 K) :
    endpointBetaL b₀ a₀ K a b ξ k ≤ (Real.sqrt 2 / (a₀ - b₀)) *
      Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k := by
  rcases exists_exhaustion_of_set K with ⟨J, hJ_sub, hJ_ev⟩
  exact le_of_tendsto (tendsto_finiteBetaL_of_exhaustion hcfg hcraig hξ hk hJ_sub hJ_ev)
    (Eventually.of_forall fun n ↦ finiteBetaL_le hcfg hcraig hξ (hJ_sub n) hk)

/-- Uniform upper bound for $\beta_{k,+}$. -/
lemma endpointBetaR_le {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {k : ℤ} (hk : k ∈ insert 0 K) :
    endpointBetaR b₀ a₀ K a b ξ k ≤ (Real.sqrt 2 / (a₀ - b₀)) *
      Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k := by
  rcases exists_exhaustion_of_set K with ⟨J, hJ_sub, hJ_ev⟩
  exact le_of_tendsto (tendsto_finiteBetaR_of_exhaustion hcfg hcraig hξ hk hJ_sub hJ_ev)
    (Eventually.of_forall fun n ↦ finiteBetaR_le hcfg hcraig hξ (hJ_sub n) hk)

lemma endpointBetaL_zero_ge {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ) :
    (Real.sqrt (a₀ - b₀) * craigFactor b₀ a₀ K a b 0)⁻¹ ≤ endpointBetaL b₀ a₀ K a b ξ 0 := by
  rcases exists_exhaustion_of_set K with ⟨J, hJ_sub, hJ_ev⟩
  exact ge_of_tendsto
    (tendsto_finiteBetaL_of_exhaustion hcfg hcraig hξ (Set.mem_insert 0 K) hJ_sub hJ_ev)
    (Eventually.of_forall fun n ↦ finiteBetaL_zero_ge hcfg hcraig hξ (hJ_sub n))

lemma endpointBetaR_zero_ge {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ) :
    (Real.sqrt (a₀ - b₀) * craigFactor b₀ a₀ K a b 0)⁻¹ ≤ endpointBetaR b₀ a₀ K a b ξ 0 := by
  rcases exists_exhaustion_of_set K with ⟨J, hJ_sub, hJ_ev⟩
  exact ge_of_tendsto
    (tendsto_finiteBetaR_of_exhaustion hcfg hcraig hξ (Set.mem_insert 0 K) hJ_sub hJ_ev)
    (Eventually.of_forall fun n ↦ finiteBetaR_zero_ge hcfg hcraig hξ (hJ_sub n))

lemma endpointBetaL_ge {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {k : ℤ} (hk : k ∈ K) :
    ((ξ k - a k) / (Real.sqrt (b k - a k) * Real.sqrt ((a k - b₀) * (a₀ - a k)))) *
        (craigFactor b₀ a₀ K a b k)⁻¹ ≤ endpointBetaL b₀ a₀ K a b ξ k := by
  rcases exists_exhaustion_of_set K with ⟨J, hJ_sub, hJ_ev⟩
  exact ge_of_tendsto
    (tendsto_finiteBetaL_of_exhaustion hcfg hcraig hξ (Set.mem_insert_of_mem 0 hk) hJ_sub hJ_ev)
    (Eventually.of_forall fun n ↦ finiteBetaL_ge hcfg hcraig hξ (hJ_sub n) hk)

lemma endpointBetaR_ge {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {k : ℤ} (hk : k ∈ K) :
    ((b k - ξ k) / (Real.sqrt (b k - a k) * Real.sqrt ((b k - b₀) * (a₀ - b k)))) *
        (craigFactor b₀ a₀ K a b k)⁻¹ ≤ endpointBetaR b₀ a₀ K a b ξ k := by
  rcases exists_exhaustion_of_set K with ⟨J, hJ_sub, hJ_ev⟩
  exact ge_of_tendsto
    (tendsto_finiteBetaR_of_exhaustion hcfg hcraig hξ (Set.mem_insert_of_mem 0 hk) hJ_sub hJ_ev)
    (Eventually.of_forall fun n ↦ finiteBetaR_ge hcfg hcraig hξ (hJ_sub n) hk)

end GapGeometry

/-! ### Concrete Non-Vacuity and Negation Witnesses -/

/-- Positive witness: single-band spectrum $[-2, 2]$ ($\mathcal{K} = \emptyset$). -/
lemma witness_singleBand :
    IsGapConfig (-2) 2 (∅ : Set ℤ) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      SummableSqrtCraig (-2) 2 (∅ : Set ℤ) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      gapSpectrum (-2) 2 (∅ : Set ℤ) (fun _ ↦ 0) (fun _ ↦ 0) = Set.Icc (-2) 2 := by
  have hfin : Finite {x : ℤ // x ∈ insert (0 : ℤ) (∅ : Set ℤ)} :=
    (Set.finite_empty.insert (0 : ℤ)).to_subtype
  refine ⟨⟨by norm_num, by simp, by simp, by simp⟩, ⟨fun j _ ↦ ?_, Summable.of_finite⟩,
    by simp [gapSpectrum]⟩
  have : Finite {l : ℤ // l ∈ insert (0 : ℤ) (∅ : Set ℤ) ∧ l ≠ j} :=
    Finite.of_injective (fun x ↦ (⟨x.1, x.2.1⟩ : {x : ℤ // x ∈ insert (0 : ℤ) (∅ : Set ℤ)}))
      fun x y h ↦ Subtype.ext (congrArg (·.1) h)
  exact Summable.of_finite

/-- Positive witness: two-band spectrum $[-3, 3] \setminus (-1, 1)$ with $\mathcal{K} = \{1\}$. -/
lemma witness_twoBand :
    IsGapConfig (-3) 3 ({1} : Set ℤ) (fun _ ↦ -1) (fun _ ↦ 1) ∧
      SummableSqrtCraig (-3) 3 ({1} : Set ℤ) (fun _ ↦ -1) (fun _ ↦ 1) ∧
      IsDirichletData ({1} : Set ℤ) (fun _ ↦ -1) (fun _ ↦ 1) (fun _ ↦ 0) := by
  have hfin : Finite {x : ℤ // x ∈ insert (0 : ℤ) ({1} : Set ℤ)} :=
    ((Set.finite_singleton (1 : ℤ)).insert 0).to_subtype
  refine ⟨⟨by norm_num, by simp, ?_, ?_⟩, ⟨fun j _ ↦ ?_, Summable.of_finite⟩, ?_⟩
  · intro k hk; simp only [Set.mem_singleton_iff] at hk; subst hk; norm_num
  · intro j hj l hl hjl
    simp only [Set.mem_singleton_iff] at hj hl; exact absurd (hj.trans hl.symm) hjl
  · have : Finite {l : ℤ // l ∈ insert (0 : ℤ) ({1} : Set ℤ) ∧ l ≠ j} :=
      Finite.of_injective (fun x ↦ (⟨x.1, x.2.1⟩ : {x : ℤ // x ∈ insert (0 : ℤ) ({1} : Set ℤ)}))
        fun x y h ↦ Subtype.ext (congrArg (·.1) h)
    exact Summable.of_finite
  · intro k hk; simp only [Set.mem_singleton_iff] at hk; subst hk; norm_num

/-- Negative witness: inverted interval ($a_0 \le b_0$) violates `IsGapConfig`. -/
lemma witness_not_isGapConfig :
    ¬ IsGapConfig 2 (-2) (∅ : Set ℤ) (fun _ ↦ 0) (fun _ ↦ 0) := fun h ↦ by linarith [h.1]

/-- Negative witness: point outside $[a_1, b_1]$ violates `IsDirichletData`. -/
lemma witness_not_isDirichletData :
    ¬ IsDirichletData ({1} : Set ℤ) (fun _ ↦ -1) (fun _ ↦ 1) (fun _ ↦ 2) := fun h ↦ by
  have h1 := h 1 rfl; norm_num at h1

/-- Negative witness: infinitely many unit-length gaps violate `SummableSqrtCraig`. -/
lemma witness_not_summableSqrtCraig :
    ¬ SummableSqrtCraig 0 1 (Set.Ici (1 : ℤ)) (fun _ ↦ 0) (fun _ ↦ 1) := by
  intro h
  have hconst : ∀ j : {j : ℤ // j ∈ insert (0 : ℤ) (Set.Ici 1)},
      Real.sqrt (gapLength 0 1 (fun _ ↦ 0) (fun _ ↦ 1) j.1) *
        craigFactor 0 1 (Set.Ici 1) (fun _ ↦ 0) (fun _ ↦ 1) j.1 = 1 := by
    intro ⟨j, _⟩
    have hγ : gapLength 0 1 (fun _ ↦ 0) (fun _ ↦ 1) j = 1 := by
      by_cases hj0 : j = 0 <;> simp [gapLength, hj0]
    have hlog0 : craigLogSum 0 1 (Set.Ici 1) (fun _ ↦ 0) (fun _ ↦ 1) j = 0 := by
      rw [craigLogSum_def]
      have hzero : ∀ l : {l : ℤ // l ∈ insert (0 : ℤ) (Set.Ici 1) ∧ l ≠ j},
          (1 / 2 : ℝ) * Real.log (1 + gapLength 0 1 (fun _ ↦ 0) (fun _ ↦ 1) l.1 /
            gapDist 0 1 (fun _ ↦ 0) (fun _ ↦ 1) j l.1) = 0 := fun ⟨l, hl⟩ ↦ by
        have hγl : gapLength 0 1 (fun _ ↦ 0) (fun _ ↦ 1) l = 1 := by
          by_cases hl0 : l = 0 <;> simp [gapLength, hl0]
        rw [hγl, gapDist_def]
        by_cases hj0 : j = 0 <;> by_cases hl0 : l = 0 <;> simp [hl.2.symm, hj0, hl0]
      rw [tsum_congr hzero, tsum_zero]
    simp [hγ, craigFactor_def, hlog0]
  have hsum1 := h.2.congr hconst
  have : Infinite {j : ℤ // j ∈ insert (0 : ℤ) (Set.Ici 1)} :=
    Infinite.of_injective
      (fun n : ℕ ↦ ⟨(n : ℤ) + 1, Set.mem_insert_of_mem 0 (Set.mem_Ici.mpr (by omega))⟩)
      fun m n hmn ↦ Int.ofNat.inj (by simpa using Subtype.mk.inj hmn)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum1.tendsto_cofinite_zero)

end Reflectionless

end
end
