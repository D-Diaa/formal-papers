module

public import PaperLib.Analysis.Normed.Lp.TreeOperators
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Boundedness and Point Spectrum of Tree Toeplitz Operators on `ℓ^p`

This module develops boundedness criteria, continuous linear realizations, eigenfunctions, point
spectrum characterization, and concrete witnesses for tree Toeplitz operators
`T_φ f = Δ(φ · ∇f)` (`SimpleGraph.IsTree.toeplitzFun`) on a locally finite rooted tree
`(G, o)` (`hG : G.IsTree`) over `lp (fun _ : V ↦ ℂ) p`.

## Main declarations (in `namespace SimpleGraph`)

- Boundedness API: `IsTree.IsBoundedToeplitz`, `IsTree.isBoundedToeplitz_def`, `IsTree.toeplitzCLM`,
  `IsTree.toeplitzCLM_apply`, `IsTree.toeplitzCLM_eq_of_forall_apply`,
  `IsTree.toeplitzCLM_proof_irrel`, `IsTree.isBoundedToeplitz_zero`, `IsTree.toeplitzCLM_zero`,
  `IsTree.isBoundedToeplitz_of_linear_bound`, `IsTree.norm_toeplitzCLM_le_of_bound`.
- `ℓ^p` boundedness (`1 ≤ p < ∞`): `IsTree.memℓp_toeplitzFun_of_weightedTreeDeriv_memℓp`,
  `IsTree.norm_toeplitzFun_le_of_weightedTreeDeriv`,
  `IsTree.isBoundedToeplitz_of_weightedTreeDeriv_memℓp`,
  `IsTree.norm_toeplitzCLM_of_weightedTreeDeriv_le`.
- `ℓ^∞` boundedness: `IsTree.memℓp_toeplitzFun_top_of_memℓp_one`,
  `IsTree.norm_toeplitzFun_top_le_of_memℓp_one`, `IsTree.isBoundedToeplitz_top_of_memℓp_one`,
  `IsTree.norm_toeplitzCLM_top_le`.
- Eigenfunctions & point spectrum: `IsTree.ancestorEigenvector`, `IsTree.ancestorEigenvector_apply`,
  `IsTree.ancestorEigenvector_ne_zero`, `IsTree.treeNabla_ancestorEigenvector`,
  `IsTree.toeplitzFun_ancestorEigenvector`, `IsTree.hasEigenvalue_of_eq_toeplitzFun_range`,
  `IsTree.hasEigenvalue_toeplitzCLM_range`, `IsTree.hasEigenvalue_iff_of_eq_toeplitzFun`,
  `IsTree.hasEigenvalue_toeplitzCLM_iff`, `IsTree.pointSpectrum_eq_range_of_eq_toeplitzFun`,
  `IsTree.pointSpectrum_toeplitzCLM_eq_range`,
  `IsTree.pointSpectrum_eq_insert_zero_range_of_eq_toeplitzFun`,
  `IsTree.pointSpectrum_toeplitzCLM_eq_insert_zero_range`,
  `IsTree.not_exists_ne_zero_treeNabla_eq_zero_one`.
- Witnesses on `SimpleGraph.hasse ℤ`: `isBoundedToeplitz_piSingle_hasse_int`,
  `toeplitzCLM_piSingle_hasse_int_ne_zero`, `not_isBoundedToeplitz_intCast_hasse_int`,
  `exists_ne_zero_treeNabla_eq_zero_top_hasse_int`.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace SimpleGraph

/-! ### Bounded Realizations of Tree Toeplitz Operators -/

section BoundedToeplitzAPI

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite]

/-- A symbol `φ : V → ℂ` defines a bounded tree Toeplitz operator on `ℓ^p(V)` if there is a
continuous linear map realizing `hG.toeplitzFun o φ` pointwise on `lp (fun _ : V ↦ ℂ) p`. -/
def IsTree.IsBoundedToeplitz (o : V) (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : V → ℂ) : Prop :=
  ∃ T : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p,
    ∀ (f : lp (fun _ : V ↦ ℂ) p) (v : V), T f v = hG.toeplitzFun o φ f v

/-- Definitional characterization of `IsTree.IsBoundedToeplitz`. -/
theorem IsTree.isBoundedToeplitz_def (o : V) (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : V → ℂ) :
    hG.IsBoundedToeplitz o p φ ↔
      ∃ T : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p,
        ∀ (f : lp (fun _ : V ↦ ℂ) p) (v : V), T f v = hG.toeplitzFun o φ f v := Iff.rfl

/-- Unique continuous linear realization of a bounded tree Toeplitz operator `T_φ` on `ℓ^p`. -/
noncomputable def IsTree.toeplitzCLM {o : V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : V → ℂ}
    (hT : hG.IsBoundedToeplitz o p φ) : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p :=
  Classical.choose hT

/-- Pointwise evaluation of `IsTree.toeplitzCLM` agrees with `IsTree.toeplitzFun`. -/
@[simp, grind =] theorem IsTree.toeplitzCLM_apply {o : V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : V → ℂ}
    (hT : hG.IsBoundedToeplitz o p φ) (f : lp (fun _ : V ↦ ℂ) p) (v : V) :
    hG.toeplitzCLM hT f v = hG.toeplitzFun o φ f v := Classical.choose_spec hT f v

/-- Any continuous linear map agreeing pointwise with `T_φ` equals `hG.toeplitzCLM hT`. -/
theorem IsTree.toeplitzCLM_eq_of_forall_apply {o : V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : V → ℂ}
    (hT : hG.IsBoundedToeplitz o p φ) {T : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p}
    (hTeq : ∀ (f : lp (fun _ : V ↦ ℂ) p) (v : V), T f v = hG.toeplitzFun o φ f v) :
    T = hG.toeplitzCLM hT := by ext f v; rw [hTeq f v, hG.toeplitzCLM_apply hT f v]

/-- `hG.toeplitzCLM` does not depend on the proof of `hG.IsBoundedToeplitz o p φ`. -/
theorem IsTree.toeplitzCLM_proof_irrel {o : V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : V → ℂ}
    (h₁ h₂ : hG.IsBoundedToeplitz o p φ) : hG.toeplitzCLM h₁ = hG.toeplitzCLM h₂ :=
  hG.toeplitzCLM_eq_of_forall_apply h₂ (hG.toeplitzCLM_apply h₁)

/-- The zero symbol defines a bounded tree Toeplitz operator on `ℓ^p`. -/
theorem IsTree.isBoundedToeplitz_zero (o : V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    hG.IsBoundedToeplitz o p 0 := ⟨0, fun _ _ ↦ by simp⟩

/-- The bounded tree Toeplitz realization of the zero symbol is the zero operator. -/
@[simp] theorem IsTree.toeplitzCLM_zero {o : V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hT : hG.IsBoundedToeplitz o p 0) : hG.toeplitzCLM hT = 0 :=
  (hG.toeplitzCLM_eq_of_forall_apply hT fun _ _ ↦ by simp).symm

/-- Construct `IsBoundedToeplitz` from `ℓ^p` membership, pointwise linearity, and a norm bound. -/
theorem IsTree.isBoundedToeplitz_of_linear_bound {o : V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : V → ℂ}
    (hmem : ∀ f : lp (fun _ : V ↦ ℂ) p, Memℓp (hG.toeplitzFun o φ f) p)
    (hadd : ∀ (f₁ f₂ : lp (fun _ : V ↦ ℂ) p) (v : V),
      hG.toeplitzFun o φ (f₁ + f₂) v = hG.toeplitzFun o φ f₁ v + hG.toeplitzFun o φ f₂ v)
    (hsmul : ∀ (c : ℂ) (f : lp (fun _ : V ↦ ℂ) p) (v : V),
      hG.toeplitzFun o φ (c • f) v = c * hG.toeplitzFun o φ f v)
    {C : ℝ} (hbound : ∀ f : lp (fun _ : V ↦ ℂ) p,
      ‖(⟨hG.toeplitzFun o φ f, hmem f⟩ : lp (fun _ : V ↦ ℂ) p)‖ ≤ C * ‖f‖) :
    hG.IsBoundedToeplitz o p φ :=
  ⟨LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨hG.toeplitzFun o φ f, hmem f⟩
        map_add' := fun f₁ f₂ ↦ by ext v; exact hadd f₁ f₂ v
        map_smul' := fun c f ↦ by ext v; exact hsmul c f v }
      C hbound,
    fun _ _ ↦ rfl⟩

/-- Upper bound on the operator norm of `hG.toeplitzCLM hT` from a uniform `ℓ^p` bound. -/
theorem IsTree.norm_toeplitzCLM_le_of_bound {o : V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : V → ℂ}
    (hT : hG.IsBoundedToeplitz o p φ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f : lp (fun _ : V ↦ ℂ) p, ‖hG.toeplitzCLM hT f‖ ≤ C * ‖f‖) :
    ‖hG.toeplitzCLM hT‖ ≤ C := ContinuousLinearMap.opNorm_le_bound _ hC hbound

end BoundedToeplitzAPI

/-! ### Boundedness on `ℓ^p` for `1 ≤ p < ∞` -/

section BoundedLpFinite

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)

private theorem IsTree.norm_parentShift_apply_le {o : V} {φ : V → ℂ} (hφ : Memℓp φ ⊤) (u : V) :
    ‖hG.parentShift o φ u‖ ≤ ‖(⟨φ, hφ⟩ : lp (fun _ : V ↦ ℂ) ⊤)‖ :=
  (lp.norm_apply_le_norm ENNReal.top_ne_zero
    ⟨hG.parentShift o φ, hG.memℓp_parentShift_infty o hφ⟩ u).trans
    (hG.norm_parentShift_le_norm_infty o ⟨φ, hφ⟩)

private theorem IsTree.memℓp_mul_parentShift {o : V} {p : ℝ≥0∞} {φ : V → ℂ}
    (hφ : Memℓp φ ⊤) (f : lp (fun _ : V ↦ ℂ) p) :
    Memℓp (fun u ↦ f u * hG.parentShift o φ u) p :=
  memℓp_of_norm_le_mul (C := ‖(⟨φ, hφ⟩ : lp (fun _ : V ↦ ℂ) ⊤)‖) (lp.memℓp f) fun u ↦ by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hG.norm_parentShift_apply_le hφ u) (norm_nonneg _)

private theorem IsTree.norm_mul_parentShift_le {o : V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : V → ℂ}
    (hφ : Memℓp φ ⊤) (f : lp (fun _ : V ↦ ℂ) p) :
    ‖(⟨fun u ↦ f u * hG.parentShift o φ u, hG.memℓp_mul_parentShift hφ f⟩ :
        lp (fun _ : V ↦ ℂ) p)‖ ≤ ‖(⟨φ, hφ⟩ : lp (fun _ : V ↦ ℂ) ⊤)‖ * ‖f‖ := by
  let φtop : lp (fun _ : V ↦ ℂ) ⊤ := ⟨φ, hφ⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hle (u : V) : ‖f u * hG.parentShift o φ u‖ ≤ ‖(‖φtop‖ : ℂ) • f u‖ := by
    rw [norm_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg φtop), mul_comm]
    exact mul_le_mul_of_nonneg_right (hG.norm_parentShift_apply_le hφ u) (norm_nonneg _)
  exact (lp.norm_mono hp0 (y := ((‖φtop‖ : ℂ) • f : lp (fun _ : V ↦ ℂ) p)) hle).trans_eq <| by
    rw [lp.norm_const_smul hp0 f, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg φtop)]

private theorem IsTree.norm_treeDelta_mul_treeDeriv_rpow_le {o : V} {p q : ℝ≥0∞}
    [p.HolderConjugate q] [Fact (1 ≤ p)] (hp1 : p ≠ 1) (hptop : p ≠ ⊤)
    {φ : V → ℂ} (hφhat : Memℓp (hG.weightedTreeDeriv o φ) q)
    (f : lp (fun _ : V ↦ ℂ) p) (v : V) :
    ‖hG.treeDelta o (fun u ↦ f u * hG.treeDeriv o φ u) v‖ ^ p.toReal ≤
      ‖(⟨hG.weightedTreeDeriv o φ, hφhat⟩ : lp (fun _ : V ↦ ℂ) q)‖ ^ p.toReal *
        ∑' u : hG.sector o v, (((G.vertexLength o u.1 + 1 : ℕ) : ℝ)⁻¹ * ‖f u.1‖ ^ p.toReal) := by
  have hpqR := ENNReal.HolderConjugate.toReal_of_ne_top hptop
    (fun hq ↦ hp1 ((ENNReal.HolderConjugate.eq_top_iff_eq_one q p).mp hq))
  have hp_pos : 0 < p.toReal := hpqR.pos
  have hq_pos : 0 < q.toReal := hpqR.symm.pos
  have hp_ge1 : (1 : ℝ) ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hptop (Fact.out : (1 : ℝ≥0∞) ≤ p)
  let φhat_lp : lp (fun _ : V ↦ ℂ) q := ⟨hG.weightedTreeDeriv o φ, hφhat⟩
  have hφhat_nn : 0 ≤ ‖φhat_lp‖ := lp.norm_nonneg' φhat_lp
  let d : V → ℝ := fun u ↦ ((G.vertexLength o u + 1 : ℕ) : ℝ)
  have hd1 (u : V) : (1 : ℝ) ≤ d u := by
    dsimp only [d]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  let a : hG.sector o v → ℝ := fun u ↦ d u.1 ^ (-p.toReal⁻¹) * ‖f u.1‖
  let b : hG.sector o v → ℝ := fun u ↦ d u.1 ^ p.toReal⁻¹ * ‖hG.treeDeriv o φ u.1‖
  have hab (u : hG.sector o v) : ‖f u.1 * hG.treeDeriv o φ u.1‖ = a u * b u := by
    rw [norm_mul]; simp only [a, b]
    have h1 : d u.1 ^ (-p.toReal⁻¹) * d u.1 ^ p.toReal⁻¹ = 1 := by
      rw [← Real.rpow_add (zero_lt_one.trans_le (hd1 u.1)), neg_add_cancel, Real.rpow_zero]
    linear_combination -(‖f u.1‖ * ‖hG.treeDeriv o φ u.1‖) * h1
  have ha_pow (u : hG.sector o v) : a u ^ p.toReal = (d u.1)⁻¹ * ‖f u.1‖ ^ p.toReal := by
    simp only [a]; rw [Real.mul_rpow (by positivity) (norm_nonneg _),
      ← Real.rpow_mul (zero_le_one.trans (hd1 u.1)),
      neg_mul, inv_mul_cancel₀ hp_pos.ne', Real.rpow_neg_one]
  have hb_pow_le (u : hG.sector o v) :
      b u ^ q.toReal ≤ ‖hG.weightedTreeDeriv o φ u.1‖ ^ q.toReal := by
    simp only [b]; rw [Real.mul_rpow (by positivity) (norm_nonneg _),
      ← Real.rpow_mul (zero_le_one.trans (hd1 u.1)), weightedTreeDeriv_apply, norm_mul,
      Complex.norm_natCast, Real.mul_rpow (by positivity) (norm_nonneg _)]
    have hexp : p.toReal⁻¹ * q.toReal ≤ q.toReal :=
      mul_le_of_le_one_left hq_pos.le (inv_le_one_of_one_le₀ hp_ge1)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (hd1 u.1) hexp) (by positivity)
  have ha_sum : Summable (fun u : hG.sector o v ↦ a u ^ p.toReal) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun u ↦ by
      rw [ha_pow u]; simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (hd1 u.1))
        (Real.rpow_nonneg (norm_nonneg (f u.1)) p.toReal))
      (((lp.memℓp f).summable hp_pos).comp_injective Subtype.val_injective)
  have hφhat_sum := hφhat.summable hq_pos
  have hb_sum : Summable (fun u : hG.sector o v ↦ b u ^ q.toReal) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hb_pow_le
      (hφhat_sum.comp_injective Subtype.val_injective)
  have hprod_sum : Summable (fun u : hG.sector o v ↦ ‖f u.1 * hG.treeDeriv o φ u.1‖) := by
    simp_rw [hab]; exact Real.summable_mul_of_Lp_Lq_of_nonneg hpqR
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) ha_sum hb_sum
  have hb_tsum_le : (∑' u : hG.sector o v, b u ^ q.toReal) ≤ ‖φhat_lp‖ ^ q.toReal := by
    rw [lp.norm_rpow_eq_tsum hq_pos φhat_lp]
    exact (hb_sum.tsum_le_tsum hb_pow_le (hφhat_sum.comp_injective Subtype.val_injective)).trans
      ((hφhat_sum.comp_injective Subtype.val_injective).tsum_le_tsum_of_inj
        Subtype.val Subtype.val_injective (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hφhat_sum)
  have hdelta_le : ‖hG.treeDelta o (fun u ↦ f u * hG.treeDeriv o φ u) v‖ ≤
      (∑' u : hG.sector o v, a u ^ p.toReal) ^ p.toReal⁻¹ * ‖φhat_lp‖ := calc
    ‖hG.treeDelta o (fun u ↦ f u * hG.treeDeriv o φ u) v‖
      ≤ ∑' u : hG.sector o v, ‖f u.1 * hG.treeDeriv o φ u.1‖ := norm_tsum_le_tsum_norm hprod_sum
    _ = ∑' u : hG.sector o v, a u * b u := tsum_congr hab
    _ ≤ (∑' u : hG.sector o v, a u ^ p.toReal) ^ p.toReal⁻¹ *
          (∑' u : hG.sector o v, b u ^ q.toReal) ^ q.toReal⁻¹ := by
        simpa [one_div] using Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpqR
          (fun _ ↦ by positivity) (fun _ ↦ by positivity) ha_sum hb_sum
    _ ≤ (∑' u : hG.sector o v, a u ^ p.toReal) ^ p.toReal⁻¹ *
          (‖φhat_lp‖ ^ q.toReal) ^ q.toReal⁻¹ := by gcongr
    _ = (∑' u : hG.sector o v, a u ^ p.toReal) ^ p.toReal⁻¹ * ‖φhat_lp‖ := by
        rw [← Real.rpow_mul hφhat_nn, mul_inv_cancel₀ hq_pos.ne', Real.rpow_one]
  refine (Real.rpow_le_rpow (norm_nonneg _) hdelta_le hp_pos.le).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _) hφhat_nn,
    ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity), inv_mul_cancel₀ hp_pos.ne',
    Real.rpow_one, mul_comm]
  simp_rw [ha_pow]; rfl

private theorem IsTree.memℓp_and_norm_treeDelta_mul_treeDeriv_le {o : V} {p q : ℝ≥0∞}
    [p.HolderConjugate q] [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {φ : V → ℂ} (hφhat : Memℓp (hG.weightedTreeDeriv o φ) q) (f : lp (fun _ : V ↦ ℂ) p) :
    ∃ hmem : Memℓp (hG.treeDelta o (fun u ↦ f u * hG.treeDeriv o φ u)) p,
      ‖(⟨hG.treeDelta o (fun u ↦ f u * hG.treeDeriv o φ u), hmem⟩ : lp (fun _ : V ↦ ℂ) p)‖ ≤
        ‖(⟨hG.weightedTreeDeriv o φ, hφhat⟩ : lp (fun _ : V ↦ ℂ) q)‖ * ‖f‖ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hptop
  have hq1 : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let φhat_lp : lp (fun _ : V ↦ ℂ) q := ⟨hG.weightedTreeDeriv o φ, hφhat⟩
  by_cases hp1 : p = 1
  · subst hp1
    obtain rfl : q = ⊤ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).mpr rfl
    have hwt (u : V) : ((G.vertexLength o u + 1 : ℕ) : ℝ) * ‖f u * hG.treeDeriv o φ u‖ =
        ‖f u * φhat_lp u‖ := by
      change _ = ‖f u * hG.weightedTreeDeriv o φ u‖
      rw [weightedTreeDeriv_apply, norm_mul, norm_mul, norm_mul, Complex.norm_natCast]; ring
    have hweighted : Summable (fun u : V ↦
        ((G.vertexLength o u + 1 : ℕ) : ℝ) * ‖f u * hG.treeDeriv o φ u‖) := by
      simp_rw [hwt]; exact summable_norm_mul_of_holderConjugate (lp.memℓp f) hφhat
    have hmem := hG.memℓp_one_treeDelta_of_weighted o hweighted
    refine ⟨hmem, ?_⟩
    rw [← (lp.hasSum_norm_one ⟨hG.treeDelta o (fun u ↦ f u * hG.treeDeriv o φ u), hmem⟩).tsum_eq,
      mul_comm]
    exact (hG.tsum_norm_treeDelta_le_weighted o hweighted).trans
      ((tsum_congr hwt).trans_le (tsum_norm_mul_le_mul_norm f φhat_lp))
  · let w : V → ℝ := fun u ↦ ((G.vertexLength o u + 1 : ℕ) : ℝ)⁻¹ * ‖f u‖ ^ p.toReal
    have hw_nn (u : V) : 0 ≤ w u := by positivity
    have hw_mul : (fun u : V ↦ ((G.vertexLength o u + 1 : ℕ) : ℝ) * w u) =
        fun u : V ↦ ‖f u‖ ^ p.toReal := funext fun u ↦ by
      simp only [w]; rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hw_sum : Summable (fun u : V ↦ ((G.vertexLength o u + 1 : ℕ) : ℝ) * w u) := by
      rw [hw_mul]; exact (lp.memℓp f).summable hp_pos
    have houter : Summable (fun v : V ↦ ∑' u : hG.sector o v, w u.1) :=
      ((summable_sigma_of_nonneg (fun x : Σ v : V, hG.sector o v ↦ hw_nn x.2.1)).mp
        ((hG.summable_sigma_sector_iff o hw_nn).mpr hw_sum)).2
    have hdom_le (v : V) := hG.norm_treeDelta_mul_treeDeriv_rpow_le hp1 hptop hφhat f v
    have hsum_delta : Summable (fun v : V ↦
        ‖hG.treeDelta o (fun u ↦ f u * hG.treeDeriv o φ u) v‖ ^ p.toReal) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom_le (houter.mul_left _)
    refine ⟨memℓp_gen hsum_delta, lp.norm_le_of_tsum_le hp_pos (by positivity) ?_⟩
    refine (hsum_delta.tsum_le_tsum hdom_le (houter.mul_left _)).trans_eq ?_
    rw [tsum_mul_left, hG.tsum_tsum_sector_eq_tsum_weighted o hw_nn hw_sum, hw_mul,
      ← lp.norm_rpow_eq_tsum hp_pos f, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

variable [G.LocallyFinite]

/-- If `φ, φ̂ ∈ ℓ^q` (`1 ≤ p < ∞`, conjugate `q`), then `T_φ f ∈ ℓ^p` for every `f ∈ ℓ^p`. -/
theorem IsTree.memℓp_toeplitzFun_of_weightedTreeDeriv_memℓp {o : V} {p q : ℝ≥0∞}
    [p.HolderConjugate q] [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {φ : V → ℂ} (hφ : Memℓp φ q) (hφhat : Memℓp (hG.weightedTreeDeriv o φ) q)
    (f : lp (fun _ : V ↦ ℂ) p) : Memℓp (hG.toeplitzFun o φ f) p := by
  have hφ' := hG.memℓp_treeDeriv_of_weightedTreeDeriv o hφhat
  rw [show hG.toeplitzFun o φ f = (fun u ↦ f u * hG.parentShift o φ u) +
      hG.treeDelta o (fun v ↦ f v * hG.treeDeriv o φ v) from funext fun u ↦
        hG.toeplitzFun_eq_mul_parentShift_add_treeDelta hφ hφ' (lp.memℓp f) u]
  exact (hG.memℓp_mul_parentShift (hφ.of_exponent_ge le_top) f).add
    (hG.memℓp_and_norm_treeDelta_mul_treeDeriv_le hptop hφhat f).1

/-- Explicit `ℓ^p` norm bound for `1 ≤ p < ∞`: `‖T_φ f‖_p ≤ (‖φ‖_∞ + ‖φ̂‖_q) · ‖f‖_p`. -/
theorem IsTree.norm_toeplitzFun_le_of_weightedTreeDeriv {o : V} {p q : ℝ≥0∞}
    [p.HolderConjugate q] [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {φ : V → ℂ} (hφ : Memℓp φ q) (hφhat : Memℓp (hG.weightedTreeDeriv o φ) q)
    (f : lp (fun _ : V ↦ ℂ) p) :
    ‖(⟨hG.toeplitzFun o φ f, hG.memℓp_toeplitzFun_of_weightedTreeDeriv_memℓp hptop hφ hφhat f⟩ :
        lp (fun _ : V ↦ ℂ) p)‖ ≤
      (‖(⟨φ, hφ.of_exponent_ge le_top⟩ : lp (fun _ : V ↦ ℂ) ⊤)‖ +
        ‖(⟨hG.weightedTreeDeriv o φ, hφhat⟩ : lp (fun _ : V ↦ ℂ) q)‖) * ‖f‖ := by
  have hφ' := hG.memℓp_treeDeriv_of_weightedTreeDeriv o hφhat
  have hφtop : Memℓp φ ⊤ := hφ.of_exponent_ge le_top
  obtain ⟨hmem_delta, hnorm_delta⟩ := hG.memℓp_and_norm_treeDelta_mul_treeDeriv_le hptop hφhat f
  let a : lp (fun _ : V ↦ ℂ) p :=
    ⟨fun u ↦ f u * hG.parentShift o φ u, hG.memℓp_mul_parentShift hφtop f⟩
  let b : lp (fun _ : V ↦ ℂ) p := ⟨hG.treeDelta o (fun v ↦ f v * hG.treeDeriv o φ v), hmem_delta⟩
  rw [show (⟨hG.toeplitzFun o φ f, hG.memℓp_toeplitzFun_of_weightedTreeDeriv_memℓp hptop hφ hφhat f⟩
      : lp (fun _ : V ↦ ℂ) p) = a + b from lp.ext <| funext fun u ↦
        hG.toeplitzFun_eq_mul_parentShift_add_treeDelta hφ hφ' (lp.memℓp f) u, add_mul]
  exact (norm_add_le a b).trans (add_le_add (hG.norm_mul_parentShift_le hφtop f) hnorm_delta)

/-- Boundedness criterion on `ℓ^p` (`1 ≤ p < ∞`): `φ, φ̂ ∈ ℓ^q` implies `T_φ` is bounded. -/
theorem IsTree.isBoundedToeplitz_of_weightedTreeDeriv_memℓp {o : V} {p q : ℝ≥0∞}
    [p.HolderConjugate q] [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {φ : V → ℂ} (hφ : Memℓp φ q) (hφhat : Memℓp (hG.weightedTreeDeriv o φ) q) :
    hG.IsBoundedToeplitz o p φ :=
  have hφ' := hG.memℓp_treeDeriv_of_weightedTreeDeriv o hφhat
  hG.isBoundedToeplitz_of_linear_bound
    (hG.memℓp_toeplitzFun_of_weightedTreeDeriv_memℓp hptop hφ hφhat)
    (fun f₁ f₂ v ↦ congrFun (hG.toeplitzFun_add_fun o
      (hG.memℓp_one_mul_treeNabla hφ hφ' (lp.memℓp f₁)).summable_of_one
      (hG.memℓp_one_mul_treeNabla hφ hφ' (lp.memℓp f₂)).summable_of_one) v)
    (fun c f v ↦ congrFun (hG.toeplitzFun_smul_fun o φ c f) v)
    (hG.norm_toeplitzFun_le_of_weightedTreeDeriv hptop hφ hφhat)

/-- Operator-norm estimate on `ℓ^p` (`1 ≤ p < ∞`): `‖T_φ‖ ≤ ‖φ‖_∞ + ‖φ̂‖_q`. -/
theorem IsTree.norm_toeplitzCLM_of_weightedTreeDeriv_le {o : V} {p q : ℝ≥0∞}
    [p.HolderConjugate q] [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {φ : V → ℂ} (hφ : Memℓp φ q) (hφhat : Memℓp (hG.weightedTreeDeriv o φ) q)
    (hT : hG.IsBoundedToeplitz o p φ) :
    ‖hG.toeplitzCLM hT‖ ≤
      ‖(⟨φ, hφ.of_exponent_ge le_top⟩ : lp (fun _ : V ↦ ℂ) ⊤)‖ +
        ‖(⟨hG.weightedTreeDeriv o φ, hφhat⟩ : lp (fun _ : V ↦ ℂ) q)‖ :=
  hG.norm_toeplitzCLM_le_of_bound hT (add_nonneg (lp.norm_nonneg' _) (lp.norm_nonneg' _)) fun f ↦ by
    rw [show hG.toeplitzCLM hT f = ⟨hG.toeplitzFun o φ f,
        hG.memℓp_toeplitzFun_of_weightedTreeDeriv_memℓp hptop hφ hφhat f⟩ from
      lp.ext (funext (hG.toeplitzCLM_apply hT f))]
    exact hG.norm_toeplitzFun_le_of_weightedTreeDeriv hptop hφ hφhat f

end BoundedLpFinite

/-! ### Boundedness on `ℓ^∞` -/

section BoundedLpTop

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite]

private theorem IsTree.norm_toeplitzFun_top_apply_le {o : V} {φ : V → ℂ}
    (hφ : Memℓp φ 1) (hφ' : Memℓp (hG.treeDeriv o φ) 1) (f : lp (fun _ : V ↦ ℂ) ⊤) (u : V) :
    ‖hG.toeplitzFun o φ f u‖ ≤
      (‖(⟨φ, hφ.of_exponent_ge le_top⟩ : lp (fun _ : V ↦ ℂ) ⊤)‖ +
        ‖(⟨hG.treeDeriv o φ, hφ'⟩ : lp (fun _ : V ↦ ℂ) 1)‖) * ‖f‖ := by
  have hφtop : Memℓp φ ⊤ := hφ.of_exponent_ge le_top
  let φtop : lp (fun _ : V ↦ ℂ) ⊤ := ⟨φ, hφtop⟩
  let φ'1 : lp (fun _ : V ↦ ℂ) 1 := ⟨hG.treeDeriv o φ, hφ'⟩
  have hsum_prod := summable_norm_mul_of_holderConjugate (p := ⊤) (q := 1) (lp.memℓp f) hφ'
  rw [hG.toeplitzFun_eq_mul_parentShift_add_treeDelta (p := ⊤) (q := 1) hφ hφ' (lp.memℓp f) u,
    add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, mul_comm]
    exact mul_le_mul (hG.norm_parentShift_apply_le hφtop u)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero f u) (norm_nonneg _) (norm_nonneg φtop)
  · calc ‖hG.treeDelta o (fun v ↦ f v * hG.treeDeriv o φ v) u‖
        ≤ ∑' v : hG.sector o u, ‖f v.1 * hG.treeDeriv o φ v.1‖ :=
          norm_tsum_le_tsum_norm (hsum_prod.comp_injective Subtype.val_injective)
      _ ≤ ∑' v : V, ‖f v * hG.treeDeriv o φ v‖ :=
          (hsum_prod.comp_injective Subtype.val_injective).tsum_le_tsum_of_inj Subtype.val
            Subtype.val_injective (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) hsum_prod
      _ ≤ ‖f‖ * ‖φ'1‖ := tsum_norm_mul_le_mul_norm (p := ⊤) (q := 1) f φ'1
      _ = ‖φ'1‖ * ‖f‖ := mul_comm _ _

/-- If `φ, φ' ∈ ℓ¹`, then `T_φ f ∈ ℓ^∞` for every `f ∈ ℓ^∞`. -/
theorem IsTree.memℓp_toeplitzFun_top_of_memℓp_one {o : V} {φ : V → ℂ}
    (hφ : Memℓp φ 1) (hφ' : Memℓp (hG.treeDeriv o φ) 1) (f : lp (fun _ : V ↦ ℂ) ⊤) :
    Memℓp (hG.toeplitzFun o φ f) ⊤ :=
  memℓp_infty ⟨(‖(⟨φ, hφ.of_exponent_ge le_top⟩ : lp (fun _ : V ↦ ℂ) ⊤)‖ +
      ‖(⟨hG.treeDeriv o φ, hφ'⟩ : lp (fun _ : V ↦ ℂ) 1)‖) * ‖f‖,
    by rintro _ ⟨u, rfl⟩; exact hG.norm_toeplitzFun_top_apply_le hφ hφ' f u⟩

/-- Explicit `ℓ^∞` norm bound: `‖T_φ f‖_∞ ≤ (‖φ‖_∞ + ‖φ'‖_1) · ‖f‖_∞` when `φ, φ' ∈ ℓ¹`. -/
theorem IsTree.norm_toeplitzFun_top_le_of_memℓp_one {o : V} {φ : V → ℂ}
    (hφ : Memℓp φ 1) (hφ' : Memℓp (hG.treeDeriv o φ) 1) (f : lp (fun _ : V ↦ ℂ) ⊤) :
    ‖(⟨hG.toeplitzFun o φ f, hG.memℓp_toeplitzFun_top_of_memℓp_one hφ hφ' f⟩ :
        lp (fun _ : V ↦ ℂ) ⊤)‖ ≤
      (‖(⟨φ, hφ.of_exponent_ge le_top⟩ : lp (fun _ : V ↦ ℂ) ⊤)‖ +
        ‖(⟨hG.treeDeriv o φ, hφ'⟩ : lp (fun _ : V ↦ ℂ) 1)‖) * ‖f‖ :=
  lp.norm_le_of_forall_le
    (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    (hG.norm_toeplitzFun_top_apply_le hφ hφ' f)

/-- Boundedness criterion on `ℓ^∞`: if `φ, φ' ∈ ℓ¹`, then `T_φ` is bounded on `ℓ^∞`. -/
theorem IsTree.isBoundedToeplitz_top_of_memℓp_one {o : V} {φ : V → ℂ}
    (hφ : Memℓp φ 1) (hφ' : Memℓp (hG.treeDeriv o φ) 1) : hG.IsBoundedToeplitz o ⊤ φ :=
  hG.isBoundedToeplitz_of_linear_bound (hG.memℓp_toeplitzFun_top_of_memℓp_one hφ hφ')
    (fun f₁ f₂ v ↦ congrFun (hG.toeplitzFun_add_fun o
      (hG.memℓp_one_mul_treeNabla (p := ⊤) (q := 1) hφ hφ' (lp.memℓp f₁)).summable_of_one
      (hG.memℓp_one_mul_treeNabla (p := ⊤) (q := 1) hφ hφ' (lp.memℓp f₂)).summable_of_one) v)
    (fun c f v ↦ congrFun (hG.toeplitzFun_smul_fun o φ c f) v)
    (hG.norm_toeplitzFun_top_le_of_memℓp_one hφ hφ')

/-- Operator-norm estimate on `ℓ^∞`: `‖T_φ‖ ≤ ‖φ‖_∞ + ‖φ'‖_1`. -/
theorem IsTree.norm_toeplitzCLM_top_le {o : V} {φ : V → ℂ}
    (hφ : Memℓp φ 1) (hφ' : Memℓp (hG.treeDeriv o φ) 1) (hT : hG.IsBoundedToeplitz o ⊤ φ) :
    ‖hG.toeplitzCLM hT‖ ≤
      ‖(⟨φ, hφ.of_exponent_ge le_top⟩ : lp (fun _ : V ↦ ℂ) ⊤)‖ +
        ‖(⟨hG.treeDeriv o φ, hφ'⟩ : lp (fun _ : V ↦ ℂ) 1)‖ :=
  hG.norm_toeplitzCLM_le_of_bound hT (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun f ↦ by
    rw [show hG.toeplitzCLM hT f =
        ⟨hG.toeplitzFun o φ f, hG.memℓp_toeplitzFun_top_of_memℓp_one hφ hφ' f⟩ from
      lp.ext (funext (hG.toeplitzCLM_apply hT f))]
    exact hG.norm_toeplitzFun_top_le_of_memℓp_one hφ hφ' f

end BoundedLpTop

/-! ### Eigenfunctions and Point Spectrum Characterization -/

section PointSpectrum

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)

private theorem IsTree.treeDelta_piSingle_apply [DecidableEq V] (o w u : V) :
    hG.treeDelta o (Pi.single w (1 : ℂ) : V → ℂ) u =
      by classical exact if hG.IsAncestor o u w then 1 else 0 := by
  rw [treeDelta_apply]
  by_cases hanc : hG.IsAncestor o u w
  · rw [tsum_eq_single (⟨w, hanc⟩ : hG.sector o u) fun v hv ↦
        Pi.single_eq_of_ne (M := fun _ : V ↦ ℂ) (fun h ↦ hv (Subtype.ext h)) (1 : ℂ),
      Pi.single_eq_same (M := fun _ : V ↦ ℂ) w (1 : ℂ)]
    classical
    simp [hanc]
  · have hzero (v : hG.sector o u) : (Pi.single w (1 : ℂ) : V → ℂ) v.1 = 0 :=
      Pi.single_eq_of_ne (M := fun _ : V ↦ ℂ) (fun h : v.1 = w ↦ hanc (h ▸ v.2)) (1 : ℂ)
    simp only [hzero, tsum_zero]
    classical
    simp [hanc]

/-- Ancestor eigenfunction `Δ(e_w) ∈ ℓ^p`, supported on the finite ancestor chain of `w`. -/
noncomputable def IsTree.ancestorEigenvector (o : V) (p : ℝ≥0∞) (w : V) : lp (fun _ : V ↦ ℂ) p :=
  ⟨fun u ↦ by classical exact if hG.IsAncestor o u w then 1 else 0, by
    classical
    exact memℓp_of_eq_zero_outside_finset (hG.ancestorFinset o w) fun u hu ↦ by
      simp [mt hG.mem_ancestorFinset_iff.mpr hu]⟩

/-- Pointwise evaluation of `IsTree.ancestorEigenvector` as the indicator of ancestors of `w`. -/
@[simp, grind =] theorem IsTree.ancestorEigenvector_apply (o : V) (p : ℝ≥0∞) (w u : V) :
    hG.ancestorEigenvector o p w u =
      by classical exact if hG.IsAncestor o u w then 1 else 0 := rfl

/-- Every ancestor eigenfunction `Δ(e_w)` is nonzero in `ℓ^p`. -/
theorem IsTree.ancestorEigenvector_ne_zero (o : V) (p : ℝ≥0∞) (w : V) :
    hG.ancestorEigenvector o p w ≠ 0 := by
  classical
  intro h; have hval := congrFun (congrArg Subtype.val h) w; simp at hval

variable [G.LocallyFinite]

/-- Applying `∇` to the ancestor eigenfunction `Δ(e_w)` recovers `e_w`. -/
theorem IsTree.treeNabla_ancestorEigenvector [DecidableEq V] (o : V) (p : ℝ≥0∞) (w : V) :
    hG.treeNabla o (hG.ancestorEigenvector o p w) = Pi.single w (1 : ℂ) := by
  rw [show (hG.ancestorEigenvector o p w : V → ℂ) = hG.treeDelta o (Pi.single w (1 : ℂ)) from
    funext fun u ↦ (hG.treeDelta_piSingle_apply o w u).symm]
  exact hG.treeNabla_treeDelta (memℓp_of_eq_zero_outside_finset ({w} : Finset V) fun v hv ↦
    Pi.single_eq_of_ne (M := fun _ : V ↦ ℂ) (Finset.notMem_singleton.mp hv) (1 : ℂ))

/-- Every ancestor eigenfunction `Δ(e_w)` is an eigenfunction of `T_φ` with eigenvalue `φ w`. -/
theorem IsTree.toeplitzFun_ancestorEigenvector (o : V) (p : ℝ≥0∞) (φ : V → ℂ) (w : V) :
    hG.toeplitzFun o φ (hG.ancestorEigenvector o p w) =
      φ w • (hG.ancestorEigenvector o p w : V → ℂ) := by
  classical
  have hmul : (fun v ↦ φ v * hG.treeNabla o (hG.ancestorEigenvector o p w) v) =
      φ w • Pi.single w (1 : ℂ) := funext fun v ↦ by
    rw [hG.treeNabla_ancestorEigenvector o p w, Pi.smul_apply, smul_eq_mul]
    by_cases hvw : v = w <;> simp [hvw, Pi.single_eq_of_ne]
  rw [toeplitzFun_def, hmul, hG.treeDelta_smul o]
  exact congrArg (φ w • ·) (funext fun u ↦ hG.treeDelta_piSingle_apply o w u)

/-- Every value `φ w` is an eigenvalue of any bounded linear realization `T` of `T_φ`. -/
theorem IsTree.hasEigenvalue_of_eq_toeplitzFun_range {o : V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {φ : V → ℂ} {T : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p}
    (hT : ∀ (f : lp (fun _ : V ↦ ℂ) p) (v : V), T f v = hG.toeplitzFun o φ f v) (w : V) :
    Module.End.HasEigenvalue T.toLinearMap (φ w) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := hG.ancestorEigenvector o p w)
    (Module.End.hasEigenvector_iff.mpr ⟨?_, hG.ancestorEigenvector_ne_zero o p w⟩)
  rw [Module.End.mem_eigenspace_iff]; ext v
  change T (hG.ancestorEigenvector o p w) v = (φ w • hG.ancestorEigenvector o p w) v
  rw [hT _ v, hG.toeplitzFun_ancestorEigenvector o p φ w]; rfl

/-- Every value `φ w` is an eigenvalue of `hG.toeplitzCLM hT`. -/
theorem IsTree.hasEigenvalue_toeplitzCLM_range {o : V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {φ : V → ℂ} (hT : hG.IsBoundedToeplitz o p φ) (w : V) :
    Module.End.HasEigenvalue (hG.toeplitzCLM hT).toLinearMap (φ w) :=
  hG.hasEigenvalue_of_eq_toeplitzFun_range (hG.toeplitzCLM_apply hT) w

/-- Point-spectrum characterization for any bounded linear realization `T` of `T_φ` under
`φ, φ' ∈ ℓ^q`: `μ` is an eigenvalue of `T` iff `μ ∈ Set.range φ` or `μ = 0` and
`ker(∇|_{ℓ^p}) ≠ {0}`. -/
theorem IsTree.hasEigenvalue_iff_of_eq_toeplitzFun {o : V} {p q : ℝ≥0∞}
    [p.HolderConjugate q] [Fact (1 ≤ p)] {φ : V → ℂ}
    (hφ : Memℓp φ q) (hφ' : Memℓp (hG.treeDeriv o φ) q)
    {T : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p}
    (hT : ∀ (f : lp (fun _ : V ↦ ℂ) p) (v : V), T f v = hG.toeplitzFun o φ f v) (μ : ℂ) :
    Module.End.HasEigenvalue T.toLinearMap μ ↔
      μ ∈ Set.range φ ∨ (μ = 0 ∧ ∃ g : lp (fun _ : V ↦ ℂ) p, g ≠ 0 ∧ hG.treeNabla o g = 0) := by
  constructor
  · intro hμ
    obtain ⟨g, hg⟩ := hμ.exists_hasEigenvector
    obtain ⟨hg_eq, hg_ne⟩ := Module.End.hasEigenvector_iff.mp hg
    rw [Module.End.mem_eigenspace_iff] at hg_eq
    have hTg : hG.toeplitzFun o φ g = μ • (g : V → ℂ) :=
      funext fun v ↦ (hT g v).symm.trans (congrFun (congrArg Subtype.val hg_eq) v)
    by_cases hnab : hG.treeNabla o g = 0
    · refine Or.inr ⟨(smul_eq_zero.mp ?_).resolve_right hg_ne, g, hg_ne, hnab⟩
      ext v
      have h0 : hG.toeplitzFun o φ g v = 0 := by
        rw [toeplitzFun_apply]; simp_rw [congrFun hnab, Pi.zero_apply, mul_zero, tsum_zero]
      simpa using (congrFun hTg v).symm.trans h0
    · left
      obtain ⟨w, hw⟩ : ∃ w : V, hG.treeNabla o g w ≠ 0 := by
        by_contra hall; push Not at hall; exact hnab (funext hall)
      have hnab_eq := (hG.treeNabla_toeplitzFun_eq hφ hφ' (lp.memℓp g)).symm.trans
        (by rw [hTg, hG.treeNabla_smul o μ g])
      exact ⟨w, mul_right_cancel₀ hw <| by simpa [Pi.smul_apply] using congrFun hnab_eq w⟩
  · rintro (⟨w, rfl⟩ | ⟨rfl, g, hg_ne, hnab⟩)
    · exact hG.hasEigenvalue_of_eq_toeplitzFun_range hT w
    · refine Module.End.hasEigenvalue_of_hasEigenvector (x := g)
        (Module.End.hasEigenvector_iff.mpr ⟨?_, hg_ne⟩)
      rw [Module.End.mem_eigenspace_iff]; ext v
      change T g v = (0 : ℂ) • g v
      rw [hT g v, toeplitzFun_apply, zero_smul]
      simp_rw [congrFun hnab, Pi.zero_apply, mul_zero, tsum_zero]

/-- Point-spectrum characterization for `hG.toeplitzCLM hT` under `φ, φ' ∈ ℓ^q`. -/
theorem IsTree.hasEigenvalue_toeplitzCLM_iff {o : V} {p q : ℝ≥0∞}
    [p.HolderConjugate q] [Fact (1 ≤ p)] {φ : V → ℂ} (hφ : Memℓp φ q)
    (hφ' : Memℓp (hG.treeDeriv o φ) q) (hT : hG.IsBoundedToeplitz o p φ) (μ : ℂ) :
    Module.End.HasEigenvalue (hG.toeplitzCLM hT).toLinearMap μ ↔
      μ ∈ Set.range φ ∨ (μ = 0 ∧ ∃ g : lp (fun _ : V ↦ ℂ) p, g ≠ 0 ∧ hG.treeNabla o g = 0) :=
  hG.hasEigenvalue_iff_of_eq_toeplitzFun hφ hφ' (hG.toeplitzCLM_apply hT) μ

/-- When `∇` has trivial kernel on `ℓ^p`, the point spectrum of `T_φ` equals `Set.range φ`. -/
theorem IsTree.pointSpectrum_eq_range_of_eq_toeplitzFun {o : V} {p q : ℝ≥0∞}
    [p.HolderConjugate q] [Fact (1 ≤ p)] {φ : V → ℂ} (hφ : Memℓp φ q)
    (hφ' : Memℓp (hG.treeDeriv o φ) q) {T : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p}
    (hT : ∀ (f : lp (fun _ : V ↦ ℂ) p) (v : V), T f v = hG.toeplitzFun o φ f v)
    (hker : ¬ ∃ g : lp (fun _ : V ↦ ℂ) p, g ≠ 0 ∧ hG.treeNabla o g = 0) :
    {μ : ℂ | Module.End.HasEigenvalue T.toLinearMap μ} = Set.range φ := by
  ext μ; simp [hG.hasEigenvalue_iff_of_eq_toeplitzFun hφ hφ' hT μ, hker]

/-- `toeplitzCLM` version of `pointSpectrum_eq_range_of_eq_toeplitzFun`. -/
theorem IsTree.pointSpectrum_toeplitzCLM_eq_range {o : V} {p q : ℝ≥0∞}
    [p.HolderConjugate q] [Fact (1 ≤ p)] {φ : V → ℂ} (hφ : Memℓp φ q)
    (hφ' : Memℓp (hG.treeDeriv o φ) q) (hT : hG.IsBoundedToeplitz o p φ)
    (hker : ¬ ∃ g : lp (fun _ : V ↦ ℂ) p, g ≠ 0 ∧ hG.treeNabla o g = 0) :
    {μ : ℂ | Module.End.HasEigenvalue (hG.toeplitzCLM hT).toLinearMap μ} = Set.range φ :=
  hG.pointSpectrum_eq_range_of_eq_toeplitzFun hφ hφ' (hG.toeplitzCLM_apply hT) hker

/-- When `∇` has nontrivial kernel on `ℓ^p`, `σ_p(T_φ) = insert 0 (Set.range φ)`. -/
theorem IsTree.pointSpectrum_eq_insert_zero_range_of_eq_toeplitzFun {o : V} {p q : ℝ≥0∞}
    [p.HolderConjugate q] [Fact (1 ≤ p)] {φ : V → ℂ} (hφ : Memℓp φ q)
    (hφ' : Memℓp (hG.treeDeriv o φ) q) {T : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p}
    (hT : ∀ (f : lp (fun _ : V ↦ ℂ) p) (v : V), T f v = hG.toeplitzFun o φ f v)
    (hker : ∃ g : lp (fun _ : V ↦ ℂ) p, g ≠ 0 ∧ hG.treeNabla o g = 0) :
    {μ : ℂ | Module.End.HasEigenvalue T.toLinearMap μ} = insert 0 (Set.range φ) := by
  ext μ; simp [hG.hasEigenvalue_iff_of_eq_toeplitzFun hφ hφ' hT μ, hker, or_comm]

/-- `toeplitzCLM` version of `pointSpectrum_eq_insert_zero_range_of_eq_toeplitzFun`. -/
theorem IsTree.pointSpectrum_toeplitzCLM_eq_insert_zero_range {o : V} {p q : ℝ≥0∞}
    [p.HolderConjugate q] [Fact (1 ≤ p)] {φ : V → ℂ} (hφ : Memℓp φ q)
    (hφ' : Memℓp (hG.treeDeriv o φ) q) (hT : hG.IsBoundedToeplitz o p φ)
    (hker : ∃ g : lp (fun _ : V ↦ ℂ) p, g ≠ 0 ∧ hG.treeNabla o g = 0) :
    {μ : ℂ | Module.End.HasEigenvalue (hG.toeplitzCLM hT).toLinearMap μ} =
      insert 0 (Set.range φ) :=
  hG.pointSpectrum_eq_insert_zero_range_of_eq_toeplitzFun hφ hφ' (hG.toeplitzCLM_apply hT) hker

/-- On `ℓ¹`, `∇` has trivial kernel because `Δ(∇g) = g` for every `g ∈ ℓ¹`. -/
theorem IsTree.not_exists_ne_zero_treeNabla_eq_zero_one (o : V) :
    ¬ ∃ g : lp (fun _ : V ↦ ℂ) 1, g ≠ 0 ∧ hG.treeNabla o g = 0 := by
  rintro ⟨g, hg_ne, hnab⟩; apply hg_ne; ext v
  have hinv := congrFun (hG.treeDelta_treeNabla (o := o) (lp.memℓp g)) v
  rw [hnab, hG.treeDelta_zero o] at hinv; simpa using hinv.symm

end PointSpectrum

/-! ### Concrete Positive and Negative Witnesses on `SimpleGraph.hasse ℤ` -/

section ConcreteWitnesses

/-- Positive witness: on `SimpleGraph.hasse ℤ` rooted at `0`, every point-mass symbol
`Pi.single ξ 1` is bounded on `ℓ^p(ℤ)` for all `1 ≤ p ≤ ∞`. -/
theorem isBoundedToeplitz_piSingle_hasse_int (p : ℝ≥0∞) [Fact (1 ≤ p)] (ξ : ℤ) :
    isTree_hasse_int.IsBoundedToeplitz 0 p (Pi.single ξ (1 : ℂ)) := by
  have hmem (r : ℝ≥0∞) : Memℓp (Pi.single ξ (1 : ℂ)) r :=
    memℓp_of_eq_zero_outside_finset ({ξ} : Finset ℤ) fun v hv ↦
      Pi.single_eq_of_ne (M := fun _ : ℤ ↦ ℂ) (Finset.notMem_singleton.mp hv) (1 : ℂ)
  rcases eq_or_ne p ⊤ with rfl | hptop
  · exact isTree_hasse_int.isBoundedToeplitz_top_of_memℓp_one
      (hmem 1) (isTree_hasse_int.memℓp_treeDeriv_piSingle 0 ξ 1)
  · let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
    have hpq : p.HolderConjugate q := ⟨by
      simp only [q, inv_inv, inv_one]
      exact add_tsub_cancel_of_le <| by
        simpa using ENNReal.inv_le_inv.mpr (Fact.out : (1 : ℝ≥0∞) ≤ p)⟩
    exact isTree_hasse_int.isBoundedToeplitz_of_weightedTreeDeriv_memℓp (q := q) hptop
      (hmem q) (isTree_hasse_int.memℓp_weightedTreeDeriv_piSingle 0 ξ q)

/-- Non-degeneracy witness: the bounded Toeplitz operator with symbol `Pi.single ξ 1` on
`SimpleGraph.hasse ℤ` is nonzero on `ℓ^p(ℤ)` for every `1 ≤ p ≤ ∞`. -/
theorem toeplitzCLM_piSingle_hasse_int_ne_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (ξ : ℤ) :
    isTree_hasse_int.toeplitzCLM (isBoundedToeplitz_piSingle_hasse_int p ξ) ≠ 0 := by
  intro hzero
  have hval := congrFun
    (congrArg Subtype.val (DFunLike.congr_fun hzero (lp.single p ξ (1 : ℂ)))) ξ
  rw [isTree_hasse_int.toeplitzCLM_apply, lp.coeFn_single,
    isTree_hasse_int.toeplitzFun_piSingle_self, Pi.single_eq_same] at hval
  simp at hval

/-- Negative witness: the unbounded symbol `φ(n) = n` on `SimpleGraph.hasse ℤ` rooted at `0` does
not define a bounded tree Toeplitz operator on `ℓ^p(ℤ)` for any `1 ≤ p ≤ ∞`. -/
theorem not_isBoundedToeplitz_intCast_hasse_int (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ isTree_hasse_int.IsBoundedToeplitz 0 p (fun n : ℤ ↦ (n : ℂ)) := by
  rintro ⟨T, hT⟩
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  obtain ⟨N, hN⟩ := exists_nat_gt ‖T‖
  let e : lp (fun _ : ℤ ↦ ℂ) p := lp.single p (N : ℤ) (1 : ℂ)
  have hcoord : ‖T e (N : ℤ)‖ = (N : ℝ) := by
    rw [hT e (N : ℤ)]
    change ‖isTree_hasse_int.toeplitzFun 0 (fun n : ℤ ↦ (n : ℂ))
      (Pi.single (N : ℤ) (1 : ℂ)) (N : ℤ)‖ = (N : ℝ)
    rw [isTree_hasse_int.toeplitzFun_piSingle_self]; simp
  have hle : (N : ℝ) ≤ ‖T‖ := by
    calc (N : ℝ) = ‖T e (N : ℤ)‖ := hcoord.symm
      _ ≤ ‖T e‖ := lp.norm_apply_le_norm hp0.ne' (T e) (N : ℤ)
      _ ≤ ‖T‖ * ‖e‖ := T.le_opNorm e
      _ = ‖T‖ := by simp [e, lp.norm_single hp0]
  linarith

/-- Non-vacuity witness for the nontrivial-kernel branch of the point-spectrum dichotomy:
on `SimpleGraph.hasse ℤ` rooted at `0`, the bounded function `g(0) = 1`, `g(n) = 1 / 2` for
`n ≠ 0` is a nonzero element of `lp (fun _ : ℤ ↦ ℂ) ⊤` in the kernel of `treeNabla`. -/
theorem exists_ne_zero_treeNabla_eq_zero_top_hasse_int :
    ∃ g : lp (fun _ : ℤ ↦ ℂ) ⊤, g ≠ 0 ∧ isTree_hasse_int.treeNabla 0 g = 0 := by
  let gFun : ℤ → ℂ := fun n ↦ if n = 0 then 1 else (1 / 2 : ℂ)
  have hg_mem : Memℓp gFun ⊤ := memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only [gFun]
    split_ifs <;> norm_num⟩
  let g : lp (fun _ : ℤ ↦ ℂ) ⊤ := ⟨gFun, hg_mem⟩
  refine ⟨g, ?_, ?_⟩
  · intro h
    have h0 := congrFun (congrArg Subtype.val h) 0
    simp [g, gFun] at h0
  · funext n
    rw [IsTree.treeNabla_apply, Pi.zero_apply]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have hch : isTree_hasse_int.childrenFinset 0 n = {n - 1} := by
        ext v
        simp only [IsTree.mem_childrenFinset_iff, IsTree.isChild_iff_adj_and_dist_eq,
          hasse_int_adj_iff, dist_hasse_int, Finset.mem_singleton]
        omega
      rw [hch, Finset.sum_singleton]
      have hne1 : n ≠ 0 := by omega
      have hne2 : n - 1 ≠ 0 := by omega
      change gFun n - gFun (n - 1) = 0
      simp [gFun, hne1, hne2]
    · have hch : isTree_hasse_int.childrenFinset 0 0 = {1, -1} := by
        ext v
        simp only [IsTree.mem_childrenFinset_iff, IsTree.isChild_iff_adj_and_dist_eq,
          hasse_int_adj_iff, dist_hasse_int, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hch, Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]
      change gFun 0 - (gFun 1 + gFun (-1)) = 0
      simp [gFun]
      ring
    · have hch : isTree_hasse_int.childrenFinset 0 n = {n + 1} := by
        ext v
        simp only [IsTree.mem_childrenFinset_iff, IsTree.isChild_iff_adj_and_dist_eq,
          hasse_int_adj_iff, dist_hasse_int, Finset.mem_singleton]
        omega
      rw [hch, Finset.sum_singleton]
      have hne1 : n ≠ 0 := by omega
      have hne2 : n + 1 ≠ 0 := by omega
      change gFun n - gFun (n + 1) = 0
      simp [gFun, hne1, hne2]

end ConcreteWitnesses

end SimpleGraph
