module

public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.Defs

/-!
# Degenerating Weight-One Nodal Elliptic Curve Witness

This module constructs the canonical degenerating weight-one nodal elliptic curve witness for
polarized limiting mixed Hodge structures (`TauCeti.Hodge.IsPolarizedLimitingMHS`,
`TauCeti.Hodge.PolarizedLimitingMHS`) on the standard rank-two coordinate lattice triple
`(ℤ × ℤ, ℚ × ℚ, ℂ × ℂ)`, together with its Deligne bigrading `I_τ^{p,q}`, the specialization to an
`ℝ`-split limit at `τ = 0` versus a non-`ℝ`-split mixed extension at `τ = i`, and the negative
`[Nontrivial]` non-tautology witness `-Q` failing Hodge–Riemann positivity on `P_2`.

## Main declarations

* `TauCeti.Hodge.nodalCurveRatMap`, `TauCeti.Hodge.nodalCurveComplexMap`,
  `TauCeti.Hodge.isBaseChange_nodalCurveRatMap`,
  `TauCeti.Hodge.isBaseChange_nodalCurveComplexMap`,
  `TauCeti.Hodge.latticeConj_nodalCurveComplexMap`,
  `TauCeti.Hodge.rationalToComplexLinearEquiv_nodalCurve_one_tmul`: standard base-change triple on
  `(ℤ × ℤ, ℚ × ℚ, ℂ × ℂ)`.
* `TauCeti.Hodge.nodalCurveMonodromy`, `TauCeti.Hodge.nodalCurveFiltration`: nilpotent monodromy
  logarithm `N(x₁, x₂) = (-x₂, 0)` and one-parameter Hodge filtration `F_τ^•`.
* `TauCeti.Hodge.nodalCurveMHS`: limiting mixed Hodge structure `(M_•(N, 1), F_τ^•)` on
  `(ℤ × ℤ, ℚ × ℚ, ℂ × ℂ)` for every `τ : ℂ`.
* `TauCeti.Hodge.nodalCurveGradedGen`, `TauCeti.Hodge.primitiveGradedPos_nodalCurveMonodromy_one`,
  `TauCeti.Hodge.gradedWeilForm_nodalCurveGradedGen`: primitive generator `ē₂ ∈ P_2(N, M(N, 1))`
  satisfying `Q_1(ē₂, ē₂) = 1`.
* `TauCeti.Hodge.isPolarizedLimitingMHS_nodalCurve`,
  `TauCeti.Hodge.nodalCurvePolarizedLimitingMHS`: positive `[Nontrivial]` witness of a weight-one
  polarized limiting mixed Hodge structure for every `τ : ℂ`.
* `TauCeti.Hodge.deligneSplitting_nodalCurveMHS_eq_bot`,
  `TauCeti.Hodge.deligneSplitting_nodalCurveMHS_zero_zero`,
  `TauCeti.Hodge.deligneSplitting_nodalCurveMHS_one_one`,
  `TauCeti.Hodge.map_deligneSplitting_nodalCurveMHS_one_one`,
  `TauCeti.Hodge.map_latticeConj_deligneSplitting_nodalCurveMHS_zero`,
  `TauCeti.Hodge.map_latticeConj_deligneSplitting_nodalCurveMHS_I_ne`: explicit Deligne bigrading,
  monodromy shift `N_ℂ(I_τ^{1,1}) = I_τ^{0,0}`, `ℝ`-split limit at `τ = 0`, and non-`ℝ`-split
  extension at `τ = i`.
* `TauCeti.Hodge.not_isPolarizedLimitingMHS_nodalCurve_neg`: negative `[Nontrivial]` non-tautology
  witness showing `-Q` does not polarize `(nodalCurveMHS τ, nodalCurveMonodromy)`.
-/

public section

open scoped ComplexOrder TensorProduct

namespace TauCeti.Hodge

open IsBaseChange

/-! ### 1. Standard rank-two coordinate lattice triple `(ℤ × ℤ, ℚ × ℚ, ℂ × ℂ)` -/

/-- Coordinatewise inclusion `ℤ × ℤ →ₗ[ℤ] ℚ × ℚ` of the standard rank-two integral lattice. -/
abbrev nodalCurveRatMap : ℤ × ℤ →ₗ[ℤ] ℚ × ℚ :=
  (Algebra.linearMap ℤ ℚ).prodMap (Algebra.linearMap ℤ ℚ)

/-- Coordinatewise inclusion `ℤ × ℤ →ₗ[ℤ] ℂ × ℂ` of the standard rank-two integral lattice. -/
abbrev nodalCurveComplexMap : ℤ × ℤ →ₗ[ℤ] ℂ × ℂ :=
  (Algebra.linearMap ℤ ℂ).prodMap (Algebra.linearMap ℤ ℂ)

/-- `ℚ × ℚ` is the rational scalar extension of `ℤ × ℤ` via `nodalCurveRatMap`. -/
theorem isBaseChange_nodalCurveRatMap : IsBaseChange ℚ nodalCurveRatMap :=
  IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
    (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ)

/-- `ℂ × ℂ` is the complex scalar extension of `ℤ × ℤ` via `nodalCurveComplexMap`. -/
theorem isBaseChange_nodalCurveComplexMap : IsBaseChange ℂ nodalCurveComplexMap :=
  IsBaseChange.prodMap (Algebra.linearMap ℤ ℂ) (Algebra.linearMap ℤ ℂ)
    (IsBaseChange.linearMap ℤ ℂ) (IsBaseChange.linearMap ℤ ℂ)

/-- Lattice conjugation on `(ℤ × ℤ, ℂ × ℂ)` acts by coordinatewise complex conjugation. -/
@[simp]
theorem latticeConj_nodalCurveComplexMap (z : ℂ × ℂ) :
    latticeConj isBaseChange_nodalCurveComplexMap z = (starRingEnd ℂ z.1, starRingEnd ℂ z.2) := by
  rw [latticeConj_prodMap (IsBaseChange.linearMap ℤ ℂ) (IsBaseChange.linearMap ℤ ℂ)]
  exact Prod.ext (latticeConj_tateLatticeMap z.1) (latticeConj_tateLatticeMap z.2)

/-- The canonical `ℂ ⊗[ℚ] (ℚ × ℚ) ≃ₗ[ℂ] ℂ × ℂ` equivalence acts coordinatewise on pure tensors. -/
@[simp]
theorem rationalToComplexLinearEquiv_nodalCurve_tmul (z : ℂ) (x : ℚ × ℚ) :
    rationalToComplexLinearEquiv isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap
        (z ⊗ₜ[ℚ] x) = (z * (x.1 : ℂ), z * (x.2 : ℂ)) := by
  have hx : x = x.1 • nodalCurveRatMap (1, 0) + x.2 • nodalCurveRatMap (0, 1) := by ext <;> simp
  conv_lhs => rw [hx]
  rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
    ← algebraMap_smul ℂ x.1, ← algebraMap_smul ℂ x.2, map_add, map_smul, map_smul]
  have he (v : ℤ × ℤ) : z ⊗ₜ[ℚ] nodalCurveRatMap v = z • ((1 : ℂ) ⊗ₜ[ℚ] nodalCurveRatMap v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [he (1, 0), he (0, 1), map_smul, map_smul,
    rationalToComplexLinearEquiv_one_tmul_ι isBaseChange_nodalCurveRatMap
      isBaseChange_nodalCurveComplexMap (1, 0),
    rationalToComplexLinearEquiv_one_tmul_ι isBaseChange_nodalCurveRatMap
      isBaseChange_nodalCurveComplexMap (0, 1)]
  ext <;> simp [Algebra.smul_def, mul_comm]

/-- On purely rational vectors `1 ⊗ₜ x`, `rationalToComplexLinearEquiv` casts both coordinates
from `ℚ` to `ℂ`. -/
theorem rationalToComplexLinearEquiv_nodalCurve_one_tmul (x : ℚ × ℚ) :
    rationalToComplexLinearEquiv isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap
        (1 ⊗ₜ[ℚ] x) = ((x.1 : ℂ), (x.2 : ℂ)) := by
  simp

private lemma complex_pair_eq_tmul_sum (z : ℂ × ℂ) :
    z = rationalToComplexLinearEquiv isBaseChange_nodalCurveRatMap
          isBaseChange_nodalCurveComplexMap (z.1 ⊗ₜ[ℚ] (1, 0)) +
        rationalToComplexLinearEquiv isBaseChange_nodalCurveRatMap
          isBaseChange_nodalCurveComplexMap (z.2 ⊗ₜ[ℚ] (0, 1)) := by
  ext <;> simp

private lemma rationalToComplexSubmodule_span_e1 :
    rationalToComplexSubmodule isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap
        (Submodule.span ℚ {(1, 0)}) = Submodule.span ℂ {(1, 0)} := by
  rw [rationalToComplexSubmodule_eq_span]
  refine le_antisymm (Submodule.span_le.2 ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hx
    dsimp only; rw [rationalToComplexLinearEquiv_nodalCurve_one_tmul]
    exact Submodule.mem_span_singleton.2 ⟨(q : ℂ), by ext <;> simp⟩
  · exact Submodule.subset_span ⟨(1, 0), Submodule.mem_span_singleton_self _, by simp⟩

/-! ### 2. Monodromy operator `N` and one-parameter Hodge filtration `F_τ^•` -/

/-- Nilpotent monodromy logarithm `N(x₁, x₂) = (-x₂, 0)` on `ℚ × ℚ` of the degenerating nodal
elliptic curve (`N e₁ = 0`, `N e₂ = -e₁`). -/
def nodalCurveMonodromy : Module.End ℚ (ℚ × ℚ) :=
  -(LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ)

/-- Definitional formula for `nodalCurveMonodromy` as `-(inl ∘ₗ snd)` on `ℚ × ℚ`. -/
theorem nodalCurveMonodromy_def :
    nodalCurveMonodromy = -(LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) := by
  rw [nodalCurveMonodromy]

/-- Coordinate evaluation of `nodalCurveMonodromy`: `N(x.1, x.2) = (-x.2, 0)`. -/
@[simp, grind =]
theorem nodalCurveMonodromy_apply (x : ℚ × ℚ) : nodalCurveMonodromy x = (-x.2, 0) := by
  rw [nodalCurveMonodromy_def]; rfl

/-- `nodalCurveMonodromy` annihilates the first standard basis vector `e₁ = (1, 0)`. -/
theorem nodalCurveMonodromy_e1 : nodalCurveMonodromy (1, 0) = 0 := by ext <;> simp

/-- `nodalCurveMonodromy` sends `e₂ = (0, 1)` to `-e₁ = (-1, 0)`. -/
theorem nodalCurveMonodromy_e2 : nodalCurveMonodromy (0, 1) = (-1, 0) := by ext <;> simp

/-- `nodalCurveMonodromy` is nonzero on `ℚ × ℚ`. -/
theorem nodalCurveMonodromy_ne_zero : nodalCurveMonodromy ≠ 0 := fun h ↦ by
  have hval := congrArg Prod.fst (LinearMap.congr_fun h (0, 1))
  norm_num at hval

/-- `nodalCurveMonodromy` has nilpotency index `2` (`N ^ 2 = 0`). -/
@[simp]
theorem nodalCurveMonodromy_sq : nodalCurveMonodromy ^ 2 = 0 := by
  apply LinearMap.ext; intro x; ext <;> simp [sq]

/-- `nodalCurveMonodromy` is nilpotent. -/
theorem isNilpotent_nodalCurveMonodromy : IsNilpotent nodalCurveMonodromy :=
  ⟨2, nodalCurveMonodromy_sq⟩

/-- Complexification of `nodalCurveMonodromy` acts on `ℂ × ℂ` by `(z₁, z₂) ↦ (-z₂, 0)`. -/
@[simp]
theorem rationalMapToComplex_nodalCurveMonodromy_apply (z : ℂ × ℂ) :
    rationalMapToComplex isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap
        isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap nodalCurveMonodromy z =
      (-z.2, 0) := by
  conv_lhs => rw [complex_pair_eq_tmul_sum z]
  rw [map_add, rationalMapToComplex_rationalToComplexLinearEquiv_tmul,
    rationalMapToComplex_rationalToComplexLinearEquiv_tmul]
  ext <;> simp

/-- One-parameter decreasing Hodge filtration `F_τ^•` on `ℂ × ℂ` for `τ : ℂ`: `⊤` for `p ≤ 0`,
`ℂ · (τ, 1)` at `p = 1`, and `⊥` for `2 ≤ p`. -/
def nodalCurveFiltration (τ : ℂ) (p : ℤ) : Submodule ℂ (ℂ × ℂ) :=
  if p ≤ 0 then ⊤ else if p = 1 then Submodule.span ℂ {(τ, 1)} else ⊥

/-- Definitional piecewise formula for the Hodge filtration `nodalCurveFiltration τ p`. -/
theorem nodalCurveFiltration_def (τ : ℂ) (p : ℤ) :
    nodalCurveFiltration τ p =
      if p ≤ 0 then ⊤ else if p = 1 then Submodule.span ℂ {(τ, 1)} else ⊥ := by
  rw [nodalCurveFiltration]

/-- For `p ≤ 0`, the Hodge filtration step `nodalCurveFiltration τ p` is `⊤`. -/
@[simp]
theorem nodalCurveFiltration_of_nonpos (τ : ℂ) {p : ℤ} (hp : p ≤ 0) :
    nodalCurveFiltration τ p = ⊤ := by simp [nodalCurveFiltration_def, hp]

/-- At `p = 1`, `nodalCurveFiltration τ 1` is the complex line spanned by `(τ, 1)`. -/
@[simp]
theorem nodalCurveFiltration_one (τ : ℂ) :
    nodalCurveFiltration τ 1 = Submodule.span ℂ {(τ, 1)} := by simp [nodalCurveFiltration_def]

/-- For `2 ≤ p`, the Hodge filtration step `nodalCurveFiltration τ p` is `⊥`. -/
@[simp]
theorem nodalCurveFiltration_of_two_le (τ : ℂ) {p : ℤ} (hp : 2 ≤ p) :
    nodalCurveFiltration τ p = ⊥ := by
  simp [nodalCurveFiltration_def, show ¬ p ≤ 0 by omega, show p ≠ 1 by omega]

/-! ### 3. Monodromy weight filtration `M_•(N, 1)` and mixed Hodge structure `nodalCurveMHS τ` -/

/-- Below degree `0`, the weight-`1` monodromy filtration of `nodalCurveMonodromy` vanishes. -/
@[simp]
theorem monodromyWeightFiltration_nodalCurveMonodromy_of_neg {k : ℤ} (hk : k < 0) :
    nodalCurveMonodromy.monodromyWeightFiltration 1 k = ⊥ :=
  Module.End.monodromyWeightFiltration_eq_bot_of_pow_eq_zero nodalCurveMonodromy_sq (by omega)

/-- At `k = -1`, `M_{-1}(N, 1) = ⊥`. -/
theorem monodromyWeightFiltration_nodalCurveMonodromy_neg_one :
    nodalCurveMonodromy.monodromyWeightFiltration 1 (-1) = ⊥ :=
  monodromyWeightFiltration_nodalCurveMonodromy_of_neg (by omega)

/-- From degree `2` upward, the weight-`1` monodromy filtration of `nodalCurveMonodromy` is `⊤`. -/
@[simp]
theorem monodromyWeightFiltration_nodalCurveMonodromy_of_two_le {k : ℤ} (hk : 2 ≤ k) :
    nodalCurveMonodromy.monodromyWeightFiltration 1 k = ⊤ :=
  Module.End.monodromyWeightFiltration_eq_top_of_pow_eq_zero nodalCurveMonodromy_sq (by omega)

private lemma span_e1_le_monodromyWeightFiltration_zero :
    Submodule.span ℚ {(1, 0)} ≤ nodalCurveMonodromy.monodromyWeightFiltration 1 0 := by
  rw [Submodule.span_singleton_le_iff_mem]
  refine Module.End.ker_inf_range_le_monodromyWeightFiltration (i := 0) (j := 1) (by omega)
    ⟨?_, (0, -1), ?_⟩
  · rw [SetLike.mem_coe, zero_add, pow_one, LinearMap.mem_ker, nodalCurveMonodromy_e1]
  · rw [pow_one, nodalCurveMonodromy_apply, neg_neg]

private lemma monodromyWeightFiltration_one_le_span_e1 :
    nodalCurveMonodromy.monodromyWeightFiltration 1 1 ≤ Submodule.span ℚ {(1, 0)} := by
  rw [Module.End.monodromyWeightFiltration_le_iff]; intro i j hij
  rcases j with _ | _ | d
  · obtain rfl : i = 0 := by omega
    refine inf_le_left.trans fun x hx ↦ ?_
    rw [zero_add, pow_one, LinearMap.mem_ker] at hx
    have hx2 : x.2 = 0 := by simpa using congrArg Prod.fst hx
    exact Submodule.mem_span_singleton.2 ⟨x.1, by ext <;> simp [hx2]⟩
  · refine inf_le_right.trans ?_
    rintro _ ⟨y, rfl⟩
    rw [pow_one, nodalCurveMonodromy_apply]
    exact Submodule.mem_span_singleton.2 ⟨-y.2, by ext <;> simp⟩
  · have hd : d + 1 + 1 = 2 + d := by omega
    rw [hd, pow_add nodalCurveMonodromy 2 d, nodalCurveMonodromy_sq, zero_mul,
      LinearMap.range_zero, inf_bot_eq]
    exact bot_le

/-- At `k = 0`, `M_0(N, 1) = ℚ · (1, 0)`. -/
@[simp]
theorem monodromyWeightFiltration_nodalCurveMonodromy_zero :
    nodalCurveMonodromy.monodromyWeightFiltration 1 0 = Submodule.span ℚ {(1, 0)} :=
  le_antisymm
    ((nodalCurveMonodromy.monodromyWeightFiltration_mono 1 (by omega : (0 : ℤ) ≤ 1)).trans
      monodromyWeightFiltration_one_le_span_e1)
    span_e1_le_monodromyWeightFiltration_zero

/-- At `k = 1`, `M_1(N, 1) = ℚ · (1, 0)`. -/
@[simp]
theorem monodromyWeightFiltration_nodalCurveMonodromy_one :
    nodalCurveMonodromy.monodromyWeightFiltration 1 1 = Submodule.span ℚ {(1, 0)} :=
  le_antisymm monodromyWeightFiltration_one_le_span_e1
    (span_e1_le_monodromyWeightFiltration_zero.trans
      (nodalCurveMonodromy.monodromyWeightFiltration_mono 1 (by omega : (0 : ℤ) ≤ 1)))

private def nodalCurveBigrading (τ : ℂ) (pq : ℤ × ℤ) : Submodule ℂ (ℂ × ℂ) :=
  if pq = (0, 0) then Submodule.span ℂ {(1, 0)}
  else if pq = (1, 1) then Submodule.span ℂ {(τ, 1)} else ⊥

private lemma disjoint_span_e1_span_tau (τ : ℂ) :
    Disjoint (Submodule.span ℂ ({(1, 0)} : Set (ℂ × ℂ))) (Submodule.span ℂ {(τ, 1)}) := by
  rw [Submodule.disjoint_def]; intro z hz1 hz2
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hz2
  have hb0 : b = 0 := by simpa using congrArg Prod.snd hb
  rw [← hb, hb0, zero_smul]

private lemma sup_span_e1_span_tau_eq_top (τ : ℂ) :
    Submodule.span ℂ ({(1, 0)} : Set (ℂ × ℂ)) ⊔ Submodule.span ℂ {(τ, 1)} = ⊤ := by
  rw [eq_top_iff]; intro z _
  have hz : z = (z.1 - z.2 * τ) • ((1 : ℂ), (0 : ℂ)) + z.2 • (τ, (1 : ℂ)) := by ext <;> simp
  rw [hz]
  exact add_mem
    (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))

private lemma isHodgeBigrading_nodalCurveBigrading (τ : ℂ) :
    IsHodgeBigrading isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap
      (nodalCurveMonodromy.monodromyWeightFiltration 1) (nodalCurveFiltration τ)
      (nodalCurveBigrading τ) where
  iSupIndep := by
    rw [iSupIndep_def]; intro pq
    by_cases h00 : pq = (0, 0)
    · subst h00
      refine (disjoint_span_e1_span_tau τ).mono (by simp [nodalCurveBigrading])
        (iSup₂_le fun rs hrs ↦ ?_)
      by_cases h11 : rs = (1, 1) <;> simp [nodalCurveBigrading, hrs, h11]
    · by_cases h11 : pq = (1, 1)
      · subst h11
        refine (disjoint_span_e1_span_tau τ).symm.mono (by simp [nodalCurveBigrading])
          (iSup₂_le fun rs hrs ↦ ?_)
        by_cases h0 : rs = (0, 0) <;> simp [nodalCurveBigrading, h0, hrs]
      · simp [nodalCurveBigrading, h00, h11]
  rationalToComplexSubmodule_eq_iSup k := by
    by_cases hk0 : k < 0
    · rw [monodromyWeightFiltration_nodalCurveMonodromy_of_neg hk0, rationalToComplexSubmodule_bot]
      refine (iSup₂_eq_bot.2 fun pq hpq ↦ ?_).symm
      have h00 : pq ≠ (0, 0) := by rintro rfl; dsimp only at hpq; omega
      have h11 : pq ≠ (1, 1) := by rintro rfl; dsimp only at hpq; omega
      simp [nodalCurveBigrading, h00, h11]
    · by_cases hk2 : k < 2
      · have hW : nodalCurveMonodromy.monodromyWeightFiltration 1 k =
            Submodule.span ℚ {(1, 0)} := by
          rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
        rw [hW, rationalToComplexSubmodule_span_e1]
        refine le_antisymm
          (le_iSup₂_of_le (0, 0) (by dsimp only; omega) (by simp [nodalCurveBigrading]))
          (iSup₂_le fun pq hpq ↦ ?_)
        have h11 : pq ≠ (1, 1) := by rintro rfl; dsimp only at hpq; omega
        by_cases h00 : pq = (0, 0) <;> simp [nodalCurveBigrading, h00, h11]
      · rw [monodromyWeightFiltration_nodalCurveMonodromy_of_two_le (by omega),
          rationalToComplexSubmodule_top, eq_comm, eq_top_iff, ← sup_span_e1_span_tau_eq_top τ]
        exact sup_le
          (le_iSup₂_of_le (0, 0) (by dsimp only; omega) (by simp [nodalCurveBigrading]))
          (le_iSup₂_of_le (1, 1) (by dsimp only; omega) (by simp [nodalCurveBigrading]))
  F_eq_iSup p := by
    by_cases hp0 : p ≤ 0
    · rw [nodalCurveFiltration_of_nonpos τ hp0, eq_comm, eq_top_iff,
        ← sup_span_e1_span_tau_eq_top τ]
      exact sup_le
        (le_iSup₂_of_le (0, 0) (by dsimp only; omega) (by simp [nodalCurveBigrading]))
        (le_iSup₂_of_le (1, 1) (by dsimp only; omega) (by simp [nodalCurveBigrading]))
    · by_cases hp1 : p = 1
      · subst hp1; rw [nodalCurveFiltration_one]
        refine le_antisymm
          (le_iSup₂_of_le (1, 1) (by dsimp only; omega) (by simp [nodalCurveBigrading]))
          (iSup₂_le fun pq hpq ↦ ?_)
        have h00 : pq ≠ (0, 0) := by rintro rfl; dsimp only at hpq; omega
        by_cases h11 : pq = (1, 1) <;> simp [nodalCurveBigrading, h00, h11]
      · rw [nodalCurveFiltration_of_two_le τ (by omega)]
        refine (iSup₂_eq_bot.2 fun pq hpq ↦ ?_).symm
        have h00 : pq ≠ (0, 0) := by rintro rfl; dsimp only at hpq; omega
        have h11 : pq ≠ (1, 1) := by rintro rfl; dsimp only at hpq; omega
        simp [nodalCurveBigrading, h00, h11]
  map_latticeConj_le pq := by
    by_cases h00 : pq = (0, 0)
    · subst h00
      refine le_trans ?_ le_sup_left
      dsimp only [Prod.swap]; simp only [nodalCurveBigrading, ↓reduceIte]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [map_smulₛₗ, latticeConj_nodalCurveComplexMap]
      exact Submodule.mem_span_singleton.2 ⟨starRingEnd ℂ c, by ext <;> simp⟩
    · by_cases h11 : pq = (1, 1)
      · subst h11
        have htop : nodalCurveBigrading τ (Prod.swap (1, 1)) ⊔
            rationalToComplexSubmodule isBaseChange_nodalCurveRatMap
              isBaseChange_nodalCurveComplexMap
              (nodalCurveMonodromy.monodromyWeightFiltration 1 ((1 : ℤ) + 1 - 1)) = ⊤ := by
          dsimp only [Prod.swap]
          rw [show (1 : ℤ) + 1 - 1 = 1 by omega,
            monodromyWeightFiltration_nodalCurveMonodromy_one, rationalToComplexSubmodule_span_e1]
          simp only [nodalCurveBigrading, show ((1 : ℤ), (1 : ℤ)) ≠ (0, 0) by decide, ↓reduceIte]
          rw [sup_comm]; exact sup_span_e1_span_tau_eq_top τ
        rw [htop]; exact le_top
      · simp [nodalCurveBigrading, h00, h11]

private noncomputable abbrev nodalCurveMHSRaw (τ : ℂ) :
    MixedHodgeStructure isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap where
  WQ := nodalCurveMonodromy.monodromyWeightFiltration 1
  WQ_monotone := nodalCurveMonodromy.monodromyWeightFiltration_mono 1
  WQ_top := ⟨2, monodromyWeightFiltration_nodalCurveMonodromy_of_two_le le_rfl⟩
  WQ_bot := ⟨-1, monodromyWeightFiltration_nodalCurveMonodromy_neg_one⟩
  F := nodalCurveFiltration τ
  F_antitone := (isHodgeBigrading_nodalCurveBigrading τ).antitone
  F_top := ⟨0, nodalCurveFiltration_of_nonpos τ le_rfl⟩
  F_bot := ⟨2, nodalCurveFiltration_of_two_le τ le_rfl⟩
  graded_pure := (isHodgeBigrading_nodalCurveBigrading τ).exists_hodgeStructure_F_eq_gradedF
    ⟨0, nodalCurveFiltration_of_nonpos τ le_rfl⟩

/-- Limiting mixed Hodge structure `(M_•(N, 1), F_τ^•)` of the degenerating weight-one nodal
elliptic curve on `(ℤ × ℤ, ℚ × ℚ, ℂ × ℂ)` for `τ : ℂ`. -/
noncomputable def nodalCurveMHS (τ : ℂ) :
    MixedHodgeStructure isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap :=
  nodalCurveMHSRaw τ

/-- The rational weight filtration of `nodalCurveMHS τ` is the weight-`1` monodromy filtration
`nodalCurveMonodromy.monodromyWeightFiltration 1`. -/
@[simp]
theorem nodalCurveMHS_WQ (τ : ℂ) :
    (nodalCurveMHS τ).WQ = nodalCurveMonodromy.monodromyWeightFiltration 1 := by
  rw [nodalCurveMHS]

/-- The Hodge filtration of `nodalCurveMHS τ` is `nodalCurveFiltration τ`. -/
@[simp]
theorem nodalCurveMHS_F (τ : ℂ) : (nodalCurveMHS τ).F = nodalCurveFiltration τ := by
  rw [nodalCurveMHS]

/-- `N_ℂ` shifts `F_τ^p` into `F_τ^{p - 1}` for every `p : ℤ`. -/
theorem map_nodalCurveFiltration_le (τ : ℂ) (p : ℤ) :
    ((nodalCurveMHS τ).F p).map
        (rationalMapToComplex isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap
          isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap nodalCurveMonodromy) ≤
      (nodalCurveMHS τ).F (p - 1) := by
  rw [nodalCurveMHS_F]
  by_cases hp : p ≤ 1
  · rw [nodalCurveFiltration_of_nonpos τ (p := p - 1) (by omega)]; exact le_top
  · rw [nodalCurveFiltration_of_two_le τ (p := p) (by omega), Submodule.map_bot]; exact bot_le

/-! ### 4. Primitive subspace `P_2`, graded Weil value, and `IsPolarizedLimitingMHS` -/

/-- `symplecticProd` has weight symmetry `(-1)^1 = -1` on `ℚ × ℚ`. -/
theorem symplecticProd_symm_weight (x y : ℚ × ℚ) :
    LinearMap.BilinForm.symplecticProd y x =
      ((1 : ℤ).negOnePow : ℚ) * LinearMap.BilinForm.symplecticProd x y := by
  simp only [LinearMap.BilinForm.symplecticProd_apply, Int.negOnePow_one, Units.val_neg,
    Units.val_one, Int.cast_neg, Int.cast_one]; ring

/-- `symplecticProd` is nondegenerate on `ℚ × ℚ`. -/
theorem nondegenerate_symplecticProd : LinearMap.BilinForm.symplecticProd.Nondegenerate := by
  have hleft : LinearMap.BilinForm.symplecticProd.SeparatingLeft := fun u hu ↦
    Prod.ext (by simpa [LinearMap.BilinForm.symplecticProd_apply] using hu (0, 1))
      (by simpa [LinearMap.BilinForm.symplecticProd_apply] using hu (1, 0))
  refine ⟨hleft, fun v hv ↦ hleft v fun u ↦ ?_⟩
  have hu := hv u; simp only [LinearMap.BilinForm.symplecticProd_apply] at hu ⊢; linarith

/-- `nodalCurveMonodromy` is an infinitesimal isometry of `symplecticProd`. -/
theorem isInfinitesimalIsometry_nodalCurveMonodromy :
    LinearMap.BilinForm.symplecticProd.IsInfinitesimalIsometry nodalCurveMonodromy :=
  LinearMap.BilinForm.isInfinitesimalIsometry_iff.2 fun x y ↦ by
    simp only [LinearMap.BilinForm.symplecticProd_apply, nodalCurveMonodromy_apply]; ring

/-- Complexification of `symplecticProd` on `(ℤ × ℤ, ℚ × ℚ, ℂ × ℂ)` is
`(u, v) ↦ u.1 * v.2 - u.2 * v.1`. -/
@[simp]
theorem ratBilinFormToComplex_symplecticProd_apply (u v : ℂ × ℂ) :
    ratBilinFormToComplex isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap
        LinearMap.BilinForm.symplecticProd u v = u.1 * v.2 - u.2 * v.1 := by
  let B : LinearMap.BilinForm ℂ (ℂ × ℂ) :=
    LinearMap.mk₂ ℂ (fun a b ↦ a.1 * b.2 - a.2 * b.1)
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
  have hB : B = ratBilinFormToComplex isBaseChange_nodalCurveRatMap
      isBaseChange_nodalCurveComplexMap LinearMap.BilinForm.symplecticProd :=
    ratBilinFormToComplex_unique isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap
      LinearMap.BilinForm.symplecticProd B fun x y ↦ by
        simp [B, LinearMap.BilinForm.symplecticProd_apply]
  exact (LinearMap.congr_fun (LinearMap.congr_fun hB u) v).symm

/-- Standard graded generator `ē₂` of `Gr^{M(N, 1)}_2 (ℚ × ℚ)`, defined as the coset of
`e₂ = (0, 1) ∈ M_2(N, 1)`. -/
def nodalCurveGradedGen :
    LinearMap.filtrationGraded (nodalCurveMonodromy.monodromyWeightFiltration 1)
      ((1 : ℤ) + (1 : ℕ)) :=
  Submodule.Quotient.mk ⟨(0, 1), by
    rw [monodromyWeightFiltration_nodalCurveMonodromy_of_two_le (by omega)]
    exact Submodule.mem_top⟩

/-- Definitional presentation of `nodalCurveGradedGen` as the coset of `(0, 1)` in
`Gr^{M(N, 1)}_2 (ℚ × ℚ)`. -/
theorem nodalCurveGradedGen_def :
    nodalCurveGradedGen =
      Submodule.Quotient.mk ⟨(0, 1), by
        rw [monodromyWeightFiltration_nodalCurveMonodromy_of_two_le (by omega)]
        exact Submodule.mem_top⟩ := by
  rw [nodalCurveGradedGen]

/-- The graded coset `nodalCurveGradedGen` of `(0, 1)` in `Gr^{M(N, 1)}_2 (ℚ × ℚ)` is nonzero. -/
theorem nodalCurveGradedGen_ne_zero : nodalCurveGradedGen ≠ 0 := fun h0 ↦ by
  rw [nodalCurveGradedGen_def, Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf,
    Submodule.mem_comap, Submodule.subtype_apply, show (1 : ℤ) + (1 : ℕ) - 1 = 1 by omega,
    monodromyWeightFiltration_nodalCurveMonodromy_one] at h0
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 h0
  have h1 : (0 : ℚ) = 1 := by simpa using congrArg Prod.snd hq
  norm_num at h1

private lemma eq_smul_nodalCurveGradedGen
    (u : LinearMap.filtrationGraded (nodalCurveMonodromy.monodromyWeightFiltration 1)
      ((1 : ℤ) + (1 : ℕ))) :
    ∃ q : ℚ, u = q • nodalCurveGradedGen := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  refine ⟨x.1.2, ?_⟩
  rw [nodalCurveGradedGen_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
    Submodule.coe_sub, SetLike.val_smul]
  rw [show (1 : ℤ) + (1 : ℕ) - 1 = 1 by omega, monodromyWeightFiltration_nodalCurveMonodromy_one]
  exact Submodule.mem_span_singleton.2 ⟨x.1.1, by ext <;> simp⟩

/-- `Gr^{M(N, 1)}_2 (ℚ × ℚ)` is spanned over `ℚ` by `nodalCurveGradedGen`. -/
theorem span_nodalCurveGradedGen : Submodule.span ℚ {nodalCurveGradedGen} = ⊤ := by
  rw [eq_top_iff]; intro u _
  obtain ⟨q, rfl⟩ := eq_smul_nodalCurveGradedGen u
  exact Submodule.smul_mem _ q (Submodule.mem_span_singleton_self _)

/-- At `r = 1` (weight `1 + 1 = 2`), the primitive subspace `P_2(N, M(N, 1))` is the entire graded
piece `Gr^{M(N, 1)}_2 (ℚ × ℚ)`. -/
@[simp]
theorem primitiveGradedPos_nodalCurveMonodromy_one :
    nodalCurveMonodromy.primitiveGradedPos
        (nodalCurveMonodromy.monodromyWeightFiltration 1)
        (nodalCurveMonodromy.map_monodromyWeightFiltration_le 1) 1 1 = ⊤ := by
  rw [eq_top_iff]; intro u _
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  rw [Module.End.mk_mem_primitiveGradedPos_iff, show 1 + 1 = 2 from rfl,
    nodalCurveMonodromy_sq, LinearMap.zero_apply]
  exact zero_mem _

/-- `P_2(N, M(N, 1))` is spanned by the coset `nodalCurveGradedGen` of `e₂ = (0, 1)`. -/
theorem primitiveGradedPos_nodalCurveMonodromy_one_eq_span :
    nodalCurveMonodromy.primitiveGradedPos
        (nodalCurveMonodromy.monodromyWeightFiltration 1)
        (nodalCurveMonodromy.map_monodromyWeightFiltration_le 1) 1 1 =
      Submodule.span ℚ {nodalCurveGradedGen} := by
  rw [primitiveGradedPos_nodalCurveMonodromy_one, span_nodalCurveGradedGen]

/-- For every `r : ℕ` with `r ≠ 1`, the primitive subspace `P_{1 + r}(N, M(N, 1))` vanishes. -/
theorem primitiveGradedPos_nodalCurveMonodromy_of_ne_one {r : ℕ} (hr : r ≠ 1) :
    nodalCurveMonodromy.primitiveGradedPos
        (nodalCurveMonodromy.monodromyWeightFiltration 1)
        (nodalCurveMonodromy.map_monodromyWeightFiltration_le 1) 1 r = ⊥ := by
  rw [eq_bot_iff]; intro u _
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf,
    Submodule.mem_comap, Submodule.subtype_apply]
  rcases eq_or_ne r 0 with rfl | hr0
  · have hx : x.1 ∈ nodalCurveMonodromy.monodromyWeightFiltration 1 1 := by simpa using x.2
    rw [show (1 : ℤ) + (0 : ℕ) - 1 = 0 by omega, monodromyWeightFiltration_nodalCurveMonodromy_zero]
    rwa [monodromyWeightFiltration_nodalCurveMonodromy_one] at hx
  · rw [monodromyWeightFiltration_nodalCurveMonodromy_of_two_le (by omega)]
    exact Submodule.mem_top

/-- Integer-indexed primitive subspace at weight `2`: `P_2(N, M(N, 1)) = ⊤`. -/
@[simp]
theorem primitiveGraded_nodalCurveMonodromy_two :
    nodalCurveMonodromy.primitiveGraded
        (nodalCurveMonodromy.monodromyWeightFiltration 1)
        (nodalCurveMonodromy.map_monodromyWeightFiltration_le 1) 1 2 = ⊤ := by
  simpa using (nodalCurveMonodromy.primitiveGraded_add_nat
    (nodalCurveMonodromy.monodromyWeightFiltration 1)
    (nodalCurveMonodromy.map_monodromyWeightFiltration_le 1) 1 1).trans
    primitiveGradedPos_nodalCurveMonodromy_one

/-- For every `r : ℤ` with `r ≠ 1`, `P_{1 + r}(N, M(N, 1)) = ⊥`. -/
theorem primitiveGraded_nodalCurveMonodromy_add_of_ne_one {r : ℤ} (hr : r ≠ 1) :
    nodalCurveMonodromy.primitiveGraded
        (nodalCurveMonodromy.monodromyWeightFiltration 1)
        (nodalCurveMonodromy.map_monodromyWeightFiltration_le 1) 1 (1 + r) = ⊥ := by
  by_cases hneg : r < 0
  · exact Module.End.primitiveGraded_of_lt (by omega)
  · have hr_nat : r = (r.toNat : ℤ) := by omega
    rw [hr_nat, Module.End.primitiveGraded_add_nat]
    exact primitiveGradedPos_nodalCurveMonodromy_of_ne_one (by omega)

/-- On `Gr^{M(N, 1)}_2 (ℚ × ℚ)`, the monodromy-twisted graded Weil form satisfies
`Q_1(ē₂, ē₂) = Q((0, 1), N(0, 1)) = 1`. -/
theorem gradedWeilForm_nodalCurveGradedGen :
    LinearMap.BilinForm.symplecticProd.gradedWeilForm nodalCurveMonodromy
        (nodalCurveMonodromy.monodromyWeightFiltration 1)
        (nodalCurveMonodromy.map_monodromyWeightFiltration_le 1)
        (isInfinitesimalIsometry_nodalCurveMonodromy.isWeightOrthogonal_monodromyWeightFiltration 1)
        1 nodalCurveGradedGen nodalCurveGradedGen = 1 := by
  rw [nodalCurveGradedGen_def, LinearMap.BilinForm.gradedWeilForm_mk_mk, pow_one,
    nodalCurveMonodromy_e2, LinearMap.BilinForm.symplecticProd_apply]; norm_num

private lemma tensor_eq_tmul_nodalCurveGradedGen
    (t : ℂ ⊗[ℚ] weightGradedRat (nodalCurveMonodromy.monodromyWeightFiltration 1)
      ((1 : ℤ) + (1 : ℕ))) :
    ∃ z : ℂ, t = z ⊗ₜ[ℚ] nodalCurveGradedGen := by
  induction t using TensorProduct.inductionOn with
  | tmul z u =>
      obtain ⟨q, rfl⟩ := eq_smul_nodalCurveGradedGen u
      refine ⟨z * (q : ℂ), ?_⟩
      rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ q, TensorProduct.smul_tmul']
      simp [mul_comm]
  | add t₁ t₂ h₁ h₂ =>
      obtain ⟨z₁, rfl⟩ := h₁; obtain ⟨z₂, rfl⟩ := h₂
      exact ⟨z₁ + z₂, (TensorProduct.add_tmul z₁ z₂ nodalCurveGradedGen).symm⟩

private lemma gradedHodgeStructure_F_eq_bot_of_two_le (τ : ℂ)
    (mhs : MixedHodgeStructure isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap)
    (hF : mhs.F = nodalCurveFiltration τ) (k : ℤ) {p : ℤ} (hp : 2 ≤ p) :
    (mhs.gradedHodgeStructure k).F p = ⊥ := by
  rw [MixedHodgeStructure.gradedHodgeStructure_F]
  exact gradedF_of_eq_bot isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap
    mhs.WQ mhs.WQ_monotone mhs.F (by rw [hF, nodalCurveFiltration_of_two_le τ hp])

/-- **Degenerating weight-one nodal elliptic curve witness (part (a))**: for every `τ : ℂ`,
`(nodalCurveMHS τ, symplecticProd, nodalCurveMonodromy)` is a polarized limiting mixed Hodge
structure of weight `1` on `(ℤ × ℤ, ℚ × ℚ, ℂ × ℂ)`. -/
theorem isPolarizedLimitingMHS_nodalCurve (τ : ℂ) :
    IsPolarizedLimitingMHS isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap 1
      (nodalCurveMHS τ) LinearMap.BilinForm.symplecticProd nodalCurveMonodromy := by
  have hF_shift := map_nodalCurveFiltration_le τ
  rw [nodalCurveMHS] at hF_shift ⊢
  refine
    { isNilpotent_N := isNilpotent_nodalCurveMonodromy
      WQ_eq := rfl
      map_F_le := hF_shift
      symm_weight := symplecticProd_symm_weight
      nondegenerate := nondegenerate_symplecticProd
      infinitesimal_isometry := isInfinitesimalIsometry_nodalCurveMonodromy
      orthogonal_F := fun p x hx y hy ↦ ?_
      primitive_ratPolarization := fun r ↦ ?_ }
  · dsimp only at hx hy
    by_cases hp0 : p ≤ 0
    · rw [nodalCurveFiltration_of_two_le τ (by omega), Submodule.mem_bot] at hy
      rw [hy, map_zero]
    · by_cases hp1 : p = 1
      · subst hp1
        rw [nodalCurveFiltration_one] at hx
        rw [show (1 : ℤ) + 1 - 1 = 1 by omega, nodalCurveFiltration_one] at hy
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
        rw [ratBilinFormToComplex_symplecticProd_apply]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      · rw [nodalCurveFiltration_of_two_le τ (by omega), Submodule.mem_bot] at hx
        rw [hx, map_zero, LinearMap.zero_apply]
  · dsimp only
    let hW_N := nodalCurveMonodromy.map_monodromyWeightFiltration_le 1
    let hOrth :=
      isInfinitesimalIsometry_nodalCurveMonodromy.isWeightOrthogonal_monodromyWeightFiltration 1
    let P := (nodalCurveMHSRaw τ).primitiveRationalSubstructure nodalCurveMonodromy hW_N
      hF_shift 1 r
    change IsRatPolarization
      (isBaseChange_integralSubmoduleToRational (isBaseChange_ratId _) P.WQ)
      (isBaseChange_integralSubmoduleToComplex (isBaseChange_ratId _)
        (isBaseChange_ratTensorMap ℂ _) P.WQ)
      P.hodgeStructure
      ((LinearMap.BilinForm.symplecticProd.gradedWeilForm nodalCurveMonodromy
        (nodalCurveMonodromy.monodromyWeightFiltration 1) hW_N hOrth r).restrict P.WQ)
    rcases eq_or_ne r 1 with rfl | hr
    · refine ⟨fun x y ↦ ?_, ?_, fun p x hx y hy ↦ ?_, fun p x hx hx0 ↦ ?_⟩
      · simpa only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] using
          LinearMap.BilinForm.symplecticProd.gradedWeilForm_symm_weight nodalCurveMonodromy
            (nodalCurveMonodromy.monodromyWeightFiltration 1) hW_N hOrth symplecticProd_symm_weight
            isInfinitesimalIsometry_nodalCurveMonodromy 1 x.1 y.1
      · rw [show P.WQ = nodalCurveMonodromy.primitiveGradedPos
            (nodalCurveMonodromy.monodromyWeightFiltration 1) hW_N 1 1 from
          MixedHodgeStructure.primitiveRationalSubstructure_WQ (nodalCurveMHSRaw τ)
            nodalCurveMonodromy hW_N hF_shift 1 1]
        exact LinearMap.BilinForm.symplecticProd
          |>.nondegenerate_restrict_primitiveGradedPos_monodromy_of_symm_weight
            isNilpotent_nodalCurveMonodromy nondegenerate_symplecticProd
            symplecticProd_symm_weight isInfinitesimalIsometry_nodalCurveMonodromy 1
      · by_cases hp : 2 ≤ p
        · rw [RationalHodgeSubstructure.hodgeStructure_F,
            gradedHodgeStructure_F_eq_bot_of_two_le τ (nodalCurveMHSRaw τ) rfl _ hp,
            Submodule.comap_bot, LinearMap.ker_eq_bot.2 (Submodule.injective_subtype _),
            Submodule.mem_bot] at hx
          rw [hx, LinearMap.map_zero₂]
        · rw [RationalHodgeSubstructure.hodgeStructure_F,
            gradedHodgeStructure_F_eq_bot_of_two_le τ (nodalCurveMHSRaw τ) rfl _
              (by omega : 2 ≤ 1 + (1 : ℕ) + 1 - p),
            Submodule.comap_bot, LinearMap.ker_eq_bot.2 (Submodule.injective_subtype _),
            Submodule.mem_bot] at hy
          rw [hy, map_zero]
      · rw [RationalHodgeSubstructure.hodgeStructure_piece, Submodule.mem_comap,
          HodgeStructureOn.piece_def, Submodule.mem_inf] at hx
        have hp_lt_two : p < 2 := by
          by_contra hge
          have hbot := gradedHodgeStructure_F_eq_bot_of_two_le τ (nodalCurveMHSRaw τ) rfl
            (1 + (1 : ℕ)) (not_lt.1 hge)
          rw [hbot, Submodule.mem_bot] at hx; exact hx0 (Subtype.ext hx.1)
        have hp_gt_zero : 0 < p := by
          by_contra hle
          have hbot := gradedHodgeStructure_F_eq_bot_of_two_le τ (nodalCurveMHSRaw τ) rfl
            (1 + (1 : ℕ)) (by omega : 2 ≤ 1 + (1 : ℕ) - p)
          have hconj_bot : ((nodalCurveMHSRaw τ).gradedHodgeStructure (1 + (1 : ℕ))).conjF
              (1 + (1 : ℕ) - p) = ⊥ := by
            rw [HodgeStructureOn.conjF_def, hbot, Submodule.map_bot]
          rw [hconj_bot, Submodule.mem_bot] at hx; exact hx0 (Subtype.ext hx.2)
        obtain rfl : p = 1 := by omega
        rw [show (2 : ℤ) * 1 - (1 + (1 : ℕ)) = 0 by omega, zpow_zero, one_mul,
          ratBilinFormToComplex_restrict]
        simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
          coe_latticeConj_integralSubmoduleToComplex]
        obtain ⟨z, hz⟩ := tensor_eq_tmul_nodalCurveGradedGen x.1
        have hz0 : z ≠ 0 := fun h0 ↦ hx0 (Subtype.ext (by
          rw [hz, h0, TensorProduct.zero_tmul, ZeroMemClass.coe_zero]))
        rw [hz, latticeConj_ratTensorMap_tmul, ratBilinFormToComplex_ratTensorMap_tmul,
          gradedWeilForm_nodalCurveGradedGen, Rat.cast_one, mul_one]
        simpa [Complex.mul_conj] using Complex.normSq_pos.mpr hz0
    · have hPWQ : P.WQ = ⊥ :=
        (MixedHodgeStructure.primitiveRationalSubstructure_WQ (nodalCurveMHSRaw τ)
          nodalCurveMonodromy hW_N hF_shift 1 r).trans
          (primitiveGradedPos_nodalCurveMonodromy_of_ne_one hr)
      have hPWC : rationalToComplexSubmodule (isBaseChange_ratId _)
          (isBaseChange_ratTensorMap ℂ _) P.WQ = ⊥ := by rw [hPWQ, rationalToComplexSubmodule_bot]
      have hsubQ : ∀ u : P.WQ, u = 0 := fun u ↦ Subtype.ext ((Submodule.mem_bot ℚ).1 (hPWQ ▸ u.2))
      have hsubC : ∀ u : rationalToComplexSubmodule (isBaseChange_ratId _)
          (isBaseChange_ratTensorMap ℂ _) P.WQ, u = 0 :=
        fun u ↦ Subtype.ext ((Submodule.mem_bot ℂ).1 (hPWC ▸ u.2))
      refine ⟨fun x y ↦ ?_, ⟨fun x _ ↦ hsubQ x, fun y _ ↦ hsubQ y⟩,
        fun _ x _ _ _ ↦ ?_, fun _ x _ hx0 ↦ absurd (hsubC x) hx0⟩
      · rw [hsubQ x, hsubQ y, LinearMap.map_zero₂, mul_zero]
      · rw [hsubC x, LinearMap.map_zero₂]

/-- Bundled polarized limiting mixed Hodge structure of weight `1` of the degenerating nodal
elliptic curve for `τ : ℂ`. -/
noncomputable def nodalCurvePolarizedLimitingMHS (τ : ℂ) :
    PolarizedLimitingMHS isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap 1 where
  mhs := nodalCurveMHS τ
  Q := LinearMap.BilinForm.symplecticProd
  N := nodalCurveMonodromy
  isPolarizedLimitingMHS := isPolarizedLimitingMHS_nodalCurve τ

/-- The underlying mixed Hodge structure of `nodalCurvePolarizedLimitingMHS τ` is
`nodalCurveMHS τ`. -/
@[simp]
theorem nodalCurvePolarizedLimitingMHS_mhs (τ : ℂ) :
    (nodalCurvePolarizedLimitingMHS τ).mhs = nodalCurveMHS τ := by
  rw [nodalCurvePolarizedLimitingMHS]

/-- The polarizing form of `nodalCurvePolarizedLimitingMHS τ` is `symplecticProd`. -/
@[simp]
theorem nodalCurvePolarizedLimitingMHS_Q (τ : ℂ) :
    (nodalCurvePolarizedLimitingMHS τ).Q = LinearMap.BilinForm.symplecticProd := by
  rw [nodalCurvePolarizedLimitingMHS]

/-- The monodromy operator of `nodalCurvePolarizedLimitingMHS τ` is `nodalCurveMonodromy`. -/
@[simp]
theorem nodalCurvePolarizedLimitingMHS_N (τ : ℂ) :
    (nodalCurvePolarizedLimitingMHS τ).N = nodalCurveMonodromy := by
  rw [nodalCurvePolarizedLimitingMHS]

/-! ### 5. Deligne bigrading `I_τ^{p,q}`, monodromy shift, and `ℝ`-split vs non-`ℝ`-split -/

private lemma span_e1_le_deligneSplitting_zero_zero (τ : ℂ) :
    Submodule.span ℂ {(1, 0)} ≤ (nodalCurveMHS τ).deligneSplitting 0 0 := by
  rw [Submodule.span_singleton_le_iff_mem]
  refine (nodalCurveMHS τ).F_inf_conjF_inf_WC_le_deligneSplitting 0 0 ⟨⟨?_, ?_⟩, ?_⟩
  · rw [nodalCurveMHS_F, nodalCurveFiltration_of_nonpos τ le_rfl]; exact Submodule.mem_top
  · rw [SetLike.mem_coe, MixedHodgeStructure.mem_conjF_iff, nodalCurveMHS_F,
      nodalCurveFiltration_of_nonpos τ le_rfl]
    exact Submodule.mem_top
  · rw [MixedHodgeStructure.WC_def, nodalCurveMHS_WQ, add_zero,
      monodromyWeightFiltration_nodalCurveMonodromy_zero, rationalToComplexSubmodule_span_e1]
    exact Submodule.mem_span_singleton_self _

private lemma span_tau_le_deligneSplitting_one_one (τ : ℂ) :
    Submodule.span ℂ {(τ, 1)} ≤ (nodalCurveMHS τ).deligneSplitting 1 1 := by
  rw [Submodule.span_singleton_le_iff_mem, MixedHodgeStructure.mem_deligneSplitting_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [nodalCurveMHS_F, nodalCurveFiltration_one]; exact Submodule.mem_span_singleton_self _
  · rw [MixedHodgeStructure.WC_def, nodalCurveMHS_WQ,
      monodromyWeightFiltration_nodalCurveMonodromy_of_two_le (by omega),
      rationalToComplexSubmodule_top]
    exact Submodule.mem_top
  · have hdecomp : (τ, (1 : ℂ)) = (starRingEnd ℂ τ, 1) + (τ - starRingEnd ℂ τ) • (1, 0) := by
      ext <;> simp
    rw [hdecomp]
    refine add_mem (Submodule.mem_sup_left ⟨?_, ?_⟩)
      (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (0 : ℕ) ⟨?_, ?_⟩))
    · rw [SetLike.mem_coe, MixedHodgeStructure.mem_conjF_iff, latticeConj_nodalCurveComplexMap,
        Complex.conj_conj, map_one, nodalCurveMHS_F, nodalCurveFiltration_one]
      exact Submodule.mem_span_singleton_self _
    · rw [MixedHodgeStructure.WC_def, nodalCurveMHS_WQ,
        monodromyWeightFiltration_nodalCurveMonodromy_of_two_le (by omega),
        rationalToComplexSubmodule_top]
      exact Submodule.mem_top
    · rw [SetLike.mem_coe, MixedHodgeStructure.mem_conjF_iff, nodalCurveMHS_F,
        nodalCurveFiltration_of_nonpos τ (by omega)]
      exact Submodule.mem_top
    · rw [MixedHodgeStructure.WC_def, nodalCurveMHS_WQ,
        show (1 : ℤ) + 1 - ((0 : ℕ) : ℤ) - 2 = 0 by omega,
        monodromyWeightFiltration_nodalCurveMonodromy_zero, rationalToComplexSubmodule_span_e1]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

private lemma eq_of_le_of_sup_eq_top_of_disjoint {A B C : Submodule ℂ (ℂ × ℂ)}
    (hAB : A ≤ B) (hAC : A ⊔ C = ⊤) (hBC : Disjoint B C) : B = A := by
  refine le_antisymm (fun x hxB ↦ ?_) hAB
  have hxtop : x ∈ A ⊔ C := hAC.symm ▸ Submodule.mem_top
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hxtop
  have hc0 : c = 0 := Submodule.disjoint_def.1 hBC c
    (by simpa only [add_sub_cancel_left] using sub_mem hxB (hAB ha)) hc
  simpa only [hc0, add_zero] using ha

/-- Deligne's bigrading `I_τ^{p,q}` of `nodalCurveMHS τ` vanishes outside `{(0, 0), (1, 1)}`. -/
theorem deligneSplitting_nodalCurveMHS_eq_bot (τ : ℂ) {p q : ℤ} (h00 : (p, q) ≠ (0, 0))
    (h11 : (p, q) ≠ (1, 1)) : (nodalCurveMHS τ).deligneSplitting p q = ⊥ := by
  have hind := (iSupIndep_def.1 (nodalCurveMHS τ).iSupIndep_deligneSplittingFamily) (p, q)
  have htop : (⨆ (rs : ℤ × ℤ) (_ : rs ≠ (p, q)), (nodalCurveMHS τ).deligneSplittingFamily rs) =
      ⊤ := by
    rw [eq_top_iff, ← sup_span_e1_span_tau_eq_top τ]
    exact sup_le
      ((span_e1_le_deligneSplitting_zero_zero τ).trans
        (le_iSup₂_of_le (0, 0) h00.symm (by rw [MixedHodgeStructure.deligneSplittingFamily_apply])))
      ((span_tau_le_deligneSplitting_one_one τ).trans
        (le_iSup₂_of_le (1, 1) h11.symm (by rw [MixedHodgeStructure.deligneSplittingFamily_apply])))
  rw [MixedHodgeStructure.deligneSplittingFamily_apply, htop, disjoint_top] at hind
  exact hind

/-- At `(0, 0)`, Deligne's bigrading satisfies `I_τ^{0,0} = ℂ · (1, 0)`. -/
@[simp]
theorem deligneSplitting_nodalCurveMHS_zero_zero (τ : ℂ) :
    (nodalCurveMHS τ).deligneSplitting 0 0 = Submodule.span ℂ {(1, 0)} := by
  have hind := (iSupIndep_def.1 (nodalCurveMHS τ).iSupIndep_deligneSplittingFamily) (0, 0)
  rw [MixedHodgeStructure.deligneSplittingFamily_apply] at hind
  have hle : Submodule.span ℂ ({(τ, 1)} : Set (ℂ × ℂ)) ≤
      ⨆ (rs : ℤ × ℤ) (_ : rs ≠ (0, 0)), (nodalCurveMHS τ).deligneSplittingFamily rs :=
    (span_tau_le_deligneSplitting_one_one τ).trans
      (le_iSup₂_of_le (1, 1) (by decide) (by rw [MixedHodgeStructure.deligneSplittingFamily_apply]))
  exact eq_of_le_of_sup_eq_top_of_disjoint (span_e1_le_deligneSplitting_zero_zero τ)
    (sup_span_e1_span_tau_eq_top τ) (hind.mono_right hle)

/-- At `(1, 1)`, Deligne's bigrading satisfies `I_τ^{1,1} = ℂ · (τ, 1)`. -/
@[simp]
theorem deligneSplitting_nodalCurveMHS_one_one (τ : ℂ) :
    (nodalCurveMHS τ).deligneSplitting 1 1 = Submodule.span ℂ {(τ, 1)} := by
  have hind := (iSupIndep_def.1 (nodalCurveMHS τ).iSupIndep_deligneSplittingFamily) (1, 1)
  rw [MixedHodgeStructure.deligneSplittingFamily_apply] at hind
  have hle : Submodule.span ℂ ({(1, 0)} : Set (ℂ × ℂ)) ≤
      ⨆ (rs : ℤ × ℤ) (_ : rs ≠ (1, 1)), (nodalCurveMHS τ).deligneSplittingFamily rs :=
    (span_e1_le_deligneSplitting_zero_zero τ).trans
      (le_iSup₂_of_le (0, 0) (by decide) (by rw [MixedHodgeStructure.deligneSplittingFamily_apply]))
  exact eq_of_le_of_sup_eq_top_of_disjoint (span_tau_le_deligneSplitting_one_one τ)
    (by rw [sup_comm]; exact sup_span_e1_span_tau_eq_top τ) (hind.mono_right hle)

/-- Monodromy carries `I_τ^{1,1}` surjectively onto `I_τ^{0,0}`: `N_ℂ(I_τ^{1,1}) = I_τ^{0,0}`. -/
theorem map_deligneSplitting_nodalCurveMHS_one_one (τ : ℂ) :
    ((nodalCurveMHS τ).deligneSplitting 1 1).map
        (rationalMapToComplex isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap
          isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap nodalCurveMonodromy) =
      (nodalCurveMHS τ).deligneSplitting 0 0 := by
  rw [deligneSplitting_nodalCurveMHS_one_one, deligneSplitting_nodalCurveMHS_zero_zero,
    Submodule.map_span, Set.image_singleton, rationalMapToComplex_nodalCurveMonodromy_apply]
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) <;>
    exact Submodule.mem_span_singleton.2 ⟨-1, by ext <;> simp⟩

/-- Lattice conjugation maps `I_τ^{1,1} = ℂ · (τ, 1)` to `ℂ · (conj τ, 1)`. -/
theorem map_latticeConj_deligneSplitting_nodalCurveMHS_one_one (τ : ℂ) :
    ((nodalCurveMHS τ).deligneSplitting 1 1).map (latticeConj isBaseChange_nodalCurveComplexMap) =
      Submodule.span ℂ {(starRingEnd ℂ τ, 1)} := by
  rw [deligneSplitting_nodalCurveMHS_one_one]
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [map_smulₛₗ, latticeConj_nodalCurveComplexMap]
    exact Submodule.mem_span_singleton.2 ⟨starRingEnd ℂ c, by ext <;> simp⟩
  · exact ⟨(τ, 1), Submodule.mem_span_singleton_self _, by simp⟩

/-- At `τ = 0`, the limiting mixed Hodge structure `nodalCurveMHS 0` is `ℝ`-split on `I_0^{1,1}`:
`conj(I_0^{1,1}) = I_0^{1,1}`. -/
theorem map_latticeConj_deligneSplitting_nodalCurveMHS_zero :
    ((nodalCurveMHS 0).deligneSplitting 1 1).map (latticeConj isBaseChange_nodalCurveComplexMap) =
      (nodalCurveMHS 0).deligneSplitting 1 1 := by
  rw [map_latticeConj_deligneSplitting_nodalCurveMHS_one_one,
    deligneSplitting_nodalCurveMHS_one_one, map_zero]

/-- At `τ = 0`, `nodalCurveMHS 0` is `ℝ`-split in every bidegree `(p, q)`. -/
theorem map_latticeConj_deligneSplitting_nodalCurveMHS_zero_all (p q : ℤ) :
    ((nodalCurveMHS 0).deligneSplitting p q).map (latticeConj isBaseChange_nodalCurveComplexMap) =
      (nodalCurveMHS 0).deligneSplitting q p := by
  by_cases h00 : (p, q) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h00
    rw [deligneSplitting_nodalCurveMHS_zero_zero, ← rationalToComplexSubmodule_span_e1,
      rationalToComplexSubmodule_conj]
  · by_cases h11 : (p, q) = (1, 1)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h11
      exact map_latticeConj_deligneSplitting_nodalCurveMHS_zero
    · have hswap00 : (q, p) ≠ (0, 0) := fun h ↦ h00 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      have hswap11 : (q, p) ≠ (1, 1) := fun h ↦ h11 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      rw [deligneSplitting_nodalCurveMHS_eq_bot 0 h00 h11,
        deligneSplitting_nodalCurveMHS_eq_bot 0 hswap00 hswap11, Submodule.map_bot]

/-- At `τ = i`, `nodalCurveMHS Complex.I` is a non-`ℝ`-split mixed extension:
`conj(I_i^{1,1}) ≠ I_i^{1,1}`. -/
theorem map_latticeConj_deligneSplitting_nodalCurveMHS_I_ne :
    ((nodalCurveMHS Complex.I).deligneSplitting 1 1).map
        (latticeConj isBaseChange_nodalCurveComplexMap) ≠
      (nodalCurveMHS Complex.I).deligneSplitting 1 1 := by
  intro heq
  rw [map_latticeConj_deligneSplitting_nodalCurveMHS_one_one,
    deligneSplitting_nodalCurveMHS_one_one, Complex.conj_I] at heq
  have hmem : (-Complex.I, (1 : ℂ)) ∈ Submodule.span ℂ {(Complex.I, (1 : ℂ))} := by
    rw [← heq]; exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have hc1 : c = 1 := by simpa using congrArg Prod.snd hc
  have hI : Complex.I = -Complex.I := by simpa [hc1] using congrArg Prod.fst hc
  have him := congrArg Complex.im hI; norm_num at him

/-! ### 6. Negative `[Nontrivial]` non-tautology witness `-symplecticProd` -/

/-- Negative `[Nontrivial]` non-tautology witness: negating the symplectic pairing destroys
Hodge–Riemann positivity on `P_2`, so `-symplecticProd` is not a polarization of
`(nodalCurveMHS τ, nodalCurveMonodromy)` for any `τ : ℂ`. -/
theorem not_isPolarizedLimitingMHS_nodalCurve_neg (τ : ℂ) :
    ¬ IsPolarizedLimitingMHS isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap 1
      (nodalCurveMHS τ) (-LinearMap.BilinForm.symplecticProd) nodalCurveMonodromy := by
  rw [nodalCurveMHS]; intro h
  have hWQ_rfl : h.WQ_eq = rfl := rfl
  have hpol := h.primitive_ratPolarization 1
  rw [hWQ_rfl] at hpol; dsimp only at hpol
  let hW_N := nodalCurveMonodromy.map_monodromyWeightFiltration_le 1
  let hOrth := h.infinitesimal_isometry.isWeightOrthogonal_monodromyWeightFiltration 1
  let P := (nodalCurveMHSRaw τ).primitiveRationalSubstructure nodalCurveMonodromy hW_N
    h.map_F_le 1 1
  change IsRatPolarization
    (isBaseChange_integralSubmoduleToRational (isBaseChange_ratId _) P.WQ)
    (isBaseChange_integralSubmoduleToComplex (isBaseChange_ratId _)
      (isBaseChange_ratTensorMap ℂ _) P.WQ)
    P.hodgeStructure
    (((-LinearMap.BilinForm.symplecticProd).gradedWeilForm nodalCurveMonodromy
      (nodalCurveMonodromy.monodromyWeightFiltration 1) hW_N hOrth 1).restrict P.WQ) at hpol
  have hPWQ : P.WQ = ⊤ :=
    (MixedHodgeStructure.primitiveRationalSubstructure_WQ (nodalCurveMHSRaw τ)
      nodalCurveMonodromy hW_N h.map_F_le 1 1).trans primitiveGradedPos_nodalCurveMonodromy_one
  have hPWC : rationalToComplexSubmodule (isBaseChange_ratId _)
      (isBaseChange_ratTensorMap ℂ _) P.WQ = ⊤ := by rw [hPWQ, rationalToComplexSubmodule_top]
  let t₀ : ℂ ⊗[ℚ] weightGradedRat (nodalCurveMonodromy.monodromyWeightFiltration 1)
      ((1 : ℤ) + (1 : ℕ)) := (1 : ℂ) ⊗ₜ[ℚ] nodalCurveGradedGen
  let x₀ : rationalToComplexSubmodule (isBaseChange_ratId _)
      (isBaseChange_ratTensorMap ℂ _) P.WQ := ⟨t₀, hPWC ▸ Submodule.mem_top⟩
  have htop2 : nodalCurveMonodromy.monodromyWeightFiltration 1 ((1 : ℤ) + (1 : ℕ)) = ⊤ :=
    monodromyWeightFiltration_nodalCurveMonodromy_of_two_le (by omega)
  have hge_t₀ :
      gradedComplexEquiv isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap
          (nodalCurveMonodromy.monodromyWeightFiltration 1)
          (nodalCurveMonodromy.monodromyWeightFiltration_mono 1) ((1 : ℤ) + (1 : ℕ)) t₀ =
        Submodule.Quotient.mk ⟨((0 : ℂ), (1 : ℂ)), by
          dsimp only; rw [htop2, rationalToComplexSubmodule_top]; exact Submodule.mem_top⟩ := by
    dsimp only [t₀]; rw [nodalCurveGradedGen_def, gradedComplexEquiv_tmul_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have ht0 : t₀ = 0 := congrArg Subtype.val h0
    have hq0 := congrArg (gradedComplexEquiv isBaseChange_nodalCurveRatMap
      isBaseChange_nodalCurveComplexMap (nodalCurveMonodromy.monodromyWeightFiltration 1)
      (nodalCurveMonodromy.monodromyWeightFiltration_mono 1) ((1 : ℤ) + (1 : ℕ))) ht0
    rw [hge_t₀, map_zero, Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf,
      Submodule.mem_comap, Submodule.subtype_apply, show (1 : ℤ) + (1 : ℕ) - 1 = 1 by omega] at hq0
    dsimp only at hq0
    rw [monodromyWeightFiltration_nodalCurveMonodromy_one,
      rationalToComplexSubmodule_span_e1] at hq0
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hq0
    have h1 : (0 : ℂ) = 1 := by simpa using congrArg Prod.snd hc
    norm_num at h1
  have ht₀_F : t₀ ∈ ((nodalCurveMHSRaw τ).gradedHodgeStructure ((1 : ℤ) + (1 : ℕ))).F 1 := by
    rw [MixedHodgeStructure.gradedHodgeStructure_F, mem_gradedF_iff]
    refine ⟨⟨(τ, 1), by
      dsimp only; rw [htop2, rationalToComplexSubmodule_top]; exact Submodule.mem_top⟩, ?_, ?_⟩
    · dsimp only; rw [nodalCurveFiltration_one]; exact Submodule.mem_span_singleton_self _
    · rw [hge_t₀, Submodule.Quotient.eq, Submodule.submoduleOf, Submodule.mem_comap,
        Submodule.subtype_apply, Submodule.coe_sub, show (1 : ℤ) + (1 : ℕ) - 1 = 1 by omega]
      dsimp only
      rw [monodromyWeightFiltration_nodalCurveMonodromy_one, rationalToComplexSubmodule_span_e1]
      exact Submodule.mem_span_singleton.2 ⟨τ, by ext <;> simp⟩
  have hx₀_piece : x₀ ∈ P.hodgeStructure.piece 1 := by
    rw [RationalHodgeSubstructure.hodgeStructure_piece, Submodule.mem_comap,
      HodgeStructureOn.piece_def, Submodule.mem_inf]
    refine ⟨ht₀_F, ?_⟩
    rw [HodgeStructureOn.mem_conjF_iff, latticeConjugation_toEquiv_apply]
    dsimp only [x₀, t₀, Submodule.subtype_apply]
    rw [latticeConj_ratTensorMap_tmul, map_one]
    exact ((nodalCurveMHSRaw τ).gradedHodgeStructure ((1 : ℤ) + (1 : ℕ))).F_antitone
      (by omega) ht₀_F
  have hpos := hpol.positive 1 x₀ hx₀_piece hx₀_ne
  rw [show (2 : ℤ) * 1 - (1 + (1 : ℕ)) = 0 by omega, zpow_zero, one_mul,
    ratBilinFormToComplex_restrict] at hpos
  simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
    coe_latticeConj_integralSubmoduleToComplex, x₀, t₀] at hpos
  rw [latticeConj_ratTensorMap_tmul, map_one, ratBilinFormToComplex_ratTensorMap_tmul,
    one_mul, one_mul] at hpos
  have hval : ((-LinearMap.BilinForm.symplecticProd).gradedWeilForm nodalCurveMonodromy
      (nodalCurveMonodromy.monodromyWeightFiltration 1) hW_N hOrth 1
      nodalCurveGradedGen nodalCurveGradedGen : ℂ) = -1 := by
    rw [nodalCurveGradedGen_def, LinearMap.BilinForm.gradedWeilForm_mk_mk, pow_one,
      nodalCurveMonodromy_e2, LinearMap.neg_apply, LinearMap.neg_apply,
      LinearMap.BilinForm.symplecticProd_apply]
    norm_num
  rw [hval] at hpos
  have hpos_re := (Complex.pos_iff.1 hpos).1
  norm_num at hpos_re

end TauCeti.Hodge
