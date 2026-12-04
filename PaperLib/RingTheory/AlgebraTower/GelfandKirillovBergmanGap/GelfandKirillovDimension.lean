module

public import PaperLib.RingTheory.FilteredAlgebra.GelfandKirillov
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.FiniteType

import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gelfand–Kirillov Dimension of Algebras and Modules

Extends `Algebra.gkDim` and `Algebra.subspacePowGrowth` from
`PaperLib.RingTheory.FilteredAlgebra.GelfandKirillov` with zero/unit/subsingleton guards,
opposite-algebra invariance, generating-subspace independence, finite-module algebra extension
invariance, and develops `moduleGkDim` for left `A`-modules over a `k`-algebra `A` (including
exact-sequence and split-exact theorems and concrete `ℚ`-algebra/`ℚ`-module separation witnesses),
using standard Lean axioms.

## Main declarations

- **Canonical `Algebra.gkDim` extensions**: `subspacePowGrowth_bot`, `subspacePowGrowth_one`,
  `gkDim_of_subsingleton`, `gkDim_op`.
- **Module GK dimension**: `moduleSubspaceGrowth`, `moduleSubspaceGrowth_def`,
  `moduleSubspaceGrowth_nonneg`, `moduleSubspaceGrowth_bot_right`, `moduleSubspaceGrowth_bot_left`,
  `moduleGkDim`, `moduleGkDim_def`, `moduleGkDim_le_iff`, `moduleSubspaceGrowth_le_moduleGkDim`,
  `moduleGkDim_nonneg`, `moduleGkDim_eq_zero_of_finite`, `moduleGkDim_of_subsingleton`,
  `moduleGkDim_self_eq_gkDim`.
- **Generating subspaces & finite extensions**: `gkDimension_independentOf_generatingSubspace`,
  `subspacePowGrowth_eq_of_generatingSubspaces`, `exists_generatingSubspace_gkDim_eq`,
  `gkDimension_exactSequence_finiteModule_eq`, `gkDimension_exactSequence_finiteRightModule_eq`,
  `gkDim_eq_of_surjective_finiteKer`.
- **Module exact sequences & witnesses**: `moduleGkDim_le_of_injective`, `moduleGkDim_congr`,
  `moduleGkDim_le_of_surjective`, `moduleGkDim_max_le_of_exact`,
  `moduleGkDim_eq_max_of_splitExact`, `moduleGkDim_eq_of_exact_finiteLeft`,
  `moduleGkDim_eq_of_exact_finiteRight`, `gkDim_separation_witness`.
-/

public section

namespace RingTheory.GKRegevGoldie

open scoped Polynomial

/-! ### Private `EReal` `limsup`, logarithm, and submodule helpers -/

section Helpers

private lemma log_natCast_le_log_of_le {a b : ℕ} (hab : a ≤ b) :
    Real.log (a : ℝ) ≤ Real.log (b : ℝ) := by
  by_cases ha : a = 0
  · subst ha; rw [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg b
  · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)) (Nat.cast_le.mpr hab)

private lemma tendsto_const_div_log_atTop (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ c / Real.log (n : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma limsup_log_div_nonneg (f : ℕ → ℕ) : 0 ≤ Filter.limsup
    (fun n : ℕ ↦ ((Real.log (f n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal)) Filter.atTop :=
  Filter.le_limsup_of_frequently_le (Filter.Eventually.of_forall fun n ↦ EReal.coe_nonneg.mpr
    (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))).frequently
    (by isBoundedDefault)

private lemma natCast_le_rpow_of_log_div_le {u n : ℕ} {r : ℝ} (hn : 1 < n)
    (h : Real.log (u : ℝ) / Real.log (n : ℝ) ≤ r) : (u : ℝ) ≤ (n : ℝ) ^ r := by
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn; have hn_pos := zero_lt_one.trans hn1
  by_cases hu0 : u = 0
  · rw [hu0, Nat.cast_zero]; exact (Real.rpow_pos_of_pos hn_pos _).le
  · have h1 := (div_le_iff₀ (Real.log_pos hn1)).mp h; rw [← Real.log_rpow hn_pos] at h1
    exact (Real.log_le_log_iff (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu0))
      (Real.rpow_pos_of_pos hn_pos _)).mp h1

private lemma log_div_le_of_le_const_mul_rpow {u n : ℕ} {K r : ℝ} (hK : 1 ≤ K) (hr : 0 ≤ r)
    (hn : 1 < n) (h : (u : ℝ) ≤ K * (n : ℝ) ^ r) :
    Real.log (u : ℝ) / Real.log (n : ℝ) ≤ r + Real.log K / Real.log (n : ℝ) := by
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
  have hn_pos := zero_lt_one.trans hn1; have hlog_pos := Real.log_pos hn1
  by_cases hu0 : u = 0
  · rw [hu0, Nat.cast_zero, Real.log_zero, zero_div]
    exact add_nonneg hr (div_nonneg (Real.log_nonneg hK) hlog_pos.le)
  · have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu0)) h
    rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hn_pos r).ne', Real.log_rpow hn_pos]
      at hlog
    rw [add_comm r, ← mul_div_cancel_right₀ r hlog_pos.ne', ← add_div]
    exact div_le_div_of_nonneg_right hlog hlog_pos.le

private lemma limsup_log_div_le_of_rpow {a : ℕ → ℕ} {L : EReal} (hL0 : 0 ≤ L)
    (h : ∀ r : ℝ, 0 ≤ r → L < (r : EReal) →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n : ℕ in Filter.atTop, (a n : ℝ) ≤ K * (n : ℝ) ^ r) :
    Filter.limsup (fun n : ℕ ↦ ((Real.log (a n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal))
      Filter.atTop ≤ L := by
  cases hL : L with
  | top => exact le_top
  | bot => exact absurd (hL ▸ hL0) (not_le_of_gt EReal.bot_lt_zero)
  | coe r₀ =>
    have hr₀ : 0 ≤ r₀ := EReal.coe_nonneg.mp (hL ▸ hL0); refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨s, hsr, hs_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have hε : 0 < s - r₀ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hsr)
    obtain ⟨K, hK1, hev⟩ := h (r₀ + (s - r₀) / 2) (by linarith)
      (by rw [hL]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
    have hdivK := (tendsto_const_div_log_atTop (Real.log K)).eventually (Iio_mem_nhds (half_pos hε))
    refine not_le_of_gt hs_lt <| Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev, hdivK, Filter.eventually_ge_atTop 2] with n han hKn hn2
    exact EReal.coe_le_coe <| by
      linarith [log_div_le_of_le_const_mul_rpow hK1 (by linarith) (by omega) han]

private lemma eventually_log_div_lt {b : ℕ → ℕ} {r : ℝ}
    (hlt : Filter.limsup (fun n : ℕ ↦ ((Real.log (b n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal))
      Filter.atTop < (r : EReal)) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (b n : ℝ) / Real.log (n : ℝ) ≤ r :=
  (Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)).mono
    fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le

private lemma limsup_log_div_le_of_le {a b : ℕ → ℕ} (h : ∀ᶠ n in Filter.atTop, a n ≤ b n) :
    Filter.limsup (fun n : ℕ ↦ ((Real.log (a n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal))
        Filter.atTop ≤ Filter.limsup (fun n : ℕ ↦
      ((Real.log (b n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal)) Filter.atTop :=
  Filter.limsup_le_limsup (h.mono fun n hn ↦ EReal.coe_le_coe (div_le_div_of_nonneg_right
    (log_natCast_le_log_of_le hn) (Real.log_natCast_nonneg n)))
    (by isBoundedDefault) (by isBoundedDefault)

private lemma limsup_log_div_le_of_le_mul_add {a b : ℕ → ℕ} {C D : ℝ} (hC : 1 ≤ C) (hD : 0 ≤ D)
    (hle : ∀ n : ℕ, 1 ≤ n → (a n : ℝ) ≤ C * (b n : ℝ) + D) :
    Filter.limsup (fun n : ℕ ↦ ((Real.log (a n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal))
        Filter.atTop ≤ Filter.limsup (fun n : ℕ ↦
      ((Real.log (b n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal)) Filter.atTop := by
  refine limsup_log_div_le_of_rpow (limsup_log_div_nonneg b) fun r hr hrL ↦ ⟨C + D, by linarith, ?_⟩
  filter_upwards [eventually_log_div_lt hrL, Filter.eventually_ge_atTop 2] with n hbn hn2
  have hb := natCast_le_rpow_of_log_div_le (by omega) hbn
  have hrp := Real.one_le_rpow (Nat.one_le_cast.mpr (by omega : 1 ≤ n)) hr
  nlinarith [hle n (by omega)]

private lemma limsup_log_div_le_of_le_mul_subseq {a b : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hle : ∀ n : ℕ, a n ≤ b (m * n)) :
    Filter.limsup (fun n : ℕ ↦ ((Real.log (a n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal))
        Filter.atTop ≤ Filter.limsup (fun n : ℕ ↦
      ((Real.log (b n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal)) Filter.atTop := by
  refine limsup_log_div_le_of_rpow (limsup_log_div_nonneg b) fun r hr hrL ↦
    ⟨max 1 ((m : ℝ) ^ r), le_max_left 1 _, ?_⟩
  have hmul : Filter.Tendsto (fun n : ℕ ↦ m * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ le_trans hn (Nat.le_mul_of_pos_left n hm)⟩
  filter_upwards [hmul.eventually (eventually_log_div_lt hrL), Filter.eventually_ge_atTop 2]
    with n hbn hn2
  have hmn2 : 2 ≤ m * n := le_trans hn2 (Nat.le_mul_of_pos_left n hm)
  have hb := natCast_le_rpow_of_log_div_le (by omega) hbn
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)] at hb
  exact (Nat.cast_le.mpr (hle n)).trans (hb.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _)
    (Real.rpow_nonneg (Nat.cast_nonneg n) r)))

private lemma limsup_log_max_le (u v : ℕ → ℕ) :
    Filter.limsup (fun n : ℕ ↦ ((Real.log ((max (u n) (v n) : ℕ) : ℝ) / Real.log (n : ℝ) : ℝ) :
        EReal)) Filter.atTop ≤
      max (Filter.limsup (fun n : ℕ ↦ ((Real.log (u n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal))
          Filter.atTop)
        (Filter.limsup (fun n : ℕ ↦ ((Real.log (v n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal))
          Filter.atTop) := by
  refine limsup_log_div_le_of_rpow (le_trans (limsup_log_div_nonneg u) (le_max_left _ _))
    fun r _ hrL ↦ ⟨1, le_rfl, ?_⟩
  filter_upwards [eventually_log_div_lt (lt_of_le_of_lt (le_max_left _ _) hrL),
    eventually_log_div_lt (lt_of_le_of_lt (le_max_right _ _) hrL), Filter.eventually_ge_atTop 2]
    with n hnU hnV hn2
  rw [one_mul, Nat.cast_max]; exact max_le (natCast_le_rpow_of_log_div_le (by omega) hnU)
    (natCast_le_rpow_of_log_div_le (by omega) hnV)

private lemma finite_one (k A : Type*) [Field k] [Ring A] [Algebra k A] :
    Module.Finite k ↑(1 : Submodule k A) := by
  rw [Submodule.one_eq_span]; exact Module.Finite.span_of_finite k (Set.finite_singleton (1 : A))

private lemma finite_map {k M N : Type*} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] {W : Submodule k M} (hW : Module.Finite k W) (f : M →ₗ[k] N) :
    Module.Finite k ↑(W.map f) :=
  Module.Finite.of_fg ((Module.Finite.iff_fg.mp hW).map f)

private lemma pow_le_pow_of_one_mem {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {V : Submodule k A} (h1 : (1 : A) ∈ V) {m n : ℕ} (hmn : m ≤ n) : V ^ m ≤ V ^ n :=
  pow_le_pow_right' (Submodule.one_le.mpr h1) hmn

private lemma finrank_sup_le {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (s t : Submodule k M) [Module.Finite k s] [Module.Finite k t] :
    Module.finrank k ↑(s ⊔ t) ≤ Module.finrank k s + Module.finrank k t := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq s t; omega

private lemma finrank_ker_comp_subtype_le {k S Q N : Type*} [Field k] [AddCommGroup S] [Module k S]
    [AddCommGroup Q] [Module k Q] [AddCommGroup N] [Module k N] [Module.Finite k N]
    {P : Submodule k S} {g : S →ₗ[k] Q} {f : N →ₗ[k] S}
    (hf : Function.Injective f) (hfg : LinearMap.range f = LinearMap.ker g) :
    Module.finrank k (LinearMap.ker (g.comp P.subtype)) ≤ Module.finrank k N := by
  let e_f := LinearEquiv.ofInjective f hf
  let incl : LinearMap.ker (g.comp P.subtype) →ₗ[k] N := e_f.symm.toLinearMap.comp
    ((P.subtype.comp (LinearMap.ker (g.comp P.subtype)).subtype).codRestrict
      (LinearMap.range f) fun x ↦ by have hx : x.1.1 ∈ LinearMap.ker g := x.2; rwa [← hfg] at hx)
  exact LinearMap.finrank_le_finrank_of_injective (f := incl) fun x y hxy ↦ Subtype.ext (Subtype.ext
    ((congrArg Subtype.val (e_f.apply_symm_apply _)).symm.trans ((congrArg Subtype.val
      (congrArg e_f hxy)).trans (congrArg Subtype.val (e_f.apply_symm_apply _)))))

private lemma split_proj_decomp {R N M Q : Type*} [Ring R] [AddCommGroup N] [Module R N]
    [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q] (f : N →ₗ[R] M) (g : M →ₗ[R] Q)
    (hf : Function.Injective f) (hfg : LinearMap.range f = LinearMap.ker g)
    (s : Q →ₗ[R] M) (hs : g.comp s = LinearMap.id) :
    ∃ πN : M →ₗ[R] N, ∀ m : M, f (πN m) + s (g m) = m := by
  let p : M →ₗ[R] M := LinearMap.id - s.comp g
  have hp : ∀ m, p m ∈ LinearMap.range f := fun m ↦ by
    have hgs : g (s (g m)) = g m := DFunLike.congr_fun hs (g m)
    rw [hfg, LinearMap.mem_ker]; simp [p, hgs]
  let e_f := LinearEquiv.ofInjective f hf
  refine ⟨e_f.symm.toLinearMap.comp (p.codRestrict _ hp), fun m ↦ ?_⟩
  have h1 : f (e_f.symm ⟨p m, hp m⟩) = p m := congrArg Subtype.val (e_f.apply_symm_apply _)
  change f (e_f.symm ⟨p m, hp m⟩) + s (g m) = m; rw [h1]; simp [p]

end Helpers

/-! ### Extensions to the canonical `Algebra.gkDim` API -/

section CanonicalGKDimExtensions

/-- The growth exponent of the zero subspace `⊥ ≤ A` is `0`. -/
theorem subspacePowGrowth_bot (k : Type*) {A : Type*} [Field k] [Ring A] [Algebra k A] :
    Algebra.subspacePowGrowth k (⊥ : Submodule k A) = 0 := by
  rw [Algebra.subspacePowGrowth_def]
  have hev : (fun n : ℕ ↦ ((Real.log (Module.finrank k ↑((⊥ : Submodule k A) ^ n)) /
      Real.log (n : ℝ) : ℝ) : EReal)) =ᶠ[Filter.atTop] fun _ ↦ (0 : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Submodule.bot_pow (by omega), finrank_bot, Nat.cast_zero, Real.log_zero,
      zero_div, EReal.coe_zero]
  rw [Filter.limsup_congr hev, Filter.limsup_const]

/-- The growth exponent of the unit subspace `1 ≤ A` is `0`. -/
theorem subspacePowGrowth_one (k : Type*) {A : Type*} [Field k] [Ring A] [Algebra k A] :
    Algebra.subspacePowGrowth k (1 : Submodule k A) = 0 := by
  refine le_antisymm ?_ (Algebra.subspacePowGrowth_nonneg k (1 : Submodule k A))
  rw [Algebra.subspacePowGrowth_def]
  refine limsup_log_div_le_of_rpow le_rfl fun r hr _ ↦ ⟨1, le_rfl, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [one_pow, one_mul, Submodule.one_eq_span]
  have hle : (Module.finrank k ↑(Submodule.span k {(1 : A)}) : ℝ) ≤ 1 := by
    by_cases h10 : (1 : A) = 0
    · have hbot : Submodule.span k {(1 : A)} = ⊥ := Submodule.span_eq_bot.mpr (by simp [h10])
      rw [hbot, finrank_bot, Nat.cast_zero]; exact zero_le_one
    · rw [finrank_span_singleton h10, Nat.cast_one]
  exact hle.trans (Real.one_le_rpow (Nat.one_le_cast.mpr hn) hr)

/-- Every subsingleton $k$-algebra has Gelfand–Kirillov dimension `0`. -/
theorem gkDim_of_subsingleton (k A : Type*) [Field k] [Ring A] [Algebra k A]
    [Subsingleton A] : Algebra.gkDim k A = 0 :=
  Algebra.gkDim_eq_zero_of_finite k A

private lemma map_opLinearEquiv_pow {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (V : Submodule k A) (n : ℕ) :
    V.map (MulOpposite.opLinearEquiv k : A ≃ₗ[k] Aᵐᵒᵖ).toLinearMap ^ n =
      (V ^ n).map (MulOpposite.opLinearEquiv k : A ≃ₗ[k] Aᵐᵒᵖ).toLinearMap := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]; ext x; simp only [Submodule.mem_map, Submodule.mem_one,
      LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv]
    exact ⟨fun ⟨r, h⟩ ↦ ⟨algebraMap k A r, ⟨r, rfl⟩, h⟩, fun ⟨_, ⟨r, rfl⟩, h⟩ ↦ ⟨r, h⟩⟩
  | succ n ih =>
    rw [pow_succ', pow_succ, ih]; refine le_antisymm ?_ ?_
    · rw [Submodule.mul_le]; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨b * a, Submodule.mul_mem_mul hb ha, rfl⟩
    · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]; intro b hb a ha
      simp only [Submodule.mem_comap, LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv,
        MulOpposite.op_mul]
      exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem ha) (Submodule.mem_map_of_mem hb)

private lemma subspacePowGrowth_op {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (V : Submodule k A) :
    Algebra.subspacePowGrowth k (V.map (MulOpposite.opLinearEquiv k : A ≃ₗ[k] Aᵐᵒᵖ).toLinearMap) =
      Algebra.subspacePowGrowth k V := by
  let e : A ≃ₗ[k] Aᵐᵒᵖ := MulOpposite.opLinearEquiv k
  rw [Algebra.subspacePowGrowth_def, Algebra.subspacePowGrowth_def]; congr 1; ext n
  rw [map_opLinearEquiv_pow V n,
    (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq]

/-- Passing to the opposite algebra `Aᵐᵒᵖ` preserves Gelfand–Kirillov dimension. -/
theorem gkDim_op (k A : Type*) [Field k] [Ring A] [Algebra k A] :
    Algebra.gkDim k Aᵐᵒᵖ = Algebra.gkDim k A := by
  let e : A ≃ₗ[k] Aᵐᵒᵖ := MulOpposite.opLinearEquiv k
  refine le_antisymm (Algebra.gkDim_le_iff.mpr fun W hW h1W ↦ ?_)
    (Algebra.gkDim_le_iff.mpr fun V hV h1V ↦ ?_)
  · let V : Submodule k A := W.map e.symm.toLinearMap
    have hVW : V.map e.toLinearMap = W := by ext x; simp [V, e]
    rw [← hVW, subspacePowGrowth_op V]
    exact Algebra.subspacePowGrowth_le_gkDim (finite_map hW e.symm.toLinearMap) ⟨(1 : Aᵐᵒᵖ), h1W,
      rfl⟩
  · rw [← subspacePowGrowth_op V]
    exact Algebra.subspacePowGrowth_le_gkDim (finite_map hV e.toLinearMap) ⟨(1 : A), h1V, rfl⟩

end CanonicalGKDimExtensions

/-! ### Module Gelfand–Kirillov dimension API -/

section ModuleGKDim

private def actionSubmodule (k : Type*) {A M : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (U : Submodule k A) (W : Submodule k M) : Submodule k M :=
  Submodule.map₂ (Algebra.lsmul k k M).toLinearMap U W

private lemma finite_actionSubmodule {k A M : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    {U : Submodule k A} {W : Submodule k M} (hU : Module.Finite k U)
    (hW : Module.Finite k W) : Module.Finite k ↑(actionSubmodule k U W) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hU; obtain ⟨t, ht⟩ := Module.Finite.iff_fg.mp hW
  refine Module.Finite.of_fg ⟨(s ×ˢ t).image fun p ↦ p.1 • p.2, ?_⟩
  rw [Finset.coe_image, Finset.coe_product, Set.image_prod]
  change Submodule.span k
    (Set.image2 (fun u w ↦ (Algebra.lsmul k k M).toLinearMap u w) (s : Set A) (t : Set M)) = _
  rw [← Submodule.map₂_span_span, hs, ht]; rfl

private lemma actionSubmodule_one_left {k A M : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (W : Submodule k M) : actionSubmodule k (1 : Submodule k A) W = W := by
  refine le_antisymm (Submodule.map₂_le.mpr ?_) fun w hw ↦ ?_
  · rintro _ ⟨r, rfl⟩ m hm; simpa [Algebra.algebraMap_eq_smul_one] using W.smul_mem r hm
  · have hmem : (1 : A) • w ∈ actionSubmodule k (1 : Submodule k A) W :=
      Submodule.apply_mem_map₂ (Algebra.lsmul k k M).toLinearMap (Submodule.one_le.mp le_rfl) hw
    rwa [one_smul] at hmem

private lemma actionSubmodule_mul_left {k A M : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (U V : Submodule k A) (W : Submodule k M) :
    actionSubmodule k (U * V) W = actionSubmodule k U (actionSubmodule k V W) := by
  refine le_antisymm ?_ ?_
  · rw [actionSubmodule, Submodule.map₂_le]; intro uv huv w hw
    refine Submodule.mul_induction_on huv (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
    · change (a * b) • w ∈ _; rw [mul_smul]
      exact Submodule.apply_mem_map₂ (Algebra.lsmul k k M).toLinearMap ha
        (Submodule.apply_mem_map₂ (Algebra.lsmul k k M).toLinearMap hb hw)
    · simpa [add_smul] using Submodule.add_mem _ hx hy
  · rw [actionSubmodule, Submodule.map₂_le]; intro u hu y hy
    rw [actionSubmodule, Submodule.map₂_eq_span_image2] at hy
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v, hv, w, hw, rfl⟩ := h; change u • (v • w) ∈ _; rw [← mul_smul]
      exact Submodule.apply_mem_map₂ (Algebra.lsmul k k M).toLinearMap
        (Submodule.mul_mem_mul hu hv) hw
    | zero => simp
    | add _ _ _ _ hx hy => simpa [smul_add] using Submodule.add_mem _ hx hy
    | smul c z _ hx =>
      change u • (c • z) ∈ _
      rw [← algebraMap_smul A c z, ← mul_smul, ← Algebra.commutes, mul_smul, algebraMap_smul]
      exact Submodule.smul_mem _ c hx

private lemma actionSubmodule_self_one {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (U : Submodule k A) : actionSubmodule k U (1 : Submodule k A) = U := by
  refine le_antisymm (Submodule.map₂_le.mpr ?_) fun u hu ↦ ?_
  · rintro u hu _ ⟨r, rfl⟩
    simpa [Algebra.algebraMap_eq_smul_one, mul_smul_comm] using U.smul_mem r hu
  · simpa [actionSubmodule] using
      Submodule.apply_mem_map₂ (Algebra.lsmul k k A).toLinearMap hu (Submodule.one_le.mp le_rfl)

/-- Growth exponent of a $k$-subspace $V \le A$ acting on a $k$-subspace $W \le M$. -/
@[expose] noncomputable def moduleSubspaceGrowth (k : Type*) {A M : Type*} [Field k] [Ring A]
    [Algebra k A] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (V : Submodule k A) (W : Submodule k M) : EReal :=
  Filter.limsup (fun n : ℕ ↦ ((Real.log
      (Module.finrank k ↑(Submodule.map₂ (Algebra.lsmul k k M).toLinearMap (V ^ n) W)) /
    Real.log (n : ℝ) : ℝ) : EReal)) Filter.atTop

/-- Definitional unfolding of `moduleSubspaceGrowth`. -/
theorem moduleSubspaceGrowth_def (k : Type*) {A M : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (V : Submodule k A) (W : Submodule k M) :
    moduleSubspaceGrowth k V W = Filter.limsup (fun n : ℕ ↦ ((Real.log
          (Module.finrank k ↑(Submodule.map₂ (Algebra.lsmul k k M).toLinearMap (V ^ n) W)) /
        Real.log (n : ℝ) : ℝ) : EReal)) Filter.atTop := rfl

/-- The module subspace growth exponent `moduleSubspaceGrowth k V W` is always nonnegative. -/
theorem moduleSubspaceGrowth_nonneg (k : Type*) {A M : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (V : Submodule k A) (W : Submodule k M) : 0 ≤ moduleSubspaceGrowth k V W :=
  limsup_log_div_nonneg fun n ↦
    Module.finrank k ↑(Submodule.map₂ (Algebra.lsmul k k M).toLinearMap (V ^ n) W)

/-- Acting on the zero submodule `⊥ ≤ M` yields module subspace growth `0`. -/
@[simp]
theorem moduleSubspaceGrowth_bot_right (k : Type*) {A M : Type*} [Field k] [Ring A]
    [Algebra k A] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (V : Submodule k A) : moduleSubspaceGrowth k V (⊥ : Submodule k M) = 0 := by
  have hfin : ∀ n : ℕ, Module.finrank k
      ↑(Submodule.map₂ (Algebra.lsmul k k M).toLinearMap (V ^ n) (⊥ : Submodule k M)) = 0 :=
    fun n ↦ by rw [Submodule.map₂_bot_right, finrank_bot]
  rw [moduleSubspaceGrowth_def]
  simp only [hfin, Nat.cast_zero, Real.log_zero, zero_div, EReal.coe_zero, Filter.limsup_const]

/-- Acting by the zero subspace `⊥ ≤ A` yields module subspace growth `0`. -/
@[simp]
theorem moduleSubspaceGrowth_bot_left (k : Type*) {A M : Type*} [Field k] [Ring A]
    [Algebra k A] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (W : Submodule k M) : moduleSubspaceGrowth k (⊥ : Submodule k A) W = 0 := by
  rw [moduleSubspaceGrowth_def]
  have hev : (fun n : ℕ ↦ ((Real.log (Module.finrank k
      ↑(Submodule.map₂ (Algebra.lsmul k k M).toLinearMap ((⊥ : Submodule k A) ^ n) W)) /
      Real.log (n : ℝ) : ℝ) : EReal)) =ᶠ[Filter.atTop] fun _ ↦ (0 : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Submodule.bot_pow (by omega), Submodule.map₂_bot_left, finrank_bot,
      Nat.cast_zero, Real.log_zero, zero_div, EReal.coe_zero]
  rw [Filter.limsup_congr hev, Filter.limsup_const]

/-- Gelfand–Kirillov dimension of an $A$-module `M` over a $k$-algebra `A`. -/
@[expose] noncomputable def moduleGkDim (k A M : Type*) [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] : EReal :=
  ⨆ (V : Submodule k A) (_ : Module.Finite k V) (_ : (1 : A) ∈ V)
    (W : Submodule k M) (_ : Module.Finite k W), moduleSubspaceGrowth k V W

/-- Definitional unfolding of `moduleGkDim`. -/
theorem moduleGkDim_def (k A M : Type*) [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] :
    moduleGkDim k A M = ⨆ (V : Submodule k A) (_ : Module.Finite k V) (_ : (1 : A) ∈ V)
      (W : Submodule k M) (_ : Module.Finite k W), moduleSubspaceGrowth k V W := rfl

/-- Characterization of upper bounds on `moduleGkDim k A M`. -/
theorem moduleGkDim_le_iff {k A M : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] {c : EReal} :
    moduleGkDim k A M ≤ c ↔ ∀ (V : Submodule k A), Module.Finite k V → (1 : A) ∈ V →
      ∀ (W : Submodule k M), Module.Finite k W → moduleSubspaceGrowth k V W ≤ c := by
  rw [moduleGkDim_def]; simp only [iSup_le_iff]

/-- Any finite-dimensional `(V, W)` with `1 ∈ V` has growth at most `moduleGkDim k A M`. -/
theorem moduleSubspaceGrowth_le_moduleGkDim {k A M : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    {V : Submodule k A} (hV : Module.Finite k V) (h1 : (1 : A) ∈ V)
    {W : Submodule k M} (hW : Module.Finite k W) :
    moduleSubspaceGrowth k V W ≤ moduleGkDim k A M := by
  rw [moduleGkDim_def]; exact le_iSup₂_of_le V hV (le_iSup_of_le h1 (le_iSup₂_of_le W hW le_rfl))

/-- The module Gelfand–Kirillov dimension `moduleGkDim k A M` is always nonnegative. -/
theorem moduleGkDim_nonneg (k A M : Type*) [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] : 0 ≤ moduleGkDim k A M :=
  (moduleSubspaceGrowth_nonneg k (1 : Submodule k A) ⊥).trans
    (moduleSubspaceGrowth_le_moduleGkDim (finite_one k A) (Submodule.one_le.mp le_rfl)
      inferInstance)

/-- Any `k`-finite-dimensional $A$-module `M` has module Gelfand–Kirillov dimension `0`. -/
theorem moduleGkDim_eq_zero_of_finite (k A M : Type*) [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [Module.Finite k M] : moduleGkDim k A M = 0 := by
  refine le_antisymm ?_ (moduleGkDim_nonneg k A M)
  refine moduleGkDim_le_iff.mpr fun V _ _ W _ ↦ ?_; rw [moduleSubspaceGrowth_def]
  refine limsup_log_div_le_of_rpow le_rfl fun r hr _ ↦ ⟨max 1 (Module.finrank k M), le_max_left 1 _,
    ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (Nat.cast_le.mpr (Submodule.finrank_le _)).trans ((le_max_right 1 _).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (Nat.one_le_cast.mpr hn) hr)))

/-- Every subsingleton $A$-module has module Gelfand–Kirillov dimension `0`. -/
@[simp]
theorem moduleGkDim_of_subsingleton (k A M : Type*) [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [Subsingleton M] : moduleGkDim k A M = 0 :=
  moduleGkDim_eq_zero_of_finite k A M

/-- Viewing `A` as a left module over itself gives `moduleGkDim k A A = Algebra.gkDim k A`. -/
theorem moduleGkDim_self_eq_gkDim (k A : Type*) [Field k] [Ring A] [Algebra k A] :
    moduleGkDim k A A = Algebra.gkDim k A := by
  refine le_antisymm ?_ ?_
  · refine moduleGkDim_le_iff.mpr fun V hV h1V W hW ↦ ?_
    let U : Submodule k A := V ⊔ W
    have hU_fin : Module.Finite k U := Module.Finite.of_fg
      (Submodule.FG.sup (Module.Finite.iff_fg.mp hV) (Module.Finite.iff_fg.mp hW))
    have h1U : (1 : A) ∈ U := Submodule.mem_sup_left h1V
    have hU2_fin := Algebra.finite_pow hU_fin 2
    have h1U2 : (1 : A) ∈ U ^ 2 := by simpa only [one_pow] using Submodule.pow_mem_pow U h1U 2
    refine (show moduleSubspaceGrowth k V W ≤ Algebra.subspacePowGrowth k (U ^ 2) from by
      rw [moduleSubspaceGrowth_def, Algebra.subspacePowGrowth_def]
      refine limsup_log_div_le_of_le ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hinc : actionSubmodule k (V ^ n) W ≤ (U ^ 2) ^ n := by
        rw [actionSubmodule, Submodule.map₂_le, ← pow_mul]
        intro x hx y hy
        have hxy : x * y ∈ U ^ (n + 1) := by
          rw [pow_succ]
          exact Submodule.mul_mem_mul (pow_le_pow_left' (le_sup_left : V ≤ U) n hx)
            (Submodule.mem_sup_right hy)
        exact pow_le_pow_of_one_mem h1U (by omega) hxy
      have hU2n_fin := Algebra.finite_pow hU2_fin n
      exact Submodule.finrank_mono hinc).trans (Algebra.subspacePowGrowth_le_gkDim hU2_fin h1U2)
  · refine Algebra.gkDim_le_iff.mpr fun V hV h1V ↦ ?_
    have hfin : ∀ n : ℕ, Module.finrank k ↑(V ^ n) = Module.finrank k
        ↑(Submodule.map₂ (Algebra.lsmul k k A).toLinearMap (V ^ n) (1 : Submodule k A)) :=
      fun n ↦ congrArg (fun S : Submodule k A ↦ Module.finrank k S)
        (actionSubmodule_self_one (V ^ n)).symm
    rw [show Algebra.subspacePowGrowth k V = moduleSubspaceGrowth k V (1 : Submodule k A) by
      rw [Algebra.subspacePowGrowth_def, moduleSubspaceGrowth_def]; congr 1; ext n; rw [hfin n]]
    exact moduleSubspaceGrowth_le_moduleGkDim hV h1V (finite_one k A)

end ModuleGKDim

/-! ### Independence of generating subspace -/

section GeneratingSubspace

/-- **Generating-subspace independence**: if `V ≤ A` is finite-dimensional, contains `1`, and
generates `A` as a $k$-algebra, then `Algebra.gkDim k A = Algebra.subspacePowGrowth k V`. -/
theorem gkDimension_independentOf_generatingSubspace {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {V : Submodule k A} (hV : Module.Finite k V) (h1 : (1 : A) ∈ V)
    (hgen : Algebra.adjoin k (V : Set A) = ⊤) :
    Algebra.gkDim k A = Algebra.subspacePowGrowth k V := by
  classical
  refine le_antisymm ?_ (Algebra.subspacePowGrowth_le_gkDim hV h1)
  have hexh : ∀ a : A, ∃ n : ℕ, a ∈ V ^ n := fun a ↦ by
    have ha : a ∈ Algebra.adjoin k (V : Set A) := hgen ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact ⟨1, by simpa using hx⟩
    | algebraMap r => exact ⟨0, by rw [pow_zero, Submodule.mem_one]; exact ⟨r, rfl⟩⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨m, hm⟩ := ihx; obtain ⟨n, hn⟩ := ihy
      exact ⟨max m n, Submodule.add_mem _ (pow_le_pow_of_one_mem h1 (le_max_left m n) hm)
        (pow_le_pow_of_one_mem h1 (le_max_right m n) hn)⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨m, hm⟩ := ihx; obtain ⟨n, hn⟩ := ihy
      exact ⟨m + n, by rw [pow_add]; exact Submodule.mul_mem_mul hm hn⟩
  refine Algebra.gkDim_le_iff.mpr fun W hW _ ↦ ?_
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hW; choose idx hidx using hexh
  let m : ℕ := max 1 (s.sup idx)
  have hWm : W ≤ V ^ m := by
    rw [← hs, Submodule.span_le]
    exact fun a ha ↦ pow_le_pow_of_one_mem h1 ((Finset.le_sup ha).trans (le_max_right 1 _)) (hidx a)
  rw [Algebra.subspacePowGrowth_def, Algebra.subspacePowGrowth_def]
  refine limsup_log_div_le_of_le_mul_subseq (m := m) (le_max_left 1 _) fun n ↦ ?_
  have hVmn_fin := Algebra.finite_pow hV (m * n)
  exact Submodule.finrank_mono ((pow_le_pow_left' hWm n).trans (by rw [pow_mul]))

/-- Any two finite-dimensional unital generating subspaces of `A` have equal
`Algebra.subspacePowGrowth`. -/
theorem subspacePowGrowth_eq_of_generatingSubspaces {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {V W : Submodule k A} (hV : Module.Finite k V) (h1V : (1 : A) ∈ V)
    (hgenV : Algebra.adjoin k (V : Set A) = ⊤) (hW : Module.Finite k W) (h1W : (1 : A) ∈ W)
    (hgenW : Algebra.adjoin k (W : Set A) = ⊤) :
    Algebra.subspacePowGrowth k V = Algebra.subspacePowGrowth k W :=
  (gkDimension_independentOf_generatingSubspace hV h1V hgenV).symm.trans
    (gkDimension_independentOf_generatingSubspace hW h1W hgenW)

/-- Every finitely generated $k$-algebra admits a finite-dimensional unital generating subspace
whose growth equals `Algebra.gkDim k A`. -/
theorem exists_generatingSubspace_gkDim_eq (k A : Type*) [Field k] [Ring A] [Algebra k A]
    [Algebra.FiniteType k A] : ∃ V : Submodule k A, Module.Finite k V ∧ (1 : A) ∈ V ∧
      Algebra.adjoin k (V : Set A) = ⊤ ∧ Algebra.gkDim k A = Algebra.subspacePowGrowth k V := by
  classical
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType k A›.out
  let V : Submodule k A := Submodule.span k (insert (1 : A) (s : Set A))
  have hV := Module.Finite.span_of_finite k (Set.Finite.insert (1 : A) s.finite_toSet)
  have h1V : (1 : A) ∈ V := Submodule.subset_span (Set.mem_insert _ _)
  have hgenV : Algebra.adjoin k (V : Set A) = ⊤ := eq_top_iff.mpr (hs ▸ Algebra.adjoin_mono
    fun x hx ↦ Submodule.subset_span (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hx)))
  exact ⟨V, hV, h1V, hgenV, gkDimension_independentOf_generatingSubspace hV h1V hgenV⟩

end GeneratingSubspace

/-! ### Exact sequences and finite algebra extensions -/

section ExactSequencesAndExtensions

/-- **Finite left-module algebra extension invariance**: if `f : A →ₐ[k] B` is injective and `B`
is finitely generated as a left `A`-module via `f`, then
`Algebra.gkDim k B = Algebra.gkDim k A`. -/
theorem gkDimension_exactSequence_finiteModule_eq {k A B : Type*} [Field k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (f : A →ₐ[k] B) (hf : Function.Injective f)
    (hfin : let _ : Module A B := RingHom.toModule f.toRingHom; Module.Finite A B) :
    Algebra.gkDim k B = Algebra.gkDim k A := by
  classical
  refine le_antisymm ?_ (Algebra.gkDim_le_of_injective f hf)
  obtain ⟨s, hs⟩ := (@Module.Finite.fg_top A B _ _ (RingHom.toModule f.toRingHom) hfin)
  have hspan : ∀ b : B, ∃ c : s → A, b = ∑ i : s, f (c i) * i.1 := fun b ↦ by
    let instM : Module A B := RingHom.toModule f.toRingHom
    have hb : b ∈ @Submodule.span A B _ _ instM (s : Set B) := hs ▸ Submodule.mem_top
    rw [@Submodule.mem_span_finset A B _ _ instM] at hb
    obtain ⟨g, _, hgb⟩ := hb; exact ⟨fun i ↦ g i.1, hgb.symm.trans (Finset.sum_attach s _).symm⟩
  refine Algebra.gkDim_le_iff.mpr fun W hW _ ↦ ?_
  obtain ⟨t, ht⟩ := Module.Finite.iff_fg.mp hW
  choose u hu using fun j : t ↦ hspan j.1; choose a ha using fun p : s × t ↦ hspan (p.1.1 * p.2.1)
  let V : Submodule k A := Submodule.span k (insert (1 : A)
    ((Set.range fun p : t × s ↦ u p.1 p.2) ∪ (Set.range fun q : (s × t) × s ↦ a q.1 q.2)))
  have hV_fin : Module.Finite k V := Module.Finite.span_of_finite k
    (((Set.finite_range _).union (Set.finite_range _)).insert 1)
  have hpow_span : ∀ n : ℕ, 1 ≤ n →
      ∀ x ∈ W ^ n, ∃ c : s → ↑(V ^ n), x = ∑ i : s, f (c i).1 * i.1 := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base =>
      intro x hx; rw [pow_one, ← ht, Submodule.mem_span_finset] at hx; obtain ⟨g, _, rfl⟩ := hx
      refine ⟨fun i ↦ ⟨∑ j ∈ t.attach, g j.1 • u j i, by
        rw [pow_one]; exact V.sum_mem fun j _ ↦ V.smul_mem _
          (Submodule.subset_span (Or.inr (Or.inl ⟨(j, i), rfl⟩)))⟩, ?_⟩
      have hsu : ∑ j ∈ t.attach, g j.1 • j.1 =
          ∑ j ∈ t.attach, g j.1 • ∑ i : s, f (u j i) * i.1 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← hu j]
      rw [← Finset.sum_attach t (fun y ↦ g y • y), hsu]
      simp only [Finset.smul_sum, smul_mul_assoc, map_sum, map_smul, Finset.sum_mul]
      exact Finset.sum_comm
    | succ n hn ih =>
      intro x hx; rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx (fun y hy z hz ↦ ?_) (fun y z hy hz ↦ ?_)
      · obtain ⟨cy, rfl⟩ := ih y hy; rw [← ht, Submodule.mem_span_finset] at hz
        obtain ⟨g, _, rfl⟩ := hz
        refine ⟨fun l ↦ ⟨∑ j ∈ t.attach, g j.1 • ∑ i : s, (cy i).1 * a (i, j) l,
          Submodule.sum_mem _ fun j _ ↦ (V ^ (n + 1)).smul_mem _ (Submodule.sum_mem _ fun i _ ↦ by
            rw [pow_succ]; exact Submodule.mul_mem_mul (cy i).2
              (Submodule.subset_span (Or.inr (Or.inr ⟨((i, j), l), rfl⟩))))⟩, ?_⟩
        rw [← Finset.sum_attach t (fun y ↦ g y • y), Finset.mul_sum]
        have hLHS : (∑ j ∈ t.attach, (∑ i : s, f (cy i).1 * i.1) * (g j.1 • j.1)) =
            ∑ j ∈ t.attach, g j.1 • ∑ i : s, ∑ l : s, (f (cy i).1 * f (a (i, j) l)) * l.1 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mul_smul_comm, Finset.sum_mul]
          refine congrArg (g j.1 • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [mul_assoc, ha (i, j), Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ (mul_assoc _ _ _).symm
        rw [hLHS]; simp only [map_sum, map_smul, map_mul, Finset.sum_mul, Finset.smul_sum,
          smul_mul_assoc]
        exact (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans Finset.sum_comm
      · obtain ⟨cy, rfl⟩ := hy; obtain ⟨cz, rfl⟩ := hz
        exact ⟨fun i ↦ cy i + cz i, by simp [map_add, add_mul, Finset.sum_add_distrib]⟩
  let φ : ∀ n : ℕ, (s → ↑(V ^ n)) →ₗ[k] B := fun n ↦
    { toFun := fun c ↦ ∑ i : s, f (c i).1 * i.1
      map_add' := fun _ _ ↦ by simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [map_smul, Finset.smul_sum] }
  have hfin_le : ∀ n : ℕ, 1 ≤ n → (Module.finrank k ↑(W ^ n) : ℝ) ≤
      max 1 (s.card : ℝ) * (Module.finrank k ↑(V ^ n) : ℝ) + 0 := fun n hn ↦ by
    have hVn_fin := Algebra.finite_pow hV_fin n; have hWn_fin := Algebra.finite_pow hW n
    have hnat := (Submodule.finrank_mono (fun x hx ↦
      let ⟨c, hc⟩ := hpow_span n hn x hx; ⟨c, hc.symm⟩ : W ^ n ≤ LinearMap.range (φ n))).trans
      ((LinearMap.finrank_range_le (φ n)).trans (by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          smul_eq_mul]))
    rw [add_zero]; exact (Nat.cast_le.mpr hnat).trans (by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right (le_max_right 1 _) (Nat.cast_nonneg _))
  exact (show Algebra.subspacePowGrowth k W ≤ Algebra.subspacePowGrowth k V from by
    rw [Algebra.subspacePowGrowth_def, Algebra.subspacePowGrowth_def]
    exact limsup_log_div_le_of_le_mul_add (le_max_left 1 _) le_rfl hfin_le).trans
    (Algebra.subspacePowGrowth_le_gkDim hV_fin (Submodule.subset_span (Set.mem_insert _ _)))

/-- **Finite right-module algebra extension invariance**: if `f : A →ₐ[k] B` is injective and `B`
is finitely generated as a right `A`-module via `f`, then
`Algebra.gkDim k B = Algebra.gkDim k A`. -/
theorem gkDimension_exactSequence_finiteRightModule_eq {k A B : Type*} [Field k] [Ring A]
    [Algebra k A] [Ring B] [Algebra k B] (f : A →ₐ[k] B) (hf : Function.Injective f)
    (hfin : ∃ s : Finset B, ∀ b : B, ∃ c : s → A, b = ∑ i : s, i.1 * f (c i)) :
    Algebra.gkDim k B = Algebra.gkDim k A := by
  classical
  obtain ⟨s, hs⟩ := hfin; let fop := f.op
  have hfop : Function.Injective fop :=
    fun _ _ hxy ↦ MulOpposite.unop_injective (hf (congrArg MulOpposite.unop hxy))
  have hfin_op : let _ : Module Aᵐᵒᵖ Bᵐᵒᵖ := RingHom.toModule fop.toRingHom
      Module.Finite Aᵐᵒᵖ Bᵐᵒᵖ := by
    let instM : Module Aᵐᵒᵖ Bᵐᵒᵖ := RingHom.toModule fop.toRingHom
    refine (⟨⟨s.image MulOpposite.op, ?_⟩⟩ : @Module.Finite Aᵐᵒᵖ Bᵐᵒᵖ _ _ instM)
    rw [eq_top_iff]; intro y _; obtain ⟨b, rfl⟩ := MulOpposite.op_surjective y
    obtain ⟨c, hc⟩ := hs b; rw [hc, Finset.op_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_; rw [MulOpposite.op_mul]
    exact Submodule.smul_mem _ (MulOpposite.op (c i)) (@Submodule.subset_span Aᵐᵒᵖ Bᵐᵒᵖ _ _ instM _
      _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ i.2)))
  calc Algebra.gkDim k B = Algebra.gkDim k Bᵐᵒᵖ := (gkDim_op k B).symm
    _ = Algebra.gkDim k Aᵐᵒᵖ := gkDimension_exactSequence_finiteModule_eq fop hfop hfin_op
    _ = Algebra.gkDim k A := gkDim_op k A

/-- **Surjective algebra homomorphism with finite-dimensional kernel**: if `f : A →ₐ[k] B` is
surjective and `LinearMap.ker f.toLinearMap` is finite-dimensional over `k`, then
`Algebra.gkDim k B = Algebra.gkDim k A`. -/
theorem gkDim_eq_of_surjective_finiteKer {k A B : Type*} [Field k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (f : A →ₐ[k] B) (hf : Function.Surjective f)
    (hker : Module.Finite k (LinearMap.ker f.toLinearMap)) :
    Algebra.gkDim k B = Algebra.gkDim k A := by
  refine le_antisymm (Algebra.gkDim_le_of_surjective f hf)
    (Algebra.gkDim_le_iff.mpr fun V hV h1 ↦ ?_)
  let W := V.map f.toLinearMap; have hW_fin := finite_map hV f.toLinearMap
  have hfin_le : ∀ n : ℕ, 1 ≤ n → (Module.finrank k ↑(V ^ n) : ℝ) ≤
      1 * (Module.finrank k ↑(W ^ n) : ℝ) +
        (Module.finrank k (LinearMap.ker f.toLinearMap) : ℝ) := fun n _ ↦ by
    have hVn_fin := Algebra.finite_pow hV n; have hWn_fin := Algebra.finite_pow hW_fin n
    let g := f.toLinearMap.comp (V ^ n).subtype
    have hker_le := finrank_ker_comp_subtype_le (P := V ^ n) (g := f.toLinearMap)
      (LinearMap.ker f.toLinearMap).injective_subtype (Submodule.range_subtype _)
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_pow V f n] at hrn
    change Module.finrank k ↑(W ^ n) + Module.finrank k (LinearMap.ker g) = _ at hrn
    change Module.finrank k (LinearMap.ker g) ≤ _ at hker_le
    rw [one_mul]; exact_mod_cast (by omega : Module.finrank k ↑(V ^ n) ≤
      Module.finrank k ↑(W ^ n) + Module.finrank k (LinearMap.ker f.toLinearMap))
  exact (show Algebra.subspacePowGrowth k V ≤ Algebra.subspacePowGrowth k W from by
    rw [Algebra.subspacePowGrowth_def, Algebra.subspacePowGrowth_def]
    exact limsup_log_div_le_of_le_mul_add le_rfl (Nat.cast_nonneg _) hfin_le).trans
    (Algebra.subspacePowGrowth_le_gkDim hW_fin ⟨1, h1, map_one f⟩)

section ModuleExact
variable {k A N M Q : Type*} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q]

private lemma actionSubmodule_map (f : N →ₗ[A] M) (U : Submodule k A) (W : Submodule k N) :
    (actionSubmodule k U W).map (f.restrictScalars k) =
      actionSubmodule k U (W.map (f.restrictScalars k)) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap, actionSubmodule, Submodule.map₂_le]; intro u hu w hw
    rw [Submodule.mem_comap]; change f (u • w) ∈ _; rw [f.map_smul]
    exact Submodule.apply_mem_map₂ (Algebra.lsmul k k M).toLinearMap hu
      (Submodule.mem_map_of_mem hw)
  · rw [actionSubmodule, Submodule.map₂_le]; rintro u hu _ ⟨w, hw, rfl⟩
    change u • f w ∈ _; rw [← f.map_smul]
    exact Submodule.mem_map_of_mem
      (Submodule.apply_mem_map₂ (Algebra.lsmul k k N).toLinearMap hu hw)

/-- An injective $A$-linear map induces `moduleGkDim k A N ≤ moduleGkDim k A M`. -/
theorem moduleGkDim_le_of_injective (f : N →ₗ[A] M) (hf : Function.Injective f) :
    moduleGkDim k A N ≤ moduleGkDim k A M := by
  refine moduleGkDim_le_iff.mpr fun V hV h1V W hW ↦ ?_
  let W' : Submodule k M := W.map (f.restrictScalars k)
  have hW' := finite_map hW (f.restrictScalars k)
  have hgrowth : moduleSubspaceGrowth k V W = moduleSubspaceGrowth k V W' := by
    have hfin : ∀ n : ℕ, Module.finrank k ↑(actionSubmodule k (V ^ n) W) =
        Module.finrank k ↑(actionSubmodule k (V ^ n) W') := fun n ↦ by
      rw [← actionSubmodule_map f (V ^ n) W]
      exact (Submodule.equivMapOfInjective (f.restrictScalars k) hf _).finrank_eq
    rw [moduleSubspaceGrowth_def, moduleSubspaceGrowth_def]; congr 1; ext n
    exact congrArg (fun d : ℕ ↦ ((Real.log (d : ℝ) / Real.log (n : ℝ) : ℝ) : EReal)) (hfin n)
  rw [hgrowth]; exact moduleSubspaceGrowth_le_moduleGkDim hV h1V hW'

/-- An $A$-linear isomorphism preserves `moduleGkDim`. -/
theorem moduleGkDim_congr (e : N ≃ₗ[A] M) : moduleGkDim k A N = moduleGkDim k A M :=
  le_antisymm (moduleGkDim_le_of_injective e.toLinearMap e.injective)
    (moduleGkDim_le_of_injective e.symm.toLinearMap e.symm.injective)

/-- A surjective $A$-linear map induces `moduleGkDim k A Q ≤ moduleGkDim k A M`. -/
theorem moduleGkDim_le_of_surjective (g : M →ₗ[A] Q) (hg : Function.Surjective g) :
    moduleGkDim k A Q ≤ moduleGkDim k A M := by
  classical
  refine moduleGkDim_le_iff.mpr fun V hV h1V W hW ↦ ?_
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hW; choose lift hlift using hg
  let W' : Submodule k M := Submodule.span k (s.image lift : Set M)
  have hW' : Module.Finite k W' := Module.Finite.span_of_finite k (s.image lift).finite_toSet
  have hWW' : W ≤ W'.map (g.restrictScalars k) := by
    rw [← hs, Submodule.span_le]; exact fun q hq ↦ ⟨lift q, Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem lift hq)), hlift q⟩
  refine (show moduleSubspaceGrowth k V W ≤ moduleSubspaceGrowth k V W' from by
    rw [moduleSubspaceGrowth_def, moduleSubspaceGrowth_def]
    refine limsup_log_div_le_of_le (Filter.Eventually.of_forall fun n ↦ ?_)
    have hfin_act := finite_actionSubmodule (Algebra.finite_pow hV n) hW'
    have hact_map := finite_map hfin_act (g.restrictScalars k)
    have hsub : actionSubmodule k (V ^ n) W ≤
        (actionSubmodule k (V ^ n) W').map (g.restrictScalars k) := by
      rw [actionSubmodule_map g (V ^ n) W']; exact Submodule.map₂_le_map₂_right hWW'
    exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)).trans
    (moduleSubspaceGrowth_le_moduleGkDim hV h1V hW')

/-- In any exact sequence `0 → N →ₗ[A] M →ₗ[A] Q → 0`,
`max (moduleGkDim k A N) (moduleGkDim k A Q) ≤ moduleGkDim k A M`. -/
theorem moduleGkDim_max_le_of_exact (f : N →ₗ[A] M) (g : M →ₗ[A] Q)
    (hf : Function.Injective f) (hg : Function.Surjective g) :
    max (moduleGkDim k A N) (moduleGkDim k A Q) ≤ moduleGkDim k A M :=
  max_le (moduleGkDim_le_of_injective f hf) (moduleGkDim_le_of_surjective g hg)

/-- **Split exact sequence equality**: if `0 → N →ₗ[A] M →ₗ[A] Q → 0` splits via `s`, then
`moduleGkDim k A M = max (moduleGkDim k A N) (moduleGkDim k A Q)`. -/
theorem moduleGkDim_eq_max_of_splitExact (f : N →ₗ[A] M) (g : M →ₗ[A] Q)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) (s : Q →ₗ[A] M) (hs : g ∘ₗ s = LinearMap.id) :
    moduleGkDim k A M = max (moduleGkDim k A N) (moduleGkDim k A Q) := by
  refine le_antisymm ?_ (moduleGkDim_max_le_of_exact f g hf hg)
  obtain ⟨πN, hdecomp⟩ := split_proj_decomp f g hf hfg s hs
  refine moduleGkDim_le_iff.mpr fun V hV h1V W hW ↦ ?_
  let WN := W.map (πN.restrictScalars k); let WQ := W.map (g.restrictScalars k)
  have hWN := finite_map hW (πN.restrictScalars k); have hWQ := finite_map hW (g.restrictScalars k)
  have hle_sum : ∀ n : ℕ, Module.finrank k ↑(actionSubmodule k (V ^ n) W) ≤
      Module.finrank k ↑(actionSubmodule k (V ^ n) WN) +
        Module.finrank k ↑(actionSubmodule k (V ^ n) WQ) := fun n ↦ by
    have hVn := Algebra.finite_pow hV n
    have hVN_fin := finite_actionSubmodule hVn hWN; have hVQ_fin := finite_actionSubmodule hVn hWQ
    have hVN_map := finite_map hVN_fin (f.restrictScalars k)
    have hVQ_map := finite_map hVQ_fin (s.restrictScalars k)
    have hsub : actionSubmodule k (V ^ n) W ≤
        (actionSubmodule k (V ^ n) WN).map (f.restrictScalars k) ⊔
          (actionSubmodule k (V ^ n) WQ).map (s.restrictScalars k) := by
      rw [actionSubmodule, Submodule.map₂_le]; intro v hv w hw; change v • w ∈ _
      rw [show v • w = f (v • πN w) + s (v • g w) by
        rw [f.map_smul, s.map_smul, ← smul_add, hdecomp w]]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v • πN w,
        Submodule.apply_mem_map₂ (Algebra.lsmul k k N).toLinearMap hv
          (Submodule.mem_map_of_mem hw), rfl⟩)
        (Submodule.mem_sup_right ⟨v • g w, Submodule.apply_mem_map₂
          (Algebra.lsmul k k Q).toLinearMap hv (Submodule.mem_map_of_mem hw), rfl⟩)
    exact (Submodule.finrank_mono hsub).trans ((finrank_sup_le _ _).trans
      (add_le_add (Submodule.finrank_map_le _ _) (Submodule.finrank_map_le _ _)))
  let u := fun n ↦ Module.finrank k ↑(actionSubmodule k (V ^ n) WN)
  let v := fun n ↦ Module.finrank k ↑(actionSubmodule k (V ^ n) WQ)
  have h1 := limsup_log_div_le_of_le_mul_add
    (a := fun n ↦ Module.finrank k ↑(actionSubmodule k (V ^ n) W))
    (b := fun n ↦ max (u n) (v n)) (C := 2) (D := 0) (by norm_num) le_rfl fun n _ ↦ by
      rw [add_zero]; exact_mod_cast (hle_sum n).trans (by dsimp only [u, v]; omega)
  exact (show moduleSubspaceGrowth k V W ≤
      max (moduleSubspaceGrowth k V WN) (moduleSubspaceGrowth k V WQ) from by
    rw [moduleSubspaceGrowth_def, moduleSubspaceGrowth_def, moduleSubspaceGrowth_def]
    exact h1.trans (limsup_log_max_le u v)).trans (max_le_max
      (moduleSubspaceGrowth_le_moduleGkDim hV h1V hWN)
        (moduleSubspaceGrowth_le_moduleGkDim hV h1V hWQ))

/-- **Exact sequence with finite-dimensional kernel**: if `0 → N →ₗ[A] M →ₗ[A] Q → 0` is exact
and `Module.Finite k N`, then `moduleGkDim k A M = moduleGkDim k A Q`. -/
theorem moduleGkDim_eq_of_exact_finiteLeft (f : N →ₗ[A] M) (g : M →ₗ[A] Q)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) [Module.Finite k N] :
    moduleGkDim k A M = moduleGkDim k A Q := by
  refine le_antisymm (moduleGkDim_le_iff.mpr fun V hV h1V W hW ↦ ?_)
    (moduleGkDim_le_of_surjective g hg)
  let W' := W.map (g.restrictScalars k); have hW' := finite_map hW (g.restrictScalars k)
  have hfg_k : LinearMap.range (f.restrictScalars k) = LinearMap.ker (g.restrictScalars k) := by
    ext x; exact Set.ext_iff.mp (congrArg SetLike.coe hfg) x
  have hfin_le : ∀ n : ℕ, 1 ≤ n → (Module.finrank k ↑(actionSubmodule k (V ^ n) W) : ℝ) ≤
      1 * (Module.finrank k ↑(actionSubmodule k (V ^ n) W') : ℝ) +
        (Module.finrank k N : ℝ) := fun n _ ↦ by
    have hact_fin := finite_actionSubmodule (Algebra.finite_pow hV n) hW
    let g_res := (g.restrictScalars k).comp (actionSubmodule k (V ^ n) W).subtype
    have hrng : LinearMap.range g_res = actionSubmodule k (V ^ n) W' := by
      rw [LinearMap.range_comp, Submodule.range_subtype, actionSubmodule_map]
    have hker_le := finrank_ker_comp_subtype_le (P := actionSubmodule k (V ^ n) W)
      (g := g.restrictScalars k) (f := f.restrictScalars k) hf hfg_k
    have hrn := LinearMap.finrank_range_add_finrank_ker g_res
    change Module.finrank k (LinearMap.ker g_res) ≤ _ at hker_le
    rw [hrng] at hrn; rw [one_mul]; exact_mod_cast (by omega :
      Module.finrank k ↑(actionSubmodule k (V ^ n) W) ≤
        Module.finrank k ↑(actionSubmodule k (V ^ n) W') + Module.finrank k N)
  exact (show moduleSubspaceGrowth k V W ≤ moduleSubspaceGrowth k V W' from by
    rw [moduleSubspaceGrowth_def, moduleSubspaceGrowth_def]
    exact limsup_log_div_le_of_le_mul_add le_rfl (Nat.cast_nonneg _) hfin_le).trans
    (moduleSubspaceGrowth_le_moduleGkDim hV h1V hW')

/-- **Exact sequence with finite-dimensional cokernel**: if `0 → N →ₗ[A] M →ₗ[A] Q → 0` is exact
and `Module.Finite k Q`, then `moduleGkDim k A M = moduleGkDim k A N`. -/
theorem moduleGkDim_eq_of_exact_finiteRight (f : N →ₗ[A] M) (g : M →ₗ[A] Q)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) [Module.Finite k Q] :
    moduleGkDim k A M = moduleGkDim k A N := by
  refine le_antisymm ?_ (moduleGkDim_le_of_injective f hf)
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (g.restrictScalars k)
    (LinearMap.range_eq_top.mpr hg)
  let E : Submodule k M := LinearMap.range s
  have hE_fin : Module.Finite k E :=
    Module.Finite.of_surjective s.rangeRestrict (LinearMap.surjective_rangeRestrict s)
  have hfg_k : LinearMap.range (f.restrictScalars k) = LinearMap.ker (g.restrictScalars k) := by
    ext x; exact Set.ext_iff.mp (congrArg SetLike.coe hfg) x
  obtain ⟨πN, hdecomp⟩ :=
    split_proj_decomp (f.restrictScalars k) (g.restrictScalars k) hf hfg_k s hs
  refine moduleGkDim_le_iff.mpr fun V hV h1V W hW ↦ ?_
  let WN : Submodule k N := W.map πN ⊔ (actionSubmodule k V E).map πN
  have hWN : Module.Finite k WN := Module.Finite.of_fg (Submodule.FG.sup
    (Module.Finite.iff_fg.mp (finite_map hW πN))
    (Module.Finite.iff_fg.mp (finite_map (finite_actionSubmodule hV hE_fin) πN)))
  have hstep_sub : ∀ n : ℕ, actionSubmodule k (V ^ n) W ≤
      (actionSubmodule k (V ^ n) WN).map (f.restrictScalars k) ⊔ E := fun n ↦ by
    induction n with
    | zero =>
      rw [pow_zero, actionSubmodule_one_left, actionSubmodule_one_left]; intro w hw
      rw [← hdecomp w]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨πN w, Submodule.mem_sup_left
        (Submodule.mem_map_of_mem hw), rfl⟩) (Submodule.mem_sup_right ⟨g w, rfl⟩)
    | succ n ih =>
      rw [pow_succ', actionSubmodule_mul_left, actionSubmodule, Submodule.map₂_le]
      intro v hv x hx; obtain ⟨_, ⟨y, hy, rfl⟩, e, he, rfl⟩ := Submodule.mem_sup.mp (ih hx)
      have h1_mem : (1 : A) ∈ V ^ (n + 1) := by
        simpa only [one_pow] using Submodule.pow_mem_pow V h1V (n + 1)
      have hve := Submodule.apply_mem_map₂ (Algebra.lsmul k k M).toLinearMap hv he
      change v • (f y + e) ∈ _; rw [smul_add, ← f.map_smul, ← hdecomp (v • e), ← add_assoc]
      refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨v • y + πN (v • e), Submodule.add_mem _ ?_
        ?_, map_add _ _ _⟩) (Submodule.mem_sup_right ⟨g (v • e), rfl⟩)
      · rw [actionSubmodule_mul_left]
        exact Submodule.apply_mem_map₂ (Algebra.lsmul k k N).toLinearMap hv hy
      · rw [← pow_succ', ← one_smul A (πN (v • e)), actionSubmodule]
        exact Submodule.apply_mem_map₂ (Algebra.lsmul k k N).toLinearMap h1_mem
          (Submodule.mem_sup_right (Submodule.mem_map_of_mem hve))
  have hfin_le : ∀ n : ℕ, 1 ≤ n → (Module.finrank k ↑(actionSubmodule k (V ^ n) W) : ℝ) ≤
      1 * (Module.finrank k ↑(actionSubmodule k (V ^ n) WN) : ℝ) +
        (Module.finrank k E : ℝ) := fun n _ ↦ by
    have hact_fin := finite_actionSubmodule (Algebra.finite_pow hV n) hWN
    have hact_map := finite_map hact_fin (f.restrictScalars k)
    rw [one_mul]; exact_mod_cast (Submodule.finrank_mono (hstep_sub n)).trans
      ((finrank_sup_le _ _).trans (Nat.add_le_add_right (Submodule.finrank_map_le _ _) _))
  exact (show moduleSubspaceGrowth k V W ≤ moduleSubspaceGrowth k V WN from by
    rw [moduleSubspaceGrowth_def, moduleSubspaceGrowth_def]
    exact limsup_log_div_le_of_le_mul_add le_rfl (Nat.cast_nonneg _) hfin_le).trans
    (moduleSubspaceGrowth_le_moduleGkDim hV h1V hWN)

end ModuleExact

end ExactSequencesAndExtensions

/-! ### Separation and non-vacuity witnesses -/

section SeparationWitnesses

/-- Joint non-vacuity and separation witness for `Algebra.gkDim` and `moduleGkDim` at dimensions
`0` and `1`: `ℚ` and `ℚ[X]`. -/
theorem gkDim_separation_witness :
    Algebra.gkDim ℚ ℚ = 0 ∧ Algebra.gkDim ℚ ℚ[X] = 1 ∧ moduleGkDim ℚ ℚ ℚ = 0 ∧
      moduleGkDim ℚ ℚ[X] ℚ[X] = 1 :=
  ⟨Algebra.gkDim_eq_zero_of_finite ℚ ℚ, Algebra.gkDim_polynomial ℚ,
    moduleGkDim_eq_zero_of_finite ℚ ℚ ℚ,
    by rw [moduleGkDim_self_eq_gkDim, Algebra.gkDim_polynomial ℚ]⟩

end SeparationWitnesses

end RingTheory.GKRegevGoldie

end
