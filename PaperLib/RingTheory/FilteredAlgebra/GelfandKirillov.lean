module

public import PaperLib.RingTheory.FilteredAlgebra.Basic.Lifting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Gelfand–Kirillov Dimension of Associative Algebras

Building on `PaperLib.RingTheory.FilteredAlgebra.Basic.Lifting`, this module develops the
Gelfand–Kirillov dimension `Algebra.gkDim` for associative unital algebras `A` over a field `k`
via the polynomial growth exponent `Algebra.subspacePowGrowth k V` of finite-dimensional unital
generating subspaces `V : Submodule k A`:

1. **Definitions and totalized-value guards**:
   `Algebra.subspacePowGrowth`, `Algebra.gkDim`, definitional equations
   (`subspacePowGrowth_def`, `gkDim_def`), power finiteness (`finite_pow`), nontrivial lower
   dimension guards (`one_le_finrank_pow`), unconditional nonnegativity
   (`subspacePowGrowth_nonneg`, `gkDim_nonneg`), and monotonicity (`finrank_pow_mono`,
   `subspacePowGrowth_mono`, `subspacePowGrowth_le_gkDim`, `gkDim_le_iff`).
2. **Functoriality and finite-dimensional algebras**:
   invariance under injective algebra maps (`subspacePowGrowth_map_of_injective`,
   `gkDim_le_of_injective`), invariance under algebra equivalences (`gkDim_congr`), subalgebra and
   quotient monotonicity (`gkDim_subalgebra_le`, `gkDim_le_of_surjective`), and vanishing for
   finite-dimensional algebras (`gkDim_eq_zero_of_finite`).
3. **Filtration growth bounds and polynomial dimensions**:
   upper bound from an exhaustive finite-dimensional filtration of polynomial growth
   (`gkDim_le_of_filtration`), lower bound from a finite-dimensional unital subspace
   (`le_subspacePowGrowth_of_finrank`, `le_gkDim_of_subspace`), matching equality
   (`gkDim_eq_of_filtration`), exact values for univariate and multivariate polynomial rings
   (`gkDim_polynomial`, `gkDim_mvPolynomial_fin`), and `ℚ`-algebra separation witnesses
   (`gkDim_rat_self`, `gkDim_rat_polynomial`, `gkDim_rat_mvPolynomial_fin_three`).

## Main declarations

- `Algebra.subspacePowGrowth`, `Algebra.gkDim`, `Algebra.subspacePowGrowth_def`,
  `Algebra.gkDim_def`.
- `Algebra.finite_pow`, `Algebra.one_le_finrank_pow`, `Algebra.finrank_pow_mono`,
  `Algebra.subspacePowGrowth_nonneg`, `Algebra.subspacePowGrowth_le_gkDim`, `Algebra.gkDim_nonneg`,
  `Algebra.gkDim_le_iff`, `Algebra.subspacePowGrowth_mono`.
- `Algebra.subspacePowGrowth_map_of_injective`, `Algebra.gkDim_le_of_injective`,
  `Algebra.gkDim_congr`, `Algebra.gkDim_subalgebra_le`, `Algebra.gkDim_le_of_surjective`,
  `Algebra.gkDim_eq_zero_of_finite`.
- `Algebra.gkDim_le_of_filtration`, `Algebra.le_subspacePowGrowth_of_finrank`,
  `Algebra.le_gkDim_of_subspace`, `Algebra.gkDim_eq_of_filtration`,
  `Algebra.gkDim_polynomial`, `Algebra.gkDim_mvPolynomial_fin`.
- `Algebra.gkDim_rat_self`, `Algebra.gkDim_rat_polynomial`,
  `Algebra.gkDim_rat_mvPolynomial_fin_three`.
-/

public section

open scoped Polynomial

namespace Algebra

/-! ### Private `EReal` `limsup` and logarithm growth helpers -/

section Helpers

private lemma log_natCast_le_log_of_le {a b : ℕ} (hab : a ≤ b) :
    Real.log (a : ℝ) ≤ Real.log (b : ℝ) := by
  by_cases ha : a = 0
  · subst ha
    rw [Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg b
  · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)) (Nat.cast_le.mpr hab)

private lemma tendsto_const_div_log_atTop (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ c / Real.log (n : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma limsup_coe_le_of_eventually_le {f : ℕ → ℝ} {d : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, f n ≤ d + ε) :
    Filter.limsup (fun n ↦ ((f n : ℝ) : EReal)) Filter.atTop ≤ (d : EReal) := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨r, hdr, hr_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  have hdr' : d < r := EReal.coe_lt_coe_iff.mp hdr
  have hle : Filter.limsup (fun n ↦ ((f n : ℝ) : EReal)) Filter.atTop ≤ (r : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault)
      ((h (r - d) (sub_pos.mpr hdr')).mono fun _ hn ↦ EReal.coe_le_coe (by linarith))
  exact not_le_of_gt hr_lt hle

private lemma coe_le_limsup_of_eventually_ge {f : ℕ → ℝ} {d : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, d - ε ≤ f n) :
    (d : EReal) ≤ Filter.limsup (fun n ↦ ((f n : ℝ) : EReal)) Filter.atTop := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨r, hr_lt, hrd⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  have hrd' : r < d := EReal.coe_lt_coe_iff.mp hrd
  have hge : (r : EReal) ≤ Filter.limsup (fun n ↦ ((f n : ℝ) : EReal)) Filter.atTop :=
    Filter.le_limsup_of_frequently_le
      ((h (d - r) (sub_pos.mpr hrd')).frequently.mono fun _ hn ↦ EReal.coe_le_coe (by linarith))
      (by isBoundedDefault)
  exact not_le_of_gt hr_lt hge

private lemma pow_step_le {k A : Type*} [Field k] [Ring A] [_root_.Algebra k A]
    (F : ℕ → Submodule k A) [IsRingFiltration F (Algebra.Filtration.prev F)]
    (m n : ℕ) : F m ^ n ≤ F (m * n) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.mul_zero, Submodule.one_le]
    exact SetLike.one_mem_graded F
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact Submodule.mul_le.mpr fun _ ha _ hb ↦ SetLike.mul_mem_graded (ih ha) hb

end Helpers

/-! ### Definition and totalized-value guards for Gelfand–Kirillov dimension -/

section Definition

/-- Polynomial growth exponent `limsup_{n → ∞} log(dim_k(V^n)) / log(n)` of the powers of a
`k`-subspace `V : Submodule k A`. -/
noncomputable def subspacePowGrowth (k : Type*) {A : Type*} [Field k] [Ring A] [_root_.Algebra k A]
    (V : Submodule k A) : EReal :=
  Filter.limsup
    (fun n : ℕ ↦ ((Real.log (Module.finrank k ↑(V ^ n)) / Real.log (n : ℝ) : ℝ) : EReal))
    Filter.atTop

/-- Definitional expansion of `Algebra.subspacePowGrowth`. -/
theorem subspacePowGrowth_def (k : Type*) {A : Type*} [Field k] [Ring A] [_root_.Algebra k A]
    (V : Submodule k A) :
    subspacePowGrowth k V =
      Filter.limsup
        (fun n : ℕ ↦ ((Real.log (Module.finrank k ↑(V ^ n)) / Real.log (n : ℝ) : ℝ) : EReal))
        Filter.atTop := by
  rfl

/-- Gelfand–Kirillov dimension of an associative `k`-algebra `A`, defined as the supremum of
`subspacePowGrowth k V` over all finite-dimensional `k`-subspaces `V ≤ A` containing `1`. -/
noncomputable def gkDim (k A : Type*) [Field k] [Ring A] [_root_.Algebra k A] : EReal :=
  ⨆ (V : Submodule k A) (_ : Module.Finite k V) (_ : (1 : A) ∈ V), subspacePowGrowth k V

/-- Definitional expansion of `Algebra.gkDim`. -/
theorem gkDim_def (k A : Type*) [Field k] [Ring A] [_root_.Algebra k A] :
    gkDim k A =
      ⨆ (V : Submodule k A) (_ : Module.Finite k V) (_ : (1 : A) ∈ V),
        subspacePowGrowth k V := by
  rfl

/-- The growth exponent `subspacePowGrowth k V` is always nonnegative in `EReal`. -/
theorem subspacePowGrowth_nonneg (k : Type*) {A : Type*} [Field k] [Ring A] [_root_.Algebra k A]
    (V : Submodule k A) : 0 ≤ subspacePowGrowth k V := by
  rw [subspacePowGrowth_def]
  refine Filter.le_limsup_of_frequently_le (Filter.Eventually.of_forall fun n ↦ ?_).frequently
    (by isBoundedDefault)
  exact EReal.coe_nonneg.mpr
    (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))

section ImplicitGuards

variable {k A : Type*} [Field k] [Ring A] [_root_.Algebra k A]

/-- Every power `V ^ n` of a finite-dimensional `k`-subspace `V ≤ A` is finite-dimensional. -/
theorem finite_pow {V : Submodule k A} (hV : Module.Finite k V) (n : ℕ) :
    Module.Finite k ↑(V ^ n) :=
  Module.Finite.of_fg ((Module.Finite.iff_fg.mp hV).pow n)

/-- When `A` is nontrivial and `V ≤ A` is finite-dimensional with `1 ∈ V`, every power `V ^ n`
has dimension at least `1`. -/
theorem one_le_finrank_pow [Nontrivial A] {V : Submodule k A} (hV : Module.Finite k V)
    (h1 : (1 : A) ∈ V) (n : ℕ) : 1 ≤ Module.finrank k ↑(V ^ n) := by
  have h1n : (1 : A) ∈ V ^ n := by
    simpa only [one_pow] using Submodule.pow_mem_pow V h1 n
  have hnt : Nontrivial ↑(V ^ n) :=
    ⟨⟨⟨1, h1n⟩, ⟨0, (V ^ n).zero_mem⟩, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩
  have hfin : Module.Finite k ↑(V ^ n) := finite_pow hV n
  exact Module.finrank_pos_iff.mpr hnt

/-- Dimension monotonicity along subspace inclusion `V ≤ W` when `W` is finite-dimensional. -/
theorem finrank_pow_mono {V W : Submodule k A} (hW : Module.Finite k W) (hVW : V ≤ W)
    (n : ℕ) : Module.finrank k ↑(V ^ n) ≤ Module.finrank k ↑(W ^ n) := by
  have hfin : Module.Finite k ↑(W ^ n) := finite_pow hW n
  exact Submodule.finrank_mono (pow_le_pow_left' hVW n)

/-- The growth exponent of any finite-dimensional unital subspace is at most `gkDim k A`. -/
theorem subspacePowGrowth_le_gkDim {V : Submodule k A} (hV : Module.Finite k V)
    (h1 : (1 : A) ∈ V) : subspacePowGrowth k V ≤ gkDim k A := by
  rw [gkDim_def]
  exact le_iSup₂_of_le V hV (le_iSup (fun _ : (1 : A) ∈ V ↦ subspacePowGrowth k V) h1)

/-- Characterization of upper bounds on `gkDim k A` via finite-dimensional unital subspaces. -/
theorem gkDim_le_iff {c : EReal} :
    gkDim k A ≤ c ↔
      ∀ V : Submodule k A, Module.Finite k V → (1 : A) ∈ V → subspacePowGrowth k V ≤ c := by
  rw [gkDim_def]
  simp only [iSup_le_iff]

/-- Monotonicity of `subspacePowGrowth` under inclusion `V ≤ W` when `W` is finite-dimensional. -/
theorem subspacePowGrowth_mono {V W : Submodule k A} (hW : Module.Finite k W) (hVW : V ≤ W) :
    subspacePowGrowth k V ≤ subspacePowGrowth k W := by
  rw [subspacePowGrowth_def, subspacePowGrowth_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ ?_)
    (by isBoundedDefault) (by isBoundedDefault)
  exact EReal.coe_le_coe
    (div_le_div_of_nonneg_right
      (log_natCast_le_log_of_le (finrank_pow_mono hW hVW n))
      (Real.log_natCast_nonneg n))

end ImplicitGuards

/-- The Gelfand–Kirillov dimension `gkDim k A` is always nonnegative in `EReal`. -/
theorem gkDim_nonneg (k A : Type*) [Field k] [Ring A] [_root_.Algebra k A] :
    0 ≤ gkDim k A := by
  have hfin : Module.Finite k ↑(1 : Submodule k A) := by
    rw [Submodule.one_eq_span]
    exact Module.Finite.span_of_finite k (Set.finite_singleton (1 : A))
  have h1 : (1 : A) ∈ (1 : Submodule k A) := Submodule.one_le.mp le_rfl
  exact (subspacePowGrowth_nonneg k (1 : Submodule k A)).trans (subspacePowGrowth_le_gkDim hfin h1)

end Definition

/-! ### Functoriality and finite-dimensional algebras -/

section Functoriality

section Morphisms

variable {k A B : Type*} [Field k] [Ring A] [_root_.Algebra k A] [Ring B] [_root_.Algebra k B]

/-- An injective `k`-algebra homomorphism preserves `subspacePowGrowth`. -/
theorem subspacePowGrowth_map_of_injective (f : A →ₐ[k] B) (hf : Function.Injective f)
    (V : Submodule k A) : subspacePowGrowth k (V.map f.toLinearMap) = subspacePowGrowth k V := by
  rw [subspacePowGrowth_def, subspacePowGrowth_def]
  congr 1
  ext n
  rw [← Submodule.map_pow V f n,
    (Submodule.equivMapOfInjective f.toLinearMap hf (V ^ n)).finrank_eq]

/-- An injective `k`-algebra homomorphism induces `gkDim k A ≤ gkDim k B`. -/
theorem gkDim_le_of_injective (f : A →ₐ[k] B) (hf : Function.Injective f) :
    gkDim k A ≤ gkDim k B := by
  refine gkDim_le_iff.mpr fun V hV h1 ↦ ?_
  have hfin : Module.Finite k ↑(V.map f.toLinearMap) :=
    Module.Finite.of_fg ((Module.Finite.iff_fg.mp hV).map f.toLinearMap)
  have h1' : (1 : B) ∈ V.map f.toLinearMap := ⟨1, h1, map_one f⟩
  rw [← subspacePowGrowth_map_of_injective f hf V]
  exact subspacePowGrowth_le_gkDim hfin h1'

/-- `k`-algebra equivalences preserve Gelfand–Kirillov dimension. -/
theorem gkDim_congr (e : A ≃ₐ[k] B) : gkDim k A = gkDim k B :=
  le_antisymm (gkDim_le_of_injective e.toAlgHom e.injective)
    (gkDim_le_of_injective e.symm.toAlgHom e.symm.injective)

/-- Any `k`-subalgebra `S` of `A` satisfies `gkDim k S ≤ gkDim k A`. -/
theorem gkDim_subalgebra_le (S : Subalgebra k A) : gkDim k S ≤ gkDim k A :=
  gkDim_le_of_injective S.val Subtype.coe_injective

/-- A surjective `k`-algebra homomorphism induces `gkDim k B ≤ gkDim k A`. -/
theorem gkDim_le_of_surjective (f : A →ₐ[k] B) (hf : Function.Surjective f) :
    gkDim k B ≤ gkDim k A := by
  classical
  refine gkDim_le_iff.mpr fun W hW _ ↦ ?_
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hW
  choose g hg using fun b : B ↦ hf b
  let V : Submodule k A := Submodule.span k (insert (1 : A) (s.image g : Set A))
  have hV_fin : Module.Finite k V :=
    Module.Finite.span_of_finite k (Set.Finite.insert _ (s.image g).finite_toSet)
  have h1V : (1 : A) ∈ V := Submodule.subset_span (Set.mem_insert _ _)
  have hWV : W ≤ V.map f.toLinearMap := by
    rw [← hs, Submodule.span_le]
    intro b hb
    refine ⟨g b, Submodule.subset_span (Set.mem_insert_of_mem _ ?_), hg b⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem g hb)
  have hVmap_fin : Module.Finite k ↑(V.map f.toLinearMap) :=
    Module.Finite.of_fg ((Module.Finite.iff_fg.mp hV_fin).map f.toLinearMap)
  have hgrowth_le : subspacePowGrowth k W ≤ subspacePowGrowth k V := by
    rw [subspacePowGrowth_def, subspacePowGrowth_def]
    refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ ?_)
      (by isBoundedDefault) (by isBoundedDefault)
    have hpow_le : Module.finrank k ↑(W ^ n) ≤ Module.finrank k ↑(V ^ n) := by
      have h1 : Module.finrank k ↑(W ^ n) ≤ Module.finrank k ↑((V.map f.toLinearMap) ^ n) :=
        finrank_pow_mono hVmap_fin hWV n
      have hfin_Vn : Module.Finite k ↑(V ^ n) := finite_pow hV_fin n
      have h2 : Module.finrank k ↑((V.map f.toLinearMap) ^ n) ≤ Module.finrank k ↑(V ^ n) := by
        rw [← Submodule.map_pow V f n]
        exact Submodule.finrank_map_le f.toLinearMap (V ^ n)
      exact h1.trans h2
    exact EReal.coe_le_coe
      (div_le_div_of_nonneg_right (log_natCast_le_log_of_le hpow_le) (Real.log_natCast_nonneg n))
  exact hgrowth_le.trans (subspacePowGrowth_le_gkDim hV_fin h1V)

end Morphisms

/-- Every finite-dimensional `k`-algebra has Gelfand–Kirillov dimension `0`. -/
theorem gkDim_eq_zero_of_finite (k A : Type*) [Field k] [Ring A] [_root_.Algebra k A]
    [Module.Finite k A] : gkDim k A = 0 := by
  refine le_antisymm ?_ (gkDim_nonneg k A)
  refine gkDim_le_iff.mpr fun V _ _ ↦ ?_
  rw [subspacePowGrowth_def]
  refine limsup_coe_le_of_eventually_le fun ε hε ↦ ?_
  have hdiv : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (Module.finrank k A) / Real.log (n : ℝ) < ε :=
    (tendsto_const_div_log_atTop (Real.log (Module.finrank k A))).eventually (Iio_mem_nhds hε)
  filter_upwards [hdiv, Filter.eventually_ge_atTop 2] with n hn_div hn2
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hle : Real.log (Module.finrank k ↑(V ^ n)) / Real.log (n : ℝ) ≤
      Real.log (Module.finrank k A) / Real.log (n : ℝ) :=
    div_le_div_of_nonneg_right (log_natCast_le_log_of_le (Submodule.finrank_le (V ^ n)))
      hlog_pos.le
  linarith

end Functoriality

/-! ### Filtration upper and subspace lower bounds -/

section FiltrationBounds

variable {k A : Type*} [Field k] [Ring A] [_root_.Algebra k A]

/-- **Filtration upper bound**: if `A` admits an exhaustive increasing `k`-algebra filtration
`F` whose steps are finite-dimensional with `(finrank k (F n) : ℝ) ≤ C * n ^ d` (`0 ≤ d`,
`0 < C`) for `n ≥ 1`, then `gkDim k A ≤ (d : EReal)`. -/
theorem gkDim_le_of_filtration (F : ℕ → Submodule k A)
    [IsRingFiltration F (Algebra.Filtration.prev F)]
    [Algebra.Filtration.IsExhaustive F] (hF_fin : ∀ n : ℕ, Module.Finite k (F n))
    {d : ℝ} (hd : 0 ≤ d)
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (Module.finrank k (F n) : ℝ) ≤ C * (n : ℝ) ^ d) :
    gkDim k A ≤ (d : EReal) := by
  classical
  obtain ⟨C, hC_pos, hC⟩ := hbound
  refine gkDim_le_iff.mpr fun V hV _ ↦ ?_
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hV
  choose idx hidx using fun a : A ↦ Algebra.Filtration.exists_mem F a
  let m : ℕ := max 1 (s.sup idx)
  have hm_pos : 1 ≤ m := le_max_left 1 _
  have hVm : V ≤ F m := by
    rw [← hs, Submodule.span_le]
    intro a ha
    have ha_le : idx a ≤ m := (Finset.le_sup ha).trans (le_max_right 1 _)
    exact Algebra.Filtration.mono F ha_le (hidx a)
  let K : ℝ := max 1 (C * (m : ℝ) ^ d)
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have hlogK_nonneg : 0 ≤ Real.log K := Real.log_nonneg hK1
  rw [subspacePowGrowth_def]
  refine limsup_coe_le_of_eventually_le fun ε hε ↦ ?_
  have hdiv : ∀ᶠ n : ℕ in Filter.atTop, Real.log K / Real.log (n : ℝ) < ε :=
    (tendsto_const_div_log_atTop (Real.log K)).eventually (Iio_mem_nhds hε)
  filter_upwards [hdiv, Filter.eventually_ge_atTop 2] with n hn_div hn2
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  by_cases hr0 : Module.finrank k ↑(V ^ n) = 0
  · rw [hr0, Nat.cast_zero, Real.log_zero, zero_div]
    have hdiv_nonneg : 0 ≤ Real.log K / Real.log (n : ℝ) :=
      div_nonneg hlogK_nonneg hlog_pos.le
    linarith
  · have hVn_le : V ^ n ≤ F (m * n) := (pow_le_pow_left' hVm n).trans (pow_step_le F m n)
    have hfin_Fmn : Module.Finite k (F (m * n)) := hF_fin (m * n)
    have hfr_le : Module.finrank k ↑(V ^ n) ≤ Module.finrank k (F (m * n)) :=
      Submodule.finrank_mono hVn_le
    have hmn1 : 1 ≤ m * n := Nat.mul_pos hm_pos (by omega)
    have hr_pos : (0 : ℝ) < (Module.finrank k ↑(V ^ n) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hbound_real : (Module.finrank k ↑(V ^ n) : ℝ) ≤ K * (n : ℝ) ^ d := by
      calc (Module.finrank k ↑(V ^ n) : ℝ)
          ≤ (Module.finrank k (F (m * n)) : ℝ) := Nat.cast_le.mpr hfr_le
        _ ≤ C * ((m * n : ℕ) : ℝ) ^ d := hC (m * n) hmn1
        _ = (C * (m : ℝ) ^ d) * (n : ℝ) ^ d := by
            rw [Nat.cast_mul, Real.mul_rpow hm_nonneg hn_pos.le, mul_assoc]
        _ ≤ K * (n : ℝ) ^ d :=
            mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg hn_pos.le d)
    have hrpow_pos : 0 < (n : ℝ) ^ d := Real.rpow_pos_of_pos hn_pos d
    have hlog_le : Real.log (Module.finrank k ↑(V ^ n)) ≤ Real.log K + d * Real.log (n : ℝ) := by
      calc Real.log (Module.finrank k ↑(V ^ n))
          ≤ Real.log (K * (n : ℝ) ^ d) := Real.log_le_log hr_pos hbound_real
        _ = Real.log K + Real.log ((n : ℝ) ^ d) := Real.log_mul hK_pos.ne' hrpow_pos.ne'
        _ = Real.log K + d * Real.log (n : ℝ) := by rw [Real.log_rpow hn_pos]
    have hdiv_le : Real.log (Module.finrank k ↑(V ^ n)) / Real.log (n : ℝ) ≤
        d + Real.log K / Real.log (n : ℝ) := by
      calc Real.log (Module.finrank k ↑(V ^ n)) / Real.log (n : ℝ)
          ≤ (Real.log K + d * Real.log (n : ℝ)) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hlog_pos.le
        _ = d + Real.log K / Real.log (n : ℝ) := by
            rw [add_div, mul_div_cancel_right₀ _ hlog_pos.ne', add_comm]
    linarith

/-- Polynomial lower bound on `Module.finrank k ↑(V ^ n)` forces
`(d : EReal) ≤ subspacePowGrowth k V`. -/
theorem le_subspacePowGrowth_of_finrank (V : Submodule k A) {d : ℝ}
    (hbound : ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → C * (n : ℝ) ^ d ≤ (Module.finrank k ↑(V ^ n) : ℝ)) :
    (d : EReal) ≤ subspacePowGrowth k V := by
  obtain ⟨C, hC_pos, hC⟩ := hbound
  rw [subspacePowGrowth_def]
  refine coe_le_limsup_of_eventually_ge fun ε hε ↦ ?_
  have hdiv : ∀ᶠ n : ℕ in Filter.atTop, -ε < Real.log C / Real.log (n : ℝ) :=
    (tendsto_const_div_log_atTop (Real.log C)).eventually (Ioi_mem_nhds (neg_lt_zero.mpr hε))
  filter_upwards [hdiv, Filter.eventually_ge_atTop 2] with n hn_div hn2
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hrpow_pos : 0 < (n : ℝ) ^ d := Real.rpow_pos_of_pos hn_pos d
  have hCn_pos : 0 < C * (n : ℝ) ^ d := mul_pos hC_pos hrpow_pos
  have hle_real : C * (n : ℝ) ^ d ≤ (Module.finrank k ↑(V ^ n) : ℝ) := hC n (by omega)
  have hlog_ge : Real.log C + d * Real.log (n : ℝ) ≤ Real.log (Module.finrank k ↑(V ^ n)) := by
    calc Real.log C + d * Real.log (n : ℝ)
        = Real.log C + Real.log ((n : ℝ) ^ d) := by rw [Real.log_rpow hn_pos]
      _ = Real.log (C * (n : ℝ) ^ d) := (Real.log_mul hC_pos.ne' hrpow_pos.ne').symm
      _ ≤ Real.log (Module.finrank k ↑(V ^ n)) := Real.log_le_log hCn_pos hle_real
  have hdiv_ge : d + Real.log C / Real.log (n : ℝ) ≤
      Real.log (Module.finrank k ↑(V ^ n)) / Real.log (n : ℝ) := by
    calc d + Real.log C / Real.log (n : ℝ)
        = (Real.log C + d * Real.log (n : ℝ)) / Real.log (n : ℝ) := by
          rw [add_div, mul_div_cancel_right₀ _ hlog_pos.ne', add_comm]
      _ ≤ Real.log (Module.finrank k ↑(V ^ n)) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hlog_ge hlog_pos.le
  linarith

/-- **Subspace lower bound**: a finite-dimensional unital subspace `V ≤ A` with polynomial
dimension growth `C * n ^ d ≤ finrank k ↑(V ^ n)` (`C > 0`) yields `(d : EReal) ≤ gkDim k A`. -/
theorem le_gkDim_of_subspace (V : Submodule k A) [Module.Finite k V] (h1 : (1 : A) ∈ V)
    {d : ℝ}
    (hbound : ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → C * (n : ℝ) ^ d ≤ (Module.finrank k ↑(V ^ n) : ℝ)) :
    (d : EReal) ≤ gkDim k A :=
  (le_subspacePowGrowth_of_finrank V hbound).trans (subspacePowGrowth_le_gkDim inferInstance h1)

/-- **Filtration dimension equality**: matching polynomial upper and lower growth bounds on an
exhaustive finite-dimensional filtration `F` and a finite-dimensional unital subspace `V` pin
`gkDim k A = (d : EReal)`. -/
theorem gkDim_eq_of_filtration (F : ℕ → Submodule k A)
    [IsRingFiltration F (Algebra.Filtration.prev F)]
    [Algebra.Filtration.IsExhaustive F] (hF_fin : ∀ n : ℕ, Module.Finite k (F n))
    (V : Submodule k A) [Module.Finite k V] (h1 : (1 : A) ∈ V) {d : ℝ} (hd : 0 ≤ d)
    (hupper : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (Module.finrank k (F n) : ℝ) ≤ C * (n : ℝ) ^ d)
    (hlower : ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → C * (n : ℝ) ^ d ≤ (Module.finrank k ↑(V ^ n) : ℝ)) :
    gkDim k A = (d : EReal) :=
  le_antisymm (gkDim_le_of_filtration F hF_fin hd hupper) (le_gkDim_of_subspace V h1 hlower)

end FiltrationBounds

/-! ### Univariate and multivariate polynomial dimensions and separation witnesses -/

section Polynomial

private lemma polyDegreeFiltration_finite (k : Type*) [Field k] (n : ℕ) :
    Module.Finite k (Algebra.Filtration.polyDegreeFiltration k n) := by
  have heq : Algebra.Filtration.polyDegreeFiltration k n = Polynomial.degreeLT k (n + 1) := by
    rw [Algebra.Filtration.polyDegreeFiltration_def, Polynomial.degreeLT_succ_eq_degreeLE]
  let e : Algebra.Filtration.polyDegreeFiltration k n ≃ₗ[k] (Fin (n + 1) → k) :=
    (LinearEquiv.ofEq _ _ heq).trans (Polynomial.degreeLTEquiv k (n + 1))
  exact Module.Finite.equiv e.symm

private lemma finrank_polyDegreeFiltration (k : Type*) [Field k] (n : ℕ) :
    Module.finrank k (Algebra.Filtration.polyDegreeFiltration k n) = n + 1 := by
  have heq : Algebra.Filtration.polyDegreeFiltration k n = Polynomial.degreeLT k (n + 1) := by
    rw [Algebra.Filtration.polyDegreeFiltration_def, Polynomial.degreeLT_succ_eq_degreeLE]
  let e : Algebra.Filtration.polyDegreeFiltration k n ≃ₗ[k] (Fin (n + 1) → k) :=
    (LinearEquiv.ofEq _ _ heq).trans (Polynomial.degreeLTEquiv k (n + 1))
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma polyDegreeFiltration_one_pow (k : Type*) [Field k] (n : ℕ) :
    Algebra.Filtration.polyDegreeFiltration k 1 ^ n =
      Algebra.Filtration.polyDegreeFiltration k n := by
  classical
  let F := Algebra.Filtration.polyDegreeFiltration k
  refine le_antisymm (Algebra.Filtration.pow_one_le F n) ?_
  rw [Algebra.Filtration.polyDegreeFiltration_def, Polynomial.degreeLE_eq_span_X_pow,
    Submodule.span_le, Finset.coe_image, Set.image_subset_iff]
  intro j hj
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1V : (1 : Submodule k k[X]) ≤ F 1 :=
    Submodule.one_le.mpr (Algebra.Filtration.one_mem_step F 1)
  have hX : (Polynomial.X : k[X]) ∈ F 1 :=
    (Algebra.Filtration.mem_polyDegreeFiltration_iff k).mpr Polynomial.degree_X_le
  exact pow_le_pow_right' h1V hj_le (Submodule.pow_mem_pow (F 1) hX j)

/-- The univariate polynomial algebra `k[X]` over a field `k` has Gelfand–Kirillov
dimension `1`. -/
theorem gkDim_polynomial (k : Type*) [Field k] : gkDim k k[X] = 1 := by
  let F := Algebra.Filtration.polyDegreeFiltration k
  have hF_fin : ∀ n : ℕ, Module.Finite k (F n) := polyDegreeFiltration_finite k
  have hfin1 : Module.Finite k (F 1) := hF_fin 1
  have h1V : (1 : k[X]) ∈ F 1 := Algebra.Filtration.one_mem_step F 1
  have hupper : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (Module.finrank k (F n) : ℝ) ≤ C * (n : ℝ) ^ (1 : ℝ) := by
    refine ⟨2, by norm_num, fun n hn ↦ ?_⟩
    rw [finrank_polyDegreeFiltration, Real.rpow_one]
    have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    push_cast
    linarith
  have hlower : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      C * (n : ℝ) ^ (1 : ℝ) ≤ (Module.finrank k ↑(F 1 ^ n) : ℝ) := by
    refine ⟨1, zero_lt_one, fun n _ ↦ ?_⟩
    rw [polyDegreeFiltration_one_pow, finrank_polyDegreeFiltration, Real.rpow_one, one_mul]
    push_cast
    linarith
  simpa using gkDim_eq_of_filtration F hF_fin (F 1) h1V zero_le_one hupper hlower

private lemma mvPolynomial_one_mem_restrictTotalDegree {k : Type*} [Field k] {d : ℕ} :
    (1 : MvPolynomial (Fin d) k) ∈ MvPolynomial.restrictTotalDegree (Fin d) k 0 :=
  (MvPolynomial.mem_restrictTotalDegree (Fin d) 0 1).mpr
    (by rw [MvPolynomial.totalDegree_one])

private lemma mvPolynomial_mul_mem_restrictTotalDegree {k : Type*} [Field k] {d i j : ℕ}
    {p q : MvPolynomial (Fin d) k}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) k i)
    (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin d) k j) :
    p * q ∈ MvPolynomial.restrictTotalDegree (Fin d) k (i + j) :=
  (MvPolynomial.mem_restrictTotalDegree (Fin d) (i + j) (p * q)).mpr <|
    (MvPolynomial.totalDegree_mul p q).trans <|
      add_le_add ((MvPolynomial.mem_restrictTotalDegree (Fin d) i p).mp hp)
        ((MvPolynomial.mem_restrictTotalDegree (Fin d) j q).mp hq)

private lemma mvPolynomial_restrictTotalDegree_mono (k : Type*) [Field k] (d : ℕ) :
    Monotone (MvPolynomial.restrictTotalDegree (Fin d) k) :=
  fun _ _ hmn _ hp ↦
    (MvPolynomial.mem_restrictTotalDegree (Fin d) _ _).mpr
      (((MvPolynomial.mem_restrictTotalDegree (Fin d) _ _).mp hp).trans hmn)

private lemma mvPolynomial_isRingFiltration (k : Type*) [Field k] (d : ℕ) :
    IsRingFiltration (MvPolynomial.restrictTotalDegree (Fin d) k)
      (Algebra.Filtration.prev (MvPolynomial.restrictTotalDegree (Fin d) k)) :=
  have _instGraded : SetLike.GradedMonoid (MvPolynomial.restrictTotalDegree (Fin d) k) :=
    { one_mem := mvPolynomial_one_mem_restrictTotalDegree
      mul_mem := fun {_ _ _ _} hx hy ↦ mvPolynomial_mul_mem_restrictTotalDegree hx hy }
  Algebra.Filtration.isRingFiltration (mvPolynomial_restrictTotalDegree_mono k d)

private lemma mvPolynomial_isExhaustive (k : Type*) [Field k] (d : ℕ) :
    Algebra.Filtration.IsExhaustive (MvPolynomial.restrictTotalDegree (Fin d) k) :=
  (Algebra.Filtration.isExhaustive_iff_forall_exists_mem
    (mvPolynomial_restrictTotalDegree_mono k d)).mpr fun p ↦
    ⟨p.totalDegree, (MvPolynomial.mem_restrictTotalDegree (Fin d) _ p).mpr le_rfl⟩

private lemma mvPolynomial_restrictTotalDegree_finite (k : Type*) [Field k] (d n : ℕ) :
    Module.Finite k (MvPolynomial.restrictTotalDegree (Fin d) k n) :=
  Module.Finite.of_injective
    (Submodule.inclusion (MvPolynomial.restrictTotalDegree_le_restrictDegree (Fin d) k n))
    (Submodule.inclusion_injective _)

private lemma mvPolynomial_monomial_mem_one_pow (k : Type*) [Field k] (d : ℕ) :
    ∀ (m : ℕ) (s : Fin d →₀ ℕ),
      (s.sum fun _ e ↦ e) ≤ m →
      MvPolynomial.monomial s (1 : k) ∈ MvPolynomial.restrictTotalDegree (Fin d) k 1 ^ m := by
  classical
  intro m
  induction m with
  | zero =>
    intro s hs
    have hs0 : s = 0 := by
      have hs_eq : (s.sum fun _ e ↦ e) = 0 := Nat.eq_zero_of_le_zero hs
      ext i
      by_cases hi : i ∈ s.support
      · exact (Finset.sum_eq_zero_iff.mp hs_eq) i hi
      · exact Finsupp.notMem_support_iff.mp hi
    subst hs0
    rw [pow_zero, MvPolynomial.monomial_zero', map_one, Submodule.mem_one]
    exact ⟨1, map_one _⟩
  | succ m ih =>
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      rw [MvPolynomial.monomial_zero', map_one]
      have h1 : (1 : MvPolynomial (Fin d) k) ∈ MvPolynomial.restrictTotalDegree (Fin d) k 1 :=
        (MvPolynomial.mem_restrictTotalDegree (Fin d) 1 1).mpr
          (by rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le 1)
      simpa only [one_pow] using
        Submodule.pow_mem_pow (MvPolynomial.restrictTotalDegree (Fin d) k 1) h1 (m + 1)
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hs0
      have hi_pos : 1 ≤ s i :=
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
      let s' := s - Finsupp.single i 1
      have hs_eq : Finsupp.single i 1 + s' = s := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [s', hi_pos]
        · simp [s', hji]
      have hsum : (s'.sum fun _ e ↦ e) + 1 = (s.sum fun _ e ↦ e) := by
        have hsing : ((Finsupp.single i 1 : Fin d →₀ ℕ).sum fun _ e ↦ e) = 1 := by simp
        calc (s'.sum fun _ e ↦ e) + 1
            = (Finsupp.single i 1).sum (fun _ e ↦ e) + s'.sum (fun _ e ↦ e) := by
              rw [hsing, add_comm]
          _ = (Finsupp.single i 1 + s').sum (fun _ e ↦ e) :=
              (Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).symm
          _ = s.sum (fun _ e ↦ e) := by rw [hs_eq]
      have hs'_le : (s'.sum fun _ e ↦ e) ≤ m := by omega
      have hX : MvPolynomial.monomial (Finsupp.single i 1) (1 : k) ∈
          MvPolynomial.restrictTotalDegree (Fin d) k 1 := by
        rw [MvPolynomial.mem_restrictTotalDegree]
        exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
      have hm_ih : MvPolynomial.monomial s' (1 : k) ∈
          MvPolynomial.restrictTotalDegree (Fin d) k 1 ^ m := ih s' hs'_le
      have hmul : MvPolynomial.monomial s (1 : k) =
          MvPolynomial.monomial s' (1 : k) *
            MvPolynomial.monomial (Finsupp.single i 1) (1 : k) := by
        rw [MvPolynomial.monomial_mul_monomial, one_mul, add_comm, hs_eq]
      rw [hmul, pow_succ]
      exact Submodule.mul_mem_mul hm_ih hX

private lemma finrank_mvPolynomial_restrictTotalDegree_le (k : Type*) [Field k] (d n : ℕ) :
    Module.finrank k (MvPolynomial.restrictTotalDegree (Fin d) k n) ≤ (n + 1) ^ d := by
  classical
  have hmono : Module.finrank k (MvPolynomial.restrictTotalDegree (Fin d) k n) ≤
      Module.finrank k (MvPolynomial.restrictDegree (Fin d) k n) :=
    Submodule.finrank_mono (MvPolynomial.restrictTotalDegree_le_restrictDegree (Fin d) k n)
  let b := MvPolynomial.basisRestrictSupport (R := k) {s : Fin d →₀ ℕ | ∀ i, s i ≤ n}
  have hcard : Module.finrank k (MvPolynomial.restrictDegree (Fin d) k n) =
      Nat.card {s : Fin d →₀ ℕ // ∀ i, s i ≤ n} :=
    Module.finrank_eq_nat_card_basis b
  let e : {s : Fin d →₀ ℕ // ∀ i, s i ≤ n} ≃ (Fin d → Fin (n + 1)) :=
    { toFun := fun s i ↦ ⟨s.1 i, Nat.lt_succ_of_le (s.2 i)⟩
      invFun := fun f ↦ ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (f i : ℕ)), fun i ↦ by
        simpa using Nat.le_of_lt_succ (f i).isLt⟩
      left_inv := fun s ↦ Subtype.ext <| Finsupp.ext fun i ↦ by simp
      right_inv := fun f ↦ funext fun i ↦ Fin.ext (by simp) }
  have hnat : Nat.card {s : Fin d →₀ ℕ // ∀ i, s i ≤ n} = (n + 1) ^ d := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  exact hmono.trans_eq (hcard.trans hnat)

private lemma le_finrank_mvPolynomial_restrictTotalDegree (k : Type*) [Field k] (d n : ℕ) :
    (n / d + 1) ^ d ≤ Module.finrank k (MvPolynomial.restrictTotalDegree (Fin d) k n) := by
  classical
  let b := MvPolynomial.basisRestrictSupport (R := k)
    {s : Fin d →₀ ℕ | (s.sum fun _ e ↦ e) ≤ n}
  have hcard : Module.finrank k (MvPolynomial.restrictTotalDegree (Fin d) k n) =
      Nat.card {s : Fin d →₀ ℕ // (s.sum fun _ e ↦ e) ≤ n} :=
    Module.finrank_eq_nat_card_basis b
  let g : (Fin d → Fin (n / d + 1)) → {s : Fin d →₀ ℕ // (s.sum fun _ e ↦ e) ≤ n} :=
    fun f ↦ ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (f i : ℕ)), by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      calc ∑ i : Fin d, (Finsupp.equivFunOnFinite.symm (fun j ↦ (f j : ℕ))) i
          = ∑ i : Fin d, (f i : ℕ) := Finset.sum_congr rfl fun i _ ↦ by simp
        _ ≤ ∑ _i : Fin d, (n / d) :=
            Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (f i).isLt
        _ = d * (n / d) := by simp
        _ ≤ n := Nat.mul_div_le n d⟩
  have hg_inj : Function.Injective g := fun f₁ f₂ h ↦ funext fun i ↦ Fin.ext <| by
    have hi := congrArg (fun x : {s : Fin d →₀ ℕ // (s.sum fun _ e ↦ e) ≤ n} ↦ x.1 i) h
    simpa [g] using hi
  have hfin_dom : Fintype.card (Fin d → Fin (n / d + 1)) = (n / d + 1) ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hfinite_box : Finite {s : Fin d →₀ ℕ // ∀ i, s i ≤ n} := by
    let e : {s : Fin d →₀ ℕ // ∀ i, s i ≤ n} ≃ (Fin d → Fin (n + 1)) :=
      { toFun := fun s i ↦ ⟨s.1 i, Nat.lt_succ_of_le (s.2 i)⟩
        invFun := fun f ↦ ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (f i : ℕ)), fun i ↦ by
          simpa using Nat.le_of_lt_succ (f i).isLt⟩
        left_inv := fun s ↦ Subtype.ext <| Finsupp.ext fun i ↦ by simp
        right_inv := fun f ↦ funext fun i ↦ Fin.ext (by simp) }
    exact Finite.of_equiv _ e.symm
  have hfinite : Finite {s : Fin d →₀ ℕ // (s.sum fun _ e ↦ e) ≤ n} := by
    refine Finite.of_injective
      (fun s : {s : Fin d →₀ ℕ // (s.sum fun _ e ↦ e) ≤ n} ↦
        (⟨s.1, fun i ↦ by
          calc s.1 i ≤ ∑ j : Fin d, s.1 j :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            _ = s.1.sum (fun _ e ↦ e) :=
                (Finsupp.sum_fintype s.1 (fun _ e ↦ e) (fun _ ↦ rfl)).symm
            _ ≤ n := s.2⟩ : {s : Fin d →₀ ℕ // ∀ i, s i ≤ n}))
      fun s₁ s₂ h ↦ Subtype.ext (congrArg (fun x : {s : Fin d →₀ ℕ // ∀ i, s i ≤ n} ↦ x.1) h)
  rw [hcard, ← hfin_dom, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective g hg_inj

/-- The multivariate polynomial algebra `MvPolynomial (Fin d) k` in `d` variables over a field
`k` has Gelfand–Kirillov dimension `d`. -/
theorem gkDim_mvPolynomial_fin (k : Type*) [Field k] (d : ℕ) :
    gkDim k (MvPolynomial (Fin d) k) = (d : EReal) := by
  have _instRingFilt := mvPolynomial_isRingFiltration k d
  have _instExh := mvPolynomial_isExhaustive k d
  have hF_fin : ∀ n : ℕ, Module.Finite k (MvPolynomial.restrictTotalDegree (Fin d) k n) :=
    mvPolynomial_restrictTotalDegree_finite k d
  have hfin1 : Module.Finite k (MvPolynomial.restrictTotalDegree (Fin d) k 1) := hF_fin 1
  have h1V : (1 : MvPolynomial (Fin d) k) ∈ MvPolynomial.restrictTotalDegree (Fin d) k 1 :=
    Algebra.Filtration.one_mem_step (MvPolynomial.restrictTotalDegree (Fin d) k) 1
  have hpow_eq : ∀ n : ℕ, MvPolynomial.restrictTotalDegree (Fin d) k 1 ^ n =
      MvPolynomial.restrictTotalDegree (Fin d) k n := fun n ↦ by
    refine le_antisymm (Algebra.Filtration.pow_one_le _ n) ?_
    change MvPolynomial.restrictSupport k {s : Fin d →₀ ℕ | (s.sum fun _ e ↦ e) ≤ n} ≤
      MvPolynomial.restrictTotalDegree (Fin d) k 1 ^ n
    rw [MvPolynomial.restrictSupport_eq_span, Submodule.span_le, Set.image_subset_iff]
    exact fun s hs ↦ mvPolynomial_monomial_mem_one_pow k d n s hs
  have hupper : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (Module.finrank k (MvPolynomial.restrictTotalDegree (Fin d) k n) : ℝ) ≤
        C * (n : ℝ) ^ (d : ℝ) := by
    refine ⟨(2 : ℝ) ^ d, pow_pos (by norm_num) d, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    calc (Module.finrank k (MvPolynomial.restrictTotalDegree (Fin d) k n) : ℝ)
        ≤ ((n + 1 : ℕ) : ℝ) ^ d := by
          exact_mod_cast finrank_mvPolynomial_restrictTotalDegree_le k d n
      _ ≤ (2 * (n : ℝ)) ^ d := by
          gcongr
          push_cast
          linarith
      _ = (2 : ℝ) ^ d * (n : ℝ) ^ (d : ℝ) := by
          rw [mul_pow, Real.rpow_natCast]
  let C_low : ℝ := ((max (d : ℝ) 1) ^ d)⁻¹
  have hmax_pos : (0 : ℝ) < max (d : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_low_pos : 0 < C_low := inv_pos.mpr (pow_pos hmax_pos d)
  have hlower : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      C * (n : ℝ) ^ (d : ℝ) ≤
        (Module.finrank k ↑(MvPolynomial.restrictTotalDegree (Fin d) k 1 ^ n) : ℝ) := by
    refine ⟨C_low, hC_low_pos, fun n _ ↦ ?_⟩
    rw [hpow_eq n]
    have hlow_nat : ((n / d + 1 : ℕ) : ℝ) ^ d ≤
        (Module.finrank k (MvPolynomial.restrictTotalDegree (Fin d) k n) : ℝ) := by
      exact_mod_cast le_finrank_mvPolynomial_restrictTotalDegree k d n
    have hpow_le : C_low * (n : ℝ) ^ (d : ℝ) ≤ ((n / d + 1 : ℕ) : ℝ) ^ d := by
      cases d with
      | zero =>
        simp [C_low]
      | succ d' =>
        have hd_pos : 0 < d' + 1 := Nat.succ_pos d'
        have hd_ge1 : (1 : ℝ) ≤ ((d' + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr hd_pos
        have hlt : n < (d' + 1) * (n / (d' + 1) + 1) := Nat.lt_mul_div_succ n hd_pos
        have hlt_real : (n : ℝ) < ((d' + 1 : ℕ) : ℝ) * ((n / (d' + 1) + 1 : ℕ) : ℝ) := by
          exact_mod_cast hlt
        have hdiv_le : (n : ℝ) / max ((d' + 1 : ℕ) : ℝ) 1 ≤ ((n / (d' + 1) + 1 : ℕ) : ℝ) := by
          rw [max_eq_left hd_ge1]
          exact (div_le_iff₀ (zero_lt_one.trans_le hd_ge1)).mpr (by linarith)
        dsimp only [C_low]
        rw [Real.rpow_natCast, ← inv_pow, mul_comm, ← mul_pow, ← div_eq_mul_inv]
        exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg n) hmax_pos.le) hdiv_le (d' + 1)
    exact hpow_le.trans hlow_nat
  simpa using gkDim_eq_of_filtration (MvPolynomial.restrictTotalDegree (Fin d) k) hF_fin
    (MvPolynomial.restrictTotalDegree (Fin d) k 1) h1V (Nat.cast_nonneg d) hupper hlower

/-- Separation witness (dimension `0`): `gkDim ℚ ℚ = 0`. -/
theorem gkDim_rat_self : gkDim ℚ ℚ = 0 :=
  gkDim_eq_zero_of_finite ℚ ℚ

/-- Separation witness (dimension `1`): `gkDim ℚ ℚ[X] = 1`. -/
theorem gkDim_rat_polynomial : gkDim ℚ ℚ[X] = 1 :=
  gkDim_polynomial ℚ

/-- Separation witness (dimension `3`): `gkDim ℚ (MvPolynomial (Fin 3) ℚ) = 3`. -/
theorem gkDim_rat_mvPolynomial_fin_three : gkDim ℚ (MvPolynomial (Fin 3) ℚ) = 3 := by
  simpa using gkDim_mvPolynomial_fin ℚ 3

end Polynomial

end Algebra
