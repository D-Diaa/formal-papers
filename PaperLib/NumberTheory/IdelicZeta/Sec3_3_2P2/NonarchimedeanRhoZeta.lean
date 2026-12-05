module

public import PaperLib.NumberTheory.LocalField.LocalFourier
public import TauCeti.Analysis.Contour.Residue.SimplePole

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Algebra.Support

/-!
# Non-Archimedean Haar Measure Comparison, $\rho$-Factors, and Local Zeta Continuation

This module develops the foundational non-archimedean local zeta infrastructure over an arbitrary
nonarchimedean local field $K$ with residue cardinality $q = \lvert \kappa_K \rvert$ and conductor
parameter $c \in \mathbb{Z}$:

* **Self-dual additive and Tate multiplicative Haar measures**: `valuationShell`,
  `selfDualAddHaar` ($\nu_K = q^{c/2}\mu_K$), `tateMulHaar`
  ($\mu_K^{\times,\mathrm{Tate}} = (1 - q^{-1}) q^{c/2} \mu_K^\times$), and the exact measure
  comparison $\nu_K = \lvert \cdot \rvert_K\,\mu_K^{\times,\mathrm{Tate}}$ on $K^\times$.
* **Non-archimedean Tate $\rho$-factors**: `rhoNonarchUnramified` and `rhoNonarchRamified`,
  proving entirety of ramified $\rho$-factors, global meromorphy and $2\pi i / \log q$-periodicity
  of the unramified $\rho$-factor, its exact simple-pole locus $-(2\pi i / \log q)\,\mathbb{Z}$,
  and its residue $q^{c/2}(1 - q^{-1}) / \log q$ at $s = 0$.
* **Local zeta integrals and meromorphic continuation**: `nonarchLocalZeta`, `nonarchFourier`,
  entirety for punctured Schwartz functions and ramified smooth characters
  (`nonarchLocalZetaRamified`), and global meromorphic continuation `nonarchLocalZetaMeromorphic`
  for the trivial character with exact simple-pole criterion $f(0) \neq 0$ and residue
  $q^{c/2}(1 - q^{-1})(\log q)^{-1} f(0)$ at $s = 0$.

## Main declarations

* `TauCeti.IdelicZeta.valuationShell`, `TauCeti.IdelicZeta.selfDualAddHaar`,
  `TauCeti.IdelicZeta.tateMulHaar`,
  `TauCeti.IdelicZeta.map_withDensity_tateMulHaar_eq_selfDualAddHaar`,
  `TauCeti.IdelicZeta.integral_mul_normalizedAbsoluteValue_tateMulHaar_eq_integral_selfDualAddHaar`
* `TauCeti.IdelicZeta.rhoNonarchUnramified`, `TauCeti.IdelicZeta.rhoNonarchRamified`,
  `TauCeti.IdelicZeta.differentiable_rhoNonarchRamified`,
  `TauCeti.IdelicZeta.meromorphic_rhoNonarchUnramified`,
  `TauCeti.IdelicZeta.rhoNonarchUnramified_periodic`,
  `TauCeti.IdelicZeta.meromorphicOrderAt_rhoNonarchUnramified_lt_zero_iff`,
  `TauCeti.IdelicZeta.residue_rhoNonarchUnramified_zero`
* `TauCeti.IdelicZeta.nonarchLocalZeta`, `TauCeti.IdelicZeta.nonarchFourier`,
  `TauCeti.IdelicZeta.differentiable_nonarchLocalZeta_of_mem_puncturedLocalSchwartz`,
  `TauCeti.IdelicZeta.nonarchLocalZetaRamified`,
  `TauCeti.IdelicZeta.differentiable_nonarchLocalZetaRamified`,
  `TauCeti.IdelicZeta.nonarchLocalZetaMeromorphic`,
  `TauCeti.IdelicZeta.nonarchLocalZetaMeromorphic_eq_of_re_pos`,
  `TauCeti.IdelicZeta.meromorphic_nonarchLocalZetaMeromorphic`,
  `TauCeti.IdelicZeta.residue_nonarchLocalZetaMeromorphic_zero`,
  `TauCeti.IdelicZeta.meromorphicOrderAt_nonarchLocalZetaMeromorphic_zero_eq_neg_one_iff`
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal NNRat Pointwise Real WithZero

namespace TauCeti.IdelicZeta

/-! ### Residue-Cardinality, Valuation-Ball, and Coset Helpers -/

section FieldHelpers
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private lemma residueCard_gt_one : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])

private lemma residueCard_pos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) :=
  zero_lt_one.trans (residueCard_gt_one (K := K))

private lemma residueCard_ne_zero : (Nat.card 𝓀[K] : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

private lemma one_sub_residueCard_inv_pos : (0 : ℝ) < 1 - (Nat.card 𝓀[K] : ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (residueCard_gt_one (K := K)))

private lemma one_sub_residueCard_inv_ne_zero : (1 : ℂ) - (Nat.card 𝓀[K] : ℂ)⁻¹ ≠ 0 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sub]
  exact Complex.ofReal_ne_zero.mpr (one_sub_residueCard_inv_pos (K := K)).ne'

private lemma log_residueCard_ne_zero : Complex.log (Nat.card 𝓀[K]) ≠ 0 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)]
  exact Complex.ofReal_ne_zero.mpr (Real.log_pos (residueCard_gt_one (K := K))).ne'

private lemma ofReal_rpow_residueCard (r : ℝ) :
    (((Nat.card 𝓀[K] : ℝ) ^ r : ℝ) : ℂ) = (Nat.card 𝓀[K] : ℂ) ^ (r : ℂ) := by
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- `(q ^ n) ^ s = q ^ (n * s)` for integer `n` and complex `s`. -/
theorem ofReal_zpow_residueCard_cpow (n : ℤ) (s : ℂ) :
    ((((Nat.card 𝓀[K] : ℝ) ^ n : ℝ) : ℂ)) ^ s = (Nat.card 𝓀[K] : ℂ) ^ ((n : ℂ) * s) := by
  have him : (Complex.log (Nat.card 𝓀[K]) * (n : ℂ)).im = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _),
      ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [Complex.ofReal_zpow, Complex.ofReal_natCast, ← Complex.cpow_intCast,
    ← Complex.cpow_mul s (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; exact Real.pi_pos.le)]

private lemma ofReal_zpow_q (n : ℤ) :
    ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ n) = (Nat.card 𝓀[K] : ℝ≥0∞) ^ n := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast,
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc,
      ENNReal.ofReal_inv_of_pos (pow_pos (residueCard_pos (K := K)) _),
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- `normalizedAbsoluteValue K` is even: `|-x|_K = |x|_K`. -/
theorem normalizedAbsoluteValue_neg (x : K) :
    normalizedAbsoluteValue K (-x) = normalizedAbsoluteValue K x := by
  have h1 : normalizedAbsoluteValue K (-1 : K) = 1 := by
    have hsq : normalizedAbsoluteValue K (-1 : K) * normalizedAbsoluteValue K (-1 : K) = 1 := by
      rw [← map_mul]; simp
    have hq : (normalizedAbsoluteValue K (-1 : K) : ℚ) ^ 2 = 1 := by
      rw [sq]; exact_mod_cast hsq
    exact NNRat.ext (by
      rw [NNRat.coe_one]
      have h0 : (0 : ℚ) ≤ (normalizedAbsoluteValue K (-1 : K) : ℚ) :=
        (normalizedAbsoluteValue K (-1 : K)).2
      nlinarith)
  rw [neg_eq_neg_one_mul, map_mul, h1, one_mul]

/-- `1 - q ^ z ≠ 0` whenever `Re(z) < 0`. -/
theorem one_sub_residueCard_cpow_ne_zero {z : ℂ} (hz : z.re < 0) :
    1 - (Nat.card 𝓀[K] : ℂ) ^ z ≠ 0 := by
  have hlt : ‖(Nat.card 𝓀[K] : ℂ) ^ z‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos Nat.card_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (residueCard_gt_one (K := K)) hz
  exact sub_ne_zero.mpr fun h ↦ by simp [← h] at hlt

/-- `valuationBall K` is antitone in the radius exponent. -/
theorem valuationBall_antitone : Antitone (valuationBall K) :=
  fun _ _ hmn _ hx ↦ hx.elim Or.inl fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr hmn).trans h)

/-- Every valuation ball `valuationBall K n` is open. -/
theorem isOpen_valuationBall (n : ℤ) : IsOpen (valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  exact valuationBall_eq_smul_integer hϖ n ▸ Valuation.isOpen_integer.smul₀ ((ϖ ^ n : Kˣ).ne_zero)

/-- Every valuation ball `valuationBall K n` is compact. -/
theorem isCompact_valuationBall (n : ℤ) : IsCompact (valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  exact valuationBall_eq_smul_integer hϖ n ▸
    (IsNonarchimedeanLocalField.isCompact_closedBall K 1).image (continuous_const_smul _)

/-- Scaled indicator of a coset of a valuation ball belongs to `localSchwartz K`. -/
theorem smul_coset_indicator_mem_localSchwartz (a : K) (n : ℤ) (α : ℂ) :
    (α • (a +ᵥ valuationBall K n).indicator fun _ ↦ (1 : ℂ)) ∈ localSchwartz K :=
  (localSchwartz K).smul_mem _ (localSchwartz_indicator_isCompact_isOpen
    ((isCompact_valuationBall n).vadd a) ((isOpen_valuationBall n).vadd a) 1)

/-- Unit membership in `valuationBall K n` in terms of `normalizedValuation`. -/
theorem coe_units_mem_valuationBall_iff {n : ℤ} {u : Kˣ} :
    (u : K) ∈ valuationBall K n ↔ n ≤ (normalizedValuation K u).toAdd := by
  rw [mem_valuationBall_iff, or_iff_right u.ne_zero, normalizedValuationWithZero_coe,
    ← ofAdd_toAdd (normalizedValuation K u), ← WithZero.exp_eq_coe_ofAdd, WithZero.exp_le_exp,
    toAdd_ofAdd]

/-- Every neighborhood of `0` in `K` contains a valuation ball. -/
theorem exists_valuationBall_subset_nhds_zero {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∃ n : ℤ, valuationBall K n ⊆ U := by
  let e : K ≃ₜ (Fin 1 → K) := (Homeomorph.funUnique (Fin 1) K).symm
  obtain ⟨n, hn⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero
    (e.symm.continuous.continuousAt.preimage_mem_nhds (show U ∈ 𝓝 (e.symm 0) from hU))
  exact ⟨n, fun x hx ↦ hn (mem_localLatticeBox_iff.mpr fun _ ↦ hx)⟩

/-- Every element of `K` lies in some valuation ball. -/
theorem exists_mem_valuationBall (x : K) : ∃ n : ℤ, x ∈ valuationBall K n :=
  let ⟨n, hn⟩ := exists_mem_localLatticeBox (F := K) (d := 1) (fun _ ↦ x)
  ⟨n, mem_localLatticeBox_iff.mp hn 0⟩

/-- Every compact subset of `K` is contained in some valuation ball. -/
theorem exists_subset_valuationBall_of_isCompact {S : Set K} (hS : IsCompact S) :
    ∃ M : ℤ, S ⊆ valuationBall K M := by
  classical
  obtain ⟨t, -, ht⟩ := hS.elim_nhds_subcover
    (fun x ↦ valuationBall K (exists_mem_valuationBall x).choose)
    fun x _ ↦ (isOpen_valuationBall _).mem_nhds (exists_mem_valuationBall x).choose_spec
  exact ⟨(insert (0 : K) t).inf' (Finset.insert_nonempty _ t)
      (fun x ↦ (exists_mem_valuationBall x).choose),
    fun x hx ↦ let ⟨_, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
      valuationBall_antitone (Finset.inf'_le _ (Finset.mem_insert_of_mem hy)) hxy⟩

/-- Every `f ∈ localSchwartz K` is a finite linear combination of indicators of cosets of a single
valuation ball `valuationBall K n`. -/
theorem exists_coset_sum_of_mem_localSchwartz {f : K → ℂ} (hf : f ∈ localSchwartz K) :
    ∃ (n : ℤ) (s : Finset K),
      f = ∑ a ∈ s, f a • (a +ᵥ valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) := by
  classical
  rcases mem_localSchwartz_iff.mp hf with ⟨hf_lc, hf_supp⟩
  choose m hm using fun x : K ↦ exists_valuationBall_subset_nhds_zero
    (((continuous_const.add continuous_id).continuousAt).preimage_mem_nhds
      (show {y : K | f y = f x} ∈ 𝓝 (x + 0) by rw [add_zero]; exact hf_lc.eventually_eq x))
  obtain ⟨t₀, -, ht₀⟩ := hf_supp.isCompact.elim_nhds_subcover
    (fun x ↦ x +ᵥ valuationBall K (m x)) fun x _ ↦
    ((isOpen_valuationBall (m x)).vadd x).mem_nhds ⟨0, zero_mem_valuationBall _, add_zero x⟩
  let n : ℤ := (insert (0 : K) t₀).sup' (Finset.insert_nonempty _ t₀) m
  have hf_inv (x : K) {u : K} (hu : u ∈ valuationBall K n) : f (x + u) = f x := by
    by_cases hxc : ∃ z ∈ t₀, x ∈ z +ᵥ valuationBall K (m z)
    · rcases hxc with ⟨z, hz, v, hv, rfl⟩
      have hu' := valuationBall_antitone (Finset.le_sup' m (Finset.mem_insert_of_mem hz)) hu
      have h1 : f (z + (v + u)) = f z := hm z (add_mem_valuationBall hv hu')
      have h2 : f (z + v) = f z := hm z hv
      change f ((z + v) + u) = f (z + v)
      rw [add_assoc, h1, h2]
    · have h0 (y : K) (hy : ¬ ∃ z ∈ t₀, y ∈ z +ᵥ valuationBall K (m z)) : f y = 0 :=
        by_contra fun h ↦
          let ⟨z, hz, h⟩ := mem_iUnion₂.mp (ht₀ (subset_tsupport f h)); hy ⟨z, hz, h⟩
      rw [h0 x hxc, h0 (x + u) fun ⟨z, hz, v, hv, hzv⟩ ↦ hxc ⟨z, hz, v + -u,
        add_mem_valuationBall hv (neg_mem_valuationBall
          (valuationBall_antitone (Finset.le_sup' m (Finset.mem_insert_of_mem hz)) hu)),
        by
          change z + (v + -u) = x; change z + v = x + u at hzv
          rw [← add_assoc, hzv]; abel⟩]
  let q : K → K ⧸ valuationBallAddSubgroup K n := QuotientAddGroup.mk
  have hdisc : DiscreteTopology (K ⧸ valuationBallAddSubgroup K n) := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    exact (show q '' valuationBall K n = {0} by
      ext y; simp only [mem_image, mem_singleton_iff]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (QuotientAddGroup.eq_zero_iff x).mpr hx,
        fun hy ↦ hy ▸ ⟨0, zero_mem_valuationBall n, rfl⟩⟩) ▸
      QuotientAddGroup.isOpenMap_coe _ (isOpen_valuationBall n)
  have hfin : (q '' tsupport f).Finite :=
    (hf_supp.isCompact.image continuous_quotient_mk').finite_of_discrete
  choose rep hrep using fun c : K ⧸ valuationBallAddSubgroup K n ↦ Quotient.exists_rep c
  refine ⟨n, hfin.toFinset.image rep, funext fun x ↦ ?_⟩
  have hmem_c (a : K) : x ∈ a +ᵥ valuationBall K n ↔ q a = q x := by
    simp only [mem_vadd_set, vadd_eq_add, q, QuotientAddGroup.eq]
    exact ⟨fun ⟨u, hu, h⟩ ↦ by rwa [← h, neg_add_cancel_left], fun h ↦ ⟨-a + x, h, by abel⟩⟩
  by_cases hqx : q x ∈ hfin.toFinset
  · rw [Finset.sum_apply, Finset.sum_eq_single (rep (q x))]
    · have hxa : x ∈ rep (q x) +ᵥ valuationBall K n := (hmem_c _).mpr (hrep _)
      rw [Pi.smul_apply, Set.indicator_of_mem hxa, smul_eq_mul, mul_one]
      rcases hxa with ⟨u, hu, hxu⟩
      have hxu' : rep (q x) + u = x := hxu
      conv_lhs => rw [← hxu']
      exact hf_inv (rep (q x)) hu
    · intro b hb hne; rcases Finset.mem_image.mp hb with ⟨c, -, rfl⟩
      rw [Pi.smul_apply, Set.indicator_of_notMem (fun h ↦ hne (congrArg rep
        ((hrep c).symm.trans ((hmem_c _).mp h)))), smul_zero]
    · exact fun h ↦ (h (Finset.mem_image_of_mem rep hqx)).elim
  · rw [Finset.sum_apply, Finset.sum_eq_zero fun b hb ↦ by
      rcases Finset.mem_image.mp hb with ⟨c, hc, rfl⟩
      rw [Pi.smul_apply, Set.indicator_of_notMem (fun h ↦ hqx
        (((hrep c).symm.trans ((hmem_c _).mp h)) ▸ hc)), smul_zero]]
    exact by_contra fun hfx ↦ hqx (hfin.mem_toFinset.mpr ⟨x, subset_tsupport f hfx, rfl⟩)
end FieldHelpers

/-! ### Self-Dual Additive and Compatible Multiplicative Haar Measures -/

section HaarMeasures
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Multiplicative valuation shell $V_K(n) = \{u \in K^\times \mid v_K(u) = n\}$. -/
def valuationShell (n : ℤ) : Set Kˣ := {u : Kˣ | (normalizedValuation K u).toAdd = n}

variable {K} in
@[simp, grind =]
theorem mem_valuationShell_iff {n : ℤ} {u : Kˣ} :
    u ∈ valuationShell K n ↔ (normalizedValuation K u).toAdd = n := Iff.rfl

section ShellHelpers
variable {K}

/-- Every multiplicative valuation shell `valuationShell K n` is open. -/
theorem isOpen_valuationShell (n : ℤ) : IsOpen (valuationShell K n) :=
  (show valuationShell K n = (normalizedValuation K) ⁻¹' {Multiplicative.ofAdd n} by
    ext u; simp only [mem_valuationShell_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ Multiplicative.toAdd.injective (h.trans (toAdd_ofAdd _).symm),
      fun h ↦ by rw [h, toAdd_ofAdd]⟩) ▸
    (isOpen_discrete _).preimage (continuous_normalizedValuation K)

/-- Every multiplicative valuation shell `valuationShell K n` is compact. -/
theorem isCompact_valuationShell (n : ℤ) : IsCompact (valuationShell K n) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  have hcoset : valuationShell K n = (ϖ ^ n) • (unitFiltration K 0 : Set Kˣ) := by
    ext u; simp only [mem_valuationShell_iff, mem_smul_set, SetLike.mem_coe,
      ← ker_normalizedValuation, MonoidHom.mem_ker]
    refine ⟨fun hu ↦ ⟨(ϖ ^ n)⁻¹ * u, ?_, by simp [smul_eq_mul]⟩, fun ⟨v, hv, hvu⟩ ↦ by
      subst hvu; rw [smul_eq_mul, map_mul, normalizedValuation_zpow_of_eq_ofAdd_one hϖ, hv,
        mul_one, toAdd_ofAdd]⟩
    rw [map_mul, map_inv, normalizedValuation_zpow_of_eq_ofAdd_one hϖ, ← ofAdd_neg,
      ← ofAdd_toAdd (normalizedValuation K u), hu, ← ofAdd_add, neg_add_cancel, ofAdd_zero]
  exact hcoset ▸ (isCompact_unitFiltration 0).image (continuous_const_smul _)

/-- Distinct valuation shells are disjoint. -/
theorem pairwiseDisjoint_valuationShell : Pairwise (Function.onFun Disjoint (valuationShell K)) :=
  fun _ _ hmn ↦ disjoint_left.mpr fun _ hm hn ↦ hmn (hm.symm.trans hn)

/-- Coercion of units identifies `valuationSphere K n` with `valuationShell K n`. -/
theorem coe_mem_valuationSphere_iff_mem_valuationShell {n : ℤ} {u : Kˣ} :
    (u : K) ∈ valuationSphere K n ↔ u ∈ valuationShell K n := by
  rw [mem_valuationSphere_iff, mem_valuationShell_iff, normalizedValuationWithZero_coe,
    ← ofAdd_toAdd (normalizedValuation K u), ← WithZero.exp_eq_coe_ofAdd, WithZero.exp_inj,
    toAdd_ofAdd]

/-- Value of `normalizedAbsoluteValue K` on `valuationShell K n`. -/
theorem normalizedAbsoluteValue_of_mem_valuationShell {n : ℤ} {u : Kˣ}
    (hu : u ∈ valuationShell K n) :
    (normalizedAbsoluteValue K u : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ (-n : ℤ) := by
  rw [normalizedAbsoluteValue_coe, NNRat.cast_zpow, NNRat.cast_natCast, hu]

/-- Complex power of `normalizedAbsoluteValue K` on `valuationShell K n`. -/
theorem cpow_normalizedAbsoluteValue_of_mem_valuationShell {n : ℤ} {u : Kˣ}
    (hu : u ∈ valuationShell K n) (s : ℂ) :
    ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s = (Nat.card 𝓀[K] : ℂ) ^ (-(n : ℂ) * s) := by
  rw [normalizedAbsoluteValue_of_mem_valuationShell hu, ofReal_zpow_residueCard_cpow]
  push_cast; rfl

private lemma mul_zpow_mem_integralUnitsLocus_iff {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) (M : ℤ) (u : Kˣ) :
    ϖ ^ (-M) * u ∈ integralUnitsLocus K ↔ (u : K) ∈ valuationBall K M := by
  rw [mem_integralUnitsLocus_iff, coe_units_mem_valuationBall_iff, map_mul,
    normalizedValuation_zpow_of_eq_ofAdd_one hϖ, ← ofAdd_toAdd (normalizedValuation K u),
    ← ofAdd_add, toAdd_ofAdd, toAdd_ofAdd]; omega
end ShellHelpers

section SelfDualAdditive
variable [MeasurableSpace K] [BorelSpace K]

/-- Self-dual additive Haar measure $\nu_K = q^{c/2}\,\mu_K$ for conductor $c \in \mathbb{Z}$. -/
def selfDualAddHaar (c : ℤ) : Measure K :=
  ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2)) • localAddHaar K

/-- Defining formula for `selfDualAddHaar`. -/
theorem selfDualAddHaar_def (c : ℤ) :
    selfDualAddHaar K c =
      ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2)) • localAddHaar K := rfl

/-- `selfDualAddHaar K c` is an additive Haar measure on $K$. -/
instance instIsAddHaarMeasureSelfDualAddHaar (c : ℤ) : IsAddHaarMeasure (selfDualAddHaar K c) :=
  IsAddHaarMeasure.nnreal_smul (localAddHaar K)
    (ne_of_gt (Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (residueCard_pos (K := K)) _)))

/-- Exact volume of a valuation ball under `selfDualAddHaar K c`. -/
theorem selfDualAddHaar_real_valuationBall (c n : ℤ) :
    (selfDualAddHaar K c).real (valuationBall K n) = (Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2 - n) := by
  have hq : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := residueCard_pos (K := K)
  rw [Measure.real, selfDualAddHaar, _root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hq _).le, localAddHaar_valuationBall,
    ← ofReal_zpow_q, ENNReal.toReal_ofReal (zpow_nonneg hq.le _), ← Real.rpow_intCast,
    ← Real.rpow_add hq]; push_cast; ring_nf
end SelfDualAdditive

section TateMultiplicative
variable [MeasurableSpace Kˣ] [BorelSpace Kˣ]

/-- Compatible multiplicative Haar measure
$\mu_K^{\times,\mathrm{Tate}} = (1 - q^{-1})\,q^{c/2}\,\mu_K^\times$ on $K^\times$. -/
def tateMulHaar (c : ℤ) : Measure Kˣ :=
  ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * (Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2)) •
    localMulHaar K

/-- Defining formula for `tateMulHaar`. -/
theorem tateMulHaar_def (c : ℤ) :
    tateMulHaar K c =
      ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * (Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2)) •
        localMulHaar K := rfl

/-- `tateMulHaar K c` is a multiplicative Haar measure on $K^\times$. -/
instance instIsHaarMeasureTateMulHaar (c : ℤ) : IsHaarMeasure (tateMulHaar K c) :=
  IsHaarMeasure.nnreal_smul (localMulHaar K)
    (ne_of_gt (Real.toNNReal_pos.mpr (mul_pos (one_sub_residueCard_inv_pos (K := K))
      (Real.rpow_pos_of_pos (residueCard_pos (K := K)) _))))

/-- Real volume of a valuation shell under `tateMulHaar K c`. -/
theorem tateMulHaar_real_valuationShell (c n : ℤ) :
    (tateMulHaar K c).real (valuationShell K n) =
      (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * (Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2) := by
  have hpos := mul_pos (one_sub_residueCard_inv_pos (K := K))
    (Real.rpow_pos_of_pos (residueCard_pos (K := K)) ((c : ℝ) / 2))
  rw [Measure.real, tateMulHaar, _root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hpos.le, valuationShell, localMulHaar_setOf_toAdd_eq, ENNReal.toReal_one,
    mul_one]
end TateMultiplicative

section MeasureComparison
variable {K} [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Kˣ] [BorelSpace Kˣ]

/-- **Exact measure comparison:** pushing forward
$\lvert u \rvert_K\,d\mu_K^{\times,\mathrm{Tate}}(u)$ along `Units.val : Kˣ → K` recovers
`selfDualAddHaar K c` on all Borel sets of $K$. -/
theorem map_withDensity_tateMulHaar_eq_selfDualAddHaar (c : ℤ) :
    ((tateMulHaar K c).withDensity
        (fun u : Kˣ ↦ ((normalizedAbsoluteValue K u : ℝ≥0) : ℝ≥0∞))).map Units.val =
      selfDualAddHaar K c := by
  have hemb : MeasurableEmbedding (Units.val : Kˣ → K) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).measurableEmbedding
  have hshell (n : ℤ) {E : Set Kˣ} (hE : E ⊆ valuationShell K n) :
      localAddHaar K (Units.val '' E) =
        (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-n : ℤ) * (1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹) * localMulHaar K E := by
    obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
    have hE0 : ((ϖ ^ (-n) : Kˣ) • E) ⊆ (unitFiltration K 0 : Set Kˣ) := by
      rintro _ ⟨u, hu, rfl⟩; rw [SetLike.mem_coe, ← ker_normalizedValuation, MonoidHom.mem_ker]
      change normalizedValuation K (ϖ ^ (-n) * u) = 1
      rw [map_mul, normalizedValuation_zpow_of_eq_ofAdd_one hϖ,
        ← ofAdd_toAdd (normalizedValuation K u), hE hu, ← ofAdd_add, neg_add_cancel, ofAdd_zero]
    have himg : Units.val '' E = ((ϖ ^ n : Kˣ) : K) • (Units.val '' ((ϖ ^ (-n) : Kˣ) • E)) := by
      ext x; simp only [mem_image, mem_smul_set, smul_eq_mul]
      exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, h ▸ by
          rw [← Units.val_mul, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]⟩,
        fun ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, h⟩ ↦ ⟨u, hu, h ▸ by
          rw [← Units.val_mul, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]⟩⟩
    have hcast : (normalizedAbsoluteValue K ((ϖ ^ n : Kˣ) : K) : ℝ≥0∞) =
        (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-n : ℤ) := by
      rw [normalizedAbsoluteValue_coe, normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd]
      change (((((Nat.card 𝓀[K] : ℚ≥0) ^ (-n) : ℚ≥0) : ℝ≥0) : ℝ≥0∞)) = _
      rw [NNRat.cast_zpow, NNRat.cast_natCast,
        ENNReal.coe_zpow (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), ENNReal.coe_natCast]
    rw [himg, addHaar_smul_units (localAddHaar K), hcast,
      localAddHaar_image_eq_mul_localMulHaar hE0, measure_smul, mul_assoc]
  ext S hS; rw [Measure.map_apply hemb.measurable hS, withDensity_apply _ (hemb.measurable hS)]
  set E : Set Kˣ := Units.val ⁻¹' S
  have hE_meas : MeasurableSet E := hemb.measurable hS
  have hS_split : selfDualAddHaar K c S = selfDualAddHaar K c (Units.val '' E) := by
    have hdiff : S \ (Units.val '' E) ⊆ ({0} : Set K) := fun x ⟨hxS, hnot⟩ ↦ by_contra fun h ↦ by
      have hx0 : x ≠ 0 := h
      exact hnot ⟨Units.mk0 x hx0, by change ((Units.mk0 x hx0 : Kˣ) : K) ∈ S; rwa [Units.val_mk0],
        Units.val_mk0 hx0⟩
    conv_lhs => rw [← Set.union_sdiff_cancel (image_preimage_subset Units.val S)]
    rw [measure_union disjoint_sdiff_self_right (hS.diff (hemb.measurableSet_image.mpr hE_meas)),
      measure_mono_null hdiff (addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField _ 0),
      add_zero]
  have hE_eq : E = ⋃ n : ℤ, (E ∩ valuationShell K n) := by
    rw [← inter_iUnion, show (⋃ n : ℤ, valuationShell K n) = univ by ext u; simp, inter_univ]
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℤ ↦ E ∩ valuationShell K n) :=
    fun _ _ h ↦ (pairwiseDisjoint_valuationShell h).mono inter_subset_right inter_subset_right
  have hmn (n : ℤ) : MeasurableSet (E ∩ valuationShell K n) :=
    hE_meas.inter (isOpen_valuationShell n).measurableSet
  rw [hS_split, hE_eq, lintegral_iUnion hmn hdisj, image_iUnion,
    measure_iUnion (fun _ _ h ↦ Set.disjoint_image_of_injective Units.val_injective (hdisj h))
      (fun n ↦ hemb.measurableSet_image.mpr (hmn n))]
  refine tsum_congr fun n ↦ ?_
  have hc : ∀ u ∈ E ∩ valuationShell K n,
      ((normalizedAbsoluteValue K u : ℝ≥0) : ℝ≥0∞) = (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-n : ℤ) := fun u hu ↦
    by rw [← ENNReal.ofReal_coe_nnreal]; change ENNReal.ofReal (normalizedAbsoluteValue K u : ℝ) = _
       rw [normalizedAbsoluteValue_of_mem_valuationShell hu.2, ofReal_zpow_q]
  rw [setLIntegral_congr_fun (hmn n) hc, setLIntegral_const, tateMulHaar, selfDualAddHaar,
    _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, hshell n inter_subset_right,
    ENNReal.ofReal_mul (one_sub_residueCard_inv_pos (K := K)).le,
    ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos (residueCard_pos (K := K)), ENNReal.ofReal_natCast]
  ring

/-- Measure-comparison integral identity for any `AEStronglyMeasurable` function on `K`. -/
theorem integral_mul_abs_tateMulHaar_eq_selfDualAddHaar
    (c : ℤ) {g : K → ℂ} (hg : AEStronglyMeasurable g (selfDualAddHaar K c)) :
    ∫ u : Kˣ, g (u : K) * ((normalizedAbsoluteValue K u : ℝ) : ℂ) ∂(tateMulHaar K c) =
      ∫ x : K, g x ∂(selfDualAddHaar K c) := by
  have hemb : MeasurableEmbedding (Units.val : Kˣ → K) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).measurableEmbedding
  have hmeas : Measurable (fun u : Kˣ ↦ (normalizedAbsoluteValue K u : ℝ≥0)) :=
    (show (fun u : Kˣ ↦ (normalizedAbsoluteValue K u : ℝ≥0)) = (fun m : Multiplicative ℤ ↦
      ((Nat.card 𝓀[K] : ℚ≥0) ^ (-m.toAdd) : ℝ≥0)) ∘ normalizedValuation K by
      ext u; simp [normalizedAbsoluteValue_coe]) ▸
      (continuous_of_discreteTopology.comp (continuous_normalizedValuation K)).measurable
  have hmap := map_withDensity_tateMulHaar_eq_selfDualAddHaar (K := K) c
  rw [← hmap, integral_map hemb.measurable.aemeasurable (hmap.symm ▸ hg),
    integral_withDensity_eq_integral_smul hmeas]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  change g (u : K) * ((normalizedAbsoluteValue K u : ℝ) : ℂ) =
    (normalizedAbsoluteValue K u : ℝ≥0) • g (u : K)
  rw [NNReal.smul_def, Complex.real_smul, mul_comm]; rfl

/-- **Measure-comparison integral identity on $C_c^\infty(K)$:**
$\int_{K^\times} f(u)\,\lvert u \rvert_K\,d\mu_K^{\times,\mathrm{Tate}}(u)
  = \int_K f(x)\,d\nu_K(x)$. -/
theorem integral_mul_normalizedAbsoluteValue_tateMulHaar_eq_integral_selfDualAddHaar
    (c : ℤ) {f : K → ℂ} (hf : f ∈ localSchwartz K) :
    ∫ u : Kˣ, f (u : K) * ((normalizedAbsoluteValue K u : ℝ) : ℂ) ∂(tateMulHaar K c) =
      ∫ x : K, f x ∂(selfDualAddHaar K c) :=
  integral_mul_abs_tateMulHaar_eq_selfDualAddHaar c hf.1.continuous.aestronglyMeasurable
end MeasureComparison
end HaarMeasures

/-! ### Non-Archimedean Tate $\rho$-Factors: Periodicity, Poles, and Residues -/

section NonarchRhoFactors
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Unramified non-archimedean Tate $\rho$-factor
$\rho_K(s) = q^{-c(s - 1/2)}\,\frac{1 - q^{s - 1}}{1 - q^{-s}}$. -/
def rhoNonarchUnramified (c : ℤ) (s : ℂ) : ℂ :=
  (Nat.card 𝓀[K] : ℂ) ^ (-(c : ℂ) * (s - 1 / 2)) *
    ((1 - (Nat.card 𝓀[K] : ℂ) ^ (s - 1)) / (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)))

/-- Defining formula for `rhoNonarchUnramified`. -/
theorem rhoNonarchUnramified_def (c : ℤ) (s : ℂ) :
    rhoNonarchUnramified K c s =
      (Nat.card 𝓀[K] : ℂ) ^ (-(c : ℂ) * (s - 1 / 2)) *
        ((1 - (Nat.card 𝓀[K] : ℂ) ^ (s - 1)) / (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s))) := rfl

/-- Ramified non-archimedean Tate $\rho$-factor
$\rho_{K,\chi}(s) = q^{(f_\chi - c)(s - 1/2)}\,\rho_0$. -/
def rhoNonarchRamified (c : ℤ) (fχ : ℕ) (ρ₀ : ℂ) (s : ℂ) : ℂ :=
  (Nat.card 𝓀[K] : ℂ) ^ (((fχ : ℂ) - (c : ℂ)) * (s - 1 / 2)) * ρ₀

/-- Defining formula for `rhoNonarchRamified`. -/
theorem rhoNonarchRamified_def (c : ℤ) (fχ : ℕ) (ρ₀ : ℂ) (s : ℂ) :
    rhoNonarchRamified K c fχ ρ₀ s =
      (Nat.card 𝓀[K] : ℂ) ^ (((fχ : ℂ) - (c : ℂ)) * (s - 1 / 2)) * ρ₀ := rfl

/-- Every ramified non-archimedean Tate $\rho$-factor is entire. -/
@[fun_prop]
theorem differentiable_rhoNonarchRamified (c : ℤ) (fχ : ℕ) (ρ₀ : ℂ) :
    Differentiable ℂ (rhoNonarchRamified K c fχ ρ₀) :=
  (Differentiable.const_cpow
    ((differentiable_const _).mul (differentiable_id.sub (differentiable_const _)))
    (Or.inl (residueCard_ne_zero (K := K)))).mul (differentiable_const ρ₀)

/-- A ramified non-archimedean Tate $\rho$-factor has no poles anywhere. -/
theorem meromorphicOrderAt_rhoNonarchRamified_nonneg (c : ℤ) (fχ : ℕ) (ρ₀ s : ℂ) :
    0 ≤ meromorphicOrderAt (rhoNonarchRamified K c fχ ρ₀) s :=
  ((differentiable_rhoNonarchRamified K c fχ ρ₀).analyticAt s).meromorphicOrderAt_nonneg

/-- Every ramified non-archimedean Tate $\rho$-factor has zero residue everywhere. -/
@[simp]
theorem residue_rhoNonarchRamified (c : ℤ) (fχ : ℕ) (ρ₀ s : ℂ) :
    TauCeti.Contour.residue (rhoNonarchRamified K c fχ ρ₀) s = 0 :=
  TauCeti.Contour.residue_eq_zero_of_analyticAt
    ((differentiable_rhoNonarchRamified K c fχ ρ₀).analyticAt s)

private lemma diff_one_sub_q_neg :
    Differentiable ℂ (fun s : ℂ ↦ (1 : ℂ) - (Nat.card 𝓀[K] : ℂ) ^ (-s)) :=
  (differentiable_const 1).sub
    (Differentiable.const_cpow differentiable_id.neg (Or.inl (residueCard_ne_zero (K := K))))

private lemma diff_rho_num (c : ℤ) :
    Differentiable ℂ (fun s : ℂ ↦ (Nat.card 𝓀[K] : ℂ) ^ (-(c : ℂ) * (s - 1 / 2)) *
      (1 - (Nat.card 𝓀[K] : ℂ) ^ (s - 1))) :=
  (Differentiable.const_cpow ((differentiable_const _).mul (differentiable_id.sub
    (differentiable_const _))) (Or.inl (residueCard_ne_zero (K := K)))).mul
      ((differentiable_const 1).sub
        (Differentiable.const_cpow (differentiable_id.sub (differentiable_const 1))
          (Or.inl (residueCard_ne_zero (K := K)))))

private lemma rhoNonarchUnramified_eq_div (c : ℤ) :
    rhoNonarchUnramified K c = (fun z : ℂ ↦ (Nat.card 𝓀[K] : ℂ) ^ (-(c : ℂ) * (z - 1 / 2)) *
      (1 - (Nat.card 𝓀[K] : ℂ) ^ (z - 1))) / fun z : ℂ ↦ 1 - (Nat.card 𝓀[K] : ℂ) ^ (-z) := by
  ext z; simp [rhoNonarchUnramified, mul_div_assoc]

private lemma hasDerivAt_one_sub_q_neg {s : ℂ} (hs : 1 - (Nat.card 𝓀[K] : ℂ) ^ (-s) = 0) :
    HasDerivAt (fun z : ℂ ↦ (1 : ℂ) - (Nat.card 𝓀[K] : ℂ) ^ (-z))
      (Complex.log (Nat.card 𝓀[K])) s := by
  refine ((hasDerivAt_const s (1 : ℂ)).sub
    (HasDerivAt.const_cpow (hasDerivAt_id s).neg
      (Or.inl (residueCard_ne_zero (K := K))))).congr_deriv ?_
  simp only [Pi.neg_apply, id_eq, (sub_eq_zero.mp hs).symm]; ring

/-- `rhoNonarchUnramified K c` is globally meromorphic on $\mathbb{C}$. -/
@[fun_prop]
theorem meromorphic_rhoNonarchUnramified (c : ℤ) : Meromorphic (rhoNonarchUnramified K c) :=
  fun s ↦ rhoNonarchUnramified_eq_div K c ▸ ((diff_rho_num K c).analyticAt s).meromorphicAt.div
    ((diff_one_sub_q_neg K).analyticAt s).meromorphicAt

/-- Periodicity of `rhoNonarchUnramified K c` with period $2\pi i / \log q$. -/
theorem rhoNonarchUnramified_periodic (c : ℤ) (s : ℂ) :
    rhoNonarchUnramified K c (s + 2 * Real.pi * Complex.I / Complex.log (Nat.card 𝓀[K])) =
      rhoNonarchUnramified K c s := by
  have hq : (Nat.card 𝓀[K] : ℂ) ≠ 0 := residueCard_ne_zero (K := K)
  set T : ℂ := 2 * Real.pi * Complex.I / Complex.log (Nat.card 𝓀[K])
  have hsh (z : ℂ) (m : ℤ) : (Nat.card 𝓀[K] : ℂ) ^ (z + (m : ℂ) * T) = (Nat.card 𝓀[K] : ℂ) ^ z := by
    have hexp : Complex.exp (Complex.log (Nat.card 𝓀[K]) * ((m : ℂ) * T)) = 1 :=
      Complex.exp_eq_one_iff.mpr ⟨m, by
        simp only [T]
        field_simp [log_residueCard_ne_zero (K := K)]⟩
    rw [Complex.cpow_def_of_ne_zero hq, Complex.cpow_def_of_ne_zero hq, mul_add, Complex.exp_add,
      hexp, mul_one]
  rw [rhoNonarchUnramified, rhoNonarchUnramified,
    show -(c : ℂ) * (s + T - 1 / 2) = -(c : ℂ) * (s - 1 / 2) + ((-c : ℤ) : ℂ) * T by
      push_cast; ring,
    show s + T - 1 = (s - 1) + ((1 : ℤ) : ℂ) * T by push_cast; ring,
    show -(s + T) = -s + ((-1 : ℤ) : ℂ) * T by push_cast; ring, hsh _ (-c), hsh _ 1, hsh _ (-1)]

/-- Every pole $s_k = -2\pi i k / \log q$ of `rhoNonarchUnramified K c` is simple. -/
theorem meromorphicOrderAt_rhoNonarchUnramified_pole (c k : ℤ) :
    meromorphicOrderAt (rhoNonarchUnramified K c)
      (-(2 * Real.pi * k : ℝ) * Complex.I / Complex.log (Nat.card 𝓀[K])) = -1 := by
  set s := -(2 * Real.pi * k : ℝ) * Complex.I / Complex.log (Nat.card 𝓀[K])
  have hq : (Nat.card 𝓀[K] : ℂ) ≠ 0 := residueCard_ne_zero (K := K)
  have hs0 : 1 - (Nat.card 𝓀[K] : ℂ) ^ (-s) = 0 :=
    (one_sub_residueCard_cpow_neg_eq_zero_iff K s).mpr ⟨k, rfl⟩
  have hqp : (Nat.card 𝓀[K] : ℂ) ^ s = 1 := by
    have hm : (Nat.card 𝓀[K] : ℂ) ^ s * (Nat.card 𝓀[K] : ℂ) ^ (-s) = 1 := by
      rw [← Complex.cpow_add _ _ hq, add_neg_cancel, Complex.cpow_zero]
    rwa [(sub_eq_zero.mp hs0).symm, mul_one] at hm
  have hnum : (Nat.card 𝓀[K] : ℂ) ^ (-(c : ℂ) * (s - 1 / 2)) *
      (1 - (Nat.card 𝓀[K] : ℂ) ^ (s - 1)) ≠ 0 :=
    mul_ne_zero (by rw [Complex.cpow_def_of_ne_zero hq]; exact Complex.exp_ne_zero _) (by
      rw [show s - 1 = s + (-1) by ring, Complex.cpow_add _ _ hq, hqp, one_mul,
        Complex.cpow_neg_one]; exact one_sub_residueCard_inv_ne_zero (K := K))
  have hden : meromorphicOrderAt (fun z : ℂ ↦ (1 : ℂ) - (Nat.card 𝓀[K] : ℂ) ^ (-z)) s = 1 := by
    rw [((diff_one_sub_q_neg K).analyticAt s).meromorphicOrderAt_eq,
      ((diff_one_sub_q_neg K).analyticAt s).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hs0
        ((hasDerivAt_one_sub_q_neg K hs0).deriv.symm ▸ log_residueCard_ne_zero (K := K))]; simp
  rw [rhoNonarchUnramified_eq_div, div_eq_mul_inv,
    meromorphicOrderAt_mul_of_ne_zero ((diff_rho_num K c).analyticAt s) hnum,
    meromorphicOrderAt_inv, hden]

/-- Exact pole classification for `rhoNonarchUnramified K c`. -/
theorem meromorphicOrderAt_rhoNonarchUnramified_lt_zero_iff (c : ℤ) (s : ℂ) :
    meromorphicOrderAt (rhoNonarchUnramified K c) s < 0 ↔
      ∃ k : ℤ, s = -(2 * Real.pi * k : ℝ) * Complex.I / Complex.log (Nat.card 𝓀[K]) := by
  refine ⟨fun hlt ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ (meromorphicOrderAt_rhoNonarchUnramified_pole K c k ▸
    WithTop.coe_lt_coe.mpr (by norm_num : (-1 : ℤ) < 0))⟩
  rw [← one_sub_residueCard_cpow_neg_eq_zero_iff K s]; by_contra hne
  exact hlt.not_ge (rhoNonarchUnramified_eq_div K c ▸ (((diff_rho_num K c).analyticAt s).div
    ((diff_one_sub_q_neg K).analyticAt s) hne).meromorphicOrderAt_nonneg)

/-- **Residue of `rhoNonarchUnramified K c` at $s = 0$:**
$\mathrm{Res}_{s=0}\,\rho_K(s) = q^{c/2}\,(1 - q^{-1}) / \log q$. -/
theorem residue_rhoNonarchUnramified_zero (c : ℤ) :
    TauCeti.Contour.residue (rhoNonarchUnramified K c) 0 =
      (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2) : ℝ) : ℂ) *
        ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) / Complex.log (Nat.card 𝓀[K])) := by
  have hv0 : (Nat.card 𝓀[K] : ℂ) ^ (-(c : ℂ) * ((0 : ℂ) - 1 / 2)) *
      (1 - (Nat.card 𝓀[K] : ℂ) ^ ((0 : ℂ) - 1)) =
      (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2) : ℝ) : ℂ) * (1 - (Nat.card 𝓀[K] : ℂ)⁻¹) := by
    rw [zero_sub, zero_sub, Complex.cpow_neg_one, ofReal_rpow_residueCard]
    congr 2; push_cast; ring
  have h1 := (((diff_rho_num K c).continuous.continuousAt (x := 0)).tendsto.mono_left
    nhdsWithin_le_nhds).mul (tendsto_mul_localEulerFactor_nhdsNE_zero K)
  rw [hv0] at h1
  rw [TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphic_rhoNonarchUnramified K c 0)
    (h1.congr fun s ↦ by
      simp only [sub_zero, rhoNonarchUnramified, localEulerFactor_def, div_eq_mul_inv]; ring),
    mul_assoc, ← div_eq_mul_inv]
end NonarchRhoFactors

/-! ### Local Zeta Function, Punctured and Ramified Entirety -/

section LocalZetaAndRamified
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Non-archimedean local zeta integral
$Z_K(f, \chi, s) = \int_{K^\times} f(u)\,\chi(u)\,\lvert u \rvert_K^s\,
d\mu_K^{\times,\mathrm{Tate}}$. -/
def nonarchLocalZeta [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    (c : ℤ) (f : K → ℂ) (χ : Kˣ →* ℂˣ) (s : ℂ) : ℂ :=
  ∫ u : Kˣ, f (u : K) * (χ u : ℂ) * ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s ∂(tateMulHaar K c)

/-- Defining formula for `nonarchLocalZeta`. -/
theorem nonarchLocalZeta_def [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    (c : ℤ) (f : K → ℂ) (χ : Kˣ →* ℂˣ) (s : ℂ) :
    nonarchLocalZeta K c f χ s =
      ∫ u : Kˣ, f (u : K) * (χ u : ℂ) * ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s
        ∂(tateMulHaar K c) := rfl

/-- One-dimensional self-dual local Fourier transform
$(\mathcal{F}_\psi f)(y) = \int_K f(x)\,\psi(x y)\,d\nu_K(x)$. -/
def nonarchFourier [MeasurableSpace K] [BorelSpace K]
    (ψ : AddChar K ℂ) (c : ℤ) (f : K → ℂ) (y : K) : ℂ :=
  ∫ x : K, f x * ψ (x * y) ∂(selfDualAddHaar K c)

/-- Defining formula for `nonarchFourier`. -/
theorem nonarchFourier_def [MeasurableSpace K] [BorelSpace K]
    (ψ : AddChar K ℂ) (c : ℤ) (f : K → ℂ) (y : K) :
    nonarchFourier K ψ c f y = ∫ x : K, f x * ψ (x * y) ∂(selfDualAddHaar K c) := rfl

variable {K}
private lemma diff_finset_sum_q_cpow (t : Finset ℤ) (a : ℤ → ℂ) :
    Differentiable ℂ (fun s : ℂ ↦ ∑ m ∈ t, a m * (Nat.card 𝓀[K] : ℂ) ^ (-(m : ℂ) * s)) :=
  Differentiable.fun_sum fun _ _ ↦ (differentiable_const _).mul
    (Differentiable.const_cpow ((differentiable_const _).mul differentiable_id)
      (Or.inl (residueCard_ne_zero (K := K))))

private lemma exists_shell_bounds_punctured {g : K → ℂ} (hg : g ∈ puncturedLocalSchwartz K) :
    ∃ (M₁ M₂ : ℤ), ∀ u : Kˣ, g (u : K) ≠ 0 →
      M₁ ≤ (normalizedValuation K u).toAdd ∧ (normalizedValuation K u).toAdd ≤ M₂ := by
  obtain ⟨M₁, hM₁⟩ := exists_subset_valuationBall_of_isCompact hg.1.2.isCompact
  obtain ⟨M₂, hM₂⟩ :=
    exists_valuationBall_subset_nhds_zero ((isClosed_tsupport g).isOpen_compl.mem_nhds hg.2)
  refine ⟨M₁, M₂, fun u hu ↦ ⟨coe_units_mem_valuationBall_iff.mp (hM₁ (subset_tsupport g hu)), ?_⟩⟩
  by_contra hgt; push Not at hgt
  exact hM₂ (coe_units_mem_valuationBall_iff.mpr hgt.le) (subset_tsupport g hu)

private lemma continuous_cpow_abs_units (s : ℂ) :
    Continuous (fun u : Kˣ ↦ ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s) :=
  (show (fun u : Kˣ ↦ ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s) =
    (fun m : Multiplicative ℤ ↦ ((((Nat.card 𝓀[K] : ℚ≥0) ^ (-m.toAdd) : ℚ≥0) : ℝ) : ℂ) ^ s) ∘
      normalizedValuation K by ext u; simp [normalizedAbsoluteValue_coe]) ▸
    continuous_of_discreteTopology.comp (continuous_normalizedValuation K)

section WithMulHaar
variable [MeasurableSpace Kˣ] [BorelSpace Kˣ]

/-- Scalar homogeneity of `nonarchLocalZeta`. -/
theorem nonarchLocalZeta_smul (c : ℤ) (α : ℂ) (f : K → ℂ) (χ : Kˣ →* ℂˣ) (s : ℂ) :
    nonarchLocalZeta K c (α • f) χ s = α * nonarchLocalZeta K c f χ s := by
  rw [nonarchLocalZeta, nonarchLocalZeta, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; ring)

private lemma integrable_punctured (c : ℤ) {g : K → ℂ} (hg : g ∈ puncturedLocalSchwartz K)
    {χ : Kˣ →* ℂˣ} (hχ : Continuous χ) (s : ℂ) :
    Integrable (fun u : Kˣ ↦ g (u : K) * (χ u : ℂ) *
      ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s) (tateMulHaar K c) := by
  obtain ⟨M₁, M₂, hM⟩ := exists_shell_bounds_punctured hg
  exact (((hg.1.1.continuous.comp Units.continuous_val).mul (Units.continuous_val.comp hχ)).mul
    (continuous_cpow_abs_units s)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      ((Finset.Icc M₁ M₂).isCompact_biUnion fun m _ ↦ isCompact_valuationShell m) fun u hu ↦
        mem_biUnion (Finset.mem_Icc.mpr (hM u fun h0 ↦ hu (by simp [h0]))) rfl)

/-- **Punctured Schwartz entirety:** $s \mapsto Z_K(g, \chi, s)$ is entire for
$g \in C_c^\infty(K \setminus \{0\})$ and continuous $\chi : K^\times \to \mathbb{C}^\times$. -/
theorem differentiable_nonarchLocalZeta_of_mem_puncturedLocalSchwartz
    (c : ℤ) {g : K → ℂ} (hg : g ∈ puncturedLocalSchwartz K) {χ : Kˣ →* ℂˣ} (hχ : Continuous χ) :
    Differentiable ℂ (nonarchLocalZeta K c g χ) := by
  obtain ⟨M₁, M₂, hM⟩ := exists_shell_bounds_punctured hg
  have hsum : nonarchLocalZeta K c g χ = fun s : ℂ ↦ ∑ m ∈ Finset.Icc M₁ M₂,
      (∫ u in valuationShell K m, g (u : K) * (χ u : ℂ) ∂(tateMulHaar K c)) *
        (Nat.card 𝓀[K] : ℂ) ^ (-(m : ℂ) * s) := by
    ext s; rw [nonarchLocalZeta]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ m ∈ Finset.Icc M₁ M₂,
          valuationShell K m) fun u hu ↦ by_contra fun hne ↦ hu (mem_biUnion
            (Finset.mem_Icc.mpr (hM u fun h0 ↦ hne (by simp [h0]))) rfl),
      integral_biUnion_finset (Finset.Icc M₁ M₂) (fun m _ ↦ (isOpen_valuationShell m).measurableSet)
        (fun _ _ _ _ h ↦ pairwiseDisjoint_valuationShell h)
        (fun m _ ↦ (integrable_punctured c hg hχ s).integrableOn)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [setIntegral_congr_fun (isOpen_valuationShell m).measurableSet
        (fun u hu ↦ by rw [cpow_normalizedAbsoluteValue_of_mem_valuationShell hu s]),
      integral_mul_const]
  exact hsum ▸ diff_finset_sum_q_cpow _ _

/-- A punctured Schwartz local zeta integral has zero residue everywhere. -/
theorem residue_nonarchLocalZeta_of_mem_puncturedLocalSchwartz
    (c : ℤ) {g : K → ℂ} (hg : g ∈ puncturedLocalSchwartz K) {χ : Kˣ →* ℂˣ} (hχ : Continuous χ)
    (s : ℂ) : TauCeti.Contour.residue (nonarchLocalZeta K c g χ) s = 0 :=
  TauCeti.Contour.residue_eq_zero_of_analyticAt
    ((differentiable_nonarchLocalZeta_of_mem_puncturedLocalSchwartz c hg hχ).analyticAt s)

private lemma setIntegral_shell_char_eq_zero (c : ℤ) {χ : Kˣ →* ℂˣ}
    (hram : ∃ v ∈ unitFiltration K 0, χ v ≠ 1) (m : ℤ) :
    ∫ u in valuationShell K m, (χ u : ℂ) ∂(tateMulHaar K c) = 0 := by
  rcases hram with ⟨v, hv, hχv⟩
  have hv1 : normalizedValuation K v = 1 := (ker_normalizedValuation K).ge hv
  have hshift : (χ v : ℂ) * ∫ u in valuationShell K m, (χ u : ℂ) ∂(tateMulHaar K c) =
      ∫ u in valuationShell K m, (χ u : ℂ) ∂(tateMulHaar K c) := by
    rw [← integral_const_mul, ← integral_indicator (isOpen_valuationShell m).measurableSet,
      ← integral_indicator (isOpen_valuationShell m).measurableSet]
    have hind (u : Kˣ) : (valuationShell K m).indicator (fun w ↦ (χ v : ℂ) * (χ w : ℂ)) u =
        (valuationShell K m).indicator (fun w ↦ (χ w : ℂ)) (v * u) := by
      have hm : u ∈ valuationShell K m ↔ v * u ∈ valuationShell K m := by simp [hv1]
      by_cases hu : u ∈ valuationShell K m
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hm.mp hu), ← Units.val_mul, ← map_mul]
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hm.mpr hu)]
    simp_rw [hind]; exact integral_mul_left_eq_self _ v
  exact (mul_eq_zero.mp (show ((χ v : ℂ) - 1) * _ = 0 by
    linear_combination hshift)).resolve_left (sub_ne_zero.mpr fun h ↦ hχv (Units.ext h))

variable (K) in
/-- Shell-sum analytic continuation of $Z_K(f, \chi, s)$ over valuation shells $V_K(m)$; entire
for ramified characters and equal to `nonarchLocalZeta K c f χ` on $\mathrm{Re}(s) > 0$. -/
def nonarchLocalZetaRamified (c : ℤ) (f : K → ℂ) (χ : Kˣ →* ℂˣ) (s : ℂ) : ℂ :=
  ∑' m : ℤ, ∫ u in valuationShell K m,
    f (u : K) * (χ u : ℂ) * ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s ∂(tateMulHaar K c)

variable (K) in
/-- Defining formula for `nonarchLocalZetaRamified`. -/
theorem nonarchLocalZetaRamified_def (c : ℤ) (f : K → ℂ) (χ : Kˣ →* ℂˣ) (s : ℂ) :
    nonarchLocalZetaRamified K c f χ s =
      ∑' m : ℤ, ∫ u in valuationShell K m,
        f (u : K) * (χ u : ℂ) * ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s
          ∂(tateMulHaar K c) := rfl

private lemma measurableSet_integralUnitsLocus : MeasurableSet (integralUnitsLocus K) :=
  (show integralUnitsLocus K = ⋃ n : ℕ, valuationShell K (n : ℤ) by
    ext u; simp only [mem_integralUnitsLocus_iff, mem_iUnion, mem_valuationShell_iff]
    exact ⟨fun h ↦ ⟨(normalizedValuation K u).toAdd.toNat, (Int.toNat_of_nonneg h).symm⟩,
      fun ⟨n, hn⟩ ↦ hn ▸ Int.natCast_nonneg n⟩) ▸
    MeasurableSet.iUnion fun n ↦ (isOpen_valuationShell (n : ℤ)).measurableSet

/-- Integrability of the non-archimedean local zeta integrand on $\mathrm{Re}(s) > 0$. -/
theorem integrable_nonarchLocalZeta_of_re_pos (c : ℤ) {f : K → ℂ} (hf : f ∈ localSchwartz K)
    {χ : Kˣ →* ℂˣ} (hχ_cont : Continuous χ) (hχ_unit : ∀ u, ‖(χ u : ℂ)‖ = 1)
    {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun u : Kˣ ↦ f (u : K) * (χ u : ℂ) *
      ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s) (tateMulHaar K c) := by
  obtain ⟨M, hM⟩ := exists_subset_valuationBall_of_isCompact hf.2.isCompact
  obtain ⟨C, hC⟩ := hf.2.isCompact.exists_bound_of_continuousOn hf.1.continuous.continuousOn
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  have h0 : IntegrableOn (fun u : Kˣ ↦ ‖((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s‖)
      (integralUnitsLocus K) (localMulHaar K) :=
    ((integrableOn_cpow_normalizedAbsoluteValue_iff (K := K) s).mpr hs).norm
  have h1 := ((h0.integrable_indicator measurableSet_integralUnitsLocus).const_mul
    ‖((normalizedAbsoluteValue K ((ϖ ^ M : Kˣ) : K) : ℝ) : ℂ) ^ s‖).comp_mul_left (ϖ ^ (-M))
  have hint_ball : Integrable (fun u : Kˣ ↦
      ((valuationBall K M).indicator (fun _ ↦ (1 : ℝ)) (u : K)) *
        ‖((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s‖) (tateMulHaar K c) :=
    (h1.smul_measure ENNReal.ofReal_ne_top).congr (Eventually.of_forall fun u ↦ by
      dsimp only
      have hm := mul_zpow_mem_integralUnitsLocus_iff hϖ M u
      by_cases hu : (u : K) ∈ valuationBall K M
      · rw [Set.indicator_of_mem (hm.mpr hu), Set.indicator_of_mem hu, one_mul, ← norm_mul,
          ← Complex.mul_cpow_ofReal_nonneg (NNRat.cast_nonneg _) (NNRat.cast_nonneg _),
          ← Complex.ofReal_mul, ← NNRat.cast_mul, ← map_mul, ← Units.val_mul, ← mul_assoc,
          ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
      · rw [Set.indicator_of_notMem (mt hm.mp hu), Set.indicator_of_notMem hu, mul_zero, zero_mul])
  refine (hint_ball.const_mul (max C 0)).mono' (((hf.1.continuous.comp Units.continuous_val).mul
    (Units.continuous_val.comp hχ_cont)).mul (continuous_cpow_abs_units s)).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  by_cases hu : (u : K) ∈ tsupport f
  · rw [norm_mul, norm_mul, hχ_unit u, mul_one, Set.indicator_of_mem (hM hu), one_mul]
    exact mul_le_mul_of_nonneg_right ((hC _ hu).trans (le_max_left C 0)) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hu, zero_mul, zero_mul, norm_zero]
    exact mul_nonneg (le_max_right C 0) (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (norm_nonneg _))

/-- On $\mathrm{Re}(s) > 0$, `nonarchLocalZetaRamified K c f χ s` equals
`nonarchLocalZeta K c f χ s`. -/
theorem nonarchLocalZetaRamified_eq_of_re_pos (c : ℤ) {f : K → ℂ} (hf : f ∈ localSchwartz K)
    {χ : Kˣ →* ℂˣ} (hχ_cont : Continuous χ) (hχ_unit : ∀ u, ‖(χ u : ℂ)‖ = 1)
    {s : ℂ} (hs : 0 < s.re) :
    nonarchLocalZetaRamified K c f χ s = nonarchLocalZeta K c f χ s := by
  have huniv : (⋃ n : ℤ, valuationShell K n) = univ := by ext u; simp
  rw [nonarchLocalZetaRamified, nonarchLocalZeta, ← setIntegral_univ, ← huniv,
    integral_iUnion (fun m ↦ (isOpen_valuationShell m).measurableSet)
      pairwiseDisjoint_valuationShell
      (huniv ▸ (integrable_nonarchLocalZeta_of_re_pos c hf hχ_cont hχ_unit hs).integrableOn)]

/-- **Ramified character entirety:** for $f \in C_c^\infty(K)$ and $\chi$ nontrivial on
$U_K^{(0)}$, `nonarchLocalZetaRamified K c f χ` is entire on $\mathbb{C}$. -/
theorem differentiable_nonarchLocalZetaRamified (c : ℤ) {f : K → ℂ} (hf : f ∈ localSchwartz K)
    {χ : Kˣ →* ℂˣ} (hram : ∃ v ∈ unitFiltration K 0, χ v ≠ 1) :
    Differentiable ℂ (nonarchLocalZetaRamified K c f χ) := by
  obtain ⟨M, hM⟩ := exists_subset_valuationBall_of_isCompact hf.2.isCompact
  obtain ⟨N, hN⟩ := exists_valuationBall_subset_nhds_zero (hf.1.eventually_eq 0)
  have hsum : nonarchLocalZetaRamified K c f χ = fun s : ℂ ↦ ∑ m ∈ Finset.Ico M N,
      (∫ u in valuationShell K m, f (u : K) * (χ u : ℂ) ∂(tateMulHaar K c)) *
        (Nat.card 𝓀[K] : ℂ) ^ (-(m : ℂ) * s) := by
    ext s; rw [nonarchLocalZetaRamified, tsum_eq_sum (s := Finset.Ico M N)]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [setIntegral_congr_fun (isOpen_valuationShell m).measurableSet
          (fun u hu ↦ by rw [cpow_normalizedAbsoluteValue_of_mem_valuationShell hu s]),
        integral_mul_const]
    · intro m hm; rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hm
      rcases hm with hlt | hge
      · refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
        have hfu : f (u : K) = 0 := by_contra fun hne ↦ by
          have := coe_units_mem_valuationBall_iff.mp (hM (subset_tsupport f hne))
          have : (normalizedValuation K u).toAdd = m := hu; omega
        simp [hfu]
      · rw [setIntegral_congr_fun (isOpen_valuationShell m).measurableSet (fun u hu ↦ by
            have hu' : (normalizedValuation K u).toAdd = m := hu
            change f (u : K) * (χ u : ℂ) * _ =
              (f 0 * (Nat.card 𝓀[K] : ℂ) ^ (-(m : ℂ) * s)) * (χ u : ℂ)
            rw [show f (u : K) = f 0 from hN (coe_units_mem_valuationBall_iff.mpr (hu' ▸ hge)),
              cpow_normalizedAbsoluteValue_of_mem_valuationShell hu s]; ring),
          integral_const_mul, setIntegral_shell_char_eq_zero c hram m, mul_zero]
  exact hsum ▸ diff_finset_sum_q_cpow _ _

/-- `nonarchLocalZetaRamified K c f χ` has zero residue everywhere. -/
theorem residue_nonarchLocalZetaRamified (c : ℤ) {f : K → ℂ} (hf : f ∈ localSchwartz K)
    {χ : Kˣ →* ℂˣ} (hram : ∃ v ∈ unitFiltration K 0, χ v ≠ 1) (s : ℂ) :
    TauCeti.Contour.residue (nonarchLocalZetaRamified K c f χ) s = 0 :=
  TauCeti.Contour.residue_eq_zero_of_analyticAt
    ((differentiable_nonarchLocalZetaRamified c hf hram).analyticAt s)

/-- On $\mathrm{Re}(s) > 0$, `nonarchLocalZeta K c f χ` is holomorphic for ramified smooth unitary
$\chi$. -/
theorem differentiableOn_nonarchLocalZeta_of_ramified (c : ℤ) {f : K → ℂ}
    (hf : f ∈ localSchwartz K) {χ : Kˣ →* ℂˣ} (hχ_cont : Continuous χ)
    (hχ_unit : ∀ u, ‖(χ u : ℂ)‖ = 1) (hram : ∃ v ∈ unitFiltration K 0, χ v ≠ 1) :
    DifferentiableOn ℂ (nonarchLocalZeta K c f χ) {s : ℂ | 0 < s.re} :=
  ((differentiable_nonarchLocalZetaRamified c hf hram).differentiableOn).congr
    fun _ hs ↦ (nonarchLocalZetaRamified_eq_of_re_pos c hf hχ_cont hχ_unit hs).symm
end WithMulHaar
end LocalZetaAndRamified

/-! ### Unramified Meromorphic Continuation and Residue at $s = 0$ -/

section UnramifiedContinuation
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private lemma sub_indicator_mem_punctured {f : K → ℂ} (hf : f ∈ localSchwartz K) (N : ℤ) :
    (f - (valuationBall K N).indicator fun _ ↦ f 0) ∈ puncturedLocalSchwartz K :=
  (mem_puncturedLocalSchwartz_iff_apply_zero (sub_mem hf (localSchwartz_indicator_isCompact_isOpen
    (isCompact_valuationBall N) (isOpen_valuationBall N) (f 0)))).mpr
    (by simp [zero_mem_valuationBall N])

section WithMulSpace
variable [MeasurableSpace Kˣ] [BorelSpace Kˣ]

/-- Additivity of the unramified local zeta integral on $\mathrm{Re}(s) > 0$. -/
theorem nonarchLocalZeta_add_re_pos (c : ℤ) {f g : K → ℂ}
    (hf : f ∈ localSchwartz K) (hg : g ∈ localSchwartz K) {s : ℂ} (hs : 0 < s.re) :
    nonarchLocalZeta K c (f + g) 1 s =
      nonarchLocalZeta K c f 1 s + nonarchLocalZeta K c g 1 s := by
  have h1c : Continuous (1 : Kˣ →* ℂˣ) := continuous_const
  rw [nonarchLocalZeta, nonarchLocalZeta, nonarchLocalZeta,
    ← integral_add (integrable_nonarchLocalZeta_of_re_pos c hf h1c (fun _ ↦ by simp) hs)
      (integrable_nonarchLocalZeta_of_re_pos c hg h1c (fun _ ↦ by simp) hs)]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by simp only [Pi.add_apply]; ring)

/-- Explicit evaluation of `nonarchLocalZeta` on the indicator of a valuation ball. -/
theorem nonarchLocalZeta_valuationBall_indicator (c N : ℤ) {s : ℂ} (hs : 0 < s.re) :
    nonarchLocalZeta K c ((valuationBall K N).indicator fun _ ↦ (1 : ℂ)) 1 s =
      ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2) : ℝ) : ℂ)) *
        (Nat.card 𝓀[K] : ℂ) ^ (-(N : ℂ) * s) * localEulerFactor K s := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  have hpos := mul_pos (one_sub_residueCard_inv_pos (K := K))
    (Real.rpow_pos_of_pos (residueCard_pos (K := K)) ((c : ℝ) / 2))
  rw [nonarchLocalZeta, tateMulHaar, integral_smul_measure, ENNReal.toReal_ofReal hpos.le,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_inv, Complex.ofReal_natCast,
    mul_assoc ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2) : ℝ) : ℂ))]
  congr 1; simp only [MonoidHom.one_apply, Units.val_one, mul_one]
  rw [← integral_mul_left_eq_self _ (ϖ ^ N)]
  have hpi : ((normalizedAbsoluteValue K ((ϖ ^ N : Kˣ) : K) : ℝ) : ℂ) ^ s =
      (Nat.card 𝓀[K] : ℂ) ^ (-(N : ℂ) * s) := by
    rw [normalizedAbsoluteValue_coe, normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd,
      NNRat.cast_zpow, NNRat.cast_natCast, ofReal_zpow_residueCard_cpow]; push_cast; rfl
  have hind (w : Kˣ) : ((valuationBall K N).indicator (fun _ ↦ (1 : ℂ)) ((ϖ ^ N * w : Kˣ) : K)) *
        ((normalizedAbsoluteValue K ((ϖ ^ N * w : Kˣ) : K) : ℝ) : ℂ) ^ s =
      (Nat.card 𝓀[K] : ℂ) ^ (-(N : ℂ) * s) * (integralUnitsLocus K).indicator
        (fun u : Kˣ ↦ ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s) w := by
    have hm : ((ϖ ^ N * w : Kˣ) : K) ∈ valuationBall K N ↔ w ∈ integralUnitsLocus K := by
      simpa [← mul_assoc, ← zpow_add] using
        (mul_zpow_mem_integralUnitsLocus_iff hϖ N (ϖ ^ N * w)).symm
    by_cases hw : w ∈ integralUnitsLocus K
    · rw [Set.indicator_of_mem (hm.mpr hw), Set.indicator_of_mem hw, one_mul, Units.val_mul,
        map_mul, NNRat.cast_mul, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (NNRat.cast_nonneg _) (NNRat.cast_nonneg _), hpi]
    · rw [Set.indicator_of_notMem (mt hm.mp hw), Set.indicator_of_notMem hw, zero_mul, mul_zero]
  simp_rw [hind]
  rw [integral_const_mul, integral_indicator measurableSet_integralUnitsLocus,
    setIntegral_cpow_normalizedAbsoluteValue hs]

variable (K) in
/-- Globally meromorphic continuation of $Z_K(f, 1, s)$ for $f \in C_c^\infty(K)$, splitting
$f = (f - f(0)\mathbf{1}_{\mathcal{O}_K}) + f(0)\mathbf{1}_{\mathcal{O}_K}$. -/
def nonarchLocalZetaMeromorphic (c : ℤ) (f : K → ℂ) (s : ℂ) : ℂ :=
  nonarchLocalZeta K c (f - (valuationBall K 0).indicator fun _ ↦ f 0) 1 s +
    f 0 * ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2) : ℝ) : ℂ)) *
      localEulerFactor K s

variable (K) in
/-- Defining formula for `nonarchLocalZetaMeromorphic`. -/
theorem nonarchLocalZetaMeromorphic_def (c : ℤ) (f : K → ℂ) (s : ℂ) :
    nonarchLocalZetaMeromorphic K c f s =
      nonarchLocalZeta K c (f - (valuationBall K 0).indicator fun _ ↦ f 0) 1 s +
        f 0 * ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2) : ℝ) : ℂ)) *
          localEulerFactor K s := rfl

/-- Independence of the splitting radius $N \in \mathbb{Z}$ away from $1 - q^{-s} = 0$. -/
theorem nonarchLocalZetaMeromorphic_eq_split (c : ℤ) {f : K → ℂ} (hf : f ∈ localSchwartz K)
    (N : ℤ) {s : ℂ} (hs : 1 - (Nat.card 𝓀[K] : ℂ) ^ (-s) ≠ 0) :
    nonarchLocalZetaMeromorphic K c f s =
      nonarchLocalZeta K c (f - (valuationBall K N).indicator fun _ ↦ f 0) 1 s +
        f 0 * ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2) : ℝ) : ℂ)) *
          (Nat.card 𝓀[K] : ℂ) ^ (-(N : ℂ) * s) * localEulerFactor K s := by
  set α : ℂ :=
    f 0 * ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2) : ℝ) : ℂ))
  set Φ : ℤ → ℂ := fun M ↦
    nonarchLocalZeta K c (f - (valuationBall K M).indicator fun _ ↦ f 0) 1 s +
      α * (Nat.card 𝓀[K] : ℂ) ^ (-(M : ℂ) * s) * localEulerFactor K s
  have hstep (M : ℤ) : Φ M = Φ (M + 1) := by
    have hsub : nonarchLocalZeta K c (f - (valuationBall K (M + 1)).indicator fun _ ↦ f 0) 1 s -
          nonarchLocalZeta K c (f - (valuationBall K M).indicator fun _ ↦ f 0) 1 s =
        α * (Nat.card 𝓀[K] : ℂ) ^ (-(M : ℂ) * s) := by
      rw [nonarchLocalZeta, nonarchLocalZeta, ← integral_sub
          (integrable_punctured c (sub_indicator_mem_punctured hf (M + 1)) continuous_const s)
          (integrable_punctured c (sub_indicator_mem_punctured hf M) continuous_const s)]
      have hc (u : Kˣ) :
          (f - (valuationBall K (M + 1)).indicator fun _ ↦ f 0) (u : K) * ((1 : Kˣ →* ℂˣ) u : ℂ) *
            ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s -
          (f - (valuationBall K M).indicator fun _ ↦ f 0) (u : K) * ((1 : Kˣ →* ℂˣ) u : ℂ) *
            ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s =
          (valuationShell K M).indicator
            (fun _ ↦ f 0 * (Nat.card 𝓀[K] : ℂ) ^ (-(M : ℂ) * s)) u := by
        simp only [MonoidHom.one_apply, Units.val_one, mul_one, ← sub_mul, Pi.sub_apply]
        have hsph : (u : K) ∈ valuationBall K M \ valuationBall K (M + 1) ↔
            u ∈ valuationShell K M :=
          valuationSphere_eq_sdiff (K := K) M ▸ coe_mem_valuationSphere_iff_mem_valuationShell
        by_cases h1 : (u : K) ∈ valuationBall K M
        · by_cases h2 : (u : K) ∈ valuationBall K (M + 1)
          · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
              Set.indicator_of_notMem (fun hu ↦ (hsph.mpr hu).2 h2), sub_self, zero_mul]
          · have hu := hsph.mp ⟨h1, h2⟩
            rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem hu,
              sub_zero, sub_sub_cancel, cpow_normalizedAbsoluteValue_of_mem_valuationShell hu s]
        · rw [Set.indicator_of_notMem h1,
            Set.indicator_of_notMem (fun h ↦ h1 (valuationBall_antitone (by omega) h)),
            Set.indicator_of_notMem (fun hu ↦ h1 (hsph.mpr hu).1), sub_self, zero_mul]
      rw [integral_congr_ae (Eventually.of_forall hc),
        integral_indicator_const _ (isOpen_valuationShell M).measurableSet,
        tateMulHaar_real_valuationShell, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_natCast]; dsimp only [α]; ring
    have heuler : (Nat.card 𝓀[K] : ℂ) ^ (-(M : ℂ) * s) * localEulerFactor K s -
        (Nat.card 𝓀[K] : ℂ) ^ (-((M + 1 : ℤ) : ℂ) * s) * localEulerFactor K s =
          (Nat.card 𝓀[K] : ℂ) ^ (-(M : ℂ) * s) := by
      rw [show (Nat.card 𝓀[K] : ℂ) ^ (-((M + 1 : ℤ) : ℂ) * s) =
            (Nat.card 𝓀[K] : ℂ) ^ (-(M : ℂ) * s) * (Nat.card 𝓀[K] : ℂ) ^ (-s) by
          rw [← Complex.cpow_add _ _ (residueCard_ne_zero (K := K))]; congr 1; push_cast; ring,
        localEulerFactor_def]; field_simp [hs]
    dsimp only [Φ]; linear_combination -hsub + α * heuler
  have hle (a b : ℤ) (h : a ≤ b) : Φ a = Φ b := by
    obtain ⟨d, rfl⟩ := Int.exists_add_of_le h
    induction d with
    | zero => simp
    | succ d ih =>
      rw [ih (by omega), show a + ((d + 1 : ℕ) : ℤ) = (a + (d : ℤ)) + 1 by omega]; exact hstep _
  simpa [nonarchLocalZetaMeromorphic, Φ, α] using
    (le_total 0 N).elim (hle 0 N) fun h ↦ (hle N 0 h).symm

/-- On $\mathrm{Re}(s) > 0$, `nonarchLocalZetaMeromorphic K c f s` equals
`nonarchLocalZeta K c f 1 s`. -/
theorem nonarchLocalZetaMeromorphic_eq_of_re_pos (c : ℤ) {f : K → ℂ} (hf : f ∈ localSchwartz K)
    {s : ℂ} (hs : 0 < s.re) :
    nonarchLocalZetaMeromorphic K c f s = nonarchLocalZeta K c f 1 s := by
  have hsmul : ((valuationBall K 0).indicator fun _ ↦ f 0) =
      f 0 • ((valuationBall K 0).indicator fun _ ↦ (1 : ℂ)) := by
    ext x; dsimp only [Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ valuationBall K 0
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have hball := nonarchLocalZeta_valuationBall_indicator (K := K) c 0 hs
  simp only [Int.cast_zero, neg_zero, zero_mul, Complex.cpow_zero, mul_one] at hball
  rw [nonarchLocalZetaMeromorphic, mul_assoc (f 0), ← hball, ← nonarchLocalZeta_smul, ← hsmul,
    ← nonarchLocalZeta_add_re_pos c (sub_indicator_mem_punctured hf 0).1
      (localSchwartz_indicator_isCompact_isOpen (isCompact_valuationBall 0)
        (isOpen_valuationBall 0) (f 0)) hs,
    sub_add_cancel]

/-- `nonarchLocalZetaMeromorphic K c f` is globally meromorphic on $\mathbb{C}$. -/
theorem meromorphic_nonarchLocalZetaMeromorphic (c : ℤ) {f : K → ℂ} (hf : f ∈ localSchwartz K) :
    Meromorphic (nonarchLocalZetaMeromorphic K c f) := fun s ↦
  ((differentiable_nonarchLocalZeta_of_mem_puncturedLocalSchwartz c
    (sub_indicator_mem_punctured hf 0) continuous_const).analyticAt s).meromorphicAt.add
    ((MeromorphicAt.const _ s).mul (((diff_one_sub_q_neg K).analyticAt s).meromorphicAt.inv))

/-- `nonarchLocalZetaMeromorphic K c f` is analytic away from $-(2\pi i / \log q)\,\mathbb{Z}$. -/
theorem analyticAt_nonarchLocalZetaMeromorphic_of_ne (c : ℤ) {f : K → ℂ}
    (hf : f ∈ localSchwartz K) {s : ℂ} (hs : 1 - (Nat.card 𝓀[K] : ℂ) ^ (-s) ≠ 0) :
    AnalyticAt ℂ (nonarchLocalZetaMeromorphic K c f) s :=
  ((differentiable_nonarchLocalZeta_of_mem_puncturedLocalSchwartz c
    (sub_indicator_mem_punctured hf 0) continuous_const).analyticAt s).add
    (analyticAt_const.mul (((diff_one_sub_q_neg K).analyticAt s).inv hs))

private lemma tendsto_sub_mul_zetaMeromorphic (c : ℤ) {f : K → ℂ}
    (hf : f ∈ localSchwartz K) {s : ℂ} (hs : 1 - (Nat.card 𝓀[K] : ℂ) ^ (-s) = 0) :
    Tendsto (fun z : ℂ ↦ (z - s) * nonarchLocalZetaMeromorphic K c f z) (𝓝[≠] s)
      (𝓝 (f 0 *
        ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2) : ℝ) : ℂ)) *
        (Complex.log (Nat.card 𝓀[K]))⁻¹)) := by
  have hlim_e : Tendsto (fun z : ℂ ↦ (z - s) * localEulerFactor K z) (𝓝[≠] s)
      (𝓝 ((Complex.log (Nat.card 𝓀[K]))⁻¹)) :=
    (((hasDerivAt_one_sub_q_neg K hs).tendsto_slope.congr fun z ↦ by
        rw [slope_def_field, hs, sub_zero, div_eq_inv_mul]).inv₀
      (log_residueCard_ne_zero (K := K))).congr' (by
      filter_upwards [self_mem_nhdsWithin] with z _
      rw [localEulerFactor_def, mul_inv, inv_inv, mul_comm])
  have h1_lim : Tendsto (fun z : ℂ ↦ (z - s) *
      nonarchLocalZeta K c (f - (valuationBall K 0).indicator fun _ ↦ f 0) 1 z) (𝓝[≠] s) (𝓝 0) := by
    simpa using (((continuous_sub_right s).tendsto s).mono_left nhdsWithin_le_nhds).mul
      (((differentiable_nonarchLocalZeta_of_mem_puncturedLocalSchwartz c
        (sub_indicator_mem_punctured hf 0) continuous_const).continuous.continuousAt.tendsto
        ).mono_left nhdsWithin_le_nhds)
  simpa only [zero_add] using (h1_lim.add ((tendsto_const_nhds (x := f 0 *
      ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2) : ℝ) : ℂ)))).mul
    hlim_e)).congr fun z ↦ by rw [nonarchLocalZetaMeromorphic]; ring

/-- Every pole of `nonarchLocalZetaMeromorphic K c f` is at most simple. -/
theorem neg_one_le_meromorphicOrderAt_nonarchLocalZetaMeromorphic (c : ℤ) {f : K → ℂ}
    (hf : f ∈ localSchwartz K) (s : ℂ) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (nonarchLocalZetaMeromorphic K c f) s := by
  by_cases hs : 1 - (Nat.card 𝓀[K] : ℂ) ^ (-s) = 0
  · exact TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul
      (tendsto_sub_mul_zetaMeromorphic c hf hs)
  · exact le_trans (WithTop.coe_le_coe.mpr (by norm_num : (-1 : ℤ) ≤ 0))
      (analyticAt_nonarchLocalZetaMeromorphic_of_ne c hf hs).meromorphicOrderAt_nonneg

/-- **Residue of `nonarchLocalZetaMeromorphic K c f` at $s = 0$:**
$\mathrm{Res}_{s=0}\,Z_K(f, 1, s) = q^{c/2}\,\frac{1 - q^{-1}}{\log q}\,f(0)$. -/
theorem residue_nonarchLocalZetaMeromorphic_zero (c : ℤ) {f : K → ℂ} (hf : f ∈ localSchwartz K) :
    TauCeti.Contour.residue (nonarchLocalZetaMeromorphic K c f) 0 =
      (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2) : ℝ) : ℂ) *
        ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) / Complex.log (Nat.card 𝓀[K])) * f 0 := by
  rw [TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphic_nonarchLocalZetaMeromorphic c hf 0)
    (tendsto_sub_mul_zetaMeromorphic c hf (s := 0) (by simp)), div_eq_mul_inv]; ring

/-- `nonarchLocalZetaMeromorphic K c f` has a simple pole at $s = 0$ iff $f(0) \ne 0$. -/
theorem meromorphicOrderAt_nonarchLocalZetaMeromorphic_zero_eq_neg_one_iff (c : ℤ)
    {f : K → ℂ} (hf : f ∈ localSchwartz K) :
    meromorphicOrderAt (nonarchLocalZetaMeromorphic K c f) 0 = -1 ↔ f 0 ≠ 0 := by
  refine ⟨fun hord hf0 ↦ ?_, fun hf0 ↦ ?_⟩
  · have htr := TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one hord
    rw [residue_nonarchLocalZetaMeromorphic_zero c hf, hf0, mul_zero] at htr
    exact ((meromorphic_nonarchLocalZetaMeromorphic c hf 0).meromorphicTrailingCoeffAt_ne_zero
      (by rw [hord]; decide)) htr.symm
  · have hlt : meromorphicOrderAt (nonarchLocalZetaMeromorphic K c f) 0 < 0 := by
      by_contra hnot; push Not at hnot
      have h0 := TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg hnot
      rw [residue_nonarchLocalZetaMeromorphic_zero c hf] at h0
      exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos
        (residueCard_pos (K := K)) _).ne') (div_ne_zero (one_sub_residueCard_inv_ne_zero (K := K))
        (log_residueCard_ne_zero (K := K)))) hf0 h0
    have hge := neg_one_le_meromorphicOrderAt_nonarchLocalZetaMeromorphic c hf 0
    rcases WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt) with ⟨n, hn⟩
    rw [← hn] at hge hlt
    rw [WithTop.coe_le_coe] at hge
    rw [show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_lt_coe] at hlt
    rw [← hn, show n = -1 by omega]; rfl

end WithMulSpace
end UnramifiedContinuation

end TauCeti.IdelicZeta

end
