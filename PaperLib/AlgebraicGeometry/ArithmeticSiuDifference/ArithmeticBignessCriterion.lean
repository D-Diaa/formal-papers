module

public import PaperLib.AlgebraicGeometry.ArithmeticSiuDifference.NefDifferenceVolume
public import PaperLib.AlgebraicGeometry.Arithmetic.Arakelov.PositiveIntersectionProduct
public import PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume.ArithmeticVolumeHomogeneity
public import PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume.ProjectiveLineWitness

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Arithmetic Bigness Criteria from Volume Positivity and Cartier Telescoping

Establishes general arithmetic bigness criteria across three layers:

1. **Abstract arithmetic intersection cones
   (`PaperLib.AlgebraicGeometry.Arakelov.ArithIntersectionCone`)**:
   positivity of `arakelovVol L` yields a nef minorant and pseudo-effectiveness unconditionally;
   under `HasYuanSiu`, `A^d - d * A^{d-1} · B > 0` implies `IsBig (A - B)` (and `arakelovVol L > 0`
   is equivalent to `IsBig L` whenever `S.nefCone` contains a class of positive self-intersection).
2. **Graded adelic section rings (`AlgebraicGeometry.AdelicSectionVolume`)**: positivity of
   `smallSectionLogCount` or `arakelovVol` guarantees nonzero small sections, and asymptotic
   quotient/Euler-characteristic bounds imply `IsArithmeticallyBig d R_diff`.
3. **Arithmetic scheme fibers (`AlgebraicGeometry`)**: positivity of `h0HatBounded` and strict
   telescoping dominance along `twistDualChain M B` yield nonzero Archimedean bounded global
   sections.
4. **Non-degenerate witnesses**: blown-up arithmetic surface (`blownUpSurfaceCone`), Weil
   projective-line twist bundles (`projLineWeilBundle`), and `ℙ¹_ℤ` Fubini–Study difference
   bigness witnesses.
-/

public section

universe u

open Filter Topology
open scoped BigOperators ENNReal

/-! ### 1. Bigness Criteria in Abstract Arithmetic Intersection Cones -/

namespace AlgebraicGeometry.Arakelov.ArithIntersectionCone

open PaperLib.AlgebraicGeometry.Arakelov PaperLib.AlgebraicGeometry.Arakelov.ArithIntersectionCone

section BignessCriteria

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (S : ArithIntersectionCone d E)

/-- Any class with strictly positive arithmetic volume admits a nef minorant (unconditionally). -/
theorem hasNefMinorant_of_arakelovVol_pos {L : E} (hvol : 0 < S.arakelovVol L) :
    S.HasNefMinorant L := by
  by_contra hno
  have hempty : { r : ℝ | ∃ A ∈ S.nefCone, S.EffLe A L ∧ r = S.selfInter A } = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro A hA hAL _
    exact hno ((S.hasNefMinorant_iff L).mpr ⟨A, hA, hAL⟩)
  rw [S.arakelovVol_eq_sSup, hempty, Real.sSup_empty] at hvol
  exact lt_irrefl 0 hvol

/-- Any class with strictly positive arithmetic volume belongs to `S.effCone`. -/
theorem mem_effCone_of_arakelovVol_pos {L : E} (hvol : 0 < S.arakelovVol L) :
    L ∈ S.effCone := by
  obtain ⟨A, hA, hAL⟩ := (S.hasNefMinorant_iff L).mp (hasNefMinorant_of_arakelovVol_pos S hvol)
  rw [effLe_iff] at hAL
  rw [show L = A + (L - A) by abel]
  exact S.effCone.add_mem (S.nef_le_eff hA) hAL

/-- `IsBig` is upward-closed with respect to the effective partial order `EffLe`. -/
theorem isBig_mono {L₁ L₂ : E} (hL₁ : S.IsBig L₁) (hle : S.EffLe L₁ L₂) : S.IsBig L₂ := by
  obtain ⟨hmin₁, habs₁⟩ := (S.isBig_iff L₁).mp hL₁
  refine (S.isBig_iff L₂).mpr ⟨S.hasNefMinorant_mono hmin₁ hle, fun M hM ↦ ?_⟩
  obtain ⟨c, hc, hML₁⟩ := habs₁ M hM
  exact ⟨c, hc, S.effLe_trans hML₁ (S.effLe_smul hc.le hle)⟩

/-- **Yuan's Arithmetic Bigness Criterion**: in any intersection system satisfying `HasYuanSiu`,
if `A, B ∈ S.nefCone` satisfy `0 < A^d - d · A^{d-1} · B`, then `A - B` is big. -/
theorem isBig_sub_of_hasYuanSiu (hSiu : S.HasYuanSiu) {A B : E}
    (hA : A ∈ S.nefCone) (hB : B ∈ S.nefCone)
    (hpos : 0 < S.selfInter A - (d : ℝ) * S.mixedPair A B) :
    S.IsBig (A - B) := by
  have hsiu := (S.hasYuanSiu_iff).mp hSiu
  have hvol0 : 0 < S.arakelovVol (A - B) := lt_of_lt_of_le hpos (hsiu A B hA hB)
  refine (S.isBig_iff (A - B)).mpr ⟨hasNefMinorant_of_arakelovVol_pos S hvol0, fun M hM ↦ ?_⟩
  have hmixM : 0 ≤ S.mixedPair A M := by
    rw [mixedPair_apply]
    refine S.inter_nef_nonneg _ fun i ↦ ?_
    by_cases hi : i = ⟨0, S.hd⟩
    · subst hi; simpa using hM
    · rw [Function.update_of_ne hi]; exact hA
  let R : ℝ := S.selfInter A - (d : ℝ) * S.mixedPair A B
  let K : ℝ := (d : ℝ) * S.mixedPair A M + 1
  have hK : 0 < K := by positivity
  let ε : ℝ := R / (2 * K)
  have hε : 0 < ε := div_pos hpos (by positivity)
  have hBε : B + ε • M ∈ S.nefCone := S.nefCone.add_mem hB (S.smul_mem_nefCone hε.le hM)
  have hdiff_pos : 0 < S.selfInter A - (d : ℝ) * S.mixedPair A (B + ε • M) := by
    rw [S.mixedPair_add_right, S.mixedPair_smul_right]
    have hmul_lt : (d : ℝ) * ε * S.mixedPair A M < R := by
      have hK_gt : (d : ℝ) * S.mixedPair A M < K := lt_add_one _
      calc
        (d : ℝ) * ε * S.mixedPair A M = ε * ((d : ℝ) * S.mixedPair A M) := by ring
        _ ≤ ε * K := mul_le_mul_of_nonneg_left hK_gt.le hε.le
        _ = R / 2 := by simp only [ε]; field_simp [hK.ne']
        _ < R := half_lt_self hpos
    linarith [show R = S.selfInter A - (d : ℝ) * S.mixedPair A B from rfl]
  have hvol_eps : 0 < S.arakelovVol (A - (B + ε • M)) :=
    lt_of_lt_of_le hdiff_pos (hsiu A (B + ε • M) hA hBε)
  have heff_eps : A - (B + ε • M) ∈ S.effCone := mem_effCone_of_arakelovVol_pos S hvol_eps
  refine ⟨ε⁻¹, inv_pos.mpr hε, ?_⟩
  rw [effLe_iff, show ε⁻¹ • (A - B) - M = ε⁻¹ • (A - (B + ε • M)) by
    rw [smul_sub, smul_sub, sub_sub, smul_add, inv_smul_smul₀ hε.ne']]
  exact S.smul_mem_effCone (inv_nonneg.mpr hε.le) heff_eps

/-- A nef class with strictly positive top self-intersection is big under `HasYuanSiu`. -/
theorem isBig_of_selfInter_pos_of_hasYuanSiu (hSiu : S.HasYuanSiu) {A : E}
    (hA : A ∈ S.nefCone) (hpos : 0 < S.selfInter A) : S.IsBig A := by
  have h := isBig_sub_of_hasYuanSiu S hSiu hA S.nefCone.zero_mem
    (by simpa [S.mixedPair_zero_right A] using hpos)
  simpa using h

/-- Scaled difference bigness criterion under `HasYuanSiu`: for `t ≥ 0` and nef `A, B`, if
`d · t · A^{d-1} · B < A^d`, then `A - t • B` is big and satisfies Yuan–Siu's volume bound. -/
theorem isBig_sub_smul_of_hasYuanSiu (hSiu : S.HasYuanSiu) {A B : E}
    (hA : A ∈ S.nefCone) (hB : B ∈ S.nefCone) {t : ℝ} (ht : 0 ≤ t)
    (hpos : (d : ℝ) * t * S.mixedPair A B < S.selfInter A) :
    S.IsBig (A - t • B) ∧ S.selfInter A - (d : ℝ) * t * S.mixedPair A B ≤
      S.arakelovVol (A - t • B) := by
  have htB : t • B ∈ S.nefCone := S.smul_mem_nefCone ht hB
  have hmix : S.mixedPair A (t • B) = t * S.mixedPair A B := S.mixedPair_smul_right A B t
  have hstrict : 0 < S.selfInter A - (d : ℝ) * S.mixedPair A (t • B) := by
    rw [hmix]; linarith
  refine ⟨isBig_sub_of_hasYuanSiu S hSiu hA htB hstrict, ?_⟩
  have hsiu := (S.hasYuanSiu_iff).mp hSiu A (t • B) hA htB
  rw [hmix] at hsiu
  linarith

/-- Under `HasYuanSiu`, strict positivity of `arakelovVol L` implies `IsBig L`. -/
theorem isBig_of_arakelovVol_pos (hSiu : S.HasYuanSiu) {L : E}
    (hvol : 0 < S.arakelovVol L) : S.IsBig L := by
  obtain ⟨A₀, hA₀, hA₀L⟩ := (S.hasNefMinorant_iff L).mp (hasNefMinorant_of_arakelovVol_pos S hvol)
  rw [S.arakelovVol_eq_sSup] at hvol
  have hne : { r : ℝ | ∃ A ∈ S.nefCone, S.EffLe A L ∧ r = S.selfInter A }.Nonempty :=
    ⟨S.selfInter A₀, A₀, hA₀, hA₀L, rfl⟩
  obtain ⟨r, ⟨A, hA, hAL, rfl⟩, hrpos⟩ := exists_lt_of_lt_csSup hne hvol
  exact isBig_mono S (isBig_of_selfInter_pos_of_hasYuanSiu S hSiu hA hrpos) hAL

/-- Any big class has strictly positive arithmetic volume whenever `S.nefCone` contains at least
one class `M` with `0 < S.selfInter M`. -/
theorem arakelovVol_pos_of_isBig {L M : E} (hL : S.IsBig L) (hM : M ∈ S.nefCone)
    (hM_pos : 0 < S.selfInter M) : 0 < S.arakelovVol L := by
  obtain ⟨_, habs⟩ := (S.isBig_iff L).mp hL
  obtain ⟨c, hc, hMcL⟩ := habs M hM
  have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc
  have hle : S.EffLe (c⁻¹ • M) L := by
    simpa [inv_smul_smul₀ hc.ne'] using S.effLe_smul hc_inv.le hMcL
  have hcm_nef : c⁻¹ • M ∈ S.nefCone := S.smul_mem_nefCone hc_inv.le hM
  have hself_pos : 0 < S.selfInter (c⁻¹ • M) := by
    rw [← S.arakelovVol_of_nef hcm_nef, S.arakelovVol_smul M hc_inv, S.arakelovVol_of_nef hM]
    exact mul_pos (pow_pos hc_inv d) hM_pos
  exact lt_of_lt_of_le hself_pos (S.selfInter_le_arakelovVol hcm_nef hle)

end BignessCriteria

end AlgebraicGeometry.Arakelov.ArithIntersectionCone

/-! ### 2. Adelic Graded Section-Ring Bigness Criteria -/

namespace AlgebraicGeometry.AdelicSectionVolume

open PaperLib.AlgebraicGeometry.AdelicSectionVolume

section AdelicBigness

private lemma ennreal_ofReal_div_natCast_pow_abc {x : ℝ} (hx : 0 ≤ x) {c m k : ℕ} (hm : 1 ≤ m) :
    ENNReal.ofReal (x * (c : ℝ) / ((m : ℝ) ^ k)) =
      ENNReal.ofReal x * (c : ℝ≥0∞) / ((m : ℝ≥0∞) ^ k) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (by omega)) k
  rw [ENNReal.ofReal_div_of_pos hm_pos, ENNReal.ofReal_mul hx, ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (Nat.cast_nonneg m), ENNReal.ofReal_natCast]

private lemma ennreal_limsup_le_add_const (f : ℕ → ℝ≥0∞) (C : ℝ≥0∞) :
    Filter.limsup (fun m ↦ f m + C) atTop ≤ Filter.limsup f atTop + C := by
  by_cases hL : Filter.limsup f atTop = ⊤
  · rw [hL, top_add]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := ENNReal.coe_pos.mpr hε
  have hev : ∀ᶠ m in atTop, f m < Filter.limsup f atTop + (ε : ℝ≥0∞) :=
    Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hL (ne_of_gt hε_pos))
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev] with m hm
  calc
    f m + C ≤ (Filter.limsup f atTop + (ε : ℝ≥0∞)) + C := add_le_add (le_of_lt hm) le_rfl
    _ = Filter.limsup f atTop + C + (ε : ℝ≥0∞) := by ac_rfl

private lemma tendsto_nat_log_div_self_abc :
    Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [pow_one, one_mul, add_zero] using h
  exact h1.comp tendsto_natCast_atTop_atTop

private lemma tendsto_rank_mul_log_rank_div_abc {A : Type*} [CommRing A]
    {d : ℕ} {R : AdelicGradedSectionRing A}
    (hrank : ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → (R.rank m : ℝ) ≤ C * (m : ℝ) ^ d) :
    Tendsto (fun m : ℕ ↦ ((R.rank m : ℝ) / 2) * Real.log (R.rank m : ℝ) / (m : ℝ) ^ (d + 1))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hrank
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hC'_ge1 : 1 ≤ C' := le_max_right C 1
  have hbound : ∀ m : ℕ, 1 ≤ m →
      0 ≤ ((R.rank m : ℝ) / 2) * Real.log (R.rank m : ℝ) / (m : ℝ) ^ (d + 1) ∧
      ((R.rank m : ℝ) / 2) * Real.log (R.rank m : ℝ) / (m : ℝ) ^ (d + 1) ≤
        (C' / 2) * (Real.log C' / (m : ℝ) + (d : ℝ) * (Real.log (m : ℝ) / (m : ℝ))) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nonneg : 0 ≤ Real.log (R.rank m : ℝ) := by
      cases hr : R.rank m with
      | zero => simp
      | succ k => exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    refine ⟨by positivity, ?_⟩
    have hrm_le : (R.rank m : ℝ) ≤ C' * (m : ℝ) ^ d :=
      le_trans (hC m hm) (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
    have hlog_le : Real.log (R.rank m : ℝ) ≤ Real.log C' + (d : ℝ) * Real.log (m : ℝ) := by
      cases hr : R.rank m with
      | zero =>
        simp only [Nat.cast_zero, Real.log_zero]
        have h1 : 0 ≤ Real.log C' := Real.log_nonneg hC'_ge1
        have h2 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
        positivity
      | succ k =>
        have hr_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        calc
          Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (C' * (m : ℝ) ^ d) :=
            Real.log_le_log hr_pos (by simpa [hr] using hrm_le)
          _ = Real.log C' + (d : ℝ) * Real.log (m : ℝ) := by
            rw [Real.log_mul (ne_of_gt hC'_pos) (ne_of_gt (pow_pos hm_pos d)), Real.log_pow]
    have hnum : ((R.rank m : ℝ) / 2) * Real.log (R.rank m : ℝ) ≤
        (C' * (m : ℝ) ^ d / 2) * (Real.log C' + (d : ℝ) * Real.log (m : ℝ)) :=
      mul_le_mul (by linarith) hlog_le hlog_nonneg (by positivity)
    calc
      ((R.rank m : ℝ) / 2) * Real.log (R.rank m : ℝ) / (m : ℝ) ^ (d + 1)
          ≤ ((C' * (m : ℝ) ^ d / 2) * (Real.log C' + (d : ℝ) * Real.log (m : ℝ))) /
              (m : ℝ) ^ (d + 1) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = (C' / 2) * (Real.log C' / (m : ℝ) + (d : ℝ) * (Real.log (m : ℝ) / (m : ℝ))) := by
        rw [pow_succ]; field_simp [ne_of_gt hm_pos]
  have hupper : Tendsto
      (fun m : ℕ ↦ (C' / 2) * (Real.log C' / (m : ℝ) + (d : ℝ) * (Real.log (m : ℝ) / (m : ℝ))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ Real.log C' / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun m : ℕ ↦ (d : ℝ) * (Real.log (m : ℝ) / (m : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_nat_log_div_self_abc.const_mul (d : ℝ)
    simpa using (h1.add h2).const_mul (C' / 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (eventually_atTop.mpr ⟨1, fun m hm ↦ (hbound m hm).1⟩)
    (eventually_atTop.mpr ⟨1, fun m hm ↦ (hbound m hm).2⟩)

/-- If `0 < arakelovVol d R`, then `R` is automatically arithmetically big (its `ℝ≥0∞` volume is
neither `0` nor `⊤`). -/
theorem isArithmeticallyBig_of_arakelovVol_pos {A : Type*} [CommRing A] {d : ℕ}
    {R : AdelicGradedSectionRing A} (hpos : 0 < arakelovVol d R) :
    IsArithmeticallyBig d R := by
  have hne : ennrealArakelovVol d R ≠ ⊤ := by
    intro htop
    rw [arakelovVol_def, htop, ENNReal.toReal_top] at hpos
    exact lt_irrefl 0 hpos
  exact (isArithmeticallyBig_iff_arakelovVol_pos d R).mpr ⟨hne, hpos⟩

/-- Strict positivity of `R.smallSectionLogCount m` implies the existence of a nonzero small
section in degree `m`. -/
theorem exists_ne_zero_smallSection_of_smallSectionLogCount_pos {A : Type*} [CommRing A]
    (R : AdelicGradedSectionRing A) {m : ℕ} (hpos : 0 < R.smallSectionLogCount m) :
    ∃ s ∈ R.smallSections m, s ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hsing : R.smallSections m = {(0 : A)} := by
    ext s
    exact ⟨fun hs ↦ Set.mem_singleton_iff.mpr (hnone s hs),
      fun hs ↦ (Set.mem_singleton_iff.mp hs) ▸ R.zero_mem_smallSections m⟩
  rw [R.smallSectionLogCount_def, hsing, Set.ncard_singleton] at hpos
  norm_num at hpos

/-- Strict positivity of `ennrealArakelovVol d R` implies that nonzero small sections exist in
arbitrarily high degrees `m ≥ M₀`. -/
theorem exists_frequently_ne_zero_smallSection_of_ennrealArakelovVol_pos
    {A : Type*} [CommRing A] (d : ℕ) (R : AdelicGradedSectionRing A)
    (hpos : 0 < ennrealArakelovVol d R) (M₀ : ℕ) :
    ∃ m ≥ M₀, ∃ s ∈ R.smallSections m, s ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ᶠ m in atTop,
      ENNReal.ofReal (R.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
        ((m : ℝ≥0∞) ^ (d + 1)) = 0 := by
    filter_upwards [eventually_ge_atTop (max M₀ 1)] with m hm
    have hlog0 : R.smallSectionLogCount m = 0 := by
      have hsing : R.smallSections m = {(0 : A)} := by
        ext s
        exact ⟨fun hs ↦ Set.mem_singleton_iff.mpr (hnone m (le_trans (le_max_left _ _) hm) s hs),
          fun hs ↦ (Set.mem_singleton_iff.mp hs) ▸ R.zero_mem_smallSections m⟩
      rw [R.smallSectionLogCount_def, hsing, Set.ncard_singleton]
      norm_num
    simp [hlog0]
  have hle : ennrealArakelovVol d R ≤ 0 := by
    rw [ennrealArakelovVol_def]
    exact Filter.limsup_le_of_le (by isBoundedDefault) (hzero.mono fun _ h ↦ h.le)
  exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl 0)

/-- Strict positivity of `arakelovVol d R` implies nonzero small sections in arbitrarily high
degrees `m ≥ M₀`. -/
theorem exists_frequently_ne_zero_smallSection_of_arakelovVol_pos
    {A : Type*} [CommRing A] (d : ℕ) (R : AdelicGradedSectionRing A)
    (hpos : 0 < arakelovVol d R) (M₀ : ℕ) :
    ∃ m ≥ M₀, ∃ s ∈ R.smallSections m, s ≠ 0 := by
  have hpos_enn : 0 < ennrealArakelovVol d R := by
    by_contra h0
    have heq : ennrealArakelovVol d R = 0 := le_antisymm (not_lt.mp h0) zero_le
    rw [arakelovVol_def, heq, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  exact exists_frequently_ne_zero_smallSection_of_ennrealArakelovVol_pos d R hpos_enn M₀

/-- Asymptotic volume difference bound from eventual small-section log-count comparison with an
error term bounded asymptotically in `limsup` by `V_err`. -/
theorem arakelovVol_ge_of_smallSectionLogCount_sub_le
    {A B : Type*} [CommRing A] [CommRing B] (d : ℕ)
    (R_A : AdelicGradedSectionRing A) (R_diff : AdelicGradedSectionRing B)
    (divErr : ℕ → ℝ) (V_err : ℝ)
    (hle : ∀ᶠ m in atTop, R_A.smallSectionLogCount m ≤ R_diff.smallSectionLogCount m + divErr m)
    (herr : Filter.limsup
      (fun m : ℕ ↦ ((divErr m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) : ℝ) : EReal))
      atTop ≤ (V_err : EReal))
    (hfin_diff : ennrealArakelovVol d R_diff ≠ ⊤) :
    arakelovVol d R_A - V_err ≤ arakelovVol d R_diff := by
  let f : ℕ → ℝ := fun m ↦ R_A.smallSectionLogCount m * ((d + 1).factorial : ℝ) /
    ((m : ℝ) ^ (d + 1))
  let g : ℕ → ℝ := fun m ↦ R_diff.smallSectionLogCount m * ((d + 1).factorial : ℝ) /
    ((m : ℝ) ^ (d + 1))
  have hlimsup_g : Filter.limsup (fun m ↦ (g m : EReal)) atTop ≤
      (arakelovVol d R_diff : EReal) := by
    rw [Filter.limsup_le_iff]
    intro y hy
    cases y with
    | bot => exact absurd hy (not_lt_of_ge bot_le)
    | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
    | coe r =>
      have hlt : arakelovVol d R_diff < r := EReal.coe_lt_coe_iff.mp hy
      have hr_pos : 0 < r := lt_of_le_of_lt (arakelovVol_nonneg d R_diff) hlt
      have hlt_enn : ennrealArakelovVol d R_diff < ENNReal.ofReal r := by
        rw [arakelovVol_def] at hlt
        rw [← ENNReal.ofReal_toReal hfin_diff]
        exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hlt
      rw [ennrealArakelovVol_def] at hlt_enn
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlt_enn, eventually_ge_atTop 1]
        with m hm hm1
      have hrew := ennreal_ofReal_div_natCast_pow_abc (R_diff.smallSectionLogCount_nonneg m)
        (c := (d + 1).factorial) (k := d + 1) hm1
      rw [← hrew] at hm
      exact EReal.coe_lt_coe_iff.mpr
        ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mp (by simpa [g] using hm))
  have hg_not_bot : Filter.limsup (fun m ↦ (g m : EReal)) atTop ≠ ⊥ := by
    intro hbot
    have h0le : (0 : EReal) ≤ Filter.limsup (fun m ↦ (g m : EReal)) atTop := by
      calc
        (0 : EReal) = Filter.limsup (fun _ : ℕ ↦ (0 : EReal)) atTop :=
          (Filter.limsup_const _).symm
        _ ≤ Filter.limsup (fun m ↦ (g m : EReal)) atTop := by
          refine Filter.limsup_le_limsup ?_
          filter_upwards [eventually_ge_atTop 1] with m _
          have h0 : (0 : ℝ) ≤ g m := div_nonneg (mul_nonneg
            (R_diff.smallSectionLogCount_nonneg m) (Nat.cast_nonneg _)) (by positivity)
          exact_mod_cast h0
    rw [hbot] at h0le
    exact absurd h0le (by decide)
  have hf_ge : (arakelovVol d R_A : EReal) ≤ Filter.limsup (fun m ↦ (f m : EReal)) atTop := by
    have hf_nonneg : ∀ m : ℕ, (0 : EReal) ≤ (f m : EReal) := fun m ↦ by
      have h0 : (0 : ℝ) ≤ f m := div_nonneg (mul_nonneg
        (R_A.smallSectionLogCount_nonneg m) (Nat.cast_nonneg _)) (by positivity)
      exact_mod_cast h0
    have h0le : (0 : EReal) ≤ Filter.limsup (fun m ↦ (f m : EReal)) atTop :=
      (Filter.limsup_const (0 : EReal) : Filter.limsup (fun _ : ℕ ↦ (0 : EReal)) atTop = 0) ▸
        Filter.limsup_le_limsup (Eventually.of_forall hf_nonneg)
    by_cases hA_pos : 0 < arakelovVol d R_A
    · have hfin_A : ennrealArakelovVol d R_A ≠ ⊤ := by
        intro htop
        rw [arakelovVol_def, htop, ENNReal.toReal_top] at hA_pos
        exact lt_irrefl 0 hA_pos
      cases hlim : Filter.limsup (fun m ↦ (f m : EReal)) atTop with
      | top => exact le_top
      | bot => exact absurd (hlim ▸ h0le) (by decide)
      | coe r =>
        refine EReal.coe_le_coe_iff.mpr ?_
        by_contra hlt
        push Not at hlt
        have hr_nonneg : 0 ≤ r := EReal.coe_le_coe_iff.mp (hlim ▸ h0le)
        let t : ℝ := (r + arakelovVol d R_A) / 2
        have hrt : r < t := by dsimp [t]; linarith
        have htA : t < arakelovVol d R_A := by dsimp [t]; linarith
        have ht_pos : 0 < t := lt_of_le_of_lt hr_nonneg hrt
        have ht_enn : ENNReal.ofReal t < ennrealArakelovVol d R_A := by
          rw [arakelovVol_def] at htA
          rw [← ENNReal.ofReal_toReal hfin_A]
          exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans ht_pos htA)).mpr htA
        rw [ennrealArakelovVol_def] at ht_enn
        have hfreq_enn := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) ht_enn
        have hfreq_f : ∃ᶠ m in atTop, (t : EReal) ≤ (f m : EReal) := by
          refine (hfreq_enn.and_eventually (eventually_ge_atTop 1)).mono fun m ⟨hm, hm1⟩ ↦ ?_
          have hrew := ennreal_ofReal_div_natCast_pow_abc (R_A.smallSectionLogCount_nonneg m)
            (c := (d + 1).factorial) (k := d + 1) hm1
          rw [← hrew] at hm
          have hfm_pos : 0 < f m :=
            ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le (by simpa [f] using hm))
          exact EReal.coe_le_coe_iff.mpr
            (le_of_lt ((ENNReal.ofReal_lt_ofReal_iff hfm_pos).mp (by simpa [f] using hm)))
        have hle_t := Filter.le_limsup_of_frequently_le hfreq_f
        rw [hlim] at hle_t
        exact absurd (EReal.coe_le_coe_iff.mp hle_t) (not_le_of_gt hrt)
    · have hA0 : arakelovVol d R_A = 0 :=
        le_antisymm (not_lt.mp hA_pos) (arakelovVol_nonneg d R_A)
      simpa [hA0] using h0le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : Filter.limsup
      (fun m : ℕ ↦ ((divErr m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) : ℝ) : EReal))
      atTop < ((V_err + ε : ℝ) : EReal) :=
    lt_of_le_of_lt herr (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right V_err hε))
  have hev_err : ∀ᶠ m in atTop,
      divErr m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) < V_err + ε := by
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with m hm
    exact EReal.coe_lt_coe_iff.mp hm
  have hle_ev : ∀ᶠ m in atTop,
      (f m : EReal) ≤ (g m : EReal) + ((V_err + ε : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1, hle, hev_err] with m hm1 hlog hm_err
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ (d + 1) := pow_pos (Nat.cast_pos.mpr (by omega)) _
    have hfac_nonneg : (0 : ℝ) ≤ ((d + 1).factorial : ℝ) := Nat.cast_nonneg _
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlog hfac_nonneg) hm_pos.le
    have hreal : f m ≤ g m + (V_err + ε) := by
      dsimp only [f, g]
      linarith [show (R_diff.smallSectionLogCount m + divErr m) * ((d + 1).factorial : ℝ) /
          ((m : ℝ) ^ (d + 1)) =
        R_diff.smallSectionLogCount m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) +
          divErr m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) by ring]
    exact_mod_cast hreal
  have hconst_lim : Filter.limsup (fun _ : ℕ ↦ ((V_err + ε : ℝ) : EReal)) atTop =
      ((V_err + ε : ℝ) : EReal) := Filter.limsup_const _
  have hsum : Filter.limsup (fun m ↦ (g m : EReal) + ((V_err + ε : ℝ) : EReal)) atTop ≤
      (arakelovVol d R_diff : EReal) + ((V_err + ε : ℝ) : EReal) := by
    have hadd := EReal.limsup_add_le
      (Or.inl hg_not_bot) (Or.inr (by rw [hconst_lim]; exact EReal.coe_ne_bot _))
    rw [hconst_lim] at hadd
    exact le_trans hadd (add_le_add hlimsup_g le_rfl)
  have hbound : (arakelovVol d R_A : EReal) ≤ ((arakelovVol d R_diff + (V_err + ε) : ℝ) : EReal) :=
    le_trans hf_ge (le_trans (Filter.limsup_le_limsup hle_ev)
      (by simpa [EReal.coe_add] using hsum))
  have hreal_le := EReal.coe_le_coe_iff.mp hbound
  linarith

/-- Direct Minkowski–Cartier asymptotic lower bound on `arakelovVol d R_diff` from
`R_A.arakelovEulerChar` (without requiring prior finiteness of `ennrealArakelovVol d R_A` or
nonnegativity of `V_err`). -/
theorem arakelovChiVol_sub_le_arakelovVol_of_eulerChar_le
    {A B : Type*} [CommRing A] [CommRing B] (d : ℕ)
    (R_A : AdelicGradedSectionRing A) (R_diff : AdelicGradedSectionRing B)
    (hdist : HasControlledDistortion d R_A)
    (hrank : ∀ᶠ m in atTop, 1 ≤ R_A.rank m)
    (hchi_bot : erealArakelovChiVol d R_A ≠ ⊥)
    (hfin_diff : ennrealArakelovVol d R_diff ≠ ⊤)
    (divErr : ℕ → ℝ) (V_err : ℝ)
    (hle : ∀ᶠ m in atTop,
      R_A.arakelovEulerChar m - ((R_A.rank m : ℝ) / 2) * Real.log (R_A.rank m : ℝ) -
          (R_A.rank m : ℝ) * Real.log (Nat.ceil (2 * R_A.distortion m) : ℝ) ≤
        R_diff.smallSectionLogCount m + divErr m)
    (herr : Filter.limsup
      (fun m : ℕ ↦ ((divErr m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) : ℝ) : EReal))
      atTop ≤ (V_err : EReal)) :
    erealArakelovChiVol d R_A ≠ ⊤ ∧ arakelovChiVol d R_A - V_err ≤ arakelovVol d R_diff := by
  rw [hasControlledDistortion_def] at hdist
  let f : ℕ → ℝ := fun m ↦ R_A.arakelovEulerChar m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))
  let g : ℕ → ℝ := fun m ↦ R_diff.smallSectionLogCount m * ((d + 1).factorial : ℝ) /
    ((m : ℝ) ^ (d + 1))
  let errMink : ℕ → ℝ := fun m ↦
    ((d + 1).factorial : ℝ) *
      (((R_A.rank m : ℝ) / 2) * Real.log (R_A.rank m : ℝ) / (m : ℝ) ^ (d + 1) +
        (R_A.rank m : ℝ) * Real.log (Nat.ceil (2 * R_A.distortion m) : ℝ) / (m : ℝ) ^ (d + 1))
  have herr_tendsto : Tendsto errMink atTop (𝓝 0) := by
    have h1 := tendsto_rank_mul_log_rank_div_abc hdist.1
    simpa [errMink] using (h1.add hdist.2).const_mul ((d + 1).factorial : ℝ)
  have hlimsup_mink : Filter.limsup (fun m ↦ (errMink m : EReal)) atTop = 0 := by
    simpa [Function.comp_def] using
      ((EReal.continuous_coe_iff.mpr continuous_id).tendsto 0 |>.comp herr_tendsto).limsup_eq
  have hlimsup_g : Filter.limsup (fun m ↦ (g m : EReal)) atTop ≤
    (arakelovVol d R_diff : EReal) := by
    rw [Filter.limsup_le_iff]
    intro y hy
    cases y with
    | bot => exact absurd hy (not_lt_of_ge bot_le)
    | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
    | coe r =>
      have hlt : arakelovVol d R_diff < r := EReal.coe_lt_coe_iff.mp hy
      have hr_pos : 0 < r := lt_of_le_of_lt (arakelovVol_nonneg d R_diff) hlt
      have hlt_enn : ennrealArakelovVol d R_diff < ENNReal.ofReal r := by
        rw [arakelovVol_def] at hlt
        rw [← ENNReal.ofReal_toReal hfin_diff]
        exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hlt
      rw [ennrealArakelovVol_def] at hlt_enn
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlt_enn, eventually_ge_atTop 1]
        with m hm hm1
      have hrew := ennreal_ofReal_div_natCast_pow_abc (R_diff.smallSectionLogCount_nonneg m)
        (c := (d + 1).factorial) (k := d + 1) hm1
      rw [← hrew] at hm
      exact EReal.coe_lt_coe_iff.mpr
        ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mp (by simpa [g] using hm))
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      erealArakelovChiVol d R_A ≤ ((arakelovVol d R_diff + (V_err + ε) : ℝ) : EReal) :=
    fun ε hε ↦ by
      have hlt : Filter.limsup
          (fun m : ℕ ↦ ((divErr m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) : ℝ) : EReal))
          atTop < ((V_err + ε : ℝ) : EReal) :=
        lt_of_le_of_lt herr (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right V_err hε))
      have hev_err : ∀ᶠ m in atTop,
          divErr m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) < V_err + ε := by
        filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with m hm
        exact EReal.coe_lt_coe_iff.mp hm
      have hle_ev : ∀ᶠ m in atTop,
          (f m : EReal) ≤ ((g m : EReal) + ((V_err + ε : ℝ) : EReal)) + (errMink m : EReal) := by
        filter_upwards [hrank, eventually_ge_atTop 1, hle, hev_err] with m _ hm1 hmink hm_err
        have hm_pos : (0 : ℝ) < (m : ℝ) ^ (d + 1) := pow_pos (Nat.cast_pos.mpr (by omega)) _
        have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have h1 : R_A.arakelovEulerChar m ≤
            R_diff.smallSectionLogCount m + divErr m +
              (((R_A.rank m : ℝ) / 2) * Real.log (R_A.rank m : ℝ) +
                (R_A.rank m : ℝ) * Real.log (Nat.ceil (2 * R_A.distortion m) : ℝ)) := by
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (div_pos hfac_pos hm_pos))
        have h3 : f m ≤ g m + (V_err + ε) + errMink m := by
          simp only [f, g, errMink]
          have hring :
              (R_diff.smallSectionLogCount m + divErr m +
                (((R_A.rank m : ℝ) / 2) * Real.log (R_A.rank m : ℝ) +
                  (R_A.rank m : ℝ) * Real.log (Nat.ceil (2 * R_A.distortion m) : ℝ))) *
                (((d + 1).factorial : ℝ) / (m : ℝ) ^ (d + 1)) =
              R_diff.smallSectionLogCount m * ((d + 1).factorial : ℝ) / (m : ℝ) ^ (d + 1) +
                divErr m * ((d + 1).factorial : ℝ) / (m : ℝ) ^ (d + 1) +
                ((d + 1).factorial : ℝ) *
                  (((R_A.rank m : ℝ) / 2) * Real.log (R_A.rank m : ℝ) / (m : ℝ) ^ (d + 1) +
                    (R_A.rank m : ℝ) * Real.log (Nat.ceil (2 * R_A.distortion m) : ℝ) /
                      (m : ℝ) ^ (d + 1)) := by ring
          have hringL : R_A.arakelovEulerChar m * (((d + 1).factorial : ℝ) / (m : ℝ) ^ (d + 1)) =
              R_A.arakelovEulerChar m * ((d + 1).factorial : ℝ) / (m : ℝ) ^ (d + 1) := by ring
          linarith
        exact_mod_cast h3
      have hconst_lim : Filter.limsup (fun _ : ℕ ↦ ((V_err + ε : ℝ) : EReal)) atTop =
          ((V_err + ε : ℝ) : EReal) := Filter.limsup_const _
      have hg_not_bot : Filter.limsup (fun m ↦ (g m : EReal)) atTop ≠ ⊥ := by
        intro hbot
        have h0le : (0 : EReal) ≤ Filter.limsup (fun m ↦ (g m : EReal)) atTop := by
          calc
            (0 : EReal) = Filter.limsup (fun _ : ℕ ↦ (0 : EReal)) atTop :=
              (Filter.limsup_const _).symm
            _ ≤ Filter.limsup (fun m ↦ (g m : EReal)) atTop := by
              refine Filter.limsup_le_limsup ?_
              filter_upwards [eventually_ge_atTop 1] with m _
              have h0 : (0 : ℝ) ≤ g m := div_nonneg (mul_nonneg
                (R_diff.smallSectionLogCount_nonneg m) (Nat.cast_nonneg _)) (by positivity)
              exact_mod_cast h0
        rw [hbot] at h0le
        exact absurd h0le (by decide)
      have hsum1 : Filter.limsup (fun m ↦ (g m : EReal) + ((V_err + ε : ℝ) : EReal)) atTop ≤
          (arakelovVol d R_diff : EReal) + ((V_err + ε : ℝ) : EReal) := by
        have hadd := EReal.limsup_add_le
          (Or.inl hg_not_bot) (Or.inr (by rw [hconst_lim]; exact EReal.coe_ne_bot _))
        rw [hconst_lim] at hadd
        exact le_trans hadd (add_le_add hlimsup_g le_rfl)
      have hsum1_not_top :
          Filter.limsup (fun m ↦ (g m : EReal) + ((V_err + ε : ℝ) : EReal)) atTop ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [← EReal.coe_add]; exact EReal.coe_ne_top _) hsum1
      rw [erealArakelovChiVol_def]
      calc
        Filter.limsup (fun m ↦ (f m : EReal)) atTop
            ≤ Filter.limsup
                (fun m ↦ ((g m : EReal) + ((V_err + ε : ℝ) : EReal)) + (errMink m : EReal))
                atTop := Filter.limsup_le_limsup hle_ev
        _ ≤ Filter.limsup (fun m ↦ (g m : EReal) + ((V_err + ε : ℝ) : EReal)) atTop +
              Filter.limsup (fun m ↦ (errMink m : EReal)) atTop :=
              EReal.limsup_add_le (Or.inr (by rw [hlimsup_mink]; exact EReal.coe_ne_top _))
                (Or.inl hsum1_not_top)
        _ ≤ ((arakelovVol d R_diff : EReal) + ((V_err + ε : ℝ) : EReal)) + 0 :=
              add_le_add hsum1 hlimsup_mink.le
        _ = ((arakelovVol d R_diff + (V_err + ε) : ℝ) : EReal) := by
              rw [add_zero, ← EReal.coe_add]
  have hchi_top : erealArakelovChiVol d R_A ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hbound_eps 1 zero_lt_one)
  refine ⟨hchi_top, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  rw [arakelovChiVol_def]
  have hcoe : ((erealArakelovChiVol d R_A).toReal : EReal) = erealArakelovChiVol d R_A :=
    EReal.coe_toReal hchi_top hchi_bot
  have hle_coe : (((erealArakelovChiVol d R_A).toReal : ℝ) : EReal) ≤
      ((arakelovVol d R_diff + (V_err + ε) : ℝ) : EReal) := hcoe ▸ hbound_eps ε hε
  have hle_real := EReal.coe_le_coe_iff.mp hle_coe
  linarith

/-- Arithmetic bigness criterion via Minkowski–Cartier Euler-characteristic dominance over the
asymptotic divisor/quotient error `V_err`. -/
theorem isArithmeticallyBig_of_eulerChar_sub_div_pos
    {A B : Type*} [CommRing A] [CommRing B] (d : ℕ)
    (R_A : AdelicGradedSectionRing A) (R_diff : AdelicGradedSectionRing B)
    (hdist : HasControlledDistortion d R_A)
    (hrank : ∀ᶠ m in atTop, 1 ≤ R_A.rank m)
    (hchi_bot : erealArakelovChiVol d R_A ≠ ⊥)
    (hfin_diff : ennrealArakelovVol d R_diff ≠ ⊤)
    (divErr : ℕ → ℝ) (V_err : ℝ)
    (hle : ∀ᶠ m in atTop,
      R_A.arakelovEulerChar m - ((R_A.rank m : ℝ) / 2) * Real.log (R_A.rank m : ℝ) -
          (R_A.rank m : ℝ) * Real.log (Nat.ceil (2 * R_A.distortion m) : ℝ) ≤
        R_diff.smallSectionLogCount m + divErr m)
    (herr : Filter.limsup
      (fun m : ℕ ↦ ((divErr m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) : ℝ) : EReal))
      atTop ≤ (V_err : EReal))
    (hpos : V_err < arakelovChiVol d R_A) :
    0 < arakelovVol d R_diff ∧ IsArithmeticallyBig d R_diff := by
  have hsub := arakelovChiVol_sub_le_arakelovVol_of_eulerChar_le d R_A R_diff hdist hrank
    hchi_bot hfin_diff divErr V_err hle herr
  have hvol_pos : 0 < arakelovVol d R_diff := by linarith [hsub.2]
  exact ⟨hvol_pos, (isArithmeticallyBig_iff_arakelovVol_pos d R_diff).mpr ⟨hfin_diff, hvol_pos⟩⟩

/-- Arithmetic bigness criterion via asymptotic small-section log-count comparison with `R_A`:
whenever `V_err < arakelovVol d R_A`, `R_diff` has strictly positive volume and is arithmetically
big. -/
theorem isArithmeticallyBig_of_smallSectionLogCount_sub_pos
    {A B : Type*} [CommRing A] [CommRing B] (d : ℕ)
    (R_A : AdelicGradedSectionRing A) (R_diff : AdelicGradedSectionRing B)
    (hfin_diff : ennrealArakelovVol d R_diff ≠ ⊤)
    (divErr : ℕ → ℝ) (V_err : ℝ)
    (hle : ∀ᶠ m in atTop, R_A.smallSectionLogCount m ≤ R_diff.smallSectionLogCount m + divErr m)
    (herr : Filter.limsup
      (fun m : ℕ ↦ ((divErr m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) : ℝ) : EReal))
      atTop ≤ (V_err : EReal))
    (hpos : V_err < arakelovVol d R_A) :
    0 < arakelovVol d R_diff ∧ IsArithmeticallyBig d R_diff := by
  have hvol := arakelovVol_ge_of_smallSectionLogCount_sub_le d R_A R_diff divErr V_err hle herr
    hfin_diff
  have hvol_pos : 0 < arakelovVol d R_diff := by linarith
  exact ⟨hvol_pos, (isArithmeticallyBig_iff_arakelovVol_pos d R_diff).mpr ⟨hfin_diff, hvol_pos⟩⟩

end AdelicBigness

end AlgebraicGeometry.AdelicSectionVolume

/-! ### 3. Scheme-Level Small-Section Existence via `twistDualChain` -/

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry

section SchemeExistence

variable {R K : Type u} [CommRing R] [NormedField K] [Algebra R K]
  {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]

/-- Strict positivity of `h0HatBounded m C` produces a nonzero bounded global section. -/
theorem exists_ne_zero_arithBoundedSection_of_h0HatBounded_pos
    {L : InvertibleSheaf X} {m : ArchContinuousMetric K (fiberLineBundle R K L)}
    {C : ℝ} (hC : 0 ≤ C) (hpos : 0 < h0HatBounded m C) :
    ∃ s ∈ arithBoundedSections m C, s ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hsing : arithBoundedSections m C = {(0 : Γ(L.obj, ⊤))} := by
    ext s
    exact ⟨fun hs ↦ Set.mem_singleton_iff.mpr (hnone s hs),
      fun hs ↦ (Set.mem_singleton_iff.mp hs) ▸ zero_mem_arithBoundedSections m hC⟩
  rw [h0HatBounded_def, hsing, Nat.card_coe_set_eq, Set.ncard_singleton] at hpos
  norm_num at hpos

/-- Along a regular global section `s : Γ(B.obj, ⊤)` with fiber norm `c ≥ 2` on `X_K^{an}`,
strict telescoping dominance yields a nonzero `C₀`-bounded global section of
`twistDualChain M B k`. -/
theorem exists_ne_zero_arithSmallSection_twistDualChain (M B : InvertibleSheaf X)
    (m_M : ArchContinuousMetric K (fiberLineBundle R K M))
    (m_B : ArchContinuousMetric K (fiberLineBundle R K B))
    {s : Γ(B.obj, ⊤)} (hs : B.IsRegularSection s)
    [Scheme.Over (B.zeroLocusIdealSheaf s).subscheme (Spec (.of R))]
    [Scheme.Hom.IsOver (B.zeroLocusIdealSheaf s).subschemeι (Spec (.of R))]
    {c C₀ : ℝ} (hc : 2 ≤ c) (hC₀ : 0 ≤ C₀)
    (hs_lb : ∀ p, c ≤ m_B.norm ⊤ (fiberSection R K B s) p)
    (hfin_m : ∀ j : ℕ, Finite (arithBoundedSections
      (twistDualMetricChain M B m_M m_B j) C₀))
    (hfin_D : ∀ j : ℕ, Finite (arithBoundedSections
      (twistDualDivisorMetric M B m_M m_B (B.zeroLocusIdealSheaf s) j) C₀))
    {k : ℕ}
    (hdom : ∑ j ∈ Finset.range k, h0HatBounded
        (twistDualDivisorMetric M B m_M m_B (B.zeroLocusIdealSheaf s) j) C₀ <
      h0HatBounded m_M C₀) :
    ∃ a ∈ arithBoundedSections (twistDualMetricChain M B m_M m_B k) C₀, a ≠ 0 := by
  have hle := h0HatBounded_twistDualChain_le_of_two_le M B m_M m_B hs hc hC₀ hs_lb hfin_m hfin_D k
  have hpos : 0 < h0HatBounded (twistDualMetricChain M B m_M m_B k) C₀ := by linarith
  exact exists_ne_zero_arithBoundedSection_of_h0HatBounded_pos hC₀ hpos

/-- General-multiplier (`0 < c`) scheme-level nonzero section existence along
`twistDualChain M B k` at radius `max 1 (2 / c) ^ k * C₀`. -/
theorem exists_ne_zero_arithBoundedSection_twistDualChain_of_pos (M B : InvertibleSheaf X)
    (m_M : ArchContinuousMetric K (fiberLineBundle R K M))
    (m_B : ArchContinuousMetric K (fiberLineBundle R K B))
    {s : Γ(B.obj, ⊤)} (hs : B.IsRegularSection s)
    [Scheme.Over (B.zeroLocusIdealSheaf s).subscheme (Spec (.of R))]
    [Scheme.Hom.IsOver (B.zeroLocusIdealSheaf s).subschemeι (Spec (.of R))]
    {c C₀ : ℝ} (hc : 0 < c) (hC₀ : 0 ≤ C₀)
    (hs_lb : ∀ p, c ≤ m_B.norm ⊤ (fiberSection R K B s) p)
    (hfin_m : ∀ j : ℕ, Finite (arithBoundedSections
      (twistDualMetricChain M B m_M m_B j) (max 1 (2 / c) ^ j * C₀)))
    (hfin_D : ∀ j : ℕ, Finite (arithBoundedSections
      (twistDualDivisorMetric M B m_M m_B (B.zeroLocusIdealSheaf s) j)
      (max 1 (2 / c) ^ j * C₀)))
    {k : ℕ}
    (hdom : ∑ j ∈ Finset.range k, h0HatBounded
        (twistDualDivisorMetric M B m_M m_B (B.zeroLocusIdealSheaf s) j)
        (max 1 (2 / c) ^ j * C₀) <
      h0HatBounded m_M C₀) :
    ∃ a ∈ arithBoundedSections (twistDualMetricChain M B m_M m_B k)
      (max 1 (2 / c) ^ k * C₀), a ≠ 0 := by
  have hle := h0HatBounded_twistDualChain_le M B m_M m_B hs hc hC₀ hs_lb hfin_m hfin_D k
  have hpos : 0 < h0HatBounded (twistDualMetricChain M B m_M m_B k)
      (max 1 (2 / c) ^ k * C₀) := by linarith
  have hrad : 0 ≤ max 1 (2 / c) ^ k * C₀ :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) k) hC₀
  exact exists_ne_zero_arithBoundedSection_of_h0HatBounded_pos hrad hpos

end SchemeExistence

/-! ### 4. Non-Degenerate Difference Bigness Witnesses -/

section Witnesses

/-- Non-degenerate bigness witness on `blownUpSurfaceCone`: `A = (4, 4, -1)` and `B = (1, 1, 0)`
satisfy `A^2 - 2 · A · B = 15 > 0`, making `A - B = (3, 3, -1)` big with positive arithmetic
volume. -/
theorem Arakelov.blownUpSurfaceCone_isBig_sub_witness :
    let A : ℝ × ℝ × ℝ := (4, 4, -1)
    let B : ℝ × ℝ × ℝ := (1, 1, 0)
    A ∈ PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone.nefCone ∧
      B ∈ PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone.nefCone ∧
      0 < PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone.selfInter A -
        (2 : ℝ) * PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone.mixedPair A B ∧
      PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone.IsBig (A - B) ∧
      0 < PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone.arakelovVol (A - B) := by
  intro A B
  have hA : A ∈ PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone.nefCone := by
    rw [PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone_nefCone,
      PaperLib.AlgebraicGeometry.Arakelov.mem_blownUpSurfaceNefCone]
    norm_num
  have hB : B ∈ PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone.nefCone := by
    rw [PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone_nefCone,
      PaperLib.AlgebraicGeometry.Arakelov.mem_blownUpSurfaceNefCone]
    norm_num
  have h0 : (⟨0, PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone.hd⟩ : Fin 2) = 0 := rfl
  have hself : PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone.selfInter A = 31 := by
    rw [PaperLib.AlgebraicGeometry.Arakelov.ArithIntersectionCone.selfInter_apply,
      PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone_inter,
      PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceInter_apply]
    norm_num
  have hmix : PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone.mixedPair A B = 8 := by
    rw [PaperLib.AlgebraicGeometry.Arakelov.ArithIntersectionCone.mixedPair_apply,
      PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone_inter,
      PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceInter_apply, h0]
    norm_num
  have hpos : 0 < PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone.selfInter A -
      (2 : ℝ) * PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone.mixedPair A B := by
    rw [hself, hmix]; norm_num
  have hbig := Arakelov.ArithIntersectionCone.isBig_sub_of_hasYuanSiu
    PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone
    PaperLib.AlgebraicGeometry.Arakelov.hasYuanSiu_blownUpSurfaceCone hA hB hpos
  have hsiu := ((PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone.hasYuanSiu_iff).mp
    PaperLib.AlgebraicGeometry.Arakelov.hasYuanSiu_blownUpSurfaceCone) A B hA hB
  have hvol : 0 < PaperLib.AlgebraicGeometry.Arakelov.blownUpSurfaceCone.arakelovVol (A - B) :=
    lt_of_lt_of_le hpos hsiu
  exact ⟨hA, hB, hpos, hbig, hvol⟩

open PaperLib.AlgebraicGeometry.AdelicSectionVolume in
/-- Non-degenerate bigness witness on `ℙ¹_ℤ` with the Weil sup-norm metric: whenever `a₂ < a₁`
and `0 ≤ lam₂ < lam₁`, the difference bundle `projLineWeilBundle (a₁ - a₂) (lam₁ - lam₂)` is
arithmetically big. -/
theorem projLineWeil_difference_isBig_witness {a₁ a₂ : ℕ} (ha : a₂ < a₁)
    {lam₁ lam₂ : ℝ} (hlam : lam₂ < lam₁) :
    IsArithmeticallyBig 1 (projLineWeilBundle (a₁ - a₂) (lam₁ - lam₂)) := by
  have hvol : arakelovVol 1 (projLineWeilBundle (a₁ - a₂) (lam₁ - lam₂)) =
      2 * ((a₁ - a₂ : ℕ) : ℝ) * (lam₁ - lam₂) := by
    rw [arakelovVol_projLineWeilBundle (by omega), max_eq_left (sub_nonneg.mpr hlam.le)]
  have ha_pos : (0 : ℝ) < ((a₁ - a₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < arakelovVol 1 (projLineWeilBundle (a₁ - a₂) (lam₁ - lam₂)) := by
    rw [hvol]
    exact mul_pos (mul_pos (by norm_num) ha_pos) (sub_pos.mpr hlam)
  exact AdelicSectionVolume.isArithmeticallyBig_of_arakelovVol_pos hpos

open PaperLib.AlgebraicGeometry.AdelicSectionVolume in
/-- Non-degenerate bigness witness on `ℙ¹_ℤ` with the Fubini–Study metric: whenever `a₂ < a₁`,
`0 ≤ lam₂ ≤ lam₁`, and `(a₁^2 / 2 + 2 a₁ lam₁) - 2(a₁ a₂ / 2 + a₁ lam₂ + a₂ lam₁) > 0`, the
difference bundle `projLineFubiniStudyBundle (a₁ - a₂) (lam₁ - lam₂)` is arithmetically big. -/
theorem projLineFubiniStudy_difference_isBig_witness {a₁ a₂ : ℕ} (ha : a₂ < a₁)
    {lam₁ lam₂ : ℝ} (hlam₂ : 0 ≤ lam₂) (hlam : lam₂ ≤ lam₁)
    (hsiu_pos : 0 < ((a₁ : ℝ) ^ 2 / 2 + 2 * (a₁ : ℝ) * lam₁) -
      2 * ((a₁ : ℝ) * (a₂ : ℝ) / 2 + (a₁ : ℝ) * lam₂ + (a₂ : ℝ) * lam₁)) :
    IsArithmeticallyBig 1 (projLineFubiniStudyBundle (a₁ - a₂) (lam₁ - lam₂)) := by
  have hge := projLineFubiniStudy_difference_volume_witness ha hlam₂ hlam
  have hvol_pos : 0 < arakelovVol 1 (projLineFubiniStudyBundle (a₁ - a₂) (lam₁ - lam₂)) :=
    lt_of_lt_of_le hsiu_pos hge
  exact AdelicSectionVolume.isArithmeticallyBig_of_arakelovVol_pos hvol_pos

end Witnesses

end AlgebraicGeometry
