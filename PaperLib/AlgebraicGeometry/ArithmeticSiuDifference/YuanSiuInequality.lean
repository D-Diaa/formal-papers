module

public import PaperLib.AlgebraicGeometry.ArithmeticSiuDifference.ArithmeticBignessCriterion
public import PaperLib.AlgebraicGeometry.Arithmetic.Arakelov.PositiveIntersectionProduct
public import PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume.ArithmeticVolumeFunction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Yuan's Arithmetic Siu Inequality for Differences of Arithmetically Nef Bundles

Establishes Yuan's arithmetic Siu inequality in both its asymptotic adelic graded section-ring
form and its arbitrary-dimension arithmetic intersection-cone form, together with non-vacuity and
optimality witnesses:

1. **Asymptotic adelic Yuan–Siu Siu-difference theorem (`AlgebraicGeometry.AdelicSectionVolume`)**:
   combining Minkowski's Euler-characteristic comparison and iterated Cartier quotient telescoping
   over $m$ divisor steps (for $m \gg 0$) whose logarithmic restriction quotients grow at most like
   $\frac{m^d}{d!} V_D$, we prove
   $\widehat{\mathrm{vol}}_{\chi}(d, R_A) - (d + 1) V_D \le \widehat{\mathrm{vol}}(d,
   R_{\mathrm{diff}})$
   with the sharp arithmetic dimension constant $d + 1$, together with the concrete witness
   `yuanSiu_iterated_quotient_witness` for $R_A \neq R_{\mathrm{diff}}$.
2. **Multi-factor arithmetic product intersection systems (`AlgebraicGeometry.Arakelov`)**:
   arbitrary-dimension $d \ge 1$ product intersection cones `arithProdCone d hd` on `Fin d → ℝ`
   (unconditionally satisfying `HasYuanSiu` for all $d \ge 1$), plus the $3$-parameter arithmetic
   product surface cone `projProductSurfaceCone` matching `projProductBundleFamily` on
   $\mathbb{P}^1_{\mathbb{Z}} \times \mathbb{P}^1_{\mathbb{Z}}$.
3. **Extended multi-divisor and scaled Siu inequalities (`ArithIntersectionCone`)**:
   finite-sum and bilateral-scaling consequences of `HasYuanSiu`.
4. **Optimality & strict-inequality witnesses in every dimension $d \ge 1$**:
   `yuanSiu_factor_optimal` proves that the constant $d$ in Yuan's inequality cannot be replaced
   by any $c < d$ in any arithmetic dimension $d \ge 1$.
-/

public section

open Filter Topology
open scoped BigOperators ENNReal

/-! ### 1. Asymptotic Adelic Yuan–Siu Siu-Difference Theorem -/

namespace AlgebraicGeometry.AdelicSectionVolume

open PaperLib.AlgebraicGeometry.AdelicSectionVolume

section AdelicYuanSiu

/-- **Asymptotic Adelic Yuan–Siu Difference Inequality**: if `R_A` has controlled distortion,
eventually positive rank, and finite lower $\chi$-volume, `R_diff` has finite arithmetic volume,
and the Euler-characteristic minus Minkowski error of `R_A` is asymptotically dominated by
`R_diff.smallSectionLogCount m + m * divStep m` where `limsup (divStep m * d! / m^d) ≤ V_D`,
then `arakelovChiVol d R_A - (d + 1) * V_D ≤ arakelovVol d R_diff`. -/
theorem arakelovVol_sub_ge_yuanSiu_of_divisor_bound
    {A B : Type*} [CommRing A] [CommRing B] (d : ℕ)
    (R_A : AdelicGradedSectionRing A) (R_diff : AdelicGradedSectionRing B)
    (hdist : HasControlledDistortion d R_A)
    (hrank : ∀ᶠ m in atTop, 1 ≤ R_A.rank m)
    (hchi_bot : erealArakelovChiVol d R_A ≠ ⊥)
    (hfin_diff : ennrealArakelovVol d R_diff ≠ ⊤)
    (divStep : ℕ → ℝ) (V_D : ℝ)
    (hle : ∀ᶠ m in atTop,
      R_A.arakelovEulerChar m - ((R_A.rank m : ℝ) / 2) * Real.log (R_A.rank m : ℝ) -
          (R_A.rank m : ℝ) * Real.log (Nat.ceil (2 * R_A.distortion m) : ℝ) ≤
        R_diff.smallSectionLogCount m + (m : ℝ) * divStep m)
    (hdiv_lim : Filter.limsup
      (fun m : ℕ ↦ ((divStep m * (d.factorial : ℝ) / ((m : ℝ) ^ d) : ℝ) : EReal))
      atTop ≤ (V_D : EReal)) :
    erealArakelovChiVol d R_A ≠ ⊤ ∧
      arakelovChiVol d R_A - (d + 1 : ℝ) * V_D ≤ arakelovVol d R_diff := by
  have herr_lim : Filter.limsup
      (fun m : ℕ ↦
        ((((m : ℝ) * divStep m) * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) : ℝ) : EReal))
      atTop ≤ (((d + 1 : ℝ) * V_D : ℝ) : EReal) := by
    rw [Filter.limsup_le_iff]
    intro y hy
    cases y with
    | bot => exact absurd hy (not_lt_of_ge bot_le)
    | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
    | coe r =>
      have hlt_real : (d + 1 : ℝ) * V_D < r := EReal.coe_lt_coe_iff.mp hy
      have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
      have hVD_lt : V_D < r / (d + 1 : ℝ) := (lt_div_iff₀' hd1_pos).mpr hlt_real
      have hdiv_lt : Filter.limsup
          (fun m : ℕ ↦ ((divStep m * (d.factorial : ℝ) / ((m : ℝ) ^ d) : ℝ) : EReal))
          atTop < ((r / (d + 1 : ℝ) : ℝ) : EReal) :=
        lt_of_le_of_lt hdiv_lim (EReal.coe_lt_coe_iff.mpr hVD_lt)
      filter_upwards [Filter.eventually_lt_of_limsup_lt hdiv_lt, eventually_ge_atTop 1]
        with m hm hm1
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm_real : divStep m * (d.factorial : ℝ) / ((m : ℝ) ^ d) < r / (d + 1 : ℝ) :=
        EReal.coe_lt_coe_iff.mp hm
      have hmul : (d + 1 : ℝ) * (divStep m * (d.factorial : ℝ) / ((m : ℝ) ^ d)) < r := by
        calc
          (d + 1 : ℝ) * (divStep m * (d.factorial : ℝ) / ((m : ℝ) ^ d))
              < (d + 1 : ℝ) * (r / (d + 1 : ℝ)) := mul_lt_mul_of_pos_left hm_real hd1_pos
          _ = r := mul_div_cancel₀ r hd1_pos.ne'
      have hident :
          ((m : ℝ) * divStep m) * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) =
            (d + 1 : ℝ) * (divStep m * (d.factorial : ℝ) / ((m : ℝ) ^ d)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
        field_simp [hm_ne]
      exact EReal.coe_lt_coe_iff.mpr (hident.symm ▸ hmul)
  exact arakelovChiVol_sub_le_arakelovVol_of_eulerChar_le d R_A R_diff hdist hrank hchi_bot
    hfin_diff (fun m ↦ (m : ℝ) * divStep m) ((d + 1 : ℝ) * V_D) hle herr_lim

/-- **Iterated Quotient-Chain Yuan–Siu Difference Theorem**: directly deduces
`arakelovChiVol d R_A - (d + 1) * V_D ≤ arakelovVol d R_diff` from an $m$-step Cartier
filtration chain `chain m : ℕ → AdelicGradedSectionRing A` connecting `R_A` at $j = 0$ to
`R_diff` at $j = m$ for all sufficiently large degrees $m$, with per-step quotient log-count
bounded by `divStep m` for $j < m$. -/
theorem arakelovVol_sub_ge_yuanSiu_of_iterated_quotient
    {A : Type*} [CommRing A] (d : ℕ)
    (R_A R_diff : AdelicGradedSectionRing A)
    (chain : ℕ → ℕ → AdelicGradedSectionRing A)
    (hchain_zero : ∀ᶠ m in atTop, chain m 0 = R_A)
    (hchain_end : ∀ᶠ m in atTop, chain m m = R_diff)
    (Q : ℕ → ℕ → Type*) [∀ m j, AddCommGroup (Q m j)]
    (ι : ∀ m j : ℕ, j < m → (chain m (j + 1)).sections m →+ (chain m j).sections m)
    (res : ∀ m j : ℕ, j < m → (chain m j).sections m →+ Q m j)
    (h_ker : ∀ m j (hj : j < m) (u : (chain m j).sections m),
      res m j hj u = 0 → u ∈ Set.range (ι m j hj))
    (S_Q : ∀ m j : ℕ, j < m → Finset (Q m j))
    (h_img : ∀ m j (hj : j < m) (u : (chain m j).sections m),
      (u : A) ∈ (chain m j).smallSections m → res m j hj u ∈ S_Q m j hj)
    (hdiv : ∀ m j (hj : j < m) (y : (chain m (j + 1)).sections m),
      (chain m j).supNorm m (ι m j hj y : A) ≤ 2 → (chain m (j + 1)).supNorm m (y : A) ≤ 1)
    (hdist : HasControlledDistortion d R_A)
    (hrank : ∀ᶠ m in atTop, 1 ≤ R_A.rank m)
    (hchi_bot : erealArakelovChiVol d R_A ≠ ⊥)
    (hfin_diff : ennrealArakelovVol d R_diff ≠ ⊤)
    (divStep : ℕ → ℝ) (V_D : ℝ)
    (hstep_le : ∀ᶠ m in atTop, ∀ (j : ℕ) (hj : j < m),
      Real.log ((S_Q m j hj).card : ℝ) ≤ divStep m)
    (hdiv_lim : Filter.limsup
      (fun m : ℕ ↦ ((divStep m * (d.factorial : ℝ) / ((m : ℝ) ^ d) : ℝ) : EReal))
      atTop ≤ (V_D : EReal)) :
    erealArakelovChiVol d R_A ≠ ⊤ ∧
      arakelovChiVol d R_A - (d + 1 : ℝ) * V_D ≤ arakelovVol d R_diff := by
  have hle : ∀ᶠ m in atTop,
      R_A.arakelovEulerChar m - ((R_A.rank m : ℝ) / 2) * Real.log (R_A.rank m : ℝ) -
          (R_A.rank m : ℝ) * Real.log (Nat.ceil (2 * R_A.distortion m) : ℝ) ≤
        R_diff.smallSectionLogCount m + (m : ℝ) * divStep m := by
    filter_upwards [hrank, hchain_zero, hchain_end, hstep_le] with m hrm hz hend hstep
    have hr₀ : 1 ≤ (chain m 0).rank m := by rwa [hz]
    have htele_k : ∀ k ≤ m,
        (chain m 0).smallSectionLogCount m ≤
          (chain m k).smallSectionLogCount m +
            ∑ j ∈ Finset.range k,
              if hj : j < m then Real.log ((S_Q m j hj).card : ℝ) else 0 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hkm : k < m := Nat.lt_of_succ_le hk
        have ih' := ih (Nat.le_of_lt hkm)
        have hq := smallSectionLogCount_le_add_quotient_unit (chain m k) (chain m (k + 1)) m
          (ι m k hkm) (res m k hkm) (h_ker m k hkm) (S_Q m k hkm) (h_img m k hkm) (hdiv m k hkm)
        rw [Finset.sum_range_succ]
        split_ifs
        linarith
    have hmink := (chain m 0).arakelovEulerChar_sub_le_smallSectionLogCount hr₀
    have htele := htele_k m le_rfl
    rw [hz] at hmink htele
    rw [hend] at htele
    have hsum : (∑ j ∈ Finset.range m,
        if hj : j < m then Real.log ((S_Q m j hj).card : ℝ) else 0) ≤ (m : ℝ) * divStep m := by
      calc
        (∑ j ∈ Finset.range m,
            if hj : j < m then Real.log ((S_Q m j hj).card : ℝ) else 0)
            ≤ ∑ _j ∈ Finset.range m, divStep m := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjm : j < m := Finset.mem_range.mp hj
              split_ifs
              exact hstep j hjm
        _ = (m : ℝ) * divStep m := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  exact arakelovVol_sub_ge_yuanSiu_of_divisor_bound d R_A R_diff hdist hrank hchi_bot hfin_diff
    divStep V_D hle hdiv_lim

/-- Under strict positivity `arakelovChiVol d R_A - (d + 1) * V_D > 0`, `R_diff` is
arithmetically big. -/
theorem isArithmeticallyBig_sub_of_divisor_bound
    {A B : Type*} [CommRing A] [CommRing B] (d : ℕ)
    (R_A : AdelicGradedSectionRing A) (R_diff : AdelicGradedSectionRing B)
    (hdist : HasControlledDistortion d R_A)
    (hrank : ∀ᶠ m in atTop, 1 ≤ R_A.rank m)
    (hchi_bot : erealArakelovChiVol d R_A ≠ ⊥)
    (hfin_diff : ennrealArakelovVol d R_diff ≠ ⊤)
    (divStep : ℕ → ℝ) (V_D : ℝ)
    (hle : ∀ᶠ m in atTop,
      R_A.arakelovEulerChar m - ((R_A.rank m : ℝ) / 2) * Real.log (R_A.rank m : ℝ) -
          (R_A.rank m : ℝ) * Real.log (Nat.ceil (2 * R_A.distortion m) : ℝ) ≤
        R_diff.smallSectionLogCount m + (m : ℝ) * divStep m)
    (hdiv_lim : Filter.limsup
      (fun m : ℕ ↦ ((divStep m * (d.factorial : ℝ) / ((m : ℝ) ^ d) : ℝ) : EReal))
      atTop ≤ (V_D : EReal))
    (hpos : (d + 1 : ℝ) * V_D < arakelovChiVol d R_A) :
    0 < arakelovVol d R_diff ∧ IsArithmeticallyBig d R_diff := by
  have hsub := arakelovVol_sub_ge_yuanSiu_of_divisor_bound d R_A R_diff hdist hrank hchi_bot
    hfin_diff divStep V_D hle hdiv_lim
  have hvol_pos : 0 < arakelovVol d R_diff := by linarith [hsub.2]
  exact ⟨hvol_pos, (isArithmeticallyBig_iff_arakelovVol_pos d R_diff).mpr ⟨hfin_diff, hvol_pos⟩⟩

/-- Non-degenerate non-vacuity witness for `arakelovVol_sub_ge_yuanSiu_of_iterated_quotient` with
distinct section rings `R_A = projProductWeilRing.twistMetric 5` and
`R_diff = projProductWeilRing.twistMetric 4` (`R_A ≠ R_diff`, `arakelovChiVol 2 R_A = 30`,
`arakelovVol 2 R_diff = 24`), jointly satisfying every hypothesis of the theorem with
multiplicative step `6` and quotient `Fin ((m + 1) * (m + 1)) → ZMod 6`. -/
theorem yuanSiu_iterated_quotient_witness :
    let R_A := projProductWeilRing.twistMetric 5
    let R_diff := projProductWeilRing.twistMetric 4
    let chain : ℕ → ℕ → AdelicGradedSectionRing (MvPolynomial (Fin 2) ℤ) :=
      fun m j ↦ projProductWeilRing.twistMetric (5 - (j : ℝ) / (m : ℝ))
    let divStep : ℕ → ℝ := fun m ↦ (((m + 1) * (m + 1) : ℕ) : ℝ) * Real.log 6
    let V_D : ℝ := 2 * Real.log 6
    R_A ≠ R_diff ∧
      HasControlledDistortion 2 R_A ∧
      (∀ᶠ m in atTop, 1 ≤ R_A.rank m) ∧
      erealArakelovChiVol 2 R_A ≠ ⊥ ∧
      ennrealArakelovVol 2 R_diff ≠ ⊤ ∧
      (∀ᶠ m in atTop, chain m 0 = R_A) ∧
      (∀ᶠ m in atTop, chain m m = R_diff) ∧
      (∃ (Q : ℕ → ℕ → Type) (_ : ∀ m j, AddCommGroup (Q m j))
        (ι : ∀ m j : ℕ, j < m → (chain m (j + 1)).sections m →+ (chain m j).sections m)
        (res : ∀ m j : ℕ, j < m → (chain m j).sections m →+ Q m j)
        (S_Q : ∀ m j : ℕ, j < m → Finset (Q m j)),
        (∀ m j (hj : j < m) (u : (chain m j).sections m),
          res m j hj u = 0 → u ∈ Set.range (ι m j hj)) ∧
        (∀ m j (hj : j < m) (u : (chain m j).sections m),
          (u : MvPolynomial (Fin 2) ℤ) ∈ (chain m j).smallSections m →
          res m j hj u ∈ S_Q m j hj) ∧
        (∀ m j (hj : j < m) (y : (chain m (j + 1)).sections m),
          (chain m j).supNorm m (ι m j hj y : MvPolynomial (Fin 2) ℤ) ≤ 2 →
          (chain m (j + 1)).supNorm m (y : MvPolynomial (Fin 2) ℤ) ≤ 1) ∧
        (∀ᶠ m in atTop, ∀ (j : ℕ) (hj : j < m),
          Real.log ((S_Q m j hj).card : ℝ) ≤ divStep m)) ∧
      Filter.limsup
        (fun m : ℕ ↦ ((divStep m * ((2 : ℕ).factorial : ℝ) / ((m : ℝ) ^ 2) : ℝ) : EReal))
        atTop ≤ (V_D : EReal) ∧
      (3 : ℝ) * V_D < arakelovChiVol 2 R_A ∧
      arakelovChiVol 2 R_A = 30 ∧
      arakelovVol 2 R_diff = 24 := by
  intro R_A R_diff chain divStep V_D
  have hgeom : Tendsto
      (fun m : ℕ ↦ (projProductWeilRing.rank m : ℝ) * ((2 : ℕ).factorial : ℝ) / ((m : ℝ) ^ 2))
      atTop (𝓝 2) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine (show Tendsto (fun m : ℕ ↦ 2 * (1 + (1 : ℝ) / (m : ℝ)) ^ 2) atTop (𝓝 2) by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow 2).const_mul 2).congr'
        (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [projProductWeilRing_rank, Nat.factorial, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hm_ne]; ring
  have hchi0 : erealArakelovChiVol 2 projProductWeilRing = 0 := by
    simpa using erealArakelovChiVol_eq_of_tendsto (d := 2) (R := projProductWeilRing) (v := 0)
      (by simp [projProductWeilRing_arakelovEulerChar])
  have hchi_RA : arakelovChiVol 2 R_A = 30 := by
    rw [show R_A = projProductWeilRing.twistMetric 5 from rfl,
      arakelovChiVol_twistMetric hgeom (by rw [hchi0]; exact EReal.zero_ne_bot)
        (by rw [hchi0]; exact EReal.zero_ne_top) 5,
      arakelovChiVol_projProductWeilRing]
    norm_num
  have hvol_RA : arakelovVol 2 R_A = 30 := by
    rw [show R_A = projProductWeilRing.twistMetric 5 from rfl,
      arakelovVol_projProductWeilRing_twist (lam := 5) (by norm_num)]
    norm_num
  have hvol_Rdiff : arakelovVol 2 R_diff = 24 := by
    rw [show R_diff = projProductWeilRing.twistMetric 4 from rfl,
      arakelovVol_projProductWeilRing_twist (lam := 4) (by norm_num)]
    norm_num
  have h_ne : R_A ≠ R_diff := fun h ↦ by
    have := congrArg (arakelovVol 2) h
    linarith
  have hdist : HasControlledDistortion 2 R_A := by
    simpa [hasControlledDistortion_def, R_A] using hasControlledDistortion_projProductWeilRing
  have hrank : ∀ᶠ m in atTop, 1 ≤ R_A.rank m := Eventually.of_forall fun m ↦ by
    simp only [R_A, AdelicGradedSectionRing.twistMetric_rank, projProductWeilRing_rank]
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m))
  have hchi_bot : erealArakelovChiVol 2 R_A ≠ ⊥ := by
    rw [show R_A = projProductWeilRing.twistMetric 5 from rfl,
      erealArakelovChiVol_twistMetric hgeom 5, hchi0, zero_add]
    exact EReal.coe_ne_bot _
  have hfin_diff : ennrealArakelovVol 2 R_diff ≠ ⊤ :=
    ((isArithmeticallyBig_iff 2 R_diff).mp
      (isArithmeticallyBig_projProductWeilRing_twist (lam := 4) (by norm_num))).1
  have hchain_zero : ∀ᶠ m in atTop, chain m 0 = R_A :=
    Eventually.of_forall fun m ↦ by simp [chain, R_A]
  have hchain_end : ∀ᶠ m in atTop, chain m m = R_diff :=
    eventually_atTop.mpr ⟨1, fun m hm ↦ by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [chain, R_diff, div_self hm_ne]
      norm_num⟩
  let Q : ℕ → ℕ → Type := fun m _ ↦ Fin (projProductWeilRing.rank m) → ZMod 6
  let toBase : ∀ {m j : ℕ}, (chain m j).sections m → projProductWeilRing.sections m :=
    fun {m j} x ↦ ⟨x.1, by simpa [chain] using x.2⟩
  let ofBase : ∀ {m j : ℕ}, projProductWeilRing.sections m → (chain m j).sections m :=
    fun {m j} x ↦ ⟨x.1, by simpa [chain] using x.2⟩
  let ι : ∀ m j : ℕ, j < m → (chain m (j + 1)).sections m →+ (chain m j).sections m :=
    fun m j _ ↦
      { toFun := fun y ↦ ofBase ((6 : ℤ) • toBase y)
        map_zero' := by apply Subtype.ext; simp [ofBase, toBase]
        map_add' := fun a b ↦ by apply Subtype.ext; simp [ofBase, toBase, smul_add] }
  let res : ∀ m j : ℕ, j < m → (chain m j).sections m →+ Q m j :=
    fun m j _ ↦
      { toFun := fun u idx ↦ ((projProductWeilRing.basis m).repr (toBase u) idx : ZMod 6)
        map_zero' := by
          ext idx
          have hz : toBase (0 : (chain m j).sections m) = 0 := rfl
          rw [hz, map_zero, Finsupp.coe_zero, Pi.zero_apply, Int.cast_zero]; rfl
        map_add' := fun a b ↦ by
          ext idx
          have hadd : toBase (a + b) = toBase a + toBase b := rfl
          rw [hadd, map_add, Finsupp.coe_add, Pi.add_apply, Int.cast_add]; rfl }
  let S_Q : ∀ m j : ℕ, j < m → Finset (Q m j) := fun _ _ _ ↦ Finset.univ
  have h_ker : ∀ m j (hj : j < m) (u : (chain m j).sections m),
      res m j hj u = 0 → u ∈ Set.range (ι m j hj) := by
    intro m j hj u hu
    let c : Fin (projProductWeilRing.rank m) → ℤ :=
      fun idx ↦ (projProductWeilRing.basis m).repr (toBase u) idx / 6
    let y₀ : projProductWeilRing.sections m :=
      (projProductWeilRing.basis m).repr.symm (Finsupp.equivFunOnFinite.symm c)
    let y : (chain m (j + 1)).sections m := ofBase y₀
    refine ⟨y, ?_⟩
    apply Subtype.ext
    have hy_eq : (6 : ℤ) • y₀ = toBase u := by
      apply (projProductWeilRing.basis m).repr.injective
      ext idx
      rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        LinearEquiv.apply_symm_apply]
      have hsymm : (Finsupp.equivFunOnFinite.symm c) idx = c idx := rfl
      rw [hsymm]
      have hz : ((projProductWeilRing.basis m).repr (toBase u) idx : ZMod 6) = 0 :=
        congrFun hu idx
      have hdvd : (6 : ℤ) ∣ (projProductWeilRing.basis m).repr (toBase u) idx :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp hz
      exact Int.mul_ediv_cancel' hdvd
    exact (congrArg Subtype.val hy_eq : ((6 : ℤ) • y₀).1 = u.1)
  have h_img : ∀ m j (hj : j < m) (u : (chain m j).sections m),
      (u : MvPolynomial (Fin 2) ℤ) ∈ (chain m j).smallSections m → res m j hj u ∈ S_Q m j hj :=
    fun _ _ _ _ _ ↦ Finset.mem_univ _
  have hdiv : ∀ m j (hj : j < m) (y : (chain m (j + 1)).sections m),
      (chain m j).supNorm m (ι m j hj y : MvPolynomial (Fin 2) ℤ) ≤ 2 →
      (chain m (j + 1)).supNorm m (y : MvPolynomial (Fin 2) ℤ) ≤ 1 := by
    intro m j hj y hy
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsmul_val : (ι m j hj y : MvPolynomial (Fin 2) ℤ) =
        (6 : ℤ) • (y : MvPolynomial (Fin 2) ℤ) := rfl
    have hy_mem : (y : MvPolynomial (Fin 2) ℤ) ∈ projProductWeilRing.sections m :=
      by simpa [chain] using y.2
    rw [hsmul_val] at hy
    dsimp only [chain] at hy ⊢
    rw [AdelicGradedSectionRing.twistMetric_supNorm,
      projProductWeilRing.supNorm_zsmul m 6 hy_mem] at hy
    have habs6 : |((6 : ℤ) : ℝ)| = 6 := by norm_num
    rw [habs6] at hy
    let t : ℝ := Real.exp (-(m : ℝ) * (5 - (j : ℝ) / (m : ℝ))) *
      projProductWeilRing.supNorm m (y : MvPolynomial (Fin 2) ℤ)
    have ht_nonneg : 0 ≤ t :=
      mul_nonneg (Real.exp_pos _).le (projProductWeilRing.supNorm_nonneg m _)
    have ht_le : t ≤ 1 / 3 := by
      have : 6 * t ≤ 2 := by dsimp [t]; linarith
      linarith
    have hexp_eq : -(m : ℝ) * (5 - ((j + 1 : ℕ) : ℝ) / (m : ℝ)) =
        1 + -(m : ℝ) * (5 - (j : ℝ) / (m : ℝ)) := by
      push_cast; field_simp [hm_ne]; ring
    rw [AdelicGradedSectionRing.twistMetric_supNorm, hexp_eq, Real.exp_add, mul_assoc]
    have hexp1_le : Real.exp 1 ≤ 3 := by
      have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 3) (by omega)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.succ_eq_add_one, abs_one, one_pow, one_mul] at hb
      norm_num at hb
      linarith [(abs_le.mp hb).2]
    nlinarith [Real.exp_pos 1]
  have hstep_le : ∀ᶠ m in atTop, ∀ (j : ℕ) (hj : j < m),
      Real.log ((S_Q m j hj).card : ℝ) ≤ divStep m :=
    Eventually.of_forall fun m j hj ↦ by
      have hcard : (S_Q m j hj).card = 6 ^ ((m + 1) * (m + 1)) := by
        simp [S_Q, Q, ZMod.card, projProductWeilRing_rank]
      rw [hcard, Nat.cast_pow, Real.log_pow]
      exact le_rfl
  have hdiv_tend : Tendsto
      (fun m : ℕ ↦ ((divStep m * ((2 : ℕ).factorial : ℝ) / ((m : ℝ) ^ 2) : ℝ) : EReal))
      atTop (𝓝 (V_D : EReal)) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hreal : Tendsto (fun m : ℕ ↦ divStep m * ((2 : ℕ).factorial : ℝ) / ((m : ℝ) ^ 2))
        atTop (𝓝 V_D) := by
      refine (show Tendsto (fun m : ℕ ↦ V_D * (1 + (1 : ℝ) / (m : ℝ)) ^ 2) atTop (𝓝 V_D) by
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow 2).const_mul V_D).congr'
          (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [divStep, V_D, Nat.factorial, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hm_ne]; ring
    exact (EReal.continuous_coe_iff.mpr continuous_id).tendsto _ |>.comp hreal
  have hdiv_lim : Filter.limsup
      (fun m : ℕ ↦ ((divStep m * ((2 : ℕ).factorial : ℝ) / ((m : ℝ) ^ 2) : ℝ) : EReal))
      atTop ≤ (V_D : EReal) := by
    rw [hdiv_tend.limsup_eq]
  have hlog6_lt : Real.log 6 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hsum4 : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp 1 :=
      Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
    have h83 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, pow_one] at hsum4
      norm_num at hsum4 ⊢
      exact hsum4
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hpos : (3 : ℝ) * V_D < arakelovChiVol 2 R_A := by
    rw [hchi_RA]
    dsimp [V_D]
    linarith
  exact ⟨h_ne, hdist, hrank, hchi_bot, hfin_diff, hchain_zero, hchain_end,
    ⟨Q, fun m j ↦ inferInstance, ι, res, S_Q, h_ker, h_img, hdiv, hstep_le⟩,
    hdiv_lim, hpos, hchi_RA, hvol_Rdiff⟩

end AdelicYuanSiu

end AlgebraicGeometry.AdelicSectionVolume

/-! ### 2. Multi-Factor Arithmetic Product Cones and Arbitrary-Dimension Yuan–Siu -/

namespace AlgebraicGeometry.Arakelov

open PaperLib.AlgebraicGeometry.Arakelov

section ProductCones

private lemma prod_perm_update {d : ℕ} [DecidableEq (Fin d)] (x : Fin d → (Fin d → ℝ))
    (k : Fin d) (v : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    ∏ i : Fin d, Function.update x k v (σ i) i =
      v (σ.symm k) * ∏ i ∈ Finset.univ.erase (σ.symm k), x (σ i) i := by
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ Function.update x k v (σ i) i)
    (Finset.mem_univ (σ.symm k))]
  simp only [Equiv.apply_symm_apply, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hne_symm : i ≠ σ.symm k := Finset.ne_of_mem_erase hi
  have hne : σ i ≠ k := fun h ↦ hne_symm (by simpa using congrArg σ.symm h)
  rw [Function.update_of_ne hne]

/-- The symmetric permanent multilinear intersection form on `Fin d → ℝ`:
`inter x = ∑ σ : Equiv.Perm (Fin d), ∏ i, x (σ i) i`. -/
def arithProdInter (d : ℕ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ (Fin d → ℝ)) ℝ where
  toFun x := ∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, x (σ i) i
  map_update_add' x k a b := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [prod_perm_update x k (a + b) σ, prod_perm_update x k a σ, prod_perm_update x k b σ,
      Pi.add_apply]
    ring
  map_update_smul' x k c a := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [prod_perm_update x k (c • a) σ, prod_perm_update x k a σ, Pi.smul_apply, smul_eq_mul]
    ring

@[simp] theorem arithProdInter_apply (d : ℕ) (x : Fin d → (Fin d → ℝ)) :
    arithProdInter d x = ∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, x (σ i) i := by
  unfold arithProdInter; rfl

/-- The nonnegative orthant cone `{v : Fin d → ℝ | ∀ i, 0 ≤ v i}`. -/
def arithProdEffCone (d : ℕ) : PointedCone ℝ (Fin d → ℝ) where
  carrier := { v : Fin d → ℝ | ∀ i : Fin d, 0 ≤ v i }
  zero_mem' := fun _ ↦ le_refl 0
  add_mem' := fun hx hy i ↦ add_nonneg (hx i) (hy i)
  smul_mem' := fun ⟨_, hc⟩ _ hx i ↦ mul_nonneg hc (hx i)

@[simp] theorem mem_arithProdEffCone (d : ℕ) (v : Fin d → ℝ) :
    v ∈ arithProdEffCone d ↔ ∀ i : Fin d, 0 ≤ v i := Iff.rfl

private lemma real_eq_max_sub_ys (r : ℝ) : r = max r 0 - max (-r) 0 := by
  rcases le_total r 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

/-- The arbitrary-dimension `d ≥ 1` multi-factor arithmetic product intersection system on
`Fin d → ℝ`, modeling products of projective lines with unit top intersection. -/
def arithProdCone (d : ℕ) (hd : 1 ≤ d) : ArithIntersectionCone d (Fin d → ℝ) where
  hd := hd
  inter := arithProdInter d
  inter_symm := fun τ x ↦ by
    simp only [arithProdInter_apply, Function.comp_apply]
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ by rfl
  nefCone := arithProdEffCone d
  effCone := arithProdEffCone d
  nef_le_eff := le_refl _
  inter_nef_nonneg := fun x hx ↦ Finset.sum_nonneg fun σ _ ↦
    Finset.prod_nonneg fun i _ ↦ (mem_arithProdEffCone d _).mp (hx (σ i)) i
  inter_mono_slot := fun x k y hx hy ↦ by
    have hdiff : arithProdInter d (Function.update x k y) - arithProdInter d x =
        arithProdInter d (Function.update x k (y - x k)) := by
      conv_lhs =>
        rw [show y = x k + (y - x k) by abel, (arithProdInter d).map_update_add,
          Function.update_eq_self]
      ring
    have hnn : 0 ≤ arithProdInter d (Function.update x k (y - x k)) := by
      refine Finset.sum_nonneg fun σ _ ↦ Finset.prod_nonneg fun i _ ↦ ?_
      by_cases hi : σ i = k
      · rw [hi, Function.update_self]; exact hy i
      · rw [Function.update_of_ne hi]; exact hx (σ i) hi i
    linarith
  nef_directed := fun {L A₁ A₂} hA₁ _ hLA₁ hLA₂ ↦
    ⟨fun i ↦ max (A₁ i) (A₂ i), fun i ↦ le_trans (hA₁ i) (le_max_left _ _),
      fun i ↦ sub_nonneg.mpr (le_max_left _ _),
      fun i ↦ sub_nonneg.mpr (le_max_right _ _),
      fun i ↦ sub_nonneg.mpr (max_le (sub_nonneg.mp (hLA₁ i)) (sub_nonneg.mp (hLA₂ i)))⟩
  exists_nef_sub := fun v ↦
    ⟨fun i ↦ max (v i) 0, fun _ ↦ le_max_right _ _,
      fun i ↦ max (-v i) 0, fun _ ↦ le_max_right _ _,
      funext fun i ↦ real_eq_max_sub_ys (v i)⟩

@[simp] theorem arithProdCone_inter (d : ℕ) (hd : 1 ≤ d) :
    (arithProdCone d hd).inter = arithProdInter d := by
  unfold arithProdCone; rfl

@[simp] theorem arithProdCone_nefCone (d : ℕ) (hd : 1 ≤ d) :
    (arithProdCone d hd).nefCone = arithProdEffCone d := by
  unfold arithProdCone; rfl

@[simp] theorem arithProdCone_effCone (d : ℕ) (hd : 1 ≤ d) :
    (arithProdCone d hd).effCone = arithProdEffCone d := by
  unfold arithProdCone; rfl

/-- Exact top self-intersection formula on `arithProdCone d hd`:
`selfInter a = d! * ∏ i, a i`. -/
theorem arithProdCone_selfInter (d : ℕ) (hd : 1 ≤ d) (a : Fin d → ℝ) :
    (arithProdCone d hd).selfInter a = (d.factorial : ℝ) * ∏ i : Fin d, a i := by
  simp only [ArithIntersectionCone.selfInter_apply, arithProdCone_inter, arithProdInter_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Exact mixed-degree identity on `arithProdCone d hd`:
`d * mixedPair a b = d! * ∑ k, b k * ∏ i ≠ k, a i`. -/
theorem arithProdCone_mul_mixedPair (d : ℕ) (hd : 1 ≤ d) (a b : Fin d → ℝ) :
    (d : ℝ) * (arithProdCone d hd).mixedPair a b =
      (d.factorial : ℝ) * ∑ k : Fin d, b k * ∏ i ∈ Finset.univ.erase k, a i := by
  calc
    (d : ℝ) * (arithProdCone d hd).mixedPair a b
        = ∑ _j : Fin d, (arithProdCone d hd).mixedPair a b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ j : Fin d, (arithProdCone d hd).inter (Function.update (fun _ ↦ a) j b) :=
          Finset.sum_congr rfl fun j _ ↦
            ((arithProdCone d hd).inter_update_const_eq_mixedPair a b j).symm
    _ = ∑ j : Fin d, ∑ σ : Equiv.Perm (Fin d),
          ∏ i : Fin d, Function.update (fun _ ↦ a) j b (σ i) i := by
          simp only [arithProdCone_inter, arithProdInter_apply]
    _ = ∑ σ : Equiv.Perm (Fin d), ∑ j : Fin d,
          ∏ i : Fin d, Function.update (fun _ ↦ a) j b (σ i) i := Finset.sum_comm
    _ = ∑ _σ : Equiv.Perm (Fin d), ∑ k : Fin d, b k * ∏ i ∈ Finset.univ.erase k, a i := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          refine Fintype.sum_equiv σ.symm _ _ fun j ↦ ?_
          simpa using prod_perm_update (fun _ ↦ a) j b σ
    _ = (d.factorial : ℝ) * ∑ k : Fin d, b k * ∏ i ∈ Finset.univ.erase k, a i := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Explicit `mixedPair` formula on `arithProdCone d hd`. -/
theorem arithProdCone_mixedPair (d : ℕ) (hd : 1 ≤ d) (a b : Fin d → ℝ) :
    (arithProdCone d hd).mixedPair a b =
      ((d - 1).factorial : ℝ) * ∑ k : Fin d, b k * ∏ i ∈ Finset.univ.erase k, a i := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul := arithProdCone_mul_mixedPair d hd a b
  have hfac : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : d ≠ 0)).symm
  rw [hfac, mul_assoc] at hmul
  exact mul_left_cancel₀ hd_ne hmul

private lemma finset_prod_sub_sum_erase_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {a b : ι → ℝ} (hb : ∀ i ∈ s, 0 ≤ b i) (hba : ∀ i ∈ s, b i ≤ a i) :
    ∏ i ∈ s, a i - ∑ k ∈ s, b k * ∏ i ∈ s.erase k, a i ≤ ∏ i ∈ s, (a i - b i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hb_s : ∀ i ∈ s, 0 ≤ b i := fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    have hba_s : ∀ i ∈ s, b i ≤ a i := fun i hi ↦ hba i (Finset.mem_insert_of_mem hi)
    have ih' := ih hb_s hba_s
    have hbx : 0 ≤ b x := hb x (Finset.mem_insert_self x s)
    have hsubx : 0 ≤ a x - b x := sub_nonneg.mpr (hba x (Finset.mem_insert_self x s))
    have hax : 0 ≤ a x := le_trans hbx (hba x (Finset.mem_insert_self x s))
    have ha_s : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ le_trans (hb_s i hi) (hba_s i hi)
    have hS_nonneg : 0 ≤ ∑ k ∈ s, b k * ∏ i ∈ s.erase k, a i :=
      Finset.sum_nonneg fun k hk ↦ mul_nonneg (hb_s k hk)
        (Finset.prod_nonneg fun i hi ↦ ha_s i (Finset.mem_of_mem_erase hi))
    have hsum_ins :
        ∑ k ∈ insert x s, b k * ∏ i ∈ (insert x s).erase k, a i =
          b x * ∏ i ∈ s, a i + a x * ∑ k ∈ s, b k * ∏ i ∈ s.erase k, a i := by
      rw [Finset.sum_insert hx, Finset.erase_insert hx, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkx : x ≠ k := fun h ↦ hx (h ▸ hk)
      have hx_not : x ∉ s.erase k := fun h ↦ hx (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hkx, Finset.prod_insert hx_not]
      ring
    rw [Finset.prod_insert hx, hsum_ins, Finset.prod_insert hx]
    have hmul_S : (a x - b x) * (∑ k ∈ s, b k * ∏ i ∈ s.erase k, a i) ≤
        a x * ∑ k ∈ s, b k * ∏ i ∈ s.erase k, a i :=
      mul_le_mul_of_nonneg_right (by linarith) hS_nonneg
    have hmul_ih := mul_le_mul_of_nonneg_left ih' hsubx
    linarith

/-- **Arbitrary-Dimension Arithmetic Product Yuan–Siu Theorem**: `arithProdCone d hd` satisfies
`HasYuanSiu` unconditionally for ALL dimensions `d ≥ 1`. -/
theorem hasYuanSiu_arithProdCone (d : ℕ) (hd : 1 ≤ d) :
    (arithProdCone d hd).HasYuanSiu := by
  rw [ArithIntersectionCone.hasYuanSiu_iff]
  intro a b ha hb
  rw [arithProdCone_nefCone, mem_arithProdEffCone] at ha hb
  rw [arithProdCone_selfInter, arithProdCone_mul_mixedPair]
  by_cases hdom : ∀ i : Fin d, b i ≤ a i
  · have hdiff_nef : a - b ∈ (arithProdCone d hd).nefCone := by
      rw [arithProdCone_nefCone, mem_arithProdEffCone]
      intro i; exact sub_nonneg.mpr (hdom i)
    rw [(arithProdCone d hd).arakelovVol_of_nef hdiff_nef, arithProdCone_selfInter]
    have hineq := finset_prod_sub_sum_erase_le Finset.univ (fun i _ ↦ hb i) (fun i _ ↦ hdom i)
    have hmul := mul_le_mul_of_nonneg_left hineq (Nat.cast_nonneg d.factorial)
    simpa [mul_sub] using hmul
  · push Not at hdom
    obtain ⟨k₀, hk₀⟩ := hdom
    have hsingle : ∏ i : Fin d, a i ≤ b k₀ * ∏ i ∈ Finset.univ.erase k₀, a i := by
      rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ k₀)]
      exact mul_le_mul_of_nonneg_right hk₀.le (Finset.prod_nonneg fun i _ ↦ ha i)
    have hsum : ∏ i : Fin d, a i ≤
        ∑ k : Fin d, b k * ∏ i ∈ Finset.univ.erase k, a i :=
      le_trans hsingle (Finset.single_le_sum (f := fun k ↦ b k * ∏ i ∈ Finset.univ.erase k, a i)
        (fun k _ ↦ mul_nonneg (hb k) (Finset.prod_nonneg fun i _ ↦ ha i)) (Finset.mem_univ k₀))
    have hnonpos : (d.factorial : ℝ) * ∏ i : Fin d, a i -
        (d.factorial : ℝ) * ∑ k : Fin d, b k * ∏ i ∈ Finset.univ.erase k, a i ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg d.factorial)
      linarith
    exact le_trans hnonpos ((arithProdCone d hd).arakelovVol_nonneg _)

/-- Canonical coordinate equivalence `ℝ × ℝ × ℝ ≃ₗ[ℝ] (Fin 3 → ℝ)`. -/
def prod3Equiv : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' c a := by ext i; fin_cases i <;> simp

@[simp] theorem prod3Equiv_apply (p : ℝ × ℝ × ℝ) :
    prod3Equiv p = ![p.1, p.2.1, p.2.2] := by
  unfold prod3Equiv; rfl

@[simp] theorem prod3Equiv_symm_apply (v : Fin 3 → ℝ) :
    prod3Equiv.symm v = (v 0, v 1, v 2) := by
  unfold prod3Equiv; rfl

/-- The symmetric trilinear intersection form on `ℝ × ℝ × ℝ` modeling arithmetic
$\mathbb{P}^1_{\mathbb{Z}} \times \mathbb{P}^1_{\mathbb{Z}}$ (`d = 3`). -/
def projProductSurfaceInter :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ (ℝ × ℝ × ℝ)) ℝ where
  toFun x := arithProdInter 3 (fun j ↦ prod3Equiv (x j))
  map_update_add' x k a b := by
    have hdec : ‹DecidableEq (Fin 3)› = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    have hup : (fun j ↦ prod3Equiv (Function.update x k (a + b) j)) =
        Function.update (fun j ↦ prod3Equiv (x j)) k (prod3Equiv a + prod3Equiv b) := by
      ext j i
      by_cases hj : j = k
      · subst hj; simp only [Function.update_self, map_add, Pi.add_apply]
      · simp only [Function.update_of_ne hj]
    have hup₁ : Function.update (fun j ↦ prod3Equiv (x j)) k (prod3Equiv a) =
        fun j ↦ prod3Equiv (Function.update x k a j) := by
      ext j i
      by_cases hj : j = k
      · subst hj; simp only [Function.update_self]
      · simp only [Function.update_of_ne hj]
    have hup₂ : Function.update (fun j ↦ prod3Equiv (x j)) k (prod3Equiv b) =
        fun j ↦ prod3Equiv (Function.update x k b j) := by
      ext j i
      by_cases hj : j = k
      · subst hj; simp only [Function.update_self]
      · simp only [Function.update_of_ne hj]
    rw [hup, (arithProdInter 3).map_update_add, hup₁, hup₂]
  map_update_smul' x k c a := by
    have hdec : ‹DecidableEq (Fin 3)› = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    have hup : (fun j ↦ prod3Equiv (Function.update x k (c • a) j)) =
        Function.update (fun j ↦ prod3Equiv (x j)) k (c • prod3Equiv a) := by
      ext j i
      by_cases hj : j = k
      · subst hj; simp only [Function.update_self, map_smul, Pi.smul_apply]
      · simp only [Function.update_of_ne hj]
    have hup₁ : Function.update (fun j ↦ prod3Equiv (x j)) k (prod3Equiv a) =
        fun j ↦ prod3Equiv (Function.update x k a j) := by
      ext j i
      by_cases hj : j = k
      · subst hj; simp only [Function.update_self]
      · simp only [Function.update_of_ne hj]
    rw [hup, (arithProdInter 3).map_update_smul, hup₁]

@[simp] theorem projProductSurfaceInter_apply (x : Fin 3 → (ℝ × ℝ × ℝ)) :
    projProductSurfaceInter x = arithProdInter 3 (fun j ↦ prod3Equiv (x j)) := by
  unfold projProductSurfaceInter; rfl

/-- The nonnegative octant cone on `ℝ × ℝ × ℝ`. -/
def projProductSurfaceEffCone : PointedCone ℝ (ℝ × ℝ × ℝ) where
  carrier := { p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 }
  zero_mem' := ⟨le_refl 0, le_refl 0, le_refl 0⟩
  add_mem' := fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ ↦
    ⟨add_nonneg a1 a2, add_nonneg b1 b2, add_nonneg c1 c2⟩
  smul_mem' := fun ⟨_, hc⟩ _ ⟨a, b, c⟩ ↦ ⟨mul_nonneg hc a, mul_nonneg hc b, mul_nonneg hc c⟩

@[simp] theorem mem_projProductSurfaceEffCone (p : ℝ × ℝ × ℝ) :
    p ∈ projProductSurfaceEffCone ↔ 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 := Iff.rfl

private lemma prod3Equiv_mem_arithProdEffCone_iff (p : ℝ × ℝ × ℝ) :
    prod3Equiv p ∈ arithProdEffCone 3 ↔ p ∈ projProductSurfaceEffCone := by
  rw [mem_arithProdEffCone, mem_projProductSurfaceEffCone, prod3Equiv_apply]
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> simpa

/-- The 3-dimensional arithmetic intersection cone (`d = 3`) on `ℝ × ℝ × ℝ` modeling
$(\mathbb{P}^1_{\mathbb{Z}} \times \mathbb{P}^1_{\mathbb{Z}}, \mathcal{O}(a_1, a_2; \lambda))$. -/
def projProductSurfaceCone : ArithIntersectionCone 3 (ℝ × ℝ × ℝ) where
  hd := by omega
  inter := projProductSurfaceInter
  inter_symm := fun σ x ↦ by
    simpa [projProductSurfaceInter_apply, Function.comp_def] using
      (arithProdCone 3 (by omega)).inter_symm σ (fun j ↦ prod3Equiv (x j))
  nefCone := projProductSurfaceEffCone
  effCone := projProductSurfaceEffCone
  nef_le_eff := le_refl _
  inter_nef_nonneg := fun x hx ↦
    (arithProdCone 3 (by omega)).inter_nef_nonneg (fun j ↦ prod3Equiv (x j))
      (fun j ↦ by
        rw [arithProdCone_nefCone]
        exact (prod3Equiv_mem_arithProdEffCone_iff (x j)).mpr (hx j))
  inter_mono_slot := fun x k y hx hy ↦ by
    have hup₁ : (fun j ↦ prod3Equiv (Function.update x k y j)) =
        Function.update (fun j ↦ prod3Equiv (x j)) k (prod3Equiv y) := by
      ext j i
      by_cases hj : j = k
      · subst hj; simp only [Function.update_self]
      · simp only [Function.update_of_ne hj]
    simp only [projProductSurfaceInter_apply, hup₁]
    rw [← arithProdCone_inter 3 (by omega)]
    refine (arithProdCone 3 (by omega)).inter_mono_slot (fun j ↦ prod3Equiv (x j)) k
      (prod3Equiv y)
      (fun j hj ↦ by
        rw [arithProdCone_nefCone]
        exact (prod3Equiv_mem_arithProdEffCone_iff (x j)).mpr (hx j hj)) ?_
    rw [arithProdCone_effCone, ← map_sub]
    exact (prod3Equiv_mem_arithProdEffCone_iff (y - x k)).mpr hy
  nef_directed := fun {L A₁ A₂} hA₁ _ hLA₁ hLA₂ ↦
    ⟨(max A₁.1 A₂.1, max A₁.2.1 A₂.2.1, max A₁.2.2 A₂.2.2),
      ⟨le_trans hA₁.1 (le_max_left _ _), le_trans hA₁.2.1 (le_max_left _ _),
        le_trans hA₁.2.2 (le_max_left _ _)⟩,
      ⟨sub_nonneg.mpr (le_max_left _ _), sub_nonneg.mpr (le_max_left _ _),
        sub_nonneg.mpr (le_max_left _ _)⟩,
      ⟨sub_nonneg.mpr (le_max_right _ _), sub_nonneg.mpr (le_max_right _ _),
        sub_nonneg.mpr (le_max_right _ _)⟩,
      ⟨sub_nonneg.mpr (max_le (sub_nonneg.mp hLA₁.1) (sub_nonneg.mp hLA₂.1)),
        sub_nonneg.mpr (max_le (sub_nonneg.mp hLA₁.2.1) (sub_nonneg.mp hLA₂.2.1)),
        sub_nonneg.mpr (max_le (sub_nonneg.mp hLA₁.2.2) (sub_nonneg.mp hLA₂.2.2))⟩⟩
  exists_nef_sub := fun p ↦
    ⟨(max p.1 0, max p.2.1 0, max p.2.2 0),
      ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩,
      (max (-p.1) 0, max (-p.2.1) 0, max (-p.2.2) 0),
      ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩,
      Prod.ext (real_eq_max_sub_ys p.1)
        (Prod.ext (real_eq_max_sub_ys p.2.1) (real_eq_max_sub_ys p.2.2))⟩

@[simp] theorem projProductSurfaceCone_inter :
    projProductSurfaceCone.inter = projProductSurfaceInter := by
  unfold projProductSurfaceCone; rfl

@[simp] theorem projProductSurfaceCone_nefCone :
    projProductSurfaceCone.nefCone = projProductSurfaceEffCone := by
  unfold projProductSurfaceCone; rfl

@[simp] theorem projProductSurfaceCone_effCone :
    projProductSurfaceCone.effCone = projProductSurfaceEffCone := by
  unfold projProductSurfaceCone; rfl

/-- Exact self-intersection formula on `projProductSurfaceCone`:
`(a, b, c)^3 = 6 a b c`. -/
theorem projProductSurfaceCone_selfInter (p : ℝ × ℝ × ℝ) :
    projProductSurfaceCone.selfInter p = 6 * p.1 * p.2.1 * p.2.2 := by
  have heq : projProductSurfaceCone.selfInter p =
      (arithProdCone 3 (by omega)).selfInter (prod3Equiv p) := by
    simp only [ArithIntersectionCone.selfInter_apply, projProductSurfaceCone_inter,
      projProductSurfaceInter_apply, arithProdCone_inter]
  rw [heq, arithProdCone_selfInter, Fin.prod_univ_three, prod3Equiv_apply]
  norm_num [Nat.factorial]
  ring

/-- Exact mixed-intersection formula on `projProductSurfaceCone`:
`p₁^2 · p₂ = 2 (a₂ b₁ c₁ + a₁ b₂ c₁ + a₁ b₁ c₂)`. -/
theorem projProductSurfaceCone_mixedPair (p₁ p₂ : ℝ × ℝ × ℝ) :
    projProductSurfaceCone.mixedPair p₁ p₂ =
      2 * (p₂.1 * p₁.2.1 * p₁.2.2 + p₁.1 * p₂.2.1 * p₁.2.2 + p₁.1 * p₁.2.1 * p₂.2.2) := by
  have hup : (fun j : Fin 3 ↦ prod3Equiv (Function.update (fun _ : Fin 3 ↦ p₁)
      ⟨0, projProductSurfaceCone.hd⟩ p₂ j)) =
      Function.update (fun _ : Fin 3 ↦ prod3Equiv p₁) ⟨0, by omega⟩ (prod3Equiv p₂) := by
    ext j i
    change prod3Equiv (Function.update (fun _ : Fin 3 ↦ p₁) 0 p₂ j) i =
      Function.update (fun _ : Fin 3 ↦ prod3Equiv p₁) 0 (prod3Equiv p₂) j i
    by_cases hj : j = 0
    · subst hj; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  have heq : projProductSurfaceCone.mixedPair p₁ p₂ =
      (arithProdCone 3 (by omega)).mixedPair (prod3Equiv p₁) (prod3Equiv p₂) := by
    simp only [ArithIntersectionCone.mixedPair_apply, projProductSurfaceCone_inter,
      projProductSurfaceInter_apply, hup, arithProdCone_inter]
  rw [heq, arithProdCone_mixedPair, Fin.sum_univ_three]
  have he0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have he1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have he2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  rw [he0, he1, he2, Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_pair (by decide)]
  simp only [prod3Equiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num [Nat.factorial]
  ring

/-- Arithmetic volume correspondence between `projProductSurfaceCone` and `arithProdCone 3`. -/
theorem projProductSurfaceCone_arakelovVol (p : ℝ × ℝ × ℝ) :
    projProductSurfaceCone.arakelovVol p =
      (arithProdCone 3 (by omega)).arakelovVol (prod3Equiv p) := by
  rw [projProductSurfaceCone.arakelovVol_eq_sSup,
    (arithProdCone 3 (by omega)).arakelovVol_eq_sSup]
  congr 1
  ext r
  constructor
  · rintro ⟨A, hA, hAp, rfl⟩
    have hA' : prod3Equiv A ∈ (arithProdCone 3 (by omega)).nefCone := by
      rw [arithProdCone_nefCone]
      rw [projProductSurfaceCone_nefCone] at hA
      exact (prod3Equiv_mem_arithProdEffCone_iff A).mpr hA
    have hAp' : (arithProdCone 3 (by omega)).EffLe (prod3Equiv A) (prod3Equiv p) := by
      rw [ArithIntersectionCone.effLe_iff, arithProdCone_effCone, ← map_sub]
      rw [ArithIntersectionCone.effLe_iff, projProductSurfaceCone_effCone] at hAp
      exact (prod3Equiv_mem_arithProdEffCone_iff (p - A)).mpr hAp
    have hself : projProductSurfaceCone.selfInter A =
        (arithProdCone 3 (by omega)).selfInter (prod3Equiv A) := by
      simp only [ArithIntersectionCone.selfInter_apply, projProductSurfaceCone_inter,
        projProductSurfaceInter_apply, arithProdCone_inter]
    exact ⟨prod3Equiv A, hA', hAp', hself⟩
  · rintro ⟨A, hA, hAp, rfl⟩
    rw [arithProdCone_nefCone, mem_arithProdEffCone] at hA
    have hA_back : prod3Equiv.symm A ∈ projProductSurfaceCone.nefCone := by
      rw [projProductSurfaceCone_nefCone, mem_projProductSurfaceEffCone, prod3Equiv_symm_apply]
      exact ⟨hA 0, hA 1, hA 2⟩
    have hAp_back : projProductSurfaceCone.EffLe (prod3Equiv.symm A) p := by
      rw [ArithIntersectionCone.effLe_iff, projProductSurfaceCone_effCone,
        ← prod3Equiv_mem_arithProdEffCone_iff, map_sub, LinearEquiv.apply_symm_apply]
      rw [ArithIntersectionCone.effLe_iff, arithProdCone_effCone] at hAp
      exact hAp
    have hself : (arithProdCone 3 (by omega)).selfInter A =
        projProductSurfaceCone.selfInter (prod3Equiv.symm A) := by
      simp only [ArithIntersectionCone.selfInter_apply, projProductSurfaceCone_inter,
        projProductSurfaceInter_apply, arithProdCone_inter, LinearEquiv.apply_symm_apply]
    exact ⟨prod3Equiv.symm A, hA_back, hAp_back, hself⟩

/-- `projProductSurfaceCone` satisfies Yuan's arithmetic Siu inequality unconditionally. -/
theorem hasYuanSiu_projProductSurfaceCone : projProductSurfaceCone.HasYuanSiu := by
  rw [ArithIntersectionCone.hasYuanSiu_iff]
  intro A B hA hB
  rw [projProductSurfaceCone_nefCone] at hA hB
  have hA' : prod3Equiv A ∈ (arithProdCone 3 (by omega)).nefCone := by
    rw [arithProdCone_nefCone]; exact (prod3Equiv_mem_arithProdEffCone_iff A).mpr hA
  have hB' : prod3Equiv B ∈ (arithProdCone 3 (by omega)).nefCone := by
    rw [arithProdCone_nefCone]; exact (prod3Equiv_mem_arithProdEffCone_iff B).mpr hB
  have hsiu := ((arithProdCone 3 (by omega)).hasYuanSiu_iff).mp
    (hasYuanSiu_arithProdCone 3 (by omega)) (prod3Equiv A) (prod3Equiv B) hA' hB'
  have hup : (fun j : Fin 3 ↦ prod3Equiv (Function.update (fun _ : Fin 3 ↦ A)
      ⟨0, projProductSurfaceCone.hd⟩ B j)) =
      Function.update (fun _ : Fin 3 ↦ prod3Equiv A) ⟨0, by omega⟩ (prod3Equiv B) := by
    ext j i
    change prod3Equiv (Function.update (fun _ : Fin 3 ↦ A) 0 B j) i =
      Function.update (fun _ : Fin 3 ↦ prod3Equiv A) 0 (prod3Equiv B) j i
    by_cases hj : j = 0
    · subst hj; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  have hmix : projProductSurfaceCone.mixedPair A B =
      (arithProdCone 3 (by omega)).mixedPair (prod3Equiv A) (prod3Equiv B) := by
    simp only [ArithIntersectionCone.mixedPair_apply, projProductSurfaceCone_inter,
      projProductSurfaceInter_apply, hup, arithProdCone_inter]
  have hself : projProductSurfaceCone.selfInter A =
      (arithProdCone 3 (by omega)).selfInter (prod3Equiv A) := by
    simp only [ArithIntersectionCone.selfInter_apply, projProductSurfaceCone_inter,
      projProductSurfaceInter_apply, arithProdCone_inter]
  rw [hself, hmix, projProductSurfaceCone_arakelovVol, map_sub]
  exact hsiu

open PaperLib.AlgebraicGeometry.AdelicSectionVolume in
/-- Quantitative correspondence between `projProductSurfaceCone` and the adelic surface volume
`projProductBundleFamily` on diagonal classes `(t, t, t)` (`t > 0`) as well as arbitrary
Veronese-twisted classes `(a, a, a * lam)` of `projProductWeilRing`. -/
theorem projProductSurfaceCone_eq_projProductBundleFamily :
    (∀ t : ℝ, 0 < t →
      projProductSurfaceCone.arakelovVol (t, t, t) =
        projProductBundleFamily.realArakelovVol (fun _ ↦ t)) ∧
    (∀ (a : ℕ), 1 ≤ a → ∀ (lam : ℝ), 0 ≤ lam →
      projProductSurfaceCone.arakelovVol ((a : ℝ), (a : ℝ), (a : ℝ) * lam) =
        arakelovVol 2 ((projProductWeilRing.twistMetric lam).veronese a)) := by
  constructor
  · intro t ht
    have hnef : (t, t, t) ∈ projProductSurfaceCone.nefCone := ⟨ht.le, ht.le, ht.le⟩
    rw [projProductSurfaceCone.arakelovVol_of_nef hnef, projProductSurfaceCone_selfInter]
    have hint : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈
        interior (projProductBundleFamily.cone : Set (Fin 2 → ℝ)) :=
      unitVec_mem_interior_projProductBundleFamily_cone
    have hfun : (fun _ : Fin 2 ↦ t) = t • (fun _ : Fin 2 ↦ (1 : ℝ)) := by ext i; simp
    rw [hfun, projProductBundleFamily.realArakelovVol_homog hint ht,
      projProductBundleFamily_realArakelovVol_unitVec]
    ring
  · intro a ha lam hlam
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hnef : ((a : ℝ), (a : ℝ), (a : ℝ) * lam) ∈ projProductSurfaceCone.nefCone :=
      ⟨ha0, ha0, mul_nonneg ha0 hlam⟩
    rw [projProductSurfaceCone.arakelovVol_of_nef hnef, projProductSurfaceCone_selfInter,
      arakelovVol_projProductWeilRing_cubic_scaling ha hlam]
    ring

end ProductCones

end AlgebraicGeometry.Arakelov

/-! ### 3. Extended Multi-Divisor and Scaled Yuan–Siu Inequalities -/

namespace AlgebraicGeometry.Arakelov.ArithIntersectionCone

open PaperLib.AlgebraicGeometry.Arakelov PaperLib.AlgebraicGeometry.Arakelov.ArithIntersectionCone

section ExtendedYuanSiu

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (S : ArithIntersectionCone d E)

private lemma mixedPair_finset_sum {ι : Type*} (s : Finset ι) (A : E) (B : ι → E) :
    S.mixedPair A (∑ i ∈ s, B i) = ∑ i ∈ s, S.mixedPair A (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, S.mixedPair_add_right, ih, Finset.sum_insert hi]

/-- Multi-divisor Yuan–Siu inequality in any `ArithIntersectionCone` satisfying `HasYuanSiu`,
along with the resulting bigness criterion when `A^d - d · ∑ i ∈ s, A^{d-1} · B_i > 0`. -/
theorem yuanSiu_sub_finset_sum (hSiu : S.HasYuanSiu) {A : E} (hA : A ∈ S.nefCone)
    {ι : Type*} (s : Finset ι) (B : ι → E) (hB : ∀ i ∈ s, B i ∈ S.nefCone) :
    S.selfInter A - (d : ℝ) * ∑ i ∈ s, S.mixedPair A (B i) ≤
        S.arakelovVol (A - ∑ i ∈ s, B i) ∧
      (0 < S.selfInter A - (d : ℝ) * ∑ i ∈ s, S.mixedPair A (B i) →
        S.IsBig (A - ∑ i ∈ s, B i)) := by
  have hBsum : ∑ i ∈ s, B i ∈ S.nefCone := S.nefCone.sum_mem hB
  have hmix : S.mixedPair A (∑ i ∈ s, B i) = ∑ i ∈ s, S.mixedPair A (B i) :=
    mixedPair_finset_sum S s A B
  have hsiu := (S.hasYuanSiu_iff).mp hSiu A (∑ i ∈ s, B i) hA hBsum
  rw [hmix] at hsiu
  refine ⟨hsiu, fun hpos ↦ ?_⟩
  exact AlgebraicGeometry.Arakelov.ArithIntersectionCone.isBig_sub_of_hasYuanSiu S hSiu hA hBsum
    (by rw [hmix]; exact hpos)

/-- Scaled difference Yuan–Siu inequality for `A - t • B` (`t ≥ 0`). -/
theorem arakelovVol_sub_smul_ge_of_hasYuanSiu (hSiu : S.HasYuanSiu) {A B : E}
    (hA : A ∈ S.nefCone) (hB : B ∈ S.nefCone) {t : ℝ} (ht : 0 ≤ t) :
    S.selfInter A - (d : ℝ) * t * S.mixedPair A B ≤ S.arakelovVol (A - t • B) := by
  have hsiu := (S.hasYuanSiu_iff).mp hSiu A (t • B) hA (S.smul_mem_nefCone ht hB)
  rw [S.mixedPair_smul_right] at hsiu
  linarith

/-- Bilaterally scaled Yuan–Siu inequality for `s • A - t • B` (`s ≥ 0, t ≥ 0`). -/
theorem selfInter_sub_mixedPair_le_arakelovVol_sub_smul (hSiu : S.HasYuanSiu) {A B : E}
    (hA : A ∈ S.nefCone) (hB : B ∈ S.nefCone) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s ^ d * S.selfInter A - (d : ℝ) * s ^ (d - 1) * t * S.mixedPair A B ≤
      S.arakelovVol (s • A - t • B) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · by_cases hd1 : d = 1
    · subst hd1
      have hmix_nonneg : 0 ≤ S.mixedPair A B := by
        rw [mixedPair_apply]
        refine S.inter_nef_nonneg _ fun i ↦ ?_
        by_cases hi : i = ⟨0, S.hd⟩
        · subst hi; simpa using hB
        · rw [Function.update_of_ne hi]; exact hA
      have hnonpos : (0 : ℝ) ^ 1 * S.selfInter A -
          ((1 : ℕ) : ℝ) * (0 : ℝ) ^ (1 - 1) * t * S.mixedPair A B ≤ 0 := by
        simp only [Nat.cast_one, pow_one, zero_mul, Nat.sub_self, pow_zero, one_mul, zero_sub,
          Left.neg_nonpos_iff]
        exact mul_nonneg ht hmix_nonneg
      exact le_trans hnonpos (by simpa using S.arakelovVol_nonneg (-(t • B)))
    · have hdm1 : d - 1 ≠ 0 := by have := S.hd; omega
      simp [zero_pow (by have := S.hd; omega : d ≠ 0), zero_pow hdm1, S.arakelovVol_nonneg]
  · have hsA : s • A ∈ S.nefCone := S.smul_mem_nefCone hs hA
    have hsiu := arakelovVol_sub_smul_ge_of_hasYuanSiu S hSiu hsA hB ht
    have hself : S.selfInter (s • A) = s ^ d * S.selfInter A := by
      rw [← S.arakelovVol_of_nef hsA, S.arakelovVol_smul A hs_pos, S.arakelovVol_of_nef hA]
    have hmix : S.mixedPair (s • A) B = s ^ (d - 1) * S.mixedPair A B := by
      rw [← S.posDegNef_of_nef hsA hB, S.posDegNef_smul_left A B hs_pos, S.posDegNef_of_nef hA hB]
    rw [hself, hmix] at hsiu
    linarith

end ExtendedYuanSiu

end AlgebraicGeometry.Arakelov.ArithIntersectionCone

/-! ### 4. Sharpness & Strict-Inequality Witnesses in Every Dimension `d ≥ 1` -/

namespace AlgebraicGeometry.Arakelov

section OptimalityWitnesses

/-- **Sharpness of the Yuan–Siu Constant `d` in Every Dimension `d ≥ 1`**: for every `c < d`,
there exist nef classes `A, B` on `arithProdCone d hd` satisfying
`arakelovVol (A - B) < selfInter A - c * mixedPair A B`, proving that the coefficient `d` cannot
be sharpened to any smaller real number. -/
theorem yuanSiu_factor_optimal (d : ℕ) (hd : 1 ≤ d) {c : ℝ} (hc : c < (d : ℝ)) :
    ∃ A B : Fin d → ℝ,
      A ∈ (arithProdCone d hd).nefCone ∧
      B ∈ (arithProdCone d hd).nefCone ∧
      (arithProdCone d hd).arakelovVol (A - B) <
        (arithProdCone d hd).selfInter A - c * (arithProdCone d hd).mixedPair A B := by
  let A : Fin d → ℝ := fun _ ↦ 1
  let B : Fin d → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
  have hA : A ∈ (arithProdCone d hd).nefCone := fun _ ↦ zero_le_one
  have hB : B ∈ (arithProdCone d hd).nefCone := fun i ↦ by dsimp [B]; split_ifs <;> norm_num
  have hdiff_nef : A - B ∈ (arithProdCone d hd).nefCone := fun i ↦ by
    dsimp [A, B]; split_ifs <;> norm_num
  have hvol0 : (arithProdCone d hd).arakelovVol (A - B) = 0 := by
    rw [(arithProdCone d hd).arakelovVol_of_nef hdiff_nef, arithProdCone_selfInter]
    have hprod0 : ∏ i : Fin d, (A - B) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) (by simp [A, B])
    rw [hprod0, mul_zero]
  have hself : (arithProdCone d hd).selfInter A = (d.factorial : ℝ) := by
    rw [arithProdCone_selfInter]; simp [A]
  have hmix : (arithProdCone d hd).mixedPair A B = ((d - 1).factorial : ℝ) := by
    rw [arithProdCone_mixedPair]
    let k0 : Fin d := ⟨0, hd⟩
    have hsum1 : ∑ k : Fin d, B k * ∏ i ∈ Finset.univ.erase k, A i = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
      have hrest : ∑ k ∈ Finset.univ.erase k0, B k * ∏ i ∈ Finset.univ.erase k, A i = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hne : k ≠ k0 := Finset.ne_of_mem_erase hk
        have hne0 : k.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
        simp [B, hne0]
      rw [hrest, add_zero]
      simp [A, B, k0]
    rw [hsum1, mul_one]
  have hfac : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : d ≠ 0)).symm
  have hpos_fac : (0 : ℝ) < ((d - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (d - 1))
  refine ⟨A, B, hA, hB, ?_⟩
  rw [hvol0, hself, hmix, hfac]
  nlinarith

/-- Non-degenerate strict Yuan–Siu inequality witness for all dimensions `d ≥ 2` on
`arithProdCone d`, where `A - B` has strictly positive volume `d!` exceeding `A^d -
  d · A^{d-1} · B`. -/
theorem yuanSiu_strict_inequality_witness (d : ℕ) (hd : 2 ≤ d) :
    let A : Fin d → ℝ := fun _ ↦ 2
    let B : Fin d → ℝ := fun _ ↦ 1
    A ∈ (arithProdCone d (by omega)).nefCone ∧
      B ∈ (arithProdCone d (by omega)).nefCone ∧
      (arithProdCone d (by omega)).selfInter A -
          (d : ℝ) * (arithProdCone d (by omega)).mixedPair A B <
        (arithProdCone d (by omega)).arakelovVol (A - B) := by
  intro A B
  have hA : A ∈ (arithProdCone d (by omega)).nefCone := fun _ ↦ by norm_num
  have hB : B ∈ (arithProdCone d (by omega)).nefCone := fun _ ↦ zero_le_one
  have hdiff : A - B ∈ (arithProdCone d (by omega)).nefCone := fun _ ↦ by dsimp [A, B]; norm_num
  have hvol : (arithProdCone d (by omega)).arakelovVol (A - B) = (d.factorial : ℝ) := by
    rw [(arithProdCone d (by omega)).arakelovVol_of_nef hdiff, arithProdCone_selfInter]
    have hprod1 : ∏ i : Fin d, (A - B) i = 1 :=
      Finset.prod_eq_one fun i _ ↦ by dsimp [A, B]; norm_num
    rw [hprod1, mul_one]
  have hself : (arithProdCone d (by omega)).selfInter A = (d.factorial : ℝ) * (2 : ℝ) ^ d := by
    rw [arithProdCone_selfInter]
    simp [A]
  have hmix : (d : ℝ) * (arithProdCone d (by omega)).mixedPair A B =
      (d.factorial : ℝ) * ((d : ℝ) * (2 : ℝ) ^ (d - 1)) := by
    rw [arithProdCone_mul_mixedPair]
    have hsum : ∑ k : Fin d, B k * ∏ i ∈ Finset.univ.erase k, A i =
        (d : ℝ) * (2 : ℝ) ^ (d - 1) := by
      have hterm : ∀ k : Fin d, B k * ∏ i ∈ Finset.univ.erase k, A i = (2 : ℝ) ^ (d - 1) :=
        fun k ↦ by
        simp [A, B, Finset.card_erase_of_mem (Finset.mem_univ k)]
      simp [hterm]
    rw [hsum]
  refine ⟨hA, hB, ?_⟩
  rw [hvol, hself, hmix]
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpow2 : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hnonpos : (d.factorial : ℝ) * (2 : ℝ) ^ d -
      (d.factorial : ℝ) * ((d : ℝ) * (2 : ℝ) ^ (d - 1)) ≤ 0 := by
    rw [hpow2]
    have h2 : 0 ≤ (d.factorial : ℝ) * (2 : ℝ) ^ (d - 1) := by positivity
    nlinarith
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  linarith

/-- Non-degenerate difference bigness and strict Yuan–Siu inequality witness on the 3-dimensional
arithmetic product surface cone `projProductSurfaceCone`: `A = (4, 4, 4)` and `B = (1, 1, 1)` give
`A^3 - 3 · A^2 · B = 96 < 162 = arakelovVol (A - B)` and `IsBig (A - B)`. -/
theorem yuanSiu_projProductSurface_witness :
    let A : ℝ × ℝ × ℝ := (4, 4, 4)
    let B : ℝ × ℝ × ℝ := (1, 1, 1)
    A ∈ projProductSurfaceCone.nefCone ∧
      B ∈ projProductSurfaceCone.nefCone ∧
      projProductSurfaceCone.selfInter A - 3 * projProductSurfaceCone.mixedPair A B = 96 ∧
      projProductSurfaceCone.arakelovVol (A - B) = 162 ∧
      projProductSurfaceCone.IsBig (A - B) := by
  intro A B
  have hA : A ∈ projProductSurfaceCone.nefCone := by norm_num
  have hB : B ∈ projProductSurfaceCone.nefCone := by norm_num
  have hdiff : A - B ∈ projProductSurfaceCone.nefCone := by
    rw [projProductSurfaceCone_nefCone, mem_projProductSurfaceEffCone]; norm_num
  have hself : projProductSurfaceCone.selfInter A = 384 := by
    rw [projProductSurfaceCone_selfInter]; norm_num
  have hmix : projProductSurfaceCone.mixedPair A B = 96 := by
    rw [projProductSurfaceCone_mixedPair]; norm_num
  have hvol : projProductSurfaceCone.arakelovVol (A - B) = 162 := by
    rw [projProductSurfaceCone.arakelovVol_of_nef hdiff, projProductSurfaceCone_selfInter]
    norm_num
  have hgap : projProductSurfaceCone.selfInter A - 3 * projProductSurfaceCone.mixedPair A B =
    96 := by
    rw [hself, hmix]; norm_num
  have hpos : 0 < projProductSurfaceCone.selfInter A -
      (3 : ℝ) * projProductSurfaceCone.mixedPair A B := by
    rw [hgap]; norm_num
  have hbig : projProductSurfaceCone.IsBig (A - B) :=
    ArithIntersectionCone.isBig_sub_of_hasYuanSiu projProductSurfaceCone
      hasYuanSiu_projProductSurfaceCone hA hB hpos
  exact ⟨hA, hB, hgap, hvol, hbig⟩

end OptimalityWitnesses

end AlgebraicGeometry.Arakelov
