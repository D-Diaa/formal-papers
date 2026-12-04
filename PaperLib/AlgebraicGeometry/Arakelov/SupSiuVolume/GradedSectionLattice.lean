module

public import PaperLib.AlgebraicGeometry.Arakelov.ArithmeticChowRing
public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.BernsteinMarkov
public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.BlichfeldtSmallSection
public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.FiltrationPigeonhole
public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.PolydiscCauchy
public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.ProjectiveToricVolume

/-!
# Graded Euclidean Section Lattices and the Arithmetic Hilbert–Samuel Formula

Let $\mathcal{X} \to \mathrm{Spec}\,\mathcal{O}_K$ be a regular projective arithmetic variety of
relative dimension $d \ge 0$ (arithmetic dimension $d + 1 \ge 1$) and $\overline{\mathcal{L}}$ be a
Hermitian line bundle on $\mathcal{X}$. Following S. Zhang (1995, *J. Amer. Math. Soc.* 8, 187–221)
and X. Yuan (2008, *Invent. Math.* 173, 603–649, §2.1 and Lemma 2.5), this module develops the
normalized asymptotic section-volume functionals (`rescaledH0Seq`, `arithSectionVolEReal`,
`arithSectionVol`), the intrinsic arithmetic bigness predicate (`IsArithBig`), Gromov's
shrinking-polydisc distortion bridge from `PolydiscCauchy` to `BernsteinMarkov`, graded Euclidean
section lattices (`SectionLattice`), the Gromov–Blichfeldt lower Hilbert–Samuel inequality,
disjoint-box first-minimum packing upper bounds, and the full two-sided arithmetic Hilbert–Samuel
identity in any Gillet–Soulé arithmetic Chow ring (`IsArithmeticChowRing (d + 1)`).

## Main declarations

- `rescaledH0Seq`, `arithSectionVolEReal`, `arithSectionVol`, `IsArithBig`: normalized degree
  `(d + 1)` section-growth sequence, `EReal` and `ℝ` asymptotic section volumes, and arithmetic
  bigness.
- `arithSectionVolEReal_nonneg`, `arithSectionVol_nonneg`, `arithSectionVolEReal_mono`,
  `arithSectionVol_mono`, `arithSectionVolEReal_eq_coe_of_isBoundedUnder`,
  `isArithBig_iff_exists_pos_frequently_ge`: monotonicity, boundedness equivalence, and
  quantitative polynomial `α * m^(d + 1)` small-section growth characterization.
- `tendsto_rescaledH0Seq_metric_shift`, `arithSectionVolEReal_metric_shift`,
  `arithSectionVol_metric_shift`: archimedean metric-twist volume shift formula.
- `gromovPolydiscDistortion`, `hasPolySupDistortion_gromovPolydisc`,
  `norm_mul_exp_le_gromovPolydiscDistortion`, `SectionLattice`: Gromov shrinking-polydisc
  Lipschitz distortion bridge and graded Euclidean section lattices.
- `SectionLattice.covolume_sub_two_totalDistortion_le_effectiveH0`,
  `gromov_blichfeldt_liminf_ge_ereal`, `gromov_blichfeldt_volEReal_ge`,
  `gromov_blichfeldt_arithSectionVol_ge`, `tendsto_packing_upper_bound_of_firstMinima`,
  `tendsto_effectiveH0_eq_arithVol`, `arithSectionVol_eq_arithVol`: Gromov–Blichfeldt lower
  Hilbert–Samuel theorem, first-minimum packing upper bound, and two-sided arithmetic
  Hilbert–Samuel equality.
- `specZSectionLattice`, `projectiveSectionLattice`, `tendsto_projectiveSectionLattice_effectiveH0`,
  `sharp_expDistortion_volume_shift`: concrete unconditional producers across all dimensions `d ≥ 0`
  and sharpness of subexponential Bernstein–Markov distortion.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.GradedSectionLattice

open Filter Topology
open scoped Nat

/-! ### Part 1: Normalized Arithmetic Section Volumes and Bigness -/

section SectionVolumeAndBigness

/-- Normalized degree-`(d + 1)` effective section-growth sequence
`((d + 1)! / m ^ (d + 1)) * h m` on an arithmetic variety of relative dimension `d`
(arithmetic dimension `d + 1`). -/
noncomputable def rescaledH0Seq (d : ℕ) (h : ℕ → ℝ) (m : ℕ) : ℝ :=
  FiltrationPigeonhole.volScale d m * h m

/-- Unfolding `@[simp]` lemma for `rescaledH0Seq`. -/
@[simp]
theorem rescaledH0Seq_apply (d : ℕ) (h : ℕ → ℝ) (m : ℕ) :
    rescaledH0Seq d h m = FiltrationPigeonhole.volScale d m * h m := rfl

/-- Explicit factorial-ratio form `((d + 1)! / m ^ (d + 1)) * h m` of `rescaledH0Seq`. -/
theorem rescaledH0Seq_eq_div (d : ℕ) (h : ℕ → ℝ) (m : ℕ) :
    rescaledH0Seq d h m = ((d + 1).factorial : ℝ) / (m : ℝ) ^ (d + 1) * h m := by
  rw [rescaledH0Seq_apply, FiltrationPigeonhole.volScale_def]

/-- Rescaling the identically zero sequence yields `0` at every tensor power `m`. -/
theorem rescaledH0Seq_zero_right (d : ℕ) (m : ℕ) :
    rescaledH0Seq d (fun _ ↦ 0) m = 0 := by
  rw [rescaledH0Seq_apply, mul_zero]

/-- At `m = 0`, `rescaledH0Seq d h 0 = 0` by totalized division in `ℝ`. -/
theorem rescaledH0Seq_at_zero (d : ℕ) (h : ℕ → ℝ) :
    rescaledH0Seq d h 0 = 0 := by
  rw [rescaledH0Seq_eq_div, Nat.cast_zero, zero_pow (Nat.succ_ne_zero d), div_zero, zero_mul]

/-- Extended-real asymptotic arithmetic section volume
`limsup_{m → ∞} (((d + 1)! / m^(d + 1)) * h m : EReal)`, requiring no upper-boundedness hypothesis
on `h`. -/
noncomputable def arithSectionVolEReal (d : ℕ) (h : ℕ → ℝ) : EReal :=
  Filter.limsup (fun m : ℕ ↦ ((rescaledH0Seq d h m : ℝ) : EReal)) Filter.atTop

/-- Definitional unfolding of `arithSectionVolEReal`. -/
@[simp]
theorem arithSectionVolEReal_def (d : ℕ) (h : ℕ → ℝ) :
    arithSectionVolEReal d h =
      Filter.limsup (fun m : ℕ ↦ ((rescaledH0Seq d h m : ℝ) : EReal)) Filter.atTop := rfl

/-- Real-valued asymptotic arithmetic section volume
`limsup_{m → ∞} (((d + 1)! / m^(d + 1)) * h m)` in `ℝ`. -/
noncomputable def arithSectionVol (d : ℕ) (h : ℕ → ℝ) : ℝ :=
  Filter.limsup (rescaledH0Seq d h) Filter.atTop

/-- Definitional unfolding of `arithSectionVol`. -/
@[simp]
theorem arithSectionVol_def (d : ℕ) (h : ℕ → ℝ) :
    arithSectionVol d h = Filter.limsup (rescaledH0Seq d h) Filter.atTop := rfl

/-- Intrinsic arithmetic bigness predicate (`Yuan 2008`, §2.1): an effective $\widehat{h}^0$
sequence `h : ℕ → ℝ` in relative dimension `d` is *arithmetically big* if its normalized asymptotic
volume is strictly positive in `EReal`. -/
def IsArithBig (d : ℕ) (h : ℕ → ℝ) : Prop :=
  (0 : EReal) < arithSectionVolEReal d h

/-- Definitional `@[simp]` characterization of `IsArithBig`. -/
@[simp]
theorem isArithBig_iff (d : ℕ) (h : ℕ → ℝ) :
    IsArithBig d h ↔ (0 : EReal) < arithSectionVolEReal d h := Iff.rfl

/-- The identically zero sequence has `arithSectionVolEReal d 0 = 0`. -/
theorem arithSectionVolEReal_zero (d : ℕ) :
    arithSectionVolEReal d (fun _ ↦ 0) = 0 := by
  rw [arithSectionVolEReal_def]
  simp only [rescaledH0Seq_zero_right, EReal.coe_zero, Filter.limsup_const]

/-- The identically zero sequence has `arithSectionVol d 0 = 0`. -/
theorem arithSectionVol_zero (d : ℕ) :
    arithSectionVol d (fun _ ↦ 0) = 0 := by
  have h0 : rescaledH0Seq d (fun _ ↦ 0) = fun _ ↦ (0 : ℝ) :=
    funext (rescaledH0Seq_zero_right d)
  rw [arithSectionVol_def, h0]
  exact Filter.limsup_const (0 : ℝ)

/-- The identically zero sequence is not arithmetically big in any dimension `d`. -/
theorem not_isArithBig_zero (d : ℕ) : ¬ IsArithBig d (fun _ ↦ 0) := by
  rw [isArithBig_iff, arithSectionVolEReal_zero]
  exact lt_irrefl 0

/-- Non-negativity of `arithSectionVolEReal` whenever `0 ≤ h m` eventually. -/
theorem arithSectionVolEReal_nonneg (d : ℕ) {h : ℕ → ℝ} (hh : ∀ᶠ m in Filter.atTop, 0 ≤ h m) :
    (0 : EReal) ≤ arithSectionVolEReal d h := by
  rw [arithSectionVolEReal_def]
  have hle : (0 : EReal) ≤
      Filter.liminf (fun m : ℕ ↦ ((rescaledH0Seq d h m : ℝ) : EReal)) Filter.atTop := by
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hh] with m hm
    rw [EReal.coe_nonneg, rescaledH0Seq_apply]
    exact mul_nonneg (FiltrationPigeonhole.volScale_nonneg d m) hm
  exact hle.trans Filter.liminf_le_limsup

/-- Unconditional non-negativity of the real-valued `arithSectionVol` whenever `0 ≤ h m`
eventually (valid both when bounded above and when `sInf ∅ = 0`). -/
theorem arithSectionVol_nonneg (d : ℕ) {h : ℕ → ℝ} (hh : ∀ᶠ m in Filter.atTop, 0 ≤ h m) :
    0 ≤ arithSectionVol d h := by
  rw [arithSectionVol_def, Filter.limsup_eq]
  let S : Set ℝ := {a : ℝ | ∀ᶠ m in Filter.atTop, rescaledH0Seq d h m ≤ a}
  change 0 ≤ sInf S
  by_cases hne : S.Nonempty
  · refine le_csInf hne fun a ha ↦ ?_
    have hev : ∀ᶠ _m : ℕ in Filter.atTop, (0 : ℝ) ≤ a := by
      filter_upwards [hh, ha] with m hm hma
      have h0 : 0 ≤ rescaledH0Seq d h m :=
        mul_nonneg (FiltrationPigeonhole.volScale_nonneg d m) hm
      exact h0.trans hma
    obtain ⟨_, h0a⟩ := hev.exists
    exact h0a
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Non-negativity of `arithSectionVol` for `h m = Real.log (N m)` when `1 ≤ N m` for all `m`. -/
theorem arithSectionVol_log_card_nonneg (d : ℕ) {N : ℕ → ℕ} (hN : ∀ m : ℕ, 1 ≤ N m) :
    0 ≤ arithSectionVol d (fun m ↦ Real.log (N m : ℝ)) :=
  arithSectionVol_nonneg d
    (Eventually.of_forall fun m ↦ Real.log_nonneg (Nat.one_le_cast.mpr (hN m)))

/-- Eventual monotonicity of `arithSectionVolEReal` without boundedness hypotheses. -/
theorem arithSectionVolEReal_mono (d : ℕ) {h₁ h₂ : ℕ → ℝ}
    (hle : ∀ᶠ m in Filter.atTop, h₁ m ≤ h₂ m) :
    arithSectionVolEReal d h₁ ≤ arithSectionVolEReal d h₂ := by
  rw [arithSectionVolEReal_def, arithSectionVolEReal_def]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [hle] with m hm
  rw [EReal.coe_le_coe_iff, rescaledH0Seq_apply, rescaledH0Seq_apply]
  exact mul_le_mul_of_nonneg_left hm (FiltrationPigeonhole.volScale_nonneg d m)

/-- Eventual monotonicity of `arithSectionVol` in `ℝ` under boundedness. -/
theorem arithSectionVol_mono (d : ℕ) {h₁ h₂ : ℕ → ℝ}
    (hbdd₂ : Filter.atTop.IsBoundedUnder (· ≤ ·) (rescaledH0Seq d h₂))
    (hbdd₁ : Filter.atTop.IsBoundedUnder (· ≥ ·) (rescaledH0Seq d h₁))
    (hle : ∀ᶠ m in Filter.atTop, h₁ m ≤ h₂ m) :
    arithSectionVol d h₁ ≤ arithSectionVol d h₂ := by
  rw [arithSectionVol_def, arithSectionVol_def]
  refine Filter.limsup_le_limsup ?_ hbdd₁.isCobounded_flip hbdd₂
  filter_upwards [hle] with m hm
  rw [rescaledH0Seq_apply, rescaledH0Seq_apply]
  exact mul_le_mul_of_nonneg_left hm (FiltrationPigeonhole.volScale_nonneg d m)

/-- Limit evaluation of `arithSectionVol`: when `rescaledH0Seq d h` converges to `V`, its
asymptotic volume equals `V`. -/
theorem arithSectionVol_eq_of_tendsto (d : ℕ) {h : ℕ → ℝ} {V : ℝ}
    (htend : Filter.Tendsto (rescaledH0Seq d h) Filter.atTop (nhds V)) :
    arithSectionVol d h = V := by
  rw [arithSectionVol_def]
  exact htend.limsup_eq

/-- Limit evaluation of `arithSectionVolEReal`: when `rescaledH0Seq d h` converges to `V : ℝ`, its
extended-real asymptotic volume equals `(V : EReal)`. -/
theorem arithSectionVolEReal_eq_of_tendsto (d : ℕ) {h : ℕ → ℝ} {V : ℝ}
    (htend : Filter.Tendsto (rescaledH0Seq d h) Filter.atTop (nhds V)) :
    arithSectionVolEReal d h = (V : EReal) := by
  rw [arithSectionVolEReal_def]
  have hcont : Continuous (fun x : ℝ ↦ (x : EReal)) := continuous_coe_real_ereal
  exact (hcont.continuousAt.tendsto.comp htend).limsup_eq

private lemma ereal_le_coe_of_forall_pos_le_add {X : EReal} {Y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → X ≤ (((Y + ε : ℝ)) : EReal)) : X ≤ (Y : EReal) := by
  cases hX : X using EReal.rec with
  | bot => exact bot_le
  | top =>
    have h1 := h 1 zero_lt_one
    rw [hX] at h1
    exact False.elim (not_le_of_gt (EReal.coe_lt_top _) h1)
  | coe x =>
    rw [EReal.coe_le_coe_iff]
    by_contra hgt
    have hε : 0 < (x - Y) / 2 := by linarith
    have hle := h ((x - Y) / 2) hε
    rw [hX, EReal.coe_le_coe_iff] at hle
    linarith

/-- Under two-sided `IsBoundedUnder` on `rescaledH0Seq d h`, the `EReal` and `ℝ` arithmetic section
volumes agree: `arithSectionVolEReal d h = (arithSectionVol d h : EReal)`. -/
theorem arithSectionVolEReal_eq_coe_of_isBoundedUnder (d : ℕ) {h : ℕ → ℝ}
    (hub : Filter.atTop.IsBoundedUnder (· ≤ ·) (rescaledH0Seq d h))
    (hlb : Filter.atTop.IsBoundedUnder (· ≥ ·) (rescaledH0Seq d h)) :
    arithSectionVolEReal d h = (arithSectionVol d h : EReal) := by
  rw [arithSectionVolEReal_def, arithSectionVol_def]
  set u := rescaledH0Seq d h
  set L : ℝ := Filter.limsup u Filter.atTop
  apply le_antisymm
  · refine ereal_le_coe_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ m in Filter.atTop, u m < L + ε :=
      Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right L hε) hub
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev] with m hm
    exact EReal.coe_le_coe_iff.mpr hm.le
  · by_contra hlt
    push Not at hlt
    set E := Filter.limsup (fun m : ℕ ↦ ((u m : ℝ) : EReal)) Filter.atTop
    cases hE : E using EReal.rec with
    | top =>
      rw [hE] at hlt
      exact not_top_lt hlt
    | bot =>
      rcases hlb with ⟨b, hb⟩
      rw [Filter.eventually_map] at hb
      have hb_le : ((b : ℝ) : EReal) ≤ E := by
        have hli : ((b : ℝ) : EReal) ≤
            Filter.liminf (fun m : ℕ ↦ ((u m : ℝ) : EReal)) Filter.atTop := by
          refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [hb] with m hm
          exact EReal.coe_le_coe_iff.mpr hm
        exact hli.trans Filter.liminf_le_limsup
      rw [hE] at hb_le
      exact not_le_of_gt (EReal.bot_lt_coe b) hb_le
    | coe r =>
      rw [hE, EReal.coe_lt_coe_iff] at hlt
      let mid : ℝ := (r + L) / 2
      have hrm : r < mid := by
        dsimp only [mid]
        linarith
      have hmL : mid < L := by
        dsimp only [mid]
        linarith
      have hlt_mid_e : E < (mid : EReal) := by
        rw [hE, EReal.coe_lt_coe_iff]
        exact hrm
      have hev_e : ∀ᶠ m in Filter.atTop, ((u m : ℝ) : EReal) < (mid : EReal) :=
        Filter.eventually_lt_of_limsup_lt hlt_mid_e (by isBoundedDefault)
      have hev_r : ∀ᶠ m in Filter.atTop, u m ≤ mid := by
        filter_upwards [hev_e] with m hm
        exact (EReal.coe_lt_coe_iff.mp hm).le
      have hL_le : L ≤ mid := Filter.limsup_le_of_le hlb.isCobounded_flip hev_r
      linarith

/-- Under two-sided `IsBoundedUnder`, `IsArithBig d h` holds iff `0 < arithSectionVol d h`. -/
theorem isArithBig_iff_arithSectionVol_pos (d : ℕ) {h : ℕ → ℝ}
    (hub : Filter.atTop.IsBoundedUnder (· ≤ ·) (rescaledH0Seq d h))
    (hlb : Filter.atTop.IsBoundedUnder (· ≥ ·) (rescaledH0Seq d h)) :
    IsArithBig d h ↔ 0 < arithSectionVol d h := by
  rw [isArithBig_iff, arithSectionVolEReal_eq_coe_of_isBoundedUnder d hub hlb,
    ← EReal.coe_zero, EReal.coe_lt_coe_iff]

/-- **Quantitative Section-Growth Characterization of `IsArithBig`**: `IsArithBig d h` holds if and
only if there exists `α > 0` such that `α * m ^ (d + 1) ≤ h m` frequently as `m → ∞` (with zero
boundedness assumptions). -/
theorem isArithBig_iff_exists_pos_frequently_ge (d : ℕ) (h : ℕ → ℝ) :
    IsArithBig d h ↔ ∃ α > 0, ∃ᶠ m : ℕ in Filter.atTop, α * (m : ℝ) ^ (d + 1) ≤ h m := by
  rw [isArithBig_iff, arithSectionVolEReal_def]
  constructor
  · intro hpos
    have hex_beta : ∃ β : ℝ, 0 < β ∧
        (β : EReal) <
          Filter.limsup (fun m : ℕ ↦ ((rescaledH0Seq d h m : ℝ) : EReal)) Filter.atTop := by
      set V := Filter.limsup (fun m : ℕ ↦ ((rescaledH0Seq d h m : ℝ) : EReal)) Filter.atTop
      cases hV : V using EReal.rec with
      | bot =>
        rw [hV] at hpos
        exact False.elim (not_lt_bot hpos)
      | top =>
        exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
      | coe r =>
        rw [hV, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hpos
        exact ⟨r / 2, half_pos hpos, EReal.coe_lt_coe_iff.mpr (half_lt_self hpos)⟩
    obtain ⟨β, hβ_pos, hβ_lt⟩ := hex_beta
    have hfreq_e : ∃ᶠ m in Filter.atTop, (β : EReal) < ((rescaledH0Seq d h m : ℝ) : EReal) :=
      Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hβ_lt
    have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (d + 1))
    refine ⟨β / ((d + 1).factorial : ℝ), div_pos hβ_pos hfac_pos, ?_⟩
    refine (hfreq_e.and_eventually (Filter.eventually_gt_atTop 0)).mono ?_
    rintro m ⟨hm_lt, hm_pos⟩
    rw [EReal.coe_lt_coe_iff, rescaledH0Seq_eq_div] at hm_lt
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (d + 1) := pow_pos hmR (d + 1)
    have hmul := mul_le_mul_of_nonneg_left hm_lt.le (div_nonneg hpow_pos.le hfac_pos.le)
    have hrhs :
        (m : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ) *
          (((d + 1).factorial : ℝ) / (m : ℝ) ^ (d + 1) * h m) = h m := by
      field_simp [hfac_pos.ne', hpow_pos.ne']
    have hlhs :
        (m : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ) * β =
          β / ((d + 1).factorial : ℝ) * (m : ℝ) ^ (d + 1) := by
      ring
    rwa [hrhs, hlhs] at hmul
  · rintro ⟨α, hα_pos, hfreq⟩
    have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (d + 1))
    set β : ℝ := ((d + 1).factorial : ℝ) * α
    have hβ_pos : 0 < β := mul_pos hfac_pos hα_pos
    have hfreq_res : ∃ᶠ m : ℕ in Filter.atTop, β ≤ rescaledH0Seq d h m := by
      refine (hfreq.and_eventually (Filter.eventually_gt_atTop 0)).mono ?_
      rintro m ⟨hm_ge, hm_pos⟩
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (d + 1) := pow_pos hmR (d + 1)
      rw [rescaledH0Seq_eq_div]
      calc
        β = ((d + 1).factorial : ℝ) / (m : ℝ) ^ (d + 1) * (α * (m : ℝ) ^ (d + 1)) := by
          dsimp only [β]
          field_simp [hpow_pos.ne']
        _ ≤ ((d + 1).factorial : ℝ) / (m : ℝ) ^ (d + 1) * h m :=
          mul_le_mul_of_nonneg_left hm_ge (div_nonneg hfac_pos.le hpow_pos.le)
    have hle_sup : (β : EReal) ≤
        Filter.limsup (fun m : ℕ ↦ ((rescaledH0Seq d h m : ℝ) : EReal)) Filter.atTop := by
      by_contra hnot
      push Not at hnot
      have hev := Filter.eventually_lt_of_limsup_lt hnot (by isBoundedDefault)
      exact hfreq_res (hev.mono fun m hm ↦ not_le_of_gt (EReal.coe_lt_coe_iff.mp hm))
    exact (EReal.coe_pos.mpr hβ_pos).trans_le hle_sup

/-- Real-valued bigness characterization when `rescaledH0Seq d h` is bounded above and `0 ≤ h m`
eventually: `0 < arithSectionVol d h ↔ ∃ α > 0, ∃ᶠ m in atTop, α * m ^ (d + 1) ≤ h m`. -/
theorem arithSectionVol_pos_iff_exists_pos_frequently_ge (d : ℕ) {h : ℕ → ℝ}
    (hub : Filter.atTop.IsBoundedUnder (· ≤ ·) (rescaledH0Seq d h))
    (hh : ∀ᶠ m in Filter.atTop, 0 ≤ h m) :
    0 < arithSectionVol d h ↔ ∃ α > 0, ∃ᶠ m : ℕ in Filter.atTop, α * (m : ℝ) ^ (d + 1) ≤ h m := by
  have hlb : Filter.atTop.IsBoundedUnder (· ≥ ·) (rescaledH0Seq d h) := by
    refine ⟨0, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hh] with m hm
    exact mul_nonneg (FiltrationPigeonhole.volScale_nonneg d m) hm
  rw [← isArithBig_iff_arithSectionVol_pos d hub hlb, isArithBig_iff_exists_pos_frequently_ge]

/-- Concrete unconditional producer 1 for `IsArithBig`: for every `d : ℕ` and `c > 0`, the monomial
growth sequence `m ↦ c * m ^ (d + 1)` satisfies `IsArithBig d`. -/
theorem isArithBig_pow_succ (d : ℕ) {c : ℝ} (hc : 0 < c) :
    IsArithBig d (fun m ↦ c * (m : ℝ) ^ (d + 1)) := by
  rw [isArithBig_iff_exists_pos_frequently_ge]
  exact ⟨c, hc, (Filter.Eventually.of_forall fun _ ↦ le_rfl).frequently⟩

/-- Concrete unconditional producer 2 for `IsArithBig`: `m ↦ m ^ (d + 1)` is arithmetically big in
every relative dimension `d : ℕ`. -/
theorem isArithBig_pow_succ_one (d : ℕ) :
    IsArithBig d (fun m ↦ (m : ℝ) ^ (d + 1)) := by
  simpa using isArithBig_pow_succ d zero_lt_one

/-- **Archimedean Metric-Twist Difference Asymptotic**: if rescaling a Hermitian metric by `e^{-c}`
shifts `h` to `h'` with `|h' m - (h m + rk m * (m * c))| ≤ err m`, where `(d! / m^d) * rk m → V_C`
and `err m / m^(d + 1) → 0`, then `rescaledH0Seq d h' m - rescaledH0Seq d h m → (d + 1) * V_C * c`.
-/
theorem tendsto_rescaledH0Seq_metric_shift (d : ℕ) {h h' err : ℕ → ℝ} {rk : ℕ → ℕ} {V_C c : ℝ}
    (hrk : Filter.Tendsto (fun m : ℕ ↦ ((d.factorial : ℝ) / (m : ℝ) ^ d) * (rk m : ℝ))
      Filter.atTop (nhds V_C))
    (herr : Filter.Tendsto (fun m : ℕ ↦ err m / (m : ℝ) ^ (d + 1)) Filter.atTop (nhds 0))
    (hshift : ∀ m : ℕ, |h' m - (h m + (rk m : ℝ) * ((m : ℝ) * c))| ≤ err m) :
    Filter.Tendsto (fun m : ℕ ↦ rescaledH0Seq d h' m - rescaledH0Seq d h m)
      Filter.atTop (nhds ((d + 1 : ℝ) * V_C * c)) := by
  have hmain : Filter.Tendsto
      (fun m : ℕ ↦ (d + 1 : ℝ) * (((d.factorial : ℝ) / (m : ℝ) ^ d) * (rk m : ℝ)) * c)
      Filter.atTop (nhds ((d + 1 : ℝ) * V_C * c)) :=
    (hrk.const_mul (d + 1 : ℝ)).mul_const c
  have herr_scaled : Filter.Tendsto
      (fun m : ℕ ↦ ((d + 1).factorial : ℝ) * (err m / (m : ℝ) ^ (d + 1)))
      Filter.atTop (nhds 0) := by
    simpa using herr.const_mul ((d + 1).factorial : ℝ)
  have hlow : Filter.Tendsto
      (fun m : ℕ ↦ (d + 1 : ℝ) * (((d.factorial : ℝ) / (m : ℝ) ^ d) * (rk m : ℝ)) * c -
        ((d + 1).factorial : ℝ) * (err m / (m : ℝ) ^ (d + 1)))
      Filter.atTop (nhds ((d + 1 : ℝ) * V_C * c)) := by
    simpa using hmain.sub herr_scaled
  have hup : Filter.Tendsto
      (fun m : ℕ ↦ (d + 1 : ℝ) * (((d.factorial : ℝ) / (m : ℝ) ^ d) * (rk m : ℝ)) * c +
        ((d + 1).factorial : ℝ) * (err m / (m : ℝ) ^ (d + 1)))
      Filter.atTop (nhds ((d + 1 : ℝ) * V_C * c)) := by
    simpa using hmain.add herr_scaled
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with m hm
    have h1 : h m + (rk m : ℝ) * ((m : ℝ) * c) - err m ≤ h' m := by
      linarith [(abs_le.mp (hshift m)).1]
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right h1 (h m))
      (FiltrationPigeonhole.volScale_nonneg d m)
    have hid : FiltrationPigeonhole.volScale d m * ((rk m : ℝ) * ((m : ℝ) * c)) =
        (d + 1 : ℝ) * (((d.factorial : ℝ) / (m : ℝ) ^ d) * (rk m : ℝ)) * c := by
      have hv := FiltrationPigeonhole.volScale_mul_pow_d d hm ((rk m : ℝ) * c)
      linarith [show ((d.factorial : ℝ) / (m : ℝ) ^ d) * ((rk m : ℝ) * c) =
          (((d.factorial : ℝ) / (m : ℝ) ^ d) * (rk m : ℝ)) * c by ring,
        show (m : ℝ) * ((rk m : ℝ) * c) = (rk m : ℝ) * ((m : ℝ) * c) by ring]
    have herr_eq : FiltrationPigeonhole.volScale d m * err m =
        ((d + 1).factorial : ℝ) * (err m / (m : ℝ) ^ (d + 1)) := by
      rw [FiltrationPigeonhole.volScale_def]
      ring
    rw [rescaledH0Seq_apply, rescaledH0Seq_apply]
    linarith
  · filter_upwards [Filter.eventually_gt_atTop 0] with m hm
    have h2 : h' m ≤ h m + (rk m : ℝ) * ((m : ℝ) * c) + err m := by
      linarith [(abs_le.mp (hshift m)).2]
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right h2 (h m))
      (FiltrationPigeonhole.volScale_nonneg d m)
    have hid : FiltrationPigeonhole.volScale d m * ((rk m : ℝ) * ((m : ℝ) * c)) =
        (d + 1 : ℝ) * (((d.factorial : ℝ) / (m : ℝ) ^ d) * (rk m : ℝ)) * c := by
      have hv := FiltrationPigeonhole.volScale_mul_pow_d d hm ((rk m : ℝ) * c)
      linarith [show ((d.factorial : ℝ) / (m : ℝ) ^ d) * ((rk m : ℝ) * c) =
          (((d.factorial : ℝ) / (m : ℝ) ^ d) * (rk m : ℝ)) * c by ring,
        show (m : ℝ) * ((rk m : ℝ) * c) = (rk m : ℝ) * ((m : ℝ) * c) by ring]
    have herr_eq : FiltrationPigeonhole.volScale d m * err m =
        ((d + 1).factorial : ℝ) * (err m / (m : ℝ) ^ (d + 1)) := by
      rw [FiltrationPigeonhole.volScale_def]
      ring
    rw [rescaledH0Seq_apply, rescaledH0Seq_apply]
    linarith

private lemma ereal_limsup_add_of_tendsto_sub {u v : ℕ → ℝ} {S : ℝ}
    (hdiff : Filter.Tendsto (fun m : ℕ ↦ u m - v m) Filter.atTop (nhds S)) :
    Filter.limsup (fun m : ℕ ↦ ((u m : ℝ) : EReal)) Filter.atTop =
      Filter.limsup (fun m : ℕ ↦ ((v m : ℝ) : EReal)) Filter.atTop + (S : EReal) := by
  have helper : ∀ {x y : ℕ → ℝ} {T : ℝ},
      Filter.Tendsto (fun m : ℕ ↦ x m - y m) Filter.atTop (nhds T) →
      Filter.limsup (fun m : ℕ ↦ ((x m : ℝ) : EReal)) Filter.atTop ≤
        Filter.limsup (fun m : ℕ ↦ ((y m : ℝ) : EReal)) Filter.atTop + (T : EReal) := by
    intro x y T hxy
    set Ly := Filter.limsup (fun m : ℕ ↦ ((y m : ℝ) : EReal)) Filter.atTop
    cases hLy : Ly using EReal.rec with
    | top =>
      rw [EReal.top_add_coe]
      exact le_top
    | bot =>
      rw [EReal.bot_add]
      have hall : ∀ B : ℝ,
          Filter.limsup (fun m : ℕ ↦ ((x m : ℝ) : EReal)) Filter.atTop < (B : EReal) := by
        intro B
        have hB : ∀ᶠ m in Filter.atTop, ((y m : ℝ) : EReal) < ((B - T - 1 : ℝ) : EReal) := by
          have hlt_b : Ly < ((B - T - 1 : ℝ) : EReal) := by
            rw [hLy]
            exact EReal.bot_lt_coe _
          exact Filter.eventually_lt_of_limsup_lt hlt_b (by isBoundedDefault)
        have hT : ∀ᶠ m in Filter.atTop, x m - y m < T + 1 / 2 :=
          hxy.eventually (Iio_mem_nhds (by linarith))
        have hev_x : ∀ᶠ m in Filter.atTop, ((x m : ℝ) : EReal) ≤ ((B - 1 / 2 : ℝ) : EReal) := by
          filter_upwards [hB, hT] with m hmB hmT
          rw [EReal.coe_lt_coe_iff] at hmB
          rw [EReal.coe_le_coe_iff]
          linarith
        calc
          Filter.limsup (fun m : ℕ ↦ ((x m : ℝ) : EReal)) Filter.atTop
              ≤ ((B - 1 / 2 : ℝ) : EReal) := Filter.limsup_le_of_le (by isBoundedDefault) hev_x
          _ < (B : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
      set Lx := Filter.limsup (fun m : ℕ ↦ ((x m : ℝ) : EReal)) Filter.atTop
      cases hLx : Lx using EReal.rec with
      | bot => exact le_rfl
      | top =>
        have h0 := hall 0
        rw [hLx] at h0
        exact False.elim (not_top_lt h0)
      | coe rx =>
        have hrx := hall rx
        rw [hLx] at hrx
        exact False.elim (lt_irrefl _ hrx)
    | coe r =>
      rw [← EReal.coe_add]
      refine ereal_le_coe_of_forall_pos_le_add fun ε hε ↦ ?_
      have hy_ev : ∀ᶠ m in Filter.atTop, ((y m : ℝ) : EReal) < ((r + ε / 2 : ℝ) : EReal) := by
        have hlt_r : Ly < ((r + ε / 2 : ℝ) : EReal) := by
          rw [hLy, EReal.coe_lt_coe_iff]
          linarith
        exact Filter.eventually_lt_of_limsup_lt hlt_r (by isBoundedDefault)
      have hxy_ev : ∀ᶠ m in Filter.atTop, x m - y m < T + ε / 2 :=
        hxy.eventually (Iio_mem_nhds (by linarith))
      have hx_ev : ∀ᶠ m in Filter.atTop, ((x m : ℝ) : EReal) ≤ ((r + T + ε : ℝ) : EReal) := by
        filter_upwards [hy_ev, hxy_ev] with m hmy hmxy
        rw [EReal.coe_lt_coe_iff] at hmy
        rw [EReal.coe_le_coe_iff]
        linarith
      exact Filter.limsup_le_of_le (by isBoundedDefault) hx_ev
  apply le_antisymm (helper hdiff)
  have hrev : Filter.Tendsto (fun m : ℕ ↦ v m - u m) Filter.atTop (nhds (-S)) := by
    simpa [neg_sub] using hdiff.neg
  have hle_rev := helper hrev
  set Lu := Filter.limsup (fun m : ℕ ↦ ((u m : ℝ) : EReal)) Filter.atTop
  set Lv := Filter.limsup (fun m : ℕ ↦ ((v m : ℝ) : EReal)) Filter.atTop
  cases hLu : Lu using EReal.rec with
  | top => exact le_top
  | bot =>
    rw [hLu, EReal.bot_add] at hle_rev
    have hLv : Lv = ⊥ := eq_bot_iff.mpr hle_rev
    rw [hLv, EReal.bot_add]
  | coe ru =>
    rw [hLu] at hle_rev
    cases hLv : Lv using EReal.rec with
    | bot =>
      rw [EReal.bot_add]
      exact bot_le
    | top =>
      rw [hLv, ← EReal.coe_add] at hle_rev
      exact False.elim (not_le_of_gt (EReal.coe_lt_top _) hle_rev)
    | coe rv =>
      rw [hLv, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_rev
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

/-- **`EReal` Archimedean Metric-Twist Volume Shift Formula**: under the hypotheses of
`tendsto_rescaledH0Seq_metric_shift`, `arithSectionVolEReal` shifts by `(d + 1) * V_C * c` with zero
boundedness assumptions. -/
theorem arithSectionVolEReal_metric_shift (d : ℕ) {h h' err : ℕ → ℝ} {rk : ℕ → ℕ} {V_C c : ℝ}
    (hrk : Filter.Tendsto (fun m : ℕ ↦ ((d.factorial : ℝ) / (m : ℝ) ^ d) * (rk m : ℝ))
      Filter.atTop (nhds V_C))
    (herr : Filter.Tendsto (fun m : ℕ ↦ err m / (m : ℝ) ^ (d + 1)) Filter.atTop (nhds 0))
    (hshift : ∀ m : ℕ, |h' m - (h m + (rk m : ℝ) * ((m : ℝ) * c))| ≤ err m) :
    arithSectionVolEReal d h' =
      arithSectionVolEReal d h + (((d + 1 : ℝ) * V_C * c : ℝ) : EReal) :=
  ereal_limsup_add_of_tendsto_sub (tendsto_rescaledH0Seq_metric_shift d hrk herr hshift)

/-- **`ℝ`-Valued Archimedean Metric-Twist Volume Shift Formula** under two-sided `IsBoundedUnder` on
`rescaledH0Seq d h`. -/
theorem arithSectionVol_metric_shift (d : ℕ) {h h' err : ℕ → ℝ} {rk : ℕ → ℕ} {V_C c : ℝ}
    (hub : Filter.atTop.IsBoundedUnder (· ≤ ·) (rescaledH0Seq d h))
    (hlb : Filter.atTop.IsBoundedUnder (· ≥ ·) (rescaledH0Seq d h))
    (hrk : Filter.Tendsto (fun m : ℕ ↦ ((d.factorial : ℝ) / (m : ℝ) ^ d) * (rk m : ℝ))
      Filter.atTop (nhds V_C))
    (herr : Filter.Tendsto (fun m : ℕ ↦ err m / (m : ℝ) ^ (d + 1)) Filter.atTop (nhds 0))
    (hshift : ∀ m : ℕ, |h' m - (h m + (rk m : ℝ) * ((m : ℝ) * c))| ≤ err m) :
    arithSectionVol d h' = arithSectionVol d h + (d + 1 : ℝ) * V_C * c := by
  have hdiff := tendsto_rescaledH0Seq_metric_shift d hrk herr hshift
  have ⟨B, hB_map⟩ := hub
  have hB : ∀ᶠ m in Filter.atTop, rescaledH0Seq d h m ≤ B := Filter.eventually_map.mp hB_map
  have ⟨A, hA_map⟩ := hlb
  have hA : ∀ᶠ m in Filter.atTop, A ≤ rescaledH0Seq d h m := Filter.eventually_map.mp hA_map
  have hd_ub : ∀ᶠ m in Filter.atTop,
      rescaledH0Seq d h' m - rescaledH0Seq d h m < (d + 1 : ℝ) * V_C * c + 1 :=
    hdiff.eventually (Iio_mem_nhds (by linarith))
  have hd_lb : ∀ᶠ m in Filter.atTop,
      (d + 1 : ℝ) * V_C * c - 1 < rescaledH0Seq d h' m - rescaledH0Seq d h m :=
    hdiff.eventually (Ioi_mem_nhds (by linarith))
  have hub' : Filter.atTop.IsBoundedUnder (· ≤ ·) (rescaledH0Seq d h') := by
    refine ⟨B + (d + 1 : ℝ) * V_C * c + 1, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hB, hd_ub] with m hmB hmd
    linarith
  have hlb' : Filter.atTop.IsBoundedUnder (· ≥ ·) (rescaledH0Seq d h') := by
    refine ⟨A + (d + 1 : ℝ) * V_C * c - 1, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hA, hd_lb] with m hmA hmd
    linarith
  have he := arithSectionVolEReal_metric_shift d hrk herr hshift
  rw [arithSectionVolEReal_eq_coe_of_isBoundedUnder d hub' hlb',
    arithSectionVolEReal_eq_coe_of_isBoundedUnder d hub hlb, ← EReal.coe_add,
    EReal.coe_eq_coe_iff] at he
  exact he

end SectionVolumeAndBigness

/-! ### Part 2: Polydisc Gromov Distortion, Graded Section Lattices, and Hilbert–Samuel -/

section GradedLatticeAndHilbertSamuel

/-- Gromov's shrinking-polydisc $L^2$-to-pointwise distortion factor
`max 1 √(exp(2 K r₀) / (π^n r₀^(2n))) * (gromovRadius 1 m)⁻¹ ^ n` on an `n`-dimensional complex
chart of radius `r₀` with `K`-Lipschitz Hermitian potential. -/
noncomputable def gromovPolydiscDistortion (n : ℕ) (r₀ K : ℝ) (m : ℕ) : ℝ :=
  max 1 (Real.sqrt (Real.exp (2 * K * r₀) / (Real.pi ^ n * r₀ ^ (2 * n)))) *
    (PolydiscCauchy.gromovRadius 1 m)⁻¹ ^ n

/-- Unfolding `@[simp]` lemma for `gromovPolydiscDistortion`. -/
@[simp]
theorem gromovPolydiscDistortion_apply (n : ℕ) (r₀ K : ℝ) (m : ℕ) :
    gromovPolydiscDistortion n r₀ K m =
      max 1 (Real.sqrt (Real.exp (2 * K * r₀) / (Real.pi ^ n * r₀ ^ (2 * n)))) *
        (PolydiscCauchy.gromovRadius 1 m)⁻¹ ^ n := rfl

/-- Gromov's shrinking-polydisc distortion sequence satisfies
`BernsteinMarkov.HasPolySupDistortion` of polynomial degree `n`, bridging `PolydiscCauchy` directly
into `BernsteinMarkov`. -/
theorem hasPolySupDistortion_gromovPolydisc (n : ℕ) (r₀ K : ℝ) :
    BernsteinMarkov.HasPolySupDistortion (gromovPolydiscDistortion n r₀ K)
      (max 1 (Real.sqrt (Real.exp (2 * K * r₀) / (Real.pi ^ n * r₀ ^ (2 * n))))) n := by
  set C := max (1 : ℝ) (Real.sqrt (Real.exp (2 * K * r₀) / (Real.pi ^ n * r₀ ^ (2 * n))))
  have hC1 : (1 : ℝ) ≤ C := le_max_left (1 : ℝ) _
  rw [BernsteinMarkov.hasPolySupDistortion_iff]
  refine ⟨hC1, fun m ↦ ?_⟩
  have hrad : (PolydiscCauchy.gromovRadius 1 m)⁻¹ = (m : ℝ) + 1 := by
    rw [PolydiscCauchy.gromovRadius_apply, one_div, inv_inv]
  rw [gromovPolydiscDistortion_apply, hrad]
  have hm1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ n :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  refine ⟨?_, le_rfl⟩
  calc
    (1 : ℝ) = 1 * 1 := (mul_one 1).symm
    _ ≤ C * ((m : ℝ) + 1) ^ n := mul_le_mul hC1 hm1 zero_le_one (zero_le_one.trans hC1)

/-- Pointwise Hermitian norm bound on `PolydiscCauchy.uniformPolydisc z₀ r₀` with factor
`gromovPolydiscDistortion n r₀ K m`. -/
theorem norm_mul_exp_le_gromovPolydiscDistortion {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {ψ : (Fin n → ℂ) → ℝ} {z₀ : Fin n → ℂ} {r₀ K : ℝ} (hr₀ : 0 < r₀) (hK : 0 ≤ K) (m : ℕ)
    (hf : DifferentiableOn ℂ f (PolydiscCauchy.uniformPolydisc z₀ r₀))
    (hψ : ∀ z ∈ PolydiscCauchy.uniformPolydisc z₀ r₀, |ψ z - ψ z₀| ≤ K * dist z z₀)
    (hint : MeasureTheory.IntegrableOn (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z))
      (PolydiscCauchy.uniformPolydisc z₀ r₀) MeasureTheory.volume) :
    ‖f z₀‖ * Real.exp (-(m : ℝ) * ψ z₀) ≤
      gromovPolydiscDistortion n r₀ K m *
        Real.sqrt (∫ z in PolydiscCauchy.uniformPolydisc z₀ r₀,
          ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z)) := by
  have hsq := PolydiscCauchy.twisted_norm_sq_le_gromov_lipschitz_dist hr₀ hK m hf hψ hint
  have hlhs_sq : (‖f z₀‖ * Real.exp (-(m : ℝ) * ψ z₀)) ^ 2 =
      ‖f z₀‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z₀) := by
    have hexp : (2 : ℝ) * (-(m : ℝ) * ψ z₀) = -2 * (m : ℝ) * ψ z₀ := by ring
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, hexp]
  set C₀ : ℝ := Real.exp (2 * K * r₀) / (Real.pi ^ n * r₀ ^ (2 * n))
  have hC₀_nonneg : 0 ≤ C₀ := by
    dsimp only [C₀]
    exact div_nonneg (Real.exp_pos _).le (mul_nonneg (pow_nonneg Real.pi_pos.le n)
      (pow_nonneg hr₀.le (2 * n)))
  have hsqrt := Real.sqrt_le_sqrt (hlhs_sq ▸ hsq)
  rw [Real.sqrt_sq (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)] at hsqrt
  have hm1_nonneg : 0 ≤ (m : ℝ) + 1 := by positivity
  have hrhs_sqrt :
      Real.sqrt (C₀ * ((m : ℝ) + 1) ^ (2 * n) *
          ∫ z in PolydiscCauchy.uniformPolydisc z₀ r₀,
            ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z)) =
        Real.sqrt C₀ * ((m : ℝ) + 1) ^ n *
          Real.sqrt (∫ z in PolydiscCauchy.uniformPolydisc z₀ r₀,
            ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z)) := by
    rw [Real.sqrt_mul (mul_nonneg hC₀_nonneg (pow_nonneg hm1_nonneg (2 * n))),
      Real.sqrt_mul hC₀_nonneg, pow_mul', Real.sqrt_sq (pow_nonneg hm1_nonneg n)]
  rw [hrhs_sqrt] at hsqrt
  refine hsqrt.trans ?_
  rw [gromovPolydiscDistortion_apply, PolydiscCauchy.gromovRadius_apply, one_div, inv_inv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 _) (pow_nonneg hm1_nonneg n))
    (Real.sqrt_nonneg _)

/-- A graded family of Euclidean integral section lattices $\Lambda_m \subset H^0(X, L^{\otimes m})$
on an arithmetic variety of relative dimension `d`, carrying polynomial rank growth `O((m + 1)^d)`,
coercive archimedean supremum seminorms, and an $L^2$-to-sup distortion sequence `distort`. -/
structure SectionLattice (d : ℕ) where
  /-- Rank `rk m` of the integral global section lattice at tensor power `m`. -/
  rk : ℕ → ℕ
  /-- Polynomial Hilbert–Samuel rank bound constant `A` in relative dimension `d`. -/
  rankConst : ℝ
  /-- Degree-`d` polynomial rank growth `rk m ≤ rankConst * (m + 1) ^ d`. -/
  rk_le : ∀ m : ℕ, (rk m : ℝ) ≤ rankConst * ((m : ℝ) + 1) ^ d
  /-- Real basis generating the integral lattice `Λ_m ⊂ ℝ^(rk m)` in an `L^2`-orthonormal frame. -/
  basis : (m : ℕ) → Module.Basis (Fin (rk m)) ℝ (Fin (rk m) → ℝ)
  /-- Archimedean supremum seminorm on `ℝ^(rk m)` at tensor power `m`. -/
  supSeminorm : (m : ℕ) → Seminorm ℝ (Fin (rk m) → ℝ)
  /-- Coercivity of `supSeminorm m` at every tensor power `m`. -/
  coercive : ∀ m : ℕ, BlichfeldtSmallSection.IsCoerciveSeminorm (supSeminorm m)
  /-- Forward `L^2`-to-`sup` distortion sequence `distort m ≥ 1`. -/
  distort : ℕ → ℝ
  /-- Normalization `1 ≤ distort m` for every `m`. -/
  one_le_distort : ∀ m : ℕ, 1 ≤ distort m
  /-- Coordinate `L^2`-to-`sup` comparison `supSeminorm m x ≤ distort m * ‖x‖_{ℓ^2}`. -/
  supSeminorm_le_distort_l2 :
    ∀ (m : ℕ) (x : Fin (rk m) → ℝ),
      supSeminorm m x ≤ distort m * Real.sqrt (∑ i : Fin (rk m), (x i) ^ 2)

/-- Effective $\widehat{h}^0$ sequence `m ↦ effectiveH0 (G.basis m) (G.supSeminorm m)` of a
`SectionLattice`. -/
noncomputable def SectionLattice.effectiveH0Seq {d : ℕ} (G : SectionLattice d) (m : ℕ) : ℝ :=
  BlichfeldtSmallSection.effectiveH0 (G.basis m) (G.supSeminorm m)

/-- Unfolding `@[simp]` lemma for `SectionLattice.effectiveH0Seq`. -/
@[simp]
theorem SectionLattice.effectiveH0Seq_apply {d : ℕ} (G : SectionLattice d) (m : ℕ) :
    G.effectiveH0Seq m = BlichfeldtSmallSection.effectiveH0 (G.basis m) (G.supSeminorm m) := rfl

/-- Covolume Euler-characteristic sequence `m ↦ covolumeEulerChar (G.basis m)` of a
`SectionLattice`. -/
noncomputable def SectionLattice.covolumeEulerCharSeq {d : ℕ} (G : SectionLattice d) (m : ℕ) : ℝ :=
  BlichfeldtSmallSection.covolumeEulerChar (G.basis m)

/-- Unfolding `@[simp]` lemma for `SectionLattice.covolumeEulerCharSeq`. -/
@[simp]
theorem SectionLattice.covolumeEulerCharSeq_apply {d : ℕ} (G : SectionLattice d) (m : ℕ) :
    G.covolumeEulerCharSeq m = BlichfeldtSmallSection.covolumeEulerChar (G.basis m) := rfl

/-- Unit-ball small-section count `m ↦ smallSectionCard (G.basis m) (G.supSeminorm m) 1` of a
`SectionLattice`. -/
noncomputable def SectionLattice.sectionCardSeq {d : ℕ} (G : SectionLattice d) (m : ℕ) : ℕ :=
  BlichfeldtSmallSection.smallSectionCard (G.basis m) (G.supSeminorm m) 1

/-- Unfolding `@[simp]` lemma for `SectionLattice.sectionCardSeq`. -/
@[simp]
theorem SectionLattice.sectionCardSeq_apply {d : ℕ} (G : SectionLattice d) (m : ℕ) :
    G.sectionCardSeq m = BlichfeldtSmallSection.smallSectionCard (G.basis m) (G.supSeminorm m) 1 :=
  rfl

private lemma det_eq_one_of_rk_zero {r : ℕ} (hr : r = 0) (M : Matrix (Fin r) (Fin r) ℝ) :
    M.det = 1 := by
  subst hr
  exact Matrix.det_isEmpty

/-- **Pointwise Gromov–Blichfeldt Lower Bound** on any `SectionLattice`: at every tensor power
`m : ℕ` (including `rk m = 0`), `covolumeEulerChar - 2 * totalSpaceLogDistortion ≤ effectiveH0`. -/
theorem SectionLattice.covolume_sub_two_totalDistortion_le_effectiveH0 {d : ℕ}
    (G : SectionLattice d) (m : ℕ) :
    G.covolumeEulerCharSeq m -
        2 * BernsteinMarkov.totalSpaceLogDistortion G.rk G.distort m ≤
      G.effectiveH0Seq m := by
  rw [SectionLattice.covolumeEulerCharSeq_apply, SectionLattice.effectiveH0Seq_apply,
    BernsteinMarkov.totalSpaceLogDistortion_apply]
  rcases Nat.eq_zero_or_pos (G.rk m) with hr0 | hr_pos
  · have hcov0 : BlichfeldtSmallSection.covolumeEulerChar (G.basis m) = 0 := by
      rw [BlichfeldtSmallSection.covolumeEulerChar_def,
        BlichfeldtSmallSection.latticeCovolume_eq_abs_det,
        det_eq_one_of_rk_zero hr0 (Matrix.of (G.basis m)), abs_one, Real.log_one, neg_zero]
    have hr0_cast : ((G.rk m : ℕ) : ℝ) = 0 := by exact_mod_cast hr0
    rw [hcov0, hr0_cast, zero_mul, mul_zero, sub_zero]
    exact BlichfeldtSmallSection.effectiveH0_nonneg (G.basis m) (G.supSeminorm m)
  · have hD1 : 1 ≤ G.distort m := G.one_le_distort m
    have hD_pos : 0 < G.distort m := zero_lt_one.trans_le hD1
    have hgb := BlichfeldtSmallSection.covolumeEulerChar_sub_log_l2_distortion_le_effectiveH0
      (Nat.succ_le_of_lt hr_pos) (G.basis m) (G.coercive m) hD_pos (G.supSeminorm_le_distort_l2 m)
    have hrR_pos : (0 : ℝ) < (G.rk m : ℝ) := Nat.cast_pos.mpr hr_pos
    have hsqrt_pos : 0 < (G.rk m : ℝ).sqrt := Real.sqrt_pos.mpr hrR_pos
    have hlog1 : Real.log (G.rk m : ℝ).sqrt ≤ Real.log (G.distort m + (G.rk m : ℝ).sqrt) :=
      Real.log_le_log hsqrt_pos (by linarith)
    have hlog2 : Real.log (G.distort m) ≤ Real.log (G.distort m + (G.rk m : ℝ).sqrt) :=
      Real.log_le_log hD_pos (by linarith [hsqrt_pos.le])
    have hlog_prod :
        Real.log ((G.rk m : ℝ).sqrt * G.distort m) ≤
          2 * Real.log (G.distort m + (G.rk m : ℝ).sqrt) := by
      rw [Real.log_mul hsqrt_pos.ne' hD_pos.ne']
      linarith
    have hmul_rk :
        (G.rk m : ℝ) * Real.log ((G.rk m : ℝ).sqrt * G.distort m) ≤
          2 * ((G.rk m : ℝ) * Real.log (G.distort m + (G.rk m : ℝ).sqrt)) := by
      have hm := mul_le_mul_of_nonneg_left hlog_prod hrR_pos.le
      linarith
    linarith

/-- Under `HasBernsteinMarkovProperty G.distort`, the rescaled total-space Gromov distortion
`rescaledH0Seq d (fun m ↦ 2 * totalSpaceLogDistortion G.rk G.distort m)` converges to `0`. -/
theorem SectionLattice.tendsto_rescaled_totalDistortion_zero {d : ℕ}
    (G : SectionLattice d) (hBM : BernsteinMarkov.HasBernsteinMarkovProperty G.distort) :
    Filter.Tendsto
      (rescaledH0Seq d (fun m ↦ 2 * BernsteinMarkov.totalSpaceLogDistortion G.rk G.distort m))
      Filter.atTop (nhds 0) := by
  have hdiv := hBM.tendsto_totalSpaceLogDistortion_div_pow_succ d G.rankConst G.rk_le
  have hmul := hdiv.const_mul (2 * ((d + 1).factorial : ℝ))
  rw [mul_zero] at hmul
  refine hmul.congr fun m ↦ ?_
  rw [rescaledH0Seq_eq_div]
  ring

/-- **Gromov–Blichfeldt Lower Hilbert–Samuel Theorem (`EReal` `liminf` Form)**: if `G` satisfies
`HasBernsteinMarkovProperty G.distort` and its rescaled covolume Euler characteristic has `EReal`
lower limit at least `I_top`, then `rescaledH0Seq d G.effectiveH0Seq` has `EReal` `liminf` at least
`I_top`. -/
theorem gromov_blichfeldt_liminf_ge_ereal {d : ℕ} (G : SectionLattice d) {I_top : ℝ}
    (hBM : BernsteinMarkov.HasBernsteinMarkovProperty G.distort)
    (hcov : (I_top : EReal) ≤
      Filter.liminf (fun m : ℕ ↦ ((rescaledH0Seq d G.covolumeEulerCharSeq m : ℝ) : EReal))
        Filter.atTop) :
    (I_top : EReal) ≤
      Filter.liminf (fun m : ℕ ↦ ((rescaledH0Seq d G.effectiveH0Seq m : ℝ) : EReal))
        Filter.atTop := by
  have hQ : Filter.Tendsto (fun m : ℕ ↦ ((d.factorial : ℝ) / (m : ℝ) ^ d) * (0 : ℝ))
      Filter.atTop (nhds 0) := by
    simp only [mul_zero, tendsto_const_nhds]
  have herr : Filter.Tendsto
      (fun m : ℕ ↦ (2 * BernsteinMarkov.totalSpaceLogDistortion G.rk G.distort m) /
        (m : ℝ) ^ (d + 1))
      Filter.atTop (nhds 0) := by
    have h0 := (hBM.tendsto_totalSpaceLogDistortion_div_pow_succ d G.rankConst G.rk_le).const_mul 2
    rw [mul_zero] at h0
    exact h0.congr fun m ↦ by ring
  have hstep : ∀ᶠ m in Filter.atTop,
      G.covolumeEulerCharSeq m - ∑ _j ∈ Finset.range m, (0 : ℝ) -
        2 * BernsteinMarkov.totalSpaceLogDistortion G.rk G.distort m ≤ G.effectiveH0Seq m := by
    refine Eventually.of_forall fun m ↦ ?_
    rw [Finset.sum_const_zero, sub_zero]
    exact G.covolume_sub_two_totalDistortion_le_effectiveH0 m
  have hsiu := FiltrationPigeonhole.ereal_siu_liminf_ge d hcov hQ herr
    (Eventually.of_forall fun _ _ _ ↦ le_rfl) hstep
  simpa using hsiu

/-- **Gromov–Blichfeldt Lower Hilbert–Samuel Theorem (`arithSectionVolEReal` Form)**. -/
theorem gromov_blichfeldt_volEReal_ge {d : ℕ} (G : SectionLattice d) {I_top : ℝ}
    (hBM : BernsteinMarkov.HasBernsteinMarkovProperty G.distort)
    (hcov : (I_top : EReal) ≤
      Filter.liminf (fun m : ℕ ↦ ((rescaledH0Seq d G.covolumeEulerCharSeq m : ℝ) : EReal))
        Filter.atTop) :
    (I_top : EReal) ≤ arithSectionVolEReal d G.effectiveH0Seq :=
  (gromov_blichfeldt_liminf_ge_ereal G hBM hcov).trans Filter.liminf_le_limsup

/-- `Tendsto` specialization of `gromov_blichfeldt_volEReal_ge`: when the rescaled covolume Euler
characteristic converges to `I_top`, both `liminf` and `arithSectionVolEReal` are `≥ I_top`. -/
theorem gromov_blichfeldt_volEReal_ge_of_tendsto {d : ℕ} (G : SectionLattice d) {I_top : ℝ}
    (hBM : BernsteinMarkov.HasBernsteinMarkovProperty G.distort)
    (hcov : Filter.Tendsto (rescaledH0Seq d G.covolumeEulerCharSeq) Filter.atTop (nhds I_top)) :
    (I_top : EReal) ≤
        Filter.liminf (fun m : ℕ ↦ ((rescaledH0Seq d G.effectiveH0Seq m : ℝ) : EReal))
          Filter.atTop ∧
      (I_top : EReal) ≤ arithSectionVolEReal d G.effectiveH0Seq := by
  have hcont : Continuous (fun x : ℝ ↦ (x : EReal)) := continuous_coe_real_ereal
  have hli : (I_top : EReal) ≤
      Filter.liminf (fun m : ℕ ↦ ((rescaledH0Seq d G.covolumeEulerCharSeq m : ℝ) : EReal))
        Filter.atTop :=
    (hcont.continuousAt.tendsto.comp hcov).liminf_eq.ge
  exact ⟨gromov_blichfeldt_liminf_ge_ereal G hBM hli, gromov_blichfeldt_volEReal_ge G hBM hli⟩

/-- Polynomial-distortion specialization of the Gromov–Blichfeldt lower Hilbert–Samuel bound via
`HasPolySupDistortion.hasBernsteinMarkovProperty`. -/
theorem gromov_blichfeldt_volEReal_ge_of_polyDistortion {d C_n : ℕ} {C : ℝ}
    (G : SectionLattice d) {I_top : ℝ}
    (hPoly : BernsteinMarkov.HasPolySupDistortion G.distort C C_n)
    (hcov : Filter.Tendsto (rescaledH0Seq d G.covolumeEulerCharSeq) Filter.atTop (nhds I_top)) :
    (I_top : EReal) ≤ arithSectionVolEReal d G.effectiveH0Seq :=
  (gromov_blichfeldt_volEReal_ge_of_tendsto G hPoly.hasBernsteinMarkovProperty hcov).2

/-- **`ℝ`-Valued Gromov–Blichfeldt Lower Hilbert–Samuel Theorem** when `rescaledH0Seq d
G.effectiveH0Seq` is bounded above. -/
theorem gromov_blichfeldt_arithSectionVol_ge {d : ℕ} (G : SectionLattice d) {I_top : ℝ}
    (hBM : BernsteinMarkov.HasBernsteinMarkovProperty G.distort)
    (hub : Filter.atTop.IsBoundedUnder (· ≤ ·) (rescaledH0Seq d G.effectiveH0Seq))
    (hcov : Filter.Tendsto (rescaledH0Seq d G.covolumeEulerCharSeq) Filter.atTop (nhds I_top)) :
    I_top ≤ Filter.liminf (rescaledH0Seq d G.effectiveH0Seq) Filter.atTop ∧
      I_top ≤ arithSectionVol d G.effectiveH0Seq := by
  have hQ : Filter.Tendsto (fun m : ℕ ↦ ((d.factorial : ℝ) / (m : ℝ) ^ d) * (0 : ℝ))
      Filter.atTop (nhds 0) := by
    simp only [mul_zero, tendsto_const_nhds]
  have herr : Filter.Tendsto
      (fun m : ℕ ↦ (2 * BernsteinMarkov.totalSpaceLogDistortion G.rk G.distort m) /
        (m : ℝ) ^ (d + 1))
      Filter.atTop (nhds 0) := by
    have h0 := (hBM.tendsto_totalSpaceLogDistortion_div_pow_succ d G.rankConst G.rk_le).const_mul 2
    rw [mul_zero] at h0
    exact h0.congr fun m ↦ by ring
  have hstep : ∀ᶠ m in Filter.atTop,
      G.covolumeEulerCharSeq m - ∑ _j ∈ Finset.range m, (0 : ℝ) -
        2 * BernsteinMarkov.totalSpaceLogDistortion G.rk G.distort m ≤ G.effectiveH0Seq m := by
    refine Eventually.of_forall fun m ↦ ?_
    rw [Finset.sum_const_zero, sub_zero]
    exact G.covolume_sub_two_totalDistortion_le_effectiveH0 m
  have ha_bdd : Filter.atTop.IsBoundedUnder (· ≥ ·) (rescaledH0Seq d G.covolumeEulerCharSeq) :=
    hcov.isBoundedUnder_ge
  have ha_li : I_top ≤ Filter.liminf (rescaledH0Seq d G.covolumeEulerCharSeq) Filter.atTop :=
    hcov.liminf_eq.ge
  have hli := FiltrationPigeonhole.real_siu_liminf_ge d ha_bdd hub ha_li hQ herr
    (Eventually.of_forall fun _ _ _ ↦ le_rfl) hstep
  have hls := FiltrationPigeonhole.real_siu_limsup_ge d ha_bdd hub ha_li hQ herr
    (Eventually.of_forall fun _ _ _ ↦ le_rfl) hstep
  have h0 : I_top - (d + 1 : ℝ) * 0 = I_top := by ring
  rw [h0] at hli hls
  have heq : (fun m : ℕ ↦ FiltrationPigeonhole.volScale d m * G.effectiveH0Seq m) =
      rescaledH0Seq d G.effectiveH0Seq := rfl
  rw [heq] at hli hls
  rw [arithSectionVol_def]
  exact ⟨hli, hls⟩

/-- **Disjoint-Box First-Minimum Packing Upper Slope Bound**: if every nonzero vector of
`Λ(b m)` has `ℓ^∞` norm at least `m₁ m > 0`, `(d! / m^d) * rk m → V_C`, and
`log (2 / m₁ m + 1) / m → c`, then the packing upper bound on `rescaledH0Seq d` of `supNorm`
converges to `(d + 1) * V_C * c`. -/
theorem tendsto_packing_upper_bound_of_firstMinima (d : ℕ) {rk : ℕ → ℕ}
    (b : ∀ m, Module.Basis (Fin (rk m)) ℝ (Fin (rk m) → ℝ)) {m₁ : ℕ → ℝ} {V_C c : ℝ}
    (hm₁_pos : ∀ m : ℕ, 0 < m₁ m)
    (hmin : ∀ (m : ℕ), ∀ v ∈ Submodule.span ℤ (Set.range (b m)), v ≠ 0 → m₁ m ≤ ‖v‖)
    (hrk : Filter.Tendsto (fun m : ℕ ↦ ((d.factorial : ℝ) / (m : ℝ) ^ d) * (rk m : ℝ))
      Filter.atTop (nhds V_C))
    (hm₁_lim : Filter.Tendsto (fun m : ℕ ↦ Real.log (2 / m₁ m + 1) / (m : ℝ))
      Filter.atTop (nhds c)) :
    ∃ U : ℕ → ℝ,
      (∀ m : ℕ,
        rescaledH0Seq d
          (fun k ↦ BlichfeldtSmallSection.effectiveH0 (b k)
            (BlichfeldtSmallSection.supNorm (rk k))) m ≤ U m) ∧
      Filter.Tendsto U Filter.atTop (nhds ((d + 1 : ℝ) * V_C * c)) := by
  let U : ℕ → ℝ := fun m ↦
    if m = 0 then 0
    else rescaledH0Seq d (fun k ↦ (rk k : ℝ) * Real.log (2 / m₁ k + 1)) m
  refine ⟨U, fun m ↦ ?_, ?_⟩
  · by_cases hm : m = 0
    · subst hm
      simp [U]
    · simp only [U, hm, ↓reduceIte, rescaledH0Seq_apply]
      exact mul_le_mul_of_nonneg_left
        (BlichfeldtSmallSection.effectiveH0_supNorm_le_packing_bound (b m) (hm₁_pos m) (hmin m))
        (FiltrationPigeonhole.volScale_nonneg d m)
  · have hprod : Filter.Tendsto
        (fun m : ℕ ↦
          (d + 1 : ℝ) * (((d.factorial : ℝ) / (m : ℝ) ^ d) * (rk m : ℝ)) *
            (Real.log (2 / m₁ m + 1) / (m : ℝ)))
        Filter.atTop (nhds ((d + 1 : ℝ) * V_C * c)) :=
      (hrk.const_mul (d + 1 : ℝ)).mul hm₁_lim
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with m hm
    have hm_ne : m ≠ 0 := hm.ne'
    have hmR_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
    simp only [U, hm_ne, ↓reduceIte, rescaledH0Seq_apply]
    have hv := FiltrationPigeonhole.volScale_mul_pow_d d hm
      ((rk m : ℝ) * (Real.log (2 / m₁ m + 1) / (m : ℝ)))
    have hcancel : (m : ℝ) * ((rk m : ℝ) * (Real.log (2 / m₁ m + 1) / (m : ℝ))) =
        (rk m : ℝ) * Real.log (2 / m₁ m + 1) := by
      field_simp [hmR_ne]
    rw [hcancel] at hv
    linarith [show (d + 1 : ℝ) * (((d.factorial : ℝ) / (m : ℝ) ^ d) *
          ((rk m : ℝ) * (Real.log (2 / m₁ m + 1) / (m : ℝ)))) =
        (d + 1 : ℝ) * (((d.factorial : ℝ) / (m : ℝ) ^ d) * (rk m : ℝ)) *
          (Real.log (2 / m₁ m + 1) / (m : ℝ)) by ring]

/-- **Full Two-Sided Arithmetic Hilbert–Samuel Limit Theorem** over any commutative `ℝ`-algebra `R`
equipped with an arithmetic degree map `arithDeg : R →ₗ[ℝ] ℝ` (in particular any
`IsArithmeticChowRing (d + 1)`): when a `SectionLattice` satisfies `HasBernsteinMarkovProperty`, its
rescaled covolume Euler characteristic converges to `arithVol arithDeg (d + 1) L`, and its rescaled
`effectiveH0Seq` is bounded above by a sequence converging to `arithVol arithDeg (d + 1) L`, then
`rescaledH0Seq d G.effectiveH0Seq` converges to `arithVol arithDeg (d + 1) L`. -/
theorem tendsto_effectiveH0_eq_arithVol
    {R : Type*} [CommRing R] [Algebra ℝ R] {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ}
    (G : SectionLattice d) (L : R)
    (hBM : BernsteinMarkov.HasBernsteinMarkovProperty G.distort)
    (hcov : Filter.Tendsto (rescaledH0Seq d G.covolumeEulerCharSeq) Filter.atTop
      (nhds (arithVol arithDeg (d + 1) L)))
    {U : ℕ → ℝ} (hU_le : ∀ᶠ m in Filter.atTop, rescaledH0Seq d G.effectiveH0Seq m ≤ U m)
    (hU_lim : Filter.Tendsto U Filter.atTop (nhds (arithVol arithDeg (d + 1) L))) :
    Filter.Tendsto (rescaledH0Seq d G.effectiveH0Seq) Filter.atTop
      (nhds (arithVol arithDeg (d + 1) L)) := by
  have hlow_lim : Filter.Tendsto
      (fun m : ℕ ↦ rescaledH0Seq d G.covolumeEulerCharSeq m -
        rescaledH0Seq d
          (fun k ↦ 2 * BernsteinMarkov.totalSpaceLogDistortion G.rk G.distort k) m)
      Filter.atTop (nhds (arithVol arithDeg (d + 1) L)) := by
    simpa using hcov.sub (G.tendsto_rescaled_totalDistortion_zero hBM)
  have hlow_le : ∀ᶠ m in Filter.atTop,
      rescaledH0Seq d G.covolumeEulerCharSeq m -
        rescaledH0Seq d
          (fun k ↦ 2 * BernsteinMarkov.totalSpaceLogDistortion G.rk G.distort k) m ≤
        rescaledH0Seq d G.effectiveH0Seq m := by
    refine Eventually.of_forall fun m ↦ ?_
    rw [rescaledH0Seq_apply, rescaledH0Seq_apply, rescaledH0Seq_apply, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (G.covolume_sub_two_totalDistortion_le_effectiveH0 m)
      (FiltrationPigeonhole.volScale_nonneg d m)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hU_lim hlow_le hU_le

/-- **Arithmetic Hilbert–Samuel Volume Identity (`ℝ`)**. -/
theorem arithSectionVol_eq_arithVol
    {R : Type*} [CommRing R] [Algebra ℝ R] {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ}
    (G : SectionLattice d) (L : R)
    (hBM : BernsteinMarkov.HasBernsteinMarkovProperty G.distort)
    (hcov : Filter.Tendsto (rescaledH0Seq d G.covolumeEulerCharSeq) Filter.atTop
      (nhds (arithVol arithDeg (d + 1) L)))
    {U : ℕ → ℝ} (hU_le : ∀ᶠ m in Filter.atTop, rescaledH0Seq d G.effectiveH0Seq m ≤ U m)
    (hU_lim : Filter.Tendsto U Filter.atTop (nhds (arithVol arithDeg (d + 1) L))) :
    arithSectionVol d G.effectiveH0Seq = arithVol arithDeg (d + 1) L :=
  arithSectionVol_eq_of_tendsto d (tendsto_effectiveH0_eq_arithVol G L hBM hcov hU_le hU_lim)

/-- **Arithmetic Hilbert–Samuel Volume Identity (`EReal`)**. -/
theorem arithSectionVolEReal_eq_arithVol
    {R : Type*} [CommRing R] [Algebra ℝ R] {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ}
    (G : SectionLattice d) (L : R)
    (hBM : BernsteinMarkov.HasBernsteinMarkovProperty G.distort)
    (hcov : Filter.Tendsto (rescaledH0Seq d G.covolumeEulerCharSeq) Filter.atTop
      (nhds (arithVol arithDeg (d + 1) L)))
    {U : ℕ → ℝ} (hU_le : ∀ᶠ m in Filter.atTop, rescaledH0Seq d G.effectiveH0Seq m ≤ U m)
    (hU_lim : Filter.Tendsto U Filter.atTop (nhds (arithVol arithDeg (d + 1) L))) :
    arithSectionVolEReal d G.effectiveH0Seq = (arithVol arithDeg (d + 1) L : EReal) :=
  arithSectionVolEReal_eq_of_tendsto d (tendsto_effectiveH0_eq_arithVol G L hBM hcov hU_le hU_lim)

/-- Strict positivity `0 < arithVol arithDeg (d + 1) L` of the top self-intersection implies
`IsArithBig d G.effectiveH0Seq` from the Gromov–Blichfeldt lower bound alone (no upper bound
needed). -/
theorem isArithBig_of_arithVol_pos
    {R : Type*} [CommRing R] [Algebra ℝ R] {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ}
    (G : SectionLattice d) (L : R)
    (hBM : BernsteinMarkov.HasBernsteinMarkovProperty G.distort)
    (hcov : Filter.Tendsto (rescaledH0Seq d G.covolumeEulerCharSeq) Filter.atTop
      (nhds (arithVol arithDeg (d + 1) L)))
    (hpos : 0 < arithVol arithDeg (d + 1) L) :
    IsArithBig d G.effectiveH0Seq := by
  rw [isArithBig_iff]
  exact (EReal.coe_pos.mpr hpos).trans_le (gromov_blichfeldt_volEReal_ge_of_tendsto G hBM hcov).2

end GradedLatticeAndHilbertSamuel

/-! ### Part 3: Concrete Graded Lattices Across All Dimensions and Sharpness -/

section ConcreteLatticesAndSharpness

/-- Standard `ℓ^∞`-to-`ℓ^2` comparison `supNorm r x ≤ D * ‖x‖_{ℓ^2}` whenever `1 ≤ D`. -/
theorem supNorm_le_distort_l2_of_one_le {r : ℕ} {D : ℝ} (hD : 1 ≤ D) (x : Fin r → ℝ) :
    BlichfeldtSmallSection.supNorm r x ≤ D * Real.sqrt (∑ i : Fin r, (x i) ^ 2) := by
  rw [BlichfeldtSmallSection.supNorm_apply]
  have hl2 : ‖x‖ ≤ Real.sqrt (∑ i : Fin r, (x i) ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))
  calc
    ‖x‖ ≤ 1 * Real.sqrt (∑ i : Fin r, (x i) ^ 2) := by
      rw [one_mul]
      exact hl2
    _ ≤ D * Real.sqrt (∑ i : Fin r, (x i) ^ 2) :=
      mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg _)

/-- Concrete unconditional producer 1 for `SectionLattice`: the rank-`1` exponentially scaled
Euclidean lattice on $\overline{\mathrm{Spec}\,\mathbb{Z}}$ (`d = 0`) with metric slope `c : ℝ`. -/
noncomputable def specZSectionLattice (c : ℝ) : SectionLattice 0 where
  rk _ := 1
  rankConst := 1
  rk_le _ := by simp
  basis m := BlichfeldtSmallSection.bScale 1 (Real.exp (-(c * (m : ℝ)))) (Real.exp_pos _)
  supSeminorm _ := BlichfeldtSmallSection.supNorm 1
  coercive _ := BlichfeldtSmallSection.isCoerciveSeminorm_supNorm 1
  distort _ := 1
  one_le_distort _ := le_rfl
  supSeminorm_le_distort_l2 _ x := supNorm_le_distort_l2_of_one_le le_rfl x

/-- `@[simp]` rank evaluation of `specZSectionLattice`. -/
@[simp]
theorem specZSectionLattice_rk (c : ℝ) (m : ℕ) : (specZSectionLattice c).rk m = 1 := rfl

/-- Concrete unconditional producer 2 for `SectionLattice`: the projective monomial-rank
(`rk m = Nat.choose (m + d) d`) lattice family in arbitrary relative dimension `d : ℕ` with
Fubini–Study distortion `BernsteinMarkov.fubiniStudyPnDistortion d` and metric slope `c : ℝ`. -/
noncomputable def projectiveSectionLattice (d : ℕ) (c : ℝ) : SectionLattice d where
  rk m := Nat.choose (m + d) d
  rankConst := 1
  rk_le m := by
    have h := (BernsteinMarkov.hasPolySupDistortion_fubiniStudyPn d).le_mul_pow m
    rwa [BernsteinMarkov.fubiniStudyPnDistortion_apply] at h
  basis m :=
    BlichfeldtSmallSection.bScale (Nat.choose (m + d) d)
      (Real.exp (-(c * (m : ℝ)))) (Real.exp_pos _)
  supSeminorm m := BlichfeldtSmallSection.supNorm (Nat.choose (m + d) d)
  coercive m := BlichfeldtSmallSection.isCoerciveSeminorm_supNorm (Nat.choose (m + d) d)
  distort := BernsteinMarkov.fubiniStudyPnDistortion d
  one_le_distort m := (BernsteinMarkov.hasPolySupDistortion_fubiniStudyPn d).one_le m
  supSeminorm_le_distort_l2 m x :=
    supNorm_le_distort_l2_of_one_le
      ((BernsteinMarkov.hasPolySupDistortion_fubiniStudyPn d).one_le m) x

/-- `@[simp]` rank evaluation of `projectiveSectionLattice`. -/
@[simp]
theorem projectiveSectionLattice_rk (d : ℕ) (c : ℝ) (m : ℕ) :
    (projectiveSectionLattice d c).rk m = Nat.choose (m + d) d := rfl

private lemma min_norm_bScale_pos (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ v ∈ Submodule.span ℤ (Set.range (BlichfeldtSmallSection.bScale r c hc)),
      v ≠ 0 → c ≤ ‖v‖ := by
  intro v hv hne
  rw [Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨k, hk⟩ := hv
  have hex : ∃ i : Fin r, k i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [← hk]
    simp [hall]
  obtain ⟨i, hi⟩ := hex
  have hcoord : v i = (k i : ℝ) * c := by
    rw [← hk, Finset.sum_apply, Finset.sum_eq_single i]
    · simp [BlichfeldtSmallSection.bScale_apply, mul_comm]
    · intro j _ hji
      simp [BlichfeldtSmallSection.bScale_apply, Ne.symm hji]
    · exact fun hnot ↦ absurd (Finset.mem_univ i) hnot
  have habs_k : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hvi : c ≤ |v i| := by
    rw [hcoord, abs_mul, abs_of_pos hc]
    nlinarith
  exact hvi.trans (Real.norm_eq_abs (v i) ▸ norm_le_pi_norm v i)

private lemma tendsto_log_two_exp_add_one_div {c : ℝ} (hc : 0 ≤ c) :
    Filter.Tendsto (fun m : ℕ ↦ Real.log (2 / Real.exp (-(c * (m : ℝ))) + 1) / (m : ℝ))
      Filter.atTop (nhds c) := by
  have hup : Filter.Tendsto (fun m : ℕ ↦ c + Real.log 3 / (m : ℝ)) Filter.atTop (nhds c) := by
    simpa using (tendsto_const_nhds (x := c)).add
      ((tendsto_const_nhds (x := Real.log 3)).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hx_ge : Real.exp (c * (m : ℝ)) ≤ 2 / Real.exp (-(c * (m : ℝ))) + 1 := by
      rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
      linarith [Real.exp_pos (c * (m : ℝ))]
    have hlog := Real.log_le_log (Real.exp_pos _) hx_ge
    rw [Real.log_exp] at hlog
    exact (le_div_iff₀ hm_pos).mpr (by linarith)
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hexp_ge : 1 ≤ Real.exp (c * (m : ℝ)) := Real.one_le_exp (mul_nonneg hc hm_pos.le)
    have hx_le : 2 / Real.exp (-(c * (m : ℝ))) + 1 ≤ 3 * Real.exp (c * (m : ℝ)) := by
      rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
      linarith
    have hpos_lhs : 0 < 2 / Real.exp (-(c * (m : ℝ))) + 1 := by positivity
    have hlog := Real.log_le_log hpos_lhs hx_le
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
    rw [div_le_iff₀ hm_pos]
    have hrhs : (c + Real.log 3 / (m : ℝ)) * (m : ℝ) = c * (m : ℝ) + Real.log 3 := by
      field_simp [hm_pos.ne']
    linarith

/-- Rescaled Hilbert–Samuel convergence on `specZSectionLattice c` for `c > 0`:
`rescaledH0Seq 0 (specZSectionLattice c).effectiveH0Seq → c`. -/
theorem tendsto_specZSectionLattice_effectiveH0 {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (rescaledH0Seq 0 (specZSectionLattice c).effectiveH0Seq)
      Filter.atTop (nhds c) := by
  have h := BlichfeldtSmallSection.tendsto_effectiveH0_bScale_div_atTop 1 hc
  rw [Nat.cast_one, one_mul] at h
  refine h.congr fun m ↦ ?_
  rw [rescaledH0Seq_eq_div, Nat.factorial_one, Nat.cast_one, pow_one,
    SectionLattice.effectiveH0Seq_apply, specZSectionLattice, div_eq_inv_mul, one_div]

/-- Exact volume `arithSectionVol 0 (specZSectionLattice c).effectiveH0Seq = c` for `c > 0`. -/
theorem arithSectionVol_specZSectionLattice {c : ℝ} (hc : 0 < c) :
    arithSectionVol 0 (specZSectionLattice c).effectiveH0Seq = c :=
  arithSectionVol_eq_of_tendsto 0 (tendsto_specZSectionLattice_effectiveH0 hc)

/-- Concrete lattice producer 3 for `IsArithBig`: `specZSectionLattice c` is arithmetically big for
every `c > 0`. -/
theorem isArithBig_specZSectionLattice {c : ℝ} (hc : 0 < c) :
    IsArithBig 0 (specZSectionLattice c).effectiveH0Seq := by
  rw [isArithBig_iff,
    arithSectionVolEReal_eq_of_tendsto 0 (tendsto_specZSectionLattice_effectiveH0 hc)]
  exact EReal.coe_pos.mpr hc

/-- **Two-Sided Hilbert–Samuel Convergence for `projectiveSectionLattice d c`** (`0 ≤ c`) derived
directly from `tendsto_effectiveH0_eq_arithVol` + `tendsto_packing_upper_bound_of_firstMinima` on
`ProjectiveArithChowRing (d + 1)`. -/
theorem tendsto_projectiveSectionLattice_effectiveH0 (d : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Filter.Tendsto (rescaledH0Seq d (projectiveSectionLattice d c).effectiveH0Seq)
      Filter.atTop
      (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1)
        (projectiveHyperplaneClass (d + 1) c))) := by
  have hn1 : 1 ≤ d + 1 := Nat.le_add_left 1 d
  have hvol_eq :
      arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (projectiveHyperplaneClass (d + 1) c) =
        (d + 1 : ℝ) * 1 * c := by
    rw [arithVol_projectiveHyperplaneClass hn1 0 c]
    push_cast
    ring
  have hrk_lim :
      Filter.Tendsto
        (fun m : ℕ ↦ ((d.factorial : ℝ) / (m : ℝ) ^ d) * (Nat.choose (m + d) d : ℝ))
        Filter.atTop (nhds 1) := by
    have hch := ProjectiveToricVolume.tendsto_choose_div_pow d 1
    simp only [mul_one, Nat.cast_one, one_pow] at hch
    have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hmul := hch.const_mul (d.factorial : ℝ)
    rw [mul_div_cancel₀ 1 hfac_ne] at hmul
    exact hmul.congr fun m ↦ by ring
  have hcov :
      Filter.Tendsto (rescaledH0Seq d (projectiveSectionLattice d c).covolumeEulerCharSeq)
        Filter.atTop
        (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1)
          (projectiveHyperplaneClass (d + 1) c))) := by
    rw [hvol_eq]
    have hlim := (hrk_lim.const_mul (d + 1 : ℝ)).mul_const c
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with m hm
    rw [rescaledH0Seq_apply, SectionLattice.covolumeEulerCharSeq_apply, projectiveSectionLattice,
      BlichfeldtSmallSection.covolumeEulerChar_bScale, Real.log_exp]
    have hv := FiltrationPigeonhole.volScale_mul_pow_d d hm ((Nat.choose (m + d) d : ℝ) * c)
    linarith [show -(Nat.choose (m + d) d : ℝ) * -(c * (m : ℝ)) =
        (m : ℝ) * ((Nat.choose (m + d) d : ℝ) * c) by ring,
      show (d + 1 : ℝ) * (((d.factorial : ℝ) / (m : ℝ) ^ d) * ((Nat.choose (m + d) d : ℝ) * c)) =
        (d + 1 : ℝ) * (((d.factorial : ℝ) / (m : ℝ) ^ d) * (Nat.choose (m + d) d : ℝ)) * c by ring]
  obtain ⟨U, hU_le, hU_lim⟩ := tendsto_packing_upper_bound_of_firstMinima d
    (projectiveSectionLattice d c).basis
    (fun m ↦ Real.exp_pos (-(c * (m : ℝ))))
    (fun m ↦ min_norm_bScale_pos (Nat.choose (m + d) d) (Real.exp_pos _))
    hrk_lim (tendsto_log_two_exp_add_one_div hc)
  rw [← hvol_eq] at hU_lim
  exact tendsto_effectiveH0_eq_arithVol
    (projectiveSectionLattice d c) (projectiveHyperplaneClass (d + 1) c)
    (BernsteinMarkov.hasBernsteinMarkovProperty_fubiniStudyPn d)
    hcov (Eventually.of_forall hU_le) hU_lim

/-- Exact volume evaluation `arithSectionVol d (projectiveSectionLattice d c).effectiveH0Seq =
(d + 1) * c` for `0 ≤ c` in every dimension `d : ℕ`. -/
theorem arithSectionVol_projectiveSectionLattice (d : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    arithSectionVol d (projectiveSectionLattice d c).effectiveH0Seq = (d + 1 : ℝ) * c := by
  rw [arithSectionVol_eq_of_tendsto d (tendsto_projectiveSectionLattice_effectiveH0 d hc),
    arithVol_projectiveHyperplaneClass (Nat.le_add_left 1 d) 0 c]
  push_cast
  ring

/-- Concrete lattice producer 4 for `IsArithBig`: `projectiveSectionLattice d c` is arithmetically
big in every dimension `d : ℕ` whenever `c > 0`. -/
theorem isArithBig_projectiveSectionLattice (d : ℕ) {c : ℝ} (hc : 0 < c) :
    IsArithBig d (projectiveSectionLattice d c).effectiveH0Seq := by
  rw [isArithBig_iff,
    arithSectionVolEReal_eq_of_tendsto d (tendsto_projectiveSectionLattice_effectiveH0 d hc.le),
    arithVol_projectiveHyperplaneClass (Nat.le_add_left 1 d) 0 c, EReal.coe_pos]
  positivity

/-- **Sharpness of Subexponential Bernstein–Markov Distortion**: replacing subexponential
distortion by `BernsteinMarkov.expSupDistortion c` (`0 < c`) shifts `arithSectionVol d` strictly by
`((d + 1).factorial : ℝ) * c > 0`. -/
theorem sharp_expDistortion_volume_shift (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ¬ BernsteinMarkov.HasBernsteinMarkovProperty (BernsteinMarkov.expSupDistortion c) ∧
      arithSectionVol d
          (fun m ↦ ((m : ℝ) + 1) ^ d * Real.log (BernsteinMarkov.expSupDistortion c m)) =
        ((d + 1).factorial : ℝ) * c ∧
      arithSectionVol d
          (fun m ↦ ((m : ℝ) + 1) ^ d * Real.log (BernsteinMarkov.expSupDistortion c m)) ≠ 0 := by
  have hnot := BernsteinMarkov.not_hasBernsteinMarkovProperty_expSupDistortion c hc
  have hlim := (BernsteinMarkov.tendsto_rescaled_log_expSupDistortion c d).const_mul
    ((d + 1).factorial : ℝ)
  have htend : Filter.Tendsto
      (rescaledH0Seq d
        (fun m ↦ ((m : ℝ) + 1) ^ d * Real.log (BernsteinMarkov.expSupDistortion c m)))
      Filter.atTop (nhds (((d + 1).factorial : ℝ) * c)) := by
    refine hlim.congr fun m ↦ ?_
    rw [rescaledH0Seq_eq_div]
    ring
  have hvol := arithSectionVol_eq_of_tendsto d htend
  have hpos : 0 < ((d + 1).factorial : ℝ) * c :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos (d + 1))) hc
  exact ⟨hnot, hvol, hvol ▸ hpos.ne'⟩

end ConcreteLatticesAndSharpness

end AlgebraicGeometry.Arakelov.GradedSectionLattice
