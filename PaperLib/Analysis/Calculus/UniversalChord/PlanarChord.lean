module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import PaperLib.Topology.FixedPoint.AcuteAngleZero
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Chord Theorems, Totik's Two-Integral Theorem, and Circle Arc Integrals

This module develops real chord sets `PaperLib.Function.chordSet` for periodic continuous
functions, a planar periodic-shift curve lemma via the two-dimensional Poincaré–Miranda theorem
`exists_zero_poincare_miranda_unitCube`, Totik's two-integral theorem on `[0, 1]`, circle arc
integral theorems on `AddCircle (1 : ℝ)` and `AddCircle p` (`0 < p`), the directed planar
horizontal chord theorem for curves `γ : ℝ → ℝ × ℝ` on `[0, 1]`, and the unit-fraction
two-integral theorem together with its sharp non-integer counterexample.

## Main definitions

- `PaperLib.Function.chordSet`: the chord set `{t : ℝ | ∃ x : ℝ, F (x + t) = F x}` of a real
  function `F : ℝ → ℝ`.
- `PaperLib.Function.addCircleArc`: the closed circular arc of length `s` starting at `a` on
  `AddCircle p`.

## Main results

- `PaperLib.Function.chordSet_def`, `PaperLib.Function.mem_chordSet_iff`,
  `PaperLib.Function.Periodic.exists_add_eq`, `PaperLib.Function.Periodic.chordSet_eq_univ`.
- `PaperLib.Function.exists_sub_eq_of_continuous_add_one`: planar periodic-shift curve lemma.
- `PaperLib.Function.exists_subinterval_integral_eq_or_one_sub`:
  Totik's two-integral theorem on `[0, 1]`.
- `PaperLib.Function.addCircleArc_def`, `PaperLib.Function.isCompact_addCircleArc`,
  `PaperLib.Function.isClosed_addCircleArc`, `PaperLib.Function.isConnected_addCircleArc`,
  `PaperLib.Function.volume_addCircleArc`, `PaperLib.Function.exists_addCircleArc_integral_eq`,
  `PaperLib.Function.exists_addCircleArc_integral_eq_ratio`.
- `PaperLib.Function.exists_planar_chord_eq_div_nat`: directed planar horizontal chord theorem.
- `PaperLib.Function.exists_subinterval_integral_eq_inv_nat`,
  `PaperLib.Function.exists_continuous_not_exists_subinterval_integral_eq_inv`:
  unit-fraction two-integral theorem and non-integer counterexample.

## References

- W. Kulpa, *The Poincaré-Miranda Theorem*, American Mathematical Monthly, 1997,
  DOI: 10.1080/00029890.1997.11990676.
- Alessandro Fonda and Paolo Gidoni, *Generalizing the Poincaré-Miranda theorem: the avoiding
  cones condition*, Annali di Matematica Pura ed Applicata, 2015,
  DOI: 10.1007/s10231-015-0519-6.
- Heinz Hopf, *Über die Drehung der Tangenten und Sehnen ebener Kurven*,
  Springer Collected Works in Mathematics, 2001, DOI: 10.1007/978-3-642-40036-0_27.
- R. P. Boas and Harold P. Boas, *A Primer of Real Functions*, American Mathematical Society,
  1996, DOI: 10.5948/upo9781614440130.
- P. K. Sahoo and T. Riedel, *Mean Value Theorems and Functional Equations*, World Scientific,
  1998, DOI: 10.1142/3857.
-/

public section

open MeasureTheory

namespace PaperLib.Function

section ChordSet

/-- The chord set $\{t \in \mathbb{R} : \exists x \in \mathbb{R},\ F(x + t) = F(x)\}$ of a real
function $F : \mathbb{R} \to \mathbb{R}$. -/
def chordSet (F : ℝ → ℝ) : Set ℝ :=
  {t : ℝ | ∃ x : ℝ, F (x + t) = F x}

/-- Unfolding identity for `PaperLib.Function.chordSet`. -/
lemma chordSet_def (F : ℝ → ℝ) :
    chordSet F = {t : ℝ | ∃ x : ℝ, F (x + t) = F x} := by
  unfold chordSet; rfl

/-- Membership characterization for `PaperLib.Function.chordSet`. -/
lemma mem_chordSet_iff {F : ℝ → ℝ} {t : ℝ} :
    t ∈ chordSet F ↔ ∃ x : ℝ, F (x + t) = F x := by
  unfold chordSet; rfl

/-- A continuous $T$-periodic function ($T > 0$) attains a global minimum and a global maximum on
$[0, T]$. -/
private lemma exists_global_min_max_of_periodic {F : ℝ → ℝ} {T : ℝ} (hF : Continuous F)
    (hper : _root_.Function.Periodic F T) (hT : 0 < T) :
    ∃ a ∈ Set.Icc (0 : ℝ) T, ∃ b ∈ Set.Icc (0 : ℝ) T,
      (∀ y : ℝ, F a ≤ F y) ∧ (∀ y : ℝ, F y ≤ F b) := by
  have hne : (Set.Icc (0 : ℝ) T).Nonempty := Set.nonempty_Icc.mpr hT.le
  obtain ⟨a, ha_mem, ha_min⟩ := isCompact_Icc.exists_isMinOn hne hF.continuousOn
  obtain ⟨b, hb_mem, hb_max⟩ := isCompact_Icc.exists_isMaxOn hne hF.continuousOn
  refine ⟨a, ha_mem, b, hb_mem, fun y ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, hz_mem, hz_eq⟩ := hper.exists_mem_Ico₀ hT y
    rw [hz_eq]
    exact ha_min ⟨hz_mem.1, hz_mem.2.le⟩
  · obtain ⟨z, hz_mem, hz_eq⟩ := hper.exists_mem_Ico₀ hT y
    rw [hz_eq]
    exact hb_max ⟨hz_mem.1, hz_mem.2.le⟩

/-- Every continuous $T$-periodic function $F : \mathbb{R} \to \mathbb{R}$ ($T > 0$) realizes every
real horizontal chord shift $t \in \mathbb{R}$, i.e., there exists $x \in \mathbb{R}$ with
$F(x + t) = F(x)$. -/
theorem Periodic.exists_add_eq {F : ℝ → ℝ} {T : ℝ} (hF : Continuous F)
    (hper : _root_.Function.Periodic F T) (hT : 0 < T) (t : ℝ) : ∃ x : ℝ, F (x + t) = F x := by
  obtain ⟨a, -, b, -, hmin, hmax⟩ := exists_global_min_max_of_periodic hF hper hT
  let g : ℝ → ℝ := fun x ↦ F (x + t) - F x
  have hg_cont : Continuous g := (hF.comp (continuous_id.add continuous_const)).sub hF
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (g b) (g a) :=
    Set.mem_uIcc.mpr (Or.inl ⟨sub_nonpos.mpr (hmax (b + t)), sub_nonneg.mpr (hmin (a + t))⟩)
  obtain ⟨x, -, hgx⟩ := intermediate_value_uIcc hg_cont.continuousOn h0_mem
  exact ⟨x, sub_eq_zero.mp hgx⟩

/-- Every continuous $T$-periodic function $F : \mathbb{R} \to \mathbb{R}$ ($T > 0$) has full chord
set $\mathbb{R}$. -/
theorem Periodic.chordSet_eq_univ {F : ℝ → ℝ} {T : ℝ} (hF : Continuous F)
    (hper : _root_.Function.Periodic F T) (hT : 0 < T) : chordSet F = Set.univ := by
  ext t
  simp only [mem_chordSet_iff, Set.mem_univ, iff_true]
  exact Periodic.exists_add_eq hF hper hT t

end ChordSet

section PeriodicShiftAndTotik

/-- **Planar Periodic-Shift Curve Lemma**: if $F, G : \mathbb{R} \to \mathbb{R}$ are continuous
functions satisfying $F(t + 1) = F(t) + 1$ and $G(t + 1) = G(t) + 1$ for all $t \in \mathbb{R}$,
then for every $r \in [0, 1]$ there exist $x, s \in [0, 1]$ such that
$F(x + s) - F(x) = r$ and $G(x + s) - G(x) = r$. -/
theorem exists_sub_eq_of_continuous_add_one {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hF1 : ∀ t, F (t + 1) = F t + 1) (hG1 : ∀ t, G (t + 1) = G t + 1) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc (0 : ℝ) 1,
      F (x + s) - F x = r ∧ G (x + s) - G x = r := by
  let H : ℝ → ℝ := fun t ↦ F t - G t
  have hH_cont : Continuous H := hF.sub hG
  have hH_per : _root_.Function.Periodic H 1 := fun t ↦ by simp only [H, hF1, hG1]; ring
  obtain ⟨a, ha_mem, b, hb_mem, hH_min, hH_max⟩ :=
    exists_global_min_max_of_periodic hH_cont hH_per zero_lt_one
  let xMap : ℝ → ℝ := fun u ↦ ((1 - u) / 2) * a + ((1 + u) / 2) * b
  let sMap : ℝ → ℝ := fun v ↦ (v + 1) / 2
  let Ψ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y i ↦
    if i = 0 then H (xMap (y 0)) - H (xMap (y 0) + sMap (y 1))
    else F (xMap (y 0) + sMap (y 1)) - F (xMap (y 0)) - r
  have hx_cont : Continuous (fun y : Fin 2 → ℝ ↦ xMap (y 0)) := by
    dsimp only [xMap]; fun_prop
  have hs_cont : Continuous (fun y : Fin 2 → ℝ ↦ sMap (y 1)) := by
    dsimp only [sMap]; fun_prop
  have hΨ_cont : Continuous Ψ := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i = 0
    · simp only [Ψ, hi, ↓reduceIte]
      exact (hH_cont.comp hx_cont).sub (hH_cont.comp (hx_cont.add hs_cont))
    · simp only [Ψ, hi, ↓reduceIte]
      exact ((hF.comp (hx_cont.add hs_cont)).sub (hF.comp hx_cont)).sub continuous_const
  have hlo : ∀ y ∈ unitCube 2, ∀ i : Fin 2, y i = -1 → Ψ y i ≤ 0 := by
    intro y _ i hyi
    by_cases hi : i = 0
    · subst hi
      simp only [Ψ, ↓reduceIte, xMap, hyi]
      have hx : ((1 - (-1 : ℝ)) / 2) * a + ((1 + (-1 : ℝ)) / 2) * b = a := by ring
      rw [hx]
      linarith [hH_min (a + sMap (y 1))]
    · have hi1 : i = 1 := by omega
      subst hi1
      simp only [Ψ, Fin.isValue, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, sMap, hyi]
      have hs : ((-1 : ℝ) + 1) / 2 = 0 := by ring
      rw [hs, add_zero, sub_self, zero_sub]
      linarith [hr.1]
  have hhi : ∀ y ∈ unitCube 2, ∀ i : Fin 2, y i = 1 → 0 ≤ Ψ y i := by
    intro y _ i hyi
    by_cases hi : i = 0
    · subst hi
      simp only [Ψ, ↓reduceIte, xMap, hyi]
      have hx : ((1 - (1 : ℝ)) / 2) * a + ((1 + (1 : ℝ)) / 2) * b = b := by ring
      rw [hx]
      linarith [hH_max (b + sMap (y 1))]
    · have hi1 : i = 1 := by omega
      subst hi1
      simp only [Ψ, Fin.isValue, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, sMap, hyi]
      have hs : ((1 : ℝ) + 1) / 2 = 1 := by ring
      rw [hs, hF1]
      linarith [hr.2]
  obtain ⟨yStar, hyStar, hΨ0⟩ :=
    exists_zero_poincare_miranda_unitCube hΨ_cont.continuousOn hlo hhi
  have hy0 := (mem_unitCube.mp hyStar) 0
  have hy1 := (mem_unitCube.mp hyStar) 1
  have h0 : Ψ yStar 0 = 0 := congrFun hΨ0 0
  have h1 : Ψ yStar 1 = 0 := congrFun hΨ0 1
  simp only [Ψ, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff, Nat.succ_ne_self] at h0 h1
  set x : ℝ := xMap (yStar 0)
  set s : ℝ := sMap (yStar 1)
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := by
    have hα : 0 ≤ (1 - yStar 0) / 2 := by linarith [hy0.2]
    have hβ : 0 ≤ (1 + yStar 0) / 2 := by linarith [hy0.1]
    have hsum : (1 - yStar 0) / 2 + (1 + yStar 0) / 2 = 1 := by ring
    exact ⟨by dsimp only [x, xMap]; nlinarith [ha_mem.1, hb_mem.1, hα, hβ, hsum],
      by dsimp only [x, xMap]; nlinarith [ha_mem.2, hb_mem.2, hα, hβ, hsum]⟩
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [s, sMap]
    constructor <;> linarith [hy1.1, hy1.2]
  have hF_eq : F (x + s) - F x = r := sub_eq_zero.mp h1
  have hG_eq : G (x + s) - G x = r := by
    simp only [H] at h0
    linarith
  exact ⟨x, hx_mem, s, hs_mem, hF_eq, hG_eq⟩

/-- Periodic extension of a function $f : \mathbb{R} \to \mathbb{R}$ from $[0, 1)$ to $\mathbb{R}$
via $t \mapsto f(\mathrm{fract}(t))$. -/
private noncomputable def fractExtend (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f (Int.fract t)

private lemma periodic_fractExtend (f : ℝ → ℝ) : _root_.Function.Periodic (fractExtend f) 1 := by
  intro t
  simp only [fractExtend, Int.fract_add_one]

private lemma intervalIntegrable_fractExtend {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    ∀ a b : ℝ, IntervalIntegrable (fractExtend f) volume a b := by
  have h01 : IntervalIntegrable (fractExtend f) volume 0 1 := by
    refine hf.congr_ae ?_
    have hne1 : ∀ᵐ t : ℝ ∂volume.restrict (Set.uIoc 0 1), t ≠ 1 :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [ae_restrict_mem measurableSet_uIoc, hne1] with t ht ht1
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
    simp only [fractExtend, Int.fract_eq_self.mpr ⟨ht.1.le, ht_lt⟩]
  exact (periodic_fractExtend f).intervalIntegrable₀ one_ne_zero h01

private lemma intervalIntegral_fractExtend_eq_of_Icc {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ t in a..b, fractExtend f t) = ∫ t in a..b, f t := by
  refine intervalIntegral.integral_congr_ae ?_
  have h1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
    rw [ae_iff]
    simp
  filter_upwards [h1] with t ht1 ht
  rw [Set.uIoc_of_le hab] at ht
  have ht_lt : t < 1 := lt_of_le_of_ne (ht.2.trans hb) ht1
  simp only [fractExtend, Int.fract_eq_self.mpr ⟨ha.trans ht.1.le, ht_lt⟩]

private lemma sub_primitive_fractExtend_eq {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ u in (0 : ℝ)..b, fractExtend f u) - (∫ u in (0 : ℝ)..a, fractExtend f u) =
      ∫ t in a..b, f t := by
  have hf_int := intervalIntegrable_fractExtend hf
  rw [← intervalIntegral_fractExtend_eq_of_Icc ha hab hb]
  linarith [intervalIntegral.integral_add_adjacent_intervals (hf_int 0 a) (hf_int a b)]

/-- **Totik's Two-Integral Theorem on $[0, 1]$**: for any two interval-integrable functions
$f, g : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$ with $\int_0^1 f = \int_0^1 g = 1$ and any
$r \in [0, 1]$, there exists a subinterval $[a, b] \subseteq [0, 1]$ on which both integrals equal
$r$ or both integrals equal $1 - r$. -/
theorem exists_subinterval_integral_eq_or_one_sub {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hf1 : (∫ t in (0 : ℝ)..1, f t) = 1) (hg1 : (∫ t in (0 : ℝ)..1, g t) = 1)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      (((∫ t in a..b, f t) = r ∧ (∫ t in a..b, g t) = r) ∨
        ((∫ t in a..b, f t) = 1 - r ∧ (∫ t in a..b, g t) = 1 - r)) := by
  have hf_int := intervalIntegrable_fractExtend hf
  have hg_int := intervalIntegrable_fractExtend hg
  let F : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, fractExtend f u
  let G : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, fractExtend g u
  have hF_cont : Continuous F := intervalIntegral.continuous_primitive hf_int 0
  have hG_cont : Continuous G := intervalIntegral.continuous_primitive hg_int 0
  have hF1 : ∀ t : ℝ, F (t + 1) = F t + 1 := fun t ↦ by
    dsimp only [F]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int 0 t) (hf_int t (t + 1)),
      (periodic_fractExtend f).intervalIntegral_add_eq t 0, zero_add,
      intervalIntegral_fractExtend_eq_of_Icc le_rfl zero_le_one le_rfl, hf1]
  have hG1 : ∀ t : ℝ, G (t + 1) = G t + 1 := fun t ↦ by
    dsimp only [G]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int 0 t) (hg_int t (t + 1)),
      (periodic_fractExtend g).intervalIntegral_add_eq t 0, zero_add,
      intervalIntegral_fractExtend_eq_of_Icc le_rfl zero_le_one le_rfl, hg1]
  obtain ⟨x, hx, s, hs, hFx, hGx⟩ :=
    exists_sub_eq_of_continuous_add_one hF_cont hG_cont hF1 hG1 hr
  by_cases hxs : x + s ≤ 1
  · refine ⟨x, x + s, hx.1, by linarith [hs.1], hxs, Or.inl ⟨?_, ?_⟩⟩
    · rw [← sub_primitive_fractExtend_eq hf hx.1 (by linarith [hs.1]) hxs]; exact hFx
    · rw [← sub_primitive_fractExtend_eq hg hx.1 (by linarith [hs.1]) hxs]; exact hGx
  · push Not at hxs
    have ha0 : 0 ≤ x + s - 1 := by linarith
    have hab : x + s - 1 ≤ x := by linarith [hs.2]
    refine ⟨x + s - 1, x, ha0, hab, hx.2, Or.inr ⟨?_, ?_⟩⟩
    · rw [← sub_primitive_fractExtend_eq hf ha0 hab hx.2]
      have hstep := hF1 (x + s - 1); rw [sub_add_cancel] at hstep; linarith
    · rw [← sub_primitive_fractExtend_eq hg ha0 hab hx.2]
      have hstep := hG1 (x + s - 1); rw [sub_add_cancel] at hstep; linarith

end PeriodicShiftAndTotik

section CircleArc

/-- The closed circular arc of length $s$ starting at $a$ on the additive circle `AddCircle p`,
defined as the image of $[a, a + s]$ under the quotient projection $\mathbb{R} \to
\mathrm{AddCircle}(p)$. -/
def addCircleArc (p a s : ℝ) : Set (AddCircle p) :=
  ((↑) : ℝ → AddCircle p) '' Set.Icc a (a + s)

/-- Unfolding identity for `PaperLib.Function.addCircleArc`. -/
lemma addCircleArc_def (p a s : ℝ) :
    addCircleArc p a s = ((↑) : ℝ → AddCircle p) '' Set.Icc a (a + s) := by
  unfold addCircleArc; rfl

/-- Every circular arc `PaperLib.Function.addCircleArc p a s` is compact. -/
theorem isCompact_addCircleArc (p a s : ℝ) : IsCompact (addCircleArc p a s) :=
  isCompact_Icc.image (AddCircle.continuous_mk' p)

/-- Every circular arc `PaperLib.Function.addCircleArc p a s` is closed in `AddCircle p`. -/
theorem isClosed_addCircleArc (p a s : ℝ) :
    IsClosed (addCircleArc p a s) :=
  (isCompact_addCircleArc p a s).isClosed

/-- For $s \ge 0$, every circular arc `PaperLib.Function.addCircleArc p a s` is connected. -/
theorem isConnected_addCircleArc {p a s : ℝ} (hs : 0 ≤ s) :
    IsConnected (addCircleArc p a s) :=
  (isConnected_Icc (by linarith : a ≤ a + s)).image _ (AddCircle.continuous_mk' p).continuousOn

private lemma preimage_addCircleArc_inter_Ioc {p : ℝ} [hp : Fact (0 < p)] (a : ℝ) {s : ℝ}
    (hs0 : 0 ≤ s) (hsp : s ≤ p) :
    (((↑) : ℝ → AddCircle p) ⁻¹' addCircleArc p a s) ∩ Set.Ioc a (a + p) =
      Set.Ioc a (a + s) ∪ {a + p} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, addCircleArc_def, Set.mem_image, Set.mem_Icc,
    Set.mem_Ioc, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨y, ⟨hay, hyas⟩, hyx⟩, hax, hxap⟩
    by_cases hxs : x ≤ a + s
    · exact Or.inl ⟨hax, hxs⟩
    · push Not at hxs
      have hx_mem : x ∈ Set.Ioc a (a + p) := ⟨hax, hxap⟩
      by_cases hy_eq : y = a
      · rw [hy_eq] at hyx
        have hxa : (x : AddCircle p) = ((a + p : ℝ) : AddCircle p) := by
          rw [← hyx, AddCircle.coe_add_period p a]
        have hap_mem : a + p ∈ Set.Ioc a (a + p) := ⟨by linarith [hp.out], le_rfl⟩
        exact Or.inr ((AddCircle.coe_eq_coe_iff_of_mem_Ioc hx_mem hap_mem).mp hxa)
      · have hy_mem : y ∈ Set.Ioc a (a + p) :=
          ⟨lt_of_le_of_ne hay (Ne.symm hy_eq), hyas.trans (by linarith)⟩
        have hyx_eq : y = x := (AddCircle.coe_eq_coe_iff_of_mem_Ioc hy_mem hx_mem).mp hyx
        linarith
  · rintro (⟨hax, hxs⟩ | rfl)
    · exact ⟨⟨x, ⟨hax.le, hxs⟩, rfl⟩, hax, hxs.trans (by linarith)⟩
    · exact ⟨⟨a, ⟨le_rfl, by linarith⟩, (AddCircle.coe_add_period p a).symm⟩,
        by linarith [hp.out], le_rfl⟩

private lemma preimage_addCircleArc_inter_Ioc_ae_eq {p : ℝ} [hp : Fact (0 < p)] (a : ℝ) {s : ℝ}
    (hs0 : 0 ≤ s) (hsp : s ≤ p) :
    (((↑) : ℝ → AddCircle p) ⁻¹' addCircleArc p a s ∩ Set.Ioc a (a + p) : Set ℝ)
      =ᵐ[volume] Set.Ioc a (a + s) := by
  rw [preimage_addCircleArc_inter_Ioc a hs0 hsp]
  exact MeasureTheory.union_ae_eq_left_of_ae_eq_empty
    (MeasureTheory.ae_eq_empty.mpr (measure_singleton (a + p)))

/-- On `AddCircle p` ($p > 0$), for $0 \le s \le p$, the Haar measure of the circular arc
`PaperLib.Function.addCircleArc p a s` equals `ENNReal.ofReal s`. -/
theorem volume_addCircleArc {p : ℝ} [hp : Fact (0 < p)] (a : ℝ) {s : ℝ}
    (hs0 : 0 ≤ s) (hsp : s ≤ p) :
    volume (addCircleArc p a s) = ENNReal.ofReal s := by
  have hmeas : MeasurableSet (addCircleArc p a s) := (isClosed_addCircleArc p a s).measurableSet
  rw [AddCircle.add_projection_respects_measure p a hmeas]
  have hpre : (QuotientAddGroup.mk ⁻¹' addCircleArc p a s ∩ Set.Ioc a (a + p) : Set ℝ)
      =ᵐ[volume] Set.Ioc a (a + s) :=
    preimage_addCircleArc_inter_Ioc_ae_eq a hs0 hsp
  rw [measure_congr hpre, Real.volume_Ioc, add_sub_cancel_left]

private lemma setIntegral_addCircleArc_eq_intervalIntegral {p : ℝ} [hp : Fact (0 < p)]
    {f : AddCircle p → ℝ} (hf : Integrable f volume) (a : ℝ) {s : ℝ}
    (hs0 : 0 ≤ s) (hsp : s ≤ p) :
    (∫ θ in addCircleArc p a s, f θ) = ∫ t in a..a + s, f (t : AddCircle p) := by
  have hmeas : MeasurableSet (addCircleArc p a s) := (isClosed_addCircleArc p a s).measurableSet
  have hmp := AddCircle.measurePreserving_mk p a
  have hf_aesm : AEStronglyMeasurable f (Measure.map ((↑) : ℝ → AddCircle p)
      (volume.restrict (Set.Ioc a (a + p)))) := by
    rw [hmp.map_eq]
    exact hf.aestronglyMeasurable
  have hset := MeasureTheory.setIntegral_map hmeas hf_aesm (AddCircle.measurable_mk').aemeasurable
  rw [hmp.map_eq] at hset
  rw [hset, Measure.restrict_restrict (AddCircle.measurable_mk' hmeas)]
  have hpre := preimage_addCircleArc_inter_Ioc_ae_eq a hs0 hsp
  rw [MeasureTheory.setIntegral_congr_set hpre,
    intervalIntegral.integral_of_le (by linarith : a ≤ a + s)]

private lemma intervalIntegrable_coe_addCircle {p : ℝ} [hp : Fact (0 < p)]
    {f : AddCircle p → ℝ} (hf : Integrable f volume) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ f (t : AddCircle p)) volume a b := by
  have hper : _root_.Function.Periodic (fun t : ℝ ↦ f (t : AddCircle p)) p := fun t ↦ by
    simp only [AddCircle.coe_add_period]
  have h0p : IntervalIntegrable (fun t : ℝ ↦ f (t : AddCircle p)) volume 0 p := by
    have hmp := AddCircle.measurePreserving_mk p 0
    have hint_on : IntegrableOn (fun t : ℝ ↦ f (t : AddCircle p)) (Set.Ioc 0 (0 + p)) volume :=
      hmp.integrable_comp_of_integrable hf
    rw [zero_add] at hint_on
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.out.le).mpr hint_on
  exact hper.intervalIntegrable₀ hp.out.ne' h0p a b

/-- **Circle Two-Integral Theorem on `AddCircle (1 : ℝ)`**: for any two integrable functions
$f, g : \mathrm{AddCircle}(1) \to \mathbb{R}$ with $\int f = \int g = 1$ and any $r \in [0, 1]$,
there exist $a, s \in \mathbb{R}$ with $0 \le s \le 1$ such that the integrals of $f$ and $g$ over
the closed arc `PaperLib.Function.addCircleArc 1 a s` both equal $r$. -/
theorem exists_addCircleArc_integral_eq {f g : AddCircle (1 : ℝ) → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hf1 : (∫ θ, f θ) = 1) (hg1 : (∫ θ, g θ) = 1) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      (∫ θ in addCircleArc 1 a s, f θ) = r ∧ (∫ θ in addCircleArc 1 a s, g θ) = r := by
  have hf_int := intervalIntegrable_coe_addCircle hf
  have hg_int := intervalIntegrable_coe_addCircle hg
  let F : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, f (u : AddCircle (1 : ℝ))
  let G : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, g (u : AddCircle (1 : ℝ))
  have hF_cont : Continuous F := intervalIntegral.continuous_primitive hf_int 0
  have hG_cont : Continuous G := intervalIntegral.continuous_primitive hg_int 0
  have hF1 : ∀ t : ℝ, F (t + 1) = F t + 1 := fun t ↦ by
    dsimp only [F]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int 0 t) (hf_int t (t + 1)),
      AddCircle.intervalIntegral_preimage 1 t f, hf1]
  have hG1 : ∀ t : ℝ, G (t + 1) = G t + 1 := fun t ↦ by
    dsimp only [G]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int 0 t) (hg_int t (t + 1)),
      AddCircle.intervalIntegral_preimage 1 t g, hg1]
  obtain ⟨a, _, s, hs, hFa, hGa⟩ :=
    exists_sub_eq_of_continuous_add_one hF_cont hG_cont hF1 hG1 hr
  refine ⟨a, s, hs.1, hs.2, ?_, ?_⟩
  · rw [setIntegral_addCircleArc_eq_intervalIntegral hf a hs.1 hs.2]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hf_int 0 a) (hf_int a (a + s))
    dsimp only [F] at hFa
    linarith
  · rw [setIntegral_addCircleArc_eq_intervalIntegral hg a hs.1 hs.2]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hg_int 0 a) (hg_int a (a + s))
    dsimp only [G] at hGa
    linarith

/-- **Proportional Circle Arc Integral Theorem on `AddCircle p` ($p > 0$)**: for any integrable
function $f : \mathrm{AddCircle}(p) \to \mathbb{R}$ and any arc length $r \in [0, p]$, there exists
$a \in \mathbb{R}$ such that the integral of $f$ over `PaperLib.Function.addCircleArc p a r`
equals $(r / p) \int f$. -/
theorem exists_addCircleArc_integral_eq_ratio {p : ℝ} [hp : Fact (0 < p)]
    {f : AddCircle p → ℝ} (hf : Integrable f volume) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) p) :
    ∃ a : ℝ, (∫ θ in addCircleArc p a r, f θ) = (r / p) * (∫ θ, f θ) := by
  have hp_pos : 0 < p := hp.out
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hf_int := intervalIntegrable_coe_addCircle hf
  set I : ℝ := ∫ θ, f θ
  let F : ℝ → ℝ := fun t ↦ (∫ u in (0 : ℝ)..t, f (u : AddCircle p)) - (I / p) * t
  have hF_cont : Continuous F :=
    (intervalIntegral.continuous_primitive hf_int 0).sub (continuous_const.mul continuous_id)
  have hF_per : _root_.Function.Periodic F p := by
    intro t
    dsimp only [F]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int 0 t) (hf_int t (t + p)),
      AddCircle.intervalIntegral_preimage p t f]
    have hmul : (I / p) * (t + p) = (I / p) * t + I := by
      field_simp [hp_ne]
    rw [hmul]
    ring
  obtain ⟨a, ha⟩ := Periodic.exists_add_eq hF_cont hF_per hp_pos r
  refine ⟨a, ?_⟩
  rw [setIntegral_addCircleArc_eq_intervalIntegral hf a hr.1 hr.2]
  have hadj := intervalIntegral.integral_add_adjacent_intervals (hf_int 0 a) (hf_int a (a + r))
  have hmul : (I / p) * (a + r) - (I / p) * a = (r / p) * I := by
    field_simp [hp_ne]
    ring
  dsimp only [F] at ha
  linarith

end CircleArc

section PlanarChordAndUnitFraction

/-- Continuous periodic extension of a function $f$ on $[0, 1]$ with $f(0) = f(1)$ to $\mathbb{R}$
via $t \mapsto f(\mathrm{fract}(t))$. -/
private lemma continuous_fractExtend_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (h01 : f 0 = f 1) :
    Continuous (fun t : ℝ ↦ f (Int.fract t)) := by
  have hcoe_fract : ∀ t : ℝ,
      (t : AddCircle (1 : ℝ)) = ((Int.fract t : ℝ) : AddCircle (1 : ℝ)) := fun t ↦ by
    have hsub : t = Int.fract t + (⌊t⌋ : ℤ) • (1 : ℝ) := by
      simp only [zsmul_eq_mul, mul_one, Int.fract]
      ring
    conv_lhs => rw [hsub]
    rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, add_zero]
  have heq : (fun t : ℝ ↦ f (Int.fract t)) =
      fun t : ℝ ↦ AddCircle.liftIco (1 : ℝ) 0 f (t : AddCircle (1 : ℝ)) := by
    funext t
    have hmem : Int.fract t ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      rw [zero_add]
      exact ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    rw [hcoe_fract t, AddCircle.liftIco_coe_apply hmem]
  rw [heq]
  exact (AddCircle.liftIco_zero_continuous h01 hf).comp (AddCircle.continuous_mk' 1)

/-- One-step planar chord alternative for any curve $\gamma$ on $[0, 1]$ and $r \in [0, 1]$:
there exists a subinterval $[a, b] \subseteq [0, 1]$ whose chord $\gamma(b) - \gamma(a)$ equals
either $r (\gamma(1) - \gamma(0))$ or $(1 - r)(\gamma(1) - \gamma(0))$. -/
private lemma exists_planar_chord_eq_mul_or_one_sub {γ : ℝ → ℝ × ℝ}
    (hγ : ContinuousOn γ (Set.Icc (0 : ℝ) 1)) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      (((γ b).1 - (γ a).1 = r * ((γ 1).1 - (γ 0).1) ∧
          (γ b).2 - (γ a).2 = r * ((γ 1).2 - (γ 0).2)) ∨
        ((γ b).1 - (γ a).1 = (1 - r) * ((γ 1).1 - (γ 0).1) ∧
          (γ b).2 - (γ a).2 = (1 - r) * ((γ 1).2 - (γ 0).2))) := by
  let v1 : ℝ := (γ 1).1 - (γ 0).1
  let v2 : ℝ := (γ 1).2 - (γ 0).2
  by_cases hv : v1 = 0 ∧ v2 = 0
  · refine ⟨0, 0, le_rfl, le_rfl, zero_le_one, Or.inl ⟨?_, ?_⟩⟩
    · change (γ 0).1 - (γ 0).1 = r * v1; rw [hv.1, sub_self, mul_zero]
    · change (γ 0).2 - (γ 0).2 = r * v2; rw [hv.2, sub_self, mul_zero]
  · have hnorm_pos : 0 < v1 ^ 2 + v2 ^ 2 := by
      rcases not_and_or.mp hv with hv1 | hv2 <;> positivity
    let normSq : ℝ := v1 ^ 2 + v2 ^ 2
    let γ1 : ℝ → ℝ := fun t ↦ (γ t).1 - (γ 0).1
    let γ2 : ℝ → ℝ := fun t ↦ (γ t).2 - (γ 0).2
    have hγ1_cont : ContinuousOn γ1 (Set.Icc (0 : ℝ) 1) :=
      (continuous_fst.comp_continuousOn hγ).sub continuousOn_const
    have hγ2_cont : ContinuousOn γ2 (Set.Icc (0 : ℝ) 1) :=
      (continuous_snd.comp_continuousOn hγ).sub continuousOn_const
    let p : ℝ → ℝ := fun t ↦ (v1 * γ1 t + v2 * γ2 t) / normSq
    let q : ℝ → ℝ := fun t ↦ (v2 * γ1 t - v1 * γ2 t) / normSq
    have hp_cont : ContinuousOn p (Set.Icc (0 : ℝ) 1) :=
      ((continuousOn_const.mul hγ1_cont).add (continuousOn_const.mul hγ2_cont)).div_const _
    have hq_cont : ContinuousOn q (Set.Icc (0 : ℝ) 1) :=
      ((continuousOn_const.mul hγ1_cont).sub (continuousOn_const.mul hγ2_cont)).div_const _
    have hp0 : p 0 = 0 := by simp [p, γ1, γ2]
    have hp1 : p 1 = 1 := by
      simp only [p, γ1, γ2, normSq, v1, v2]
      have hsq : ((γ 1).1 - (γ 0).1) * ((γ 1).1 - (γ 0).1) +
          ((γ 1).2 - (γ 0).2) * ((γ 1).2 - (γ 0).2) =
          ((γ 1).1 - (γ 0).1) ^ 2 + ((γ 1).2 - (γ 0).2) ^ 2 := by ring
      rw [hsq, div_self hnorm_pos.ne']
    have hq0 : q 0 = 0 := by simp [q, γ1, γ2]
    have hq1 : q 1 = 0 := by
      simp only [q, γ1, γ2, v1, v2]
      have hzero : ((γ 1).2 - (γ 0).2) * ((γ 1).1 - (γ 0).1) -
          ((γ 1).1 - (γ 0).1) * ((γ 1).2 - (γ 0).2) = 0 := by ring
      rw [hzero, zero_div]
    let P : ℝ → ℝ := fun t ↦ p (Int.fract t) + (⌊t⌋ : ℝ)
    let Q : ℝ → ℝ := fun t ↦ q (Int.fract t)
    have hP_cont : Continuous P := by
      have hP_eq : P = fun t : ℝ ↦ (fun u ↦ p u - u) (Int.fract t) + t := by
        funext t; simp only [P, Int.fract]; ring
      rw [hP_eq]
      exact (continuous_fractExtend_of_continuousOn (hp_cont.sub continuousOn_id)
        (by simp [hp0, hp1])).add continuous_id
    have hQ_cont : Continuous Q :=
      continuous_fractExtend_of_continuousOn hq_cont (hq0.trans hq1.symm)
    have hP1 : ∀ t : ℝ, P (t + 1) = P t + 1 := fun t ↦ by
      simp only [P, Int.fract_add_one, Int.floor_add_one, Int.cast_add, Int.cast_one]; ring
    have hQ1 : ∀ t : ℝ, Q (t + 1) = Q t := fun t ↦ by simp only [Q, Int.fract_add_one]
    have hP_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, P t = p t := by
      intro t ht
      rcases ht.2.eq_or_lt with rfl | ht1
      · simp [P, hp0, hp1]
      · simp [P, Int.fract_eq_self.mpr ⟨ht.1, ht1⟩, Int.floor_eq_zero_iff.mpr ⟨ht.1, ht1⟩]
    have hQ_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, Q t = q t := by
      intro t ht
      rcases ht.2.eq_or_lt with rfl | ht1
      · simp [Q, hq0, hq1]
      · simp [Q, Int.fract_eq_self.mpr ⟨ht.1, ht1⟩]
    obtain ⟨x, hx, s, hs, hPx, hPQx⟩ := exists_sub_eq_of_continuous_add_one hP_cont
      (hP_cont.add hQ_cont) hP1 (fun t ↦ by simp only [Pi.add_apply, hP1, hQ1]; ring) hr
    have hQx : Q (x + s) - Q x = 0 := by simp only [Pi.add_apply] at hPQx; linarith
    have recover : ∀ a b c : ℝ, p b - p a = c → q b - q a = 0 →
        (γ b).1 - (γ a).1 = c * v1 ∧ (γ b).2 - (γ a).2 = c * v2 := by
      intro a b c hpb hqb
      have h1 : v1 * ((γ b).1 - (γ a).1) + v2 * ((γ b).2 - (γ a).2) = c * normSq := by
        have hsub : ((v1 * γ1 b + v2 * γ2 b) - (v1 * γ1 a + v2 * γ2 a)) / normSq = c := by
          rw [sub_div]; exact hpb
        have hmul := (div_eq_iff hnorm_pos.ne').mp hsub
        dsimp only [γ1, γ2] at hmul; linarith
      have h2 : v2 * ((γ b).1 - (γ a).1) - v1 * ((γ b).2 - (γ a).2) = 0 := by
        have hsub : ((v2 * γ1 b - v1 * γ2 b) - (v2 * γ1 a - v1 * γ2 a)) / normSq = 0 := by
          rw [sub_div]; exact hqb
        have hmul := (div_eq_iff hnorm_pos.ne').mp hsub
        dsimp only [γ1, γ2] at hmul; linarith
      constructor
      · apply mul_left_cancel₀ hnorm_pos.ne'
        calc
          normSq * ((γ b).1 - (γ a).1) =
              v1 * (v1 * ((γ b).1 - (γ a).1) + v2 * ((γ b).2 - (γ a).2)) +
                v2 * (v2 * ((γ b).1 - (γ a).1) - v1 * ((γ b).2 - (γ a).2)) := by
            dsimp only [normSq]; ring
          _ = v1 * (c * normSq) + v2 * 0 := by rw [h1, h2]
          _ = normSq * (c * v1) := by ring
      · apply mul_left_cancel₀ hnorm_pos.ne'
        calc
          normSq * ((γ b).2 - (γ a).2) =
              v2 * (v1 * ((γ b).1 - (γ a).1) + v2 * ((γ b).2 - (γ a).2)) -
                v1 * (v2 * ((γ b).1 - (γ a).1) - v1 * ((γ b).2 - (γ a).2)) := by
            dsimp only [normSq]; ring
          _ = v2 * (c * normSq) - v1 * 0 := by rw [h1, h2]
          _ = normSq * (c * v2) := by ring
    by_cases hxs : x + s ≤ 1
    · have hxs_mem : x + s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1, hs.1], hxs⟩
      refine ⟨x, x + s, hx.1, by linarith [hs.1], hxs, Or.inl ?_⟩
      exact recover x (x + s) r (by rw [← hP_Icc (x + s) hxs_mem, ← hP_Icc x hx]; exact hPx)
        (by rw [← hQ_Icc (x + s) hxs_mem, ← hQ_Icc x hx]; exact hQx)
    · push Not at hxs
      set a₀ : ℝ := x + s - 1
      have ha₀_mem : a₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2, hs.2]⟩
      have ha1 : a₀ + 1 = x + s := by dsimp only [a₀]; ring
      refine ⟨a₀, x, ha₀_mem.1, by linarith [hs.2], hx.2, Or.inr ?_⟩
      refine recover a₀ x (1 - r) ?_ ?_
      · rw [← hP_Icc x hx, ← hP_Icc a₀ ha₀_mem]
        have hstep := hP1 a₀; rw [ha1] at hstep; linarith
      · rw [← hQ_Icc x hx, ← hQ_Icc a₀ ha₀_mem]
        have hstep := hQ1 a₀; rw [ha1] at hstep; linarith

/-- **Directed Planar Horizontal Chord Theorem**: for any continuous planar curve
$\gamma : \mathbb{R} \to \mathbb{R} \times \mathbb{R}$ on $[0, 1]$ and any positive integer
$k > 0$, there exist $0 \le a \le b \le 1$ such that
$\gamma(b) - \gamma(a) = (\gamma(1) - \gamma(0)) / k$. -/
theorem exists_planar_chord_eq_div_nat {γ : ℝ → ℝ × ℝ} (hγ : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    {k : ℕ} (hk : 0 < k) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      (γ b).1 - (γ a).1 = ((γ 1).1 - (γ 0).1) / k ∧
      (γ b).2 - (γ a).2 = ((γ 1).2 - (γ 0).2) / k := by
  induction k using Nat.strong_induction_on generalizing γ with
  | ind k ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · exact ⟨0, 1, le_rfl, zero_le_one, le_rfl, by simp, by simp⟩
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hinv_mem : (1 / (k : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_one hk_pos]
        exact_mod_cast hk
      obtain ⟨a₀, b₀, ha₀, hab₀, hb₀, hcase | hcase⟩ :=
        exists_planar_chord_eq_mul_or_one_sub hγ hinv_mem
      · refine ⟨a₀, b₀, ha₀, hab₀, hb₀, ?_, ?_⟩
        · rw [hcase.1, one_div_mul_eq_div]
        · rw [hcase.2, one_div_mul_eq_div]
      · have hba_nonneg : 0 ≤ b₀ - a₀ := sub_nonneg.mpr hab₀
        let γ' : ℝ → ℝ × ℝ := fun t ↦ γ (a₀ + t * (b₀ - a₀))
        have hmaps : Set.MapsTo (fun t : ℝ ↦ a₀ + t * (b₀ - a₀))
            (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
          rintro t ⟨ht0, ht1⟩
          refine ⟨add_nonneg ha₀ (mul_nonneg ht0 hba_nonneg), ?_⟩
          calc
            a₀ + t * (b₀ - a₀) ≤ a₀ + 1 * (b₀ - a₀) :=
              add_le_add_right (mul_le_mul_of_nonneg_right ht1 hba_nonneg) a₀
            _ = b₀ := by ring
            _ ≤ 1 := hb₀
        have hγ'_cont : ContinuousOn γ' (Set.Icc (0 : ℝ) 1) :=
          hγ.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn hmaps
        obtain ⟨u, v, hu0, huv, hv1, hγ'1, hγ'2⟩ :=
          ih (k - 1) (Nat.sub_lt hk Nat.zero_lt_one) hγ'_cont (by omega)
        have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (Nat.succ_le_of_lt hk)
        have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) < k := by exact_mod_cast hk2
          linarith
        have hγ'0_eq : γ' 0 = γ a₀ := by simp [γ']
        have hγ'1_eq : γ' 1 = γ b₀ := by simp [γ']
        refine ⟨a₀ + u * (b₀ - a₀), a₀ + v * (b₀ - a₀),
          add_nonneg ha₀ (mul_nonneg hu0 hba_nonneg),
          add_le_add_right (mul_le_mul_of_nonneg_right huv hba_nonneg) a₀, ?_, ?_, ?_⟩
        · calc
            a₀ + v * (b₀ - a₀) ≤ a₀ + 1 * (b₀ - a₀) :=
              add_le_add_right (mul_le_mul_of_nonneg_right hv1 hba_nonneg) a₀
            _ = b₀ := by ring
            _ ≤ 1 := hb₀
        · change (γ' v).1 - (γ' u).1 = ((γ 1).1 - (γ 0).1) / (k : ℝ)
          rw [hγ'1, hγ'1_eq, hγ'0_eq, hcase.1, hk1_cast]
          field_simp [hk_ne, hk1_ne]
        · change (γ' v).2 - (γ' u).2 = ((γ 1).2 - (γ 0).2) / (k : ℝ)
          rw [hγ'2, hγ'1_eq, hγ'0_eq, hcase.2, hk1_cast]
          field_simp [hk_ne, hk1_ne]

/-- **Unit-Fraction Two-Integral Theorem**: for any two interval-integrable functions
$f, g : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$ with $\int_0^1 f = \int_0^1 g = 1$ and any positive
integer $k > 0$, there exists a subinterval $[a, b] \subseteq [0, 1]$ on which both integrals equal
$1 / k$. -/
theorem exists_subinterval_integral_eq_inv_nat {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hf1 : (∫ t in (0 : ℝ)..1, f t) = 1) (hg1 : (∫ t in (0 : ℝ)..1, g t) = 1)
    {k : ℕ} (hk : 0 < k) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      (∫ t in a..b, f t) = 1 / (k : ℝ) ∧ (∫ t in a..b, g t) = 1 / (k : ℝ) := by
  let F : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, fractExtend f u
  let G : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, fractExtend g u
  have hγ_cont : ContinuousOn (fun t ↦ (F t, G t)) (Set.Icc (0 : ℝ) 1) :=
    ((intervalIntegral.continuous_primitive (intervalIntegrable_fractExtend hf) 0).prodMk
      (intervalIntegral.continuous_primitive (intervalIntegrable_fractExtend hg) 0)).continuousOn
  obtain ⟨a, b, ha0, hab, hb1, h1, h2⟩ := exists_planar_chord_eq_div_nat hγ_cont hk
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  have hF1 : F 1 = 1 := by
    dsimp only [F]; rw [intervalIntegral_fractExtend_eq_of_Icc le_rfl zero_le_one le_rfl, hf1]
  have hG1 : G 1 = 1 := by
    dsimp only [G]; rw [intervalIntegral_fractExtend_eq_of_Icc le_rfl zero_le_one le_rfl, hg1]
  refine ⟨a, b, ha0, hab, hb1, ?_, ?_⟩
  · rw [← sub_primitive_fractExtend_eq hf ha0 hab hb1]
    simpa only [F, hF1, hF0, sub_zero] using h1
  · rw [← sub_primitive_fractExtend_eq hg ha0 hab hb1]
    simpa only [G, hG1, hG0, sub_zero] using h2

/-- **Non-Integer Counterexample for the Two-Integral Theorem**: for every $c \in \mathbb{R}$ with
$c \ne 0$ and $c \ne k$ for all positive integers $k > 0$, there exist continuous functions
$f, g : \mathbb{R} \to \mathbb{R}$ with $\int_0^1 f = \int_0^1 g = 1$ such that no subinterval
$[a, b] \subseteq [0, 1]$ satisfies $\int_a^b f = \int_a^b g = 1 / c$. -/
theorem exists_continuous_not_exists_subinterval_integral_eq_inv {c : ℝ} (hc0 : c ≠ 0)
    (hc : ∀ k : ℕ, 0 < k → c ≠ k) :
    ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧
      (∫ t in (0 : ℝ)..1, f t) = 1 ∧ (∫ t in (0 : ℝ)..1, g t) = 1 ∧
      ¬ ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
        (∫ t in a..b, f t) = 1 / c ∧ (∫ t in a..b, g t) = 1 / c := by
  by_cases hc_lt : c < 1
  · refine ⟨fun _ ↦ 1, fun _ ↦ 1, continuous_const, continuous_const, ?_, ?_, ?_⟩
    · simp
    · simp
    · rintro ⟨a, b, ha0, hab, hb1, h1, -⟩
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
      rcases lt_or_gt_of_ne hc0 with hneg | hpos
      · have hinv_neg : 1 / c < 0 := div_neg_of_pos_of_neg zero_lt_one hneg
        linarith
      · have hinv_gt : 1 < 1 / c := (one_lt_div hpos).mpr hc_lt
        linarith
  · push Not at hc_lt
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_lt
    have hcos_ne : Real.cos (2 * Real.pi * c) ≠ 1 := by
      intro hcos
      rw [Real.cos_eq_one_iff] at hcos
      rcases hcos with ⟨m, hm⟩
      have h2pi_ne : (2 : ℝ) * Real.pi ≠ 0 := by positivity
      have hmc : (m : ℝ) = c := by
        apply mul_right_cancel₀ h2pi_ne
        linarith
      have hm_pos_real : (0 : ℝ) < m := by linarith
      have hm_pos : 0 < m := Int.cast_pos.mp hm_pos_real
      lift m to ℕ using hm_pos.le
      have hk_pos : 0 < m := by exact_mod_cast hm_pos
      exact hc m hk_pos (by exact_mod_cast hmc.symm)
    let δ : ℝ := 1 - Real.cos (2 * Real.pi * c)
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      have hle : Real.cos (2 * Real.pi * c) ≤ 1 := Real.cos_le_one _
      have hlt : Real.cos (2 * Real.pi * c) < 1 := lt_of_le_of_ne hle hcos_ne
      linarith
    let f : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := fun t ↦ 1 + δ - 2 * Real.pi * c * Real.sin (2 * Real.pi * c * t)
    have hf_cont : Continuous f := continuous_const
    have hg_cont : Continuous g := by
      dsimp only [g]
      fun_prop
    let G : ℝ → ℝ := fun t ↦ (1 + δ) * t + Real.cos (2 * Real.pi * c * t)
    have hG_deriv : ∀ t : ℝ, HasDerivAt G (g t) t := fun t ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 + δ) * x) (1 + δ) t := by
        simpa using (hasDerivAt_id t).const_mul (1 + δ)
      have h2 : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * c * x) (2 * Real.pi * c) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * c)
      have h3 : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * Real.pi * c * x))
          (-Real.sin (2 * Real.pi * c * t) * (2 * Real.pi * c)) t :=
        (Real.hasDerivAt_cos (2 * Real.pi * c * t)).comp t h2
      convert h1.add h3 using 1
      dsimp only [g]
      ring
    have hG_int : ∀ a b : ℝ, (∫ t in a..b, g t) = G b - G a := fun a b ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hG_deriv t)
        (hg_cont.intervalIntegrable a b)
    refine ⟨f, g, hf_cont, hg_cont, ?_, ?_, ?_⟩
    · simp [f]
    · rw [hG_int 0 1]
      simp only [G, δ, mul_one, mul_zero, Real.cos_zero]
      ring
    · rintro ⟨a, b, -, -, -, h1, h2⟩
      simp only [f, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
      rw [hG_int a b] at h2
      have hba : b = a + 1 / c := by linarith
      have hcos_eq : Real.cos (2 * Real.pi * c * b) = Real.cos (2 * Real.pi * c * a) := by
        have harg : 2 * Real.pi * c * b = 2 * Real.pi * c * a + 2 * Real.pi := by
          rw [hba]
          field_simp [hc0]
        rw [harg, Real.cos_add_two_pi]
      have hdiff : G b - G a = (1 + δ) * (1 / c) := by
        dsimp only [G]
        rw [hcos_eq, hba]
        ring
      rw [hdiff] at h2
      have hδ_zero : δ * (1 / c) = 0 := by linarith
      rcases mul_eq_zero.mp hδ_zero with hδ0 | hinv0
      · exact hδ_pos.ne' hδ0
      · exact (div_pos zero_lt_one hc_pos).ne' hinv0

end PlanarChordAndUnitFraction

end PaperLib.Function
