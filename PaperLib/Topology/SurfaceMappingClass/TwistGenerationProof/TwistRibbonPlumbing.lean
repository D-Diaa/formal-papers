module

public import PaperLib.Topology.SurfaceMappingClass.DehnTwist
public import PaperLib.Topology.SurfaceMappingClass.RibbonOneMap

import PaperLib.Topology.SurfaceMappingClass.CrossCoords
import PaperLib.Topology.SurfaceMappingClass.HyperbolicCover
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Plumbed Annular Collar Pair on a Once-Intersecting Geodesic Ribbon

Explicit periodic universal-cover lifts `OneCrossRibbon.liftA`, `OneCrossRibbon.liftB` and
embedded `IsAnnularCollar ∅` collars `OneCrossRibbon.collarA`, `OneCrossRibbon.collarB` around
two once-intersecting simple closed geodesics inside any open neighborhood `U_avoid`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  Set TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 2: Explicit Plumbing Strips and Collars on `OneCrossRibbon` -/

section RibbonPlumbing

variable {g : ℕ} {hg : 2 ≤ g} {γA γB : PSL(2, ℝ)}
  {hγA : γA ∈ hyperbolicSurfaceGroup g hg} {hneA : γA ≠ 1}
  {hγB : γB ∈ hyperbolicSurfaceGroup g hg} {hneB : γB ≠ 1}
  {U_avoid : Set (HyperbolicSurface g hg)} {δ₀ : PSL(2, ℝ)}
  {hne₀ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
    Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB))}
  {hint₀ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
    Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty}

namespace OneCrossRibbon

/-- Unit-period longitudinal coordinate `sAUnit r t` on `t ∈ [-1/4, 3/4]` matching cross-coordinates
on `[-1/4, 1/4]` and linearly interpolating across `[1/4, 3/4]`. -/
def sAUnit (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    (r t : ℝ) : ℝ :=
  if t ≤ 1 / 4 then
    ctx.sA r (-ctx.sigma * (4 * ctx.δ * t))
  else
    (1 - (2 * t - 1 / 2)) * ctx.sA r (-ctx.sigma * ctx.δ) +
      (2 * t - 1 / 2) * (ctx.sA r (ctx.sigma * ctx.δ) + ctx.ℓA)

/-- Globally continuous, `ℓA`-quasi-periodic extension of `sAUnit` to `ℝ`. -/
def sAExt (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    (r x : ℝ) : ℝ :=
  ctx.sAUnit r (x - (⌊x + 1 / 4⌋ : ℝ)) + (⌊x + 1 / 4⌋ : ℝ) * ctx.ℓA

/-- Unit-period longitudinal coordinate `sBUnit ρ t` on `t ∈ [-1/4, 3/4]` matching cross-coordinates
on `[-1/4, 1/4]` and linearly interpolating across `[1/4, 3/4]`. -/
def sBUnit (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    (ρ t : ℝ) : ℝ :=
  if t ≤ 1 / 4 then
    ctx.sB (ctx.sigma * (4 * ctx.ε * t)) ρ
  else
    (1 - (2 * t - 1 / 2)) * ctx.sB (ctx.sigma * ctx.ε) ρ +
      (2 * t - 1 / 2) * (ctx.sB (-ctx.sigma * ctx.ε) ρ + ctx.ℓB)

/-- Globally continuous, `ℓB`-quasi-periodic extension of `sBUnit` to `ℝ`. -/
def sBExt (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    (ρ y : ℝ) : ℝ :=
  ctx.sBUnit ρ (y - (⌊y + 1 / 4⌋ : ℝ)) + (⌊y + 1 / 4⌋ : ℝ) * ctx.ℓB

lemma sAExt_add_one (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    (r x : ℝ) : ctx.sAExt r (x + 1) = ctx.sAExt r x + ctx.ℓA := by
  dsimp only [sAExt]
  have hfl : ⌊x + 1 + 1 / 4⌋ = ⌊x + 1 / 4⌋ + 1 := by
    rw [show x + 1 + 1 / 4 = (x + 1 / 4) + (1 : ℤ) by push_cast; ring, Int.floor_add_intCast]
  rw [hfl]; push_cast
  have hsub : x + 1 - (↑⌊x + 1 / 4⌋ + 1) = x - ↑⌊x + 1 / 4⌋ := by ring
  rw [hsub]; ring

lemma sBExt_add_one (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    (ρ y : ℝ) : ctx.sBExt ρ (y + 1) = ctx.sBExt ρ y + ctx.ℓB := by
  dsimp only [sBExt]
  have hfl : ⌊y + 1 + 1 / 4⌋ = ⌊y + 1 / 4⌋ + 1 := by
    rw [show y + 1 + 1 / 4 = (y + 1 / 4) + (1 : ℤ) by push_cast; ring, Int.floor_add_intCast]
  rw [hfl]; push_cast
  have hsub : y + 1 - (↑⌊y + 1 / 4⌋ + 1) = y - ↑⌊y + 1 / 4⌋ := by ring
  rw [hsub]; ring

lemma sAExt_add_int (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    (r x : ℝ) (n : ℤ) : ctx.sAExt r (x + n) = ctx.sAExt r x + (n : ℝ) * ctx.ℓA := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, ctx.sAExt_add_one, ih]; ring
  | pred k ih =>
    have h := ctx.sAExt_add_one r (x + ((-(k : ℤ) - 1 : ℤ) : ℝ))
    have hstep : x + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(k : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [hstep, ih] at h
    push_cast at h ⊢; linarith

lemma sBExt_add_int (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    (ρ y : ℝ) (n : ℤ) : ctx.sBExt ρ (y + n) = ctx.sBExt ρ y + (n : ℝ) * ctx.ℓB := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, ctx.sBExt_add_one, ih]; ring
  | pred k ih =>
    have h := ctx.sBExt_add_one ρ (y + ((-(k : ℤ) - 1 : ℤ) : ℝ))
    have hstep : y + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = y + ((-(k : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [hstep, ih] at h
    push_cast at h ⊢; linarith

lemma sAExt_of_mem_Icc (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    (r : ℝ) {x : ℝ} (hx1 : -(1 / 4 : ℝ) ≤ x) (hx2 : x ≤ 1 / 4) :
    ctx.sAExt r x = ctx.sA r (-ctx.sigma * (4 * ctx.δ * x)) := by
  have hfl : ⌊x + 1 / 4⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  dsimp only [sAExt, sAUnit]
  rw [hfl, Int.cast_zero, sub_zero, zero_mul, add_zero, ite_eq_left hx2]

lemma sBExt_of_mem_Icc (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    (ρ : ℝ) {y : ℝ} (hy1 : -(1 / 4 : ℝ) ≤ y) (hy2 : y ≤ 1 / 4) :
    ctx.sBExt ρ y = ctx.sB (ctx.sigma * (4 * ctx.ε * y)) ρ := by
  have hfl : ⌊y + 1 / 4⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  dsimp only [sBExt, sBUnit]
  rw [hfl, Int.cast_zero, sub_zero, zero_mul, add_zero, ite_eq_left hy2]

lemma continuous_sAUnit (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :
    Continuous (fun p : ℝ × ℝ ↦ ctx.sAUnit p.1 p.2) := by
  have hcsA : Continuous (fun p : ℝ × ℝ ↦ ctx.sA p.1 p.2) :=
    (continuous_fst.comp (geodesicCoordsHomeo ctx.hA).continuous).comp ctx.Φ.continuous
  refine continuous_if_le continuous_snd continuous_const
    (Continuous.continuousOn (hcsA.comp
      (continuous_fst.prodMk (continuous_const.mul (continuous_const.mul continuous_snd)))))
    ((((continuous_const.sub ((continuous_const.mul continuous_snd).sub continuous_const)).mul
        (hcsA.comp (continuous_fst.prodMk continuous_const))).add
      (((continuous_const.mul continuous_snd).sub continuous_const).mul
        ((hcsA.comp (continuous_fst.prodMk continuous_const)).add continuous_const)))).continuousOn
    (fun p hp ↦ ?_)
  have hp2 : p.2 = 1 / 4 := hp
  rw [hp2]; norm_num; congr 1; ring

lemma continuous_sBUnit (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :
    Continuous (fun p : ℝ × ℝ ↦ ctx.sBUnit p.1 p.2) := by
  have hcsB : Continuous (fun p : ℝ × ℝ ↦ ctx.sB p.1 p.2) :=
    (continuous_fst.comp (geodesicCoordsHomeo (δ₀ * ctx.hB)).continuous).comp ctx.Φ.continuous
  refine continuous_if_le continuous_snd continuous_const
    (Continuous.continuousOn (hcsB.comp
      ((continuous_const.mul (continuous_const.mul continuous_snd)).prodMk continuous_fst)))
    ((((continuous_const.sub ((continuous_const.mul continuous_snd).sub continuous_const)).mul
        (hcsB.comp (continuous_const.prodMk continuous_fst))).add
      (((continuous_const.mul continuous_snd).sub continuous_const).mul
        ((hcsB.comp (continuous_const.prodMk continuous_fst)).add continuous_const)))).continuousOn
    (fun p hp ↦ ?_)
  have hp2 : p.2 = 1 / 4 := hp
  rw [hp2]; norm_num; congr 1; ring

lemma continuous_sAExt (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :
    Continuous (fun p : ℝ × ℝ ↦ ctx.sAExt p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨r₀, x₀⟩
  let n : ℤ := ⌊x₀ + 1 / 4⌋
  let gn : ℝ × ℝ → ℝ := fun p ↦ ctx.sAUnit p.1 (p.2 - (n : ℝ)) + (n : ℝ) * ctx.ℓA
  have hgn : Continuous gn :=
    (ctx.continuous_sAUnit.comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_const))).add continuous_const
  by_cases hbd : x₀ + 1 / 4 = n
  · -- At a seam `x₀ = n - 1/4`, glue left and right closed half-spaces!
    have hx₀ : x₀ = (n : ℝ) - 1 / 4 := by linarith
    have hcont_r : ContinuousOn (fun p : ℝ × ℝ ↦ ctx.sAExt p.1 p.2)
        {p : ℝ × ℝ | (n : ℝ) - 1 / 4 ≤ p.2 ∧ p.2 ≤ (n : ℝ) + 1 / 4} := by
      refine hgn.continuousOn.congr fun p hp ↦ ?_
      have hfl : ⌊p.2 + 1 / 4⌋ = n :=
        Int.floor_eq_iff.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
      dsimp only [sAExt, gn]; rw [hfl]
    have hcont_l : ContinuousOn (fun p : ℝ × ℝ ↦ ctx.sAExt p.1 p.2)
        {p : ℝ × ℝ | (n : ℝ) - 3 / 4 ≤ p.2 ∧ p.2 ≤ (n : ℝ) - 1 / 4} := by
      let g : ℝ × ℝ → ℝ := fun p ↦
        ctx.sAUnit p.1 (p.2 - ((n - 1 : ℤ) : ℝ)) + ((n - 1 : ℤ) : ℝ) * ctx.ℓA
      have hg_cont : Continuous g :=
        (ctx.continuous_sAUnit.comp
          (continuous_fst.prodMk (continuous_snd.sub continuous_const))).add continuous_const
      refine hg_cont.continuousOn.congr fun p hp ↦ ?_
      rcases lt_or_eq_of_le hp.2 with hlt | heq
      · have hfl : ⌊p.2 + 1 / 4⌋ = n - 1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hp.1], by push_cast; linarith⟩
        dsimp only [sAExt, g]; rw [hfl]
      · have hfl : ⌊p.2 + 1 / 4⌋ = n :=
          Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        dsimp only [sAExt, g, sAUnit]
        rw [hfl, heq]
        have h1 : ((n : ℝ) - 1 / 4) - (n : ℝ) = -(1 / 4) := by ring
        have h2 : ((n : ℝ) - 1 / 4) - ((n - 1 : ℤ) : ℝ) = 3 / 4 := by push_cast; ring
        rw [h1, h2, ite_eq_left (by norm_num), ite_eq_right (by norm_num)]
        push_cast; ring_nf
    have hcont_strip : ContinuousOn (fun p : ℝ × ℝ ↦ ctx.sAExt p.1 p.2)
        ({p : ℝ × ℝ | (n : ℝ) - 3 / 4 ≤ p.2 ∧ p.2 ≤ (n : ℝ) - 1 / 4} ∪
          {p : ℝ × ℝ | (n : ℝ) - 1 / 4 ≤ p.2 ∧ p.2 ≤ (n : ℝ) + 1 / 4}) :=
      hcont_l.union_of_isClosed hcont_r
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd continuous_const))
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd continuous_const))
    refine hcont_strip.continuousAt ?_
    refine Filter.mem_of_superset
      (((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)).mem_nhds
        (show (n : ℝ) - 3 / 4 < x₀ ∧ x₀ < (n : ℝ) + 1 / 4 from
          ⟨by linarith, by linarith⟩)) ?_
    rintro p ⟨h1, h2⟩
    rcases le_total p.2 ((n : ℝ) - 1 / 4) with h | h
    · exact Or.inl ⟨h1.le, h⟩
    · exact Or.inr ⟨h, h2.le⟩
  · have hlt1 : (n : ℝ) < x₀ + 1 / 4 := lt_of_le_of_ne (Int.floor_le _) (Ne.symm hbd)
    have hlt2 : x₀ + 1 / 4 < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ ctx.sAExt p.1 p.2)
        {p : ℝ × ℝ | (n : ℝ) < p.2 + 1 / 4 ∧ p.2 + 1 / 4 < (n : ℝ) + 1} := by
      refine hgn.continuousOn.congr fun p hp ↦ ?_
      have hfl : ⌊p.2 + 1 / 4⌋ = n := Int.floor_eq_iff.mpr ⟨hp.1.le, hp.2⟩
      dsimp only [sAExt, gn]; rw [hfl]
    exact hcont.continuousAt
      (((isOpen_lt continuous_const (continuous_snd.add continuous_const)).inter
        (isOpen_lt (continuous_snd.add continuous_const) continuous_const)).mem_nhds ⟨hlt1, hlt2⟩)

lemma continuous_sBExt (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :
    Continuous (fun p : ℝ × ℝ ↦ ctx.sBExt p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨ρ₀, y₀⟩
  let n : ℤ := ⌊y₀ + 1 / 4⌋
  let gn : ℝ × ℝ → ℝ := fun p ↦ ctx.sBUnit p.1 (p.2 - (n : ℝ)) + (n : ℝ) * ctx.ℓB
  have hgn : Continuous gn :=
    (ctx.continuous_sBUnit.comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_const))).add continuous_const
  by_cases hbd : y₀ + 1 / 4 = n
  · have hy₀ : y₀ = (n : ℝ) - 1 / 4 := by linarith
    have hcont_r : ContinuousOn (fun p : ℝ × ℝ ↦ ctx.sBExt p.1 p.2)
        {p : ℝ × ℝ | (n : ℝ) - 1 / 4 ≤ p.2 ∧ p.2 ≤ (n : ℝ) + 1 / 4} := by
      refine hgn.continuousOn.congr fun p hp ↦ ?_
      have hfl : ⌊p.2 + 1 / 4⌋ = n :=
        Int.floor_eq_iff.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
      dsimp only [sBExt, gn]; rw [hfl]
    have hcont_l : ContinuousOn (fun p : ℝ × ℝ ↦ ctx.sBExt p.1 p.2)
        {p : ℝ × ℝ | (n : ℝ) - 3 / 4 ≤ p.2 ∧ p.2 ≤ (n : ℝ) - 1 / 4} := by
      let g : ℝ × ℝ → ℝ := fun p ↦
        ctx.sBUnit p.1 (p.2 - ((n - 1 : ℤ) : ℝ)) + ((n - 1 : ℤ) : ℝ) * ctx.ℓB
      have hg_cont : Continuous g :=
        (ctx.continuous_sBUnit.comp
          (continuous_fst.prodMk (continuous_snd.sub continuous_const))).add continuous_const
      refine hg_cont.continuousOn.congr fun p hp ↦ ?_
      rcases lt_or_eq_of_le hp.2 with hlt | heq
      · have hfl : ⌊p.2 + 1 / 4⌋ = n - 1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hp.1], by push_cast; linarith⟩
        dsimp only [sBExt, g]; rw [hfl]
      · have hfl : ⌊p.2 + 1 / 4⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        dsimp only [sBExt, g, sBUnit]
        rw [hfl, heq]
        have h1 : ((n : ℝ) - 1 / 4) - (n : ℝ) = -(1 / 4) := by ring
        have h2 : ((n : ℝ) - 1 / 4) - ((n - 1 : ℤ) : ℝ) = 3 / 4 := by push_cast; ring
        rw [h1, h2, ite_eq_left (by norm_num), ite_eq_right (by norm_num)]
        push_cast; ring_nf
    have hcont_strip : ContinuousOn (fun p : ℝ × ℝ ↦ ctx.sBExt p.1 p.2)
        ({p : ℝ × ℝ | (n : ℝ) - 3 / 4 ≤ p.2 ∧ p.2 ≤ (n : ℝ) - 1 / 4} ∪
          {p : ℝ × ℝ | (n : ℝ) - 1 / 4 ≤ p.2 ∧ p.2 ≤ (n : ℝ) + 1 / 4}) :=
      hcont_l.union_of_isClosed hcont_r
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd continuous_const))
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd continuous_const))
    refine hcont_strip.continuousAt ?_
    refine Filter.mem_of_superset
      (((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)).mem_nhds
        (show (n : ℝ) - 3 / 4 < y₀ ∧ y₀ < (n : ℝ) + 1 / 4 from
          ⟨by linarith, by linarith⟩)) ?_
    rintro p ⟨h1, h2⟩
    rcases le_total p.2 ((n : ℝ) - 1 / 4) with h | h
    · exact Or.inl ⟨h1.le, h⟩
    · exact Or.inr ⟨h, h2.le⟩
  · have hlt1 : (n : ℝ) < y₀ + 1 / 4 := lt_of_le_of_ne (Int.floor_le _) (Ne.symm hbd)
    have hlt2 : y₀ + 1 / 4 < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ ctx.sBExt p.1 p.2)
        {p : ℝ × ℝ | (n : ℝ) < p.2 + 1 / 4 ∧ p.2 + 1 / 4 < (n : ℝ) + 1} := by
      refine hgn.continuousOn.congr fun p hp ↦ ?_
      have hfl : ⌊p.2 + 1 / 4⌋ = n := Int.floor_eq_iff.mpr ⟨hp.1.le, hp.2⟩
      dsimp only [sBExt, gn]; rw [hfl]
    exact hcont.continuousAt
      (((isOpen_lt continuous_const (continuous_snd.add continuous_const)).inter
        (isOpen_lt (continuous_snd.add continuous_const) continuous_const)).mem_nhds ⟨hlt1, hlt2⟩)

lemma strictMono_sAUnit (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    {r : ℝ} (hr : |r| ≤ 2 * ctx.ε) :
    StrictMonoOn (ctx.sAUnit r) (Set.Icc (-(1 / 4 : ℝ)) (3 / 4)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hsp := ctx.sA_span_lt hr
  have hmono1 : ∀ {a b : ℝ}, a < b → ctx.sA r (-ctx.sigma * (4 * ctx.δ * a)) <
      ctx.sA r (-ctx.sigma * (4 * ctx.δ * b)) := fun hab ↦
    ctx.sA_strictMono r (by nlinarith [ctx.hδ])
  by_cases h1 : t₁ ≤ 1 / 4
  · by_cases h2 : t₂ ≤ 1 / 4
    · dsimp only [sAUnit]; rw [ite_eq_left h1, ite_eq_left h2]; exact hmono1 hlt
    · push Not at h2
      dsimp only [sAUnit]; rw [ite_eq_left h1, ite_eq_right (not_le.mpr h2)]
      have hle : ctx.sA r (-ctx.sigma * (4 * ctx.δ * t₁)) ≤ ctx.sA r (-ctx.sigma * ctx.δ) := by
        rcases eq_or_lt_of_le h1 with rfl | h1lt
        · exact le_of_eq (by ring_nf)
        · have hlt' := hmono1 h1lt
          rw [show 4 * ctx.δ * (1 / 4 : ℝ) = ctx.δ by ring] at hlt'
          exact hlt'.le
      nlinarith
  · push Not at h1
    have h2 : ¬ t₂ ≤ 1 / 4 := not_le.mpr (h1.trans hlt)
    dsimp only [sAUnit]; rw [ite_eq_right (not_le.mpr h1), ite_eq_right h2]
    nlinarith

lemma strictMono_sBUnit (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    {ρ : ℝ} (hρ : |ρ| ≤ 2 * ctx.δ) :
    StrictMonoOn (ctx.sBUnit ρ) (Set.Icc (-(1 / 4 : ℝ)) (3 / 4)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hsp := ctx.sB_bridge_nonempty hρ
  have hmono1 : ∀ {a b : ℝ}, a < b → ctx.sB (ctx.sigma * (4 * ctx.ε * a)) ρ <
      ctx.sB (ctx.sigma * (4 * ctx.ε * b)) ρ := fun hab ↦
    ctx.sB_strictMono ρ (by nlinarith [ctx.hε])
  by_cases h1 : t₁ ≤ 1 / 4
  · by_cases h2 : t₂ ≤ 1 / 4
    · dsimp only [sBUnit]; rw [ite_eq_left h1, ite_eq_left h2]; exact hmono1 hlt
    · push Not at h2
      dsimp only [sBUnit]; rw [ite_eq_left h1, ite_eq_right (not_le.mpr h2)]
      have hle : ctx.sB (ctx.sigma * (4 * ctx.ε * t₁)) ρ ≤ ctx.sB (ctx.sigma * ctx.ε) ρ := by
        rcases eq_or_lt_of_le h1 with rfl | h1lt
        · exact le_of_eq (by ring_nf)
        · have hlt' := hmono1 h1lt
          rw [show 4 * ctx.ε * (1 / 4 : ℝ) = ctx.ε by ring] at hlt'
          exact hlt'.le
      nlinarith
  · push Not at h1
    have h2 : ¬ t₂ ≤ 1 / 4 := not_le.mpr (h1.trans hlt)
    dsimp only [sBUnit]; rw [ite_eq_right (not_le.mpr h1), ite_eq_right h2]
    nlinarith

lemma strictMono_sAExt (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    {r : ℝ} (hr : |r| ≤ 2 * ctx.ε) : StrictMono (ctx.sAExt r) := by
  intro x₁ x₂ hlt
  let n₁ := ⌊x₁ + 1 / 4⌋; let n₂ := ⌊x₂ + 1 / 4⌋
  have hle : n₁ ≤ n₂ := Int.floor_mono (by linarith)
  have ht₁ : x₁ - n₁ ∈ Set.Icc (-(1 / 4 : ℝ)) (3 / 4) :=
    ⟨by linarith [Int.floor_le (x₁ + 1 / 4)], by linarith [Int.lt_floor_add_one (x₁ + 1 / 4)]⟩
  have ht₂ : x₂ - n₂ ∈ Set.Icc (-(1 / 4 : ℝ)) (3 / 4) :=
    ⟨by linarith [Int.floor_le (x₂ + 1 / 4)], by linarith [Int.lt_floor_add_one (x₂ + 1 / 4)]⟩
  have hunit := ctx.strictMono_sAUnit hr
  have hlt_top : ctx.sAUnit r (x₁ - n₁) < ctx.sAUnit r (3 / 4) :=
    hunit ht₁ ⟨by norm_num, le_rfl⟩ (by linarith [Int.lt_floor_add_one (x₁ + 1 / 4)])
  have htop_val : ctx.sAUnit r (3 / 4) = ctx.sAUnit r (-(1 / 4)) + ctx.ℓA := by
    dsimp only [sAUnit]; rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)]; ring_nf
  have hbot_le : ctx.sAUnit r (-(1 / 4)) ≤ ctx.sAUnit r (x₂ - n₂) := by
    rcases eq_or_lt_of_le ht₂.1 with heq | hgt
    · rw [heq]
    · exact (hunit ⟨le_rfl, by norm_num⟩ ht₂ hgt).le
  rcases eq_or_lt_of_le hle with heq | hnl
  · dsimp only [sAExt]
    rw [show ⌊x₁ + 1 / 4⌋ = n₁ from rfl, show ⌊x₂ + 1 / 4⌋ = n₂ from rfl, heq]
    have := hunit (heq ▸ ht₁) ht₂ (by linarith)
    linarith
  · dsimp only [sAExt]
    rw [show ⌊x₁ + 1 / 4⌋ = n₁ from rfl, show ⌊x₂ + 1 / 4⌋ = n₂ from rfl]
    have hℓ := hyperbolicTranslationLength_pos g hg γA hγA hneA
    have hn1 : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast hnl
    nlinarith

lemma strictMono_sBExt (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    {ρ : ℝ} (hρ : |ρ| ≤ 2 * ctx.δ) : StrictMono (ctx.sBExt ρ) := by
  intro y₁ y₂ hlt
  let n₁ := ⌊y₁ + 1 / 4⌋; let n₂ := ⌊y₂ + 1 / 4⌋
  have hle : n₁ ≤ n₂ := Int.floor_mono (by linarith)
  have ht₁ : y₁ - n₁ ∈ Set.Icc (-(1 / 4 : ℝ)) (3 / 4) :=
    ⟨by linarith [Int.floor_le (y₁ + 1 / 4)], by linarith [Int.lt_floor_add_one (y₁ + 1 / 4)]⟩
  have ht₂ : y₂ - n₂ ∈ Set.Icc (-(1 / 4 : ℝ)) (3 / 4) :=
    ⟨by linarith [Int.floor_le (y₂ + 1 / 4)], by linarith [Int.lt_floor_add_one (y₂ + 1 / 4)]⟩
  have hunit := ctx.strictMono_sBUnit hρ
  have hlt_top : ctx.sBUnit ρ (y₁ - n₁) < ctx.sBUnit ρ (3 / 4) :=
    hunit ht₁ ⟨by norm_num, le_rfl⟩ (by linarith [Int.lt_floor_add_one (y₁ + 1 / 4)])
  have htop_val : ctx.sBUnit ρ (3 / 4) = ctx.sBUnit ρ (-(1 / 4)) + ctx.ℓB := by
    dsimp only [sBUnit]; rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)]; ring_nf
  have hbot_le : ctx.sBUnit ρ (-(1 / 4)) ≤ ctx.sBUnit ρ (y₂ - n₂) := by
    rcases eq_or_lt_of_le ht₂.1 with heq | hgt
    · rw [heq]
    · exact (hunit ⟨le_rfl, by norm_num⟩ ht₂ hgt).le
  rcases eq_or_lt_of_le hle with heq | hnl
  · dsimp only [sBExt]
    rw [show ⌊y₁ + 1 / 4⌋ = n₁ from rfl, show ⌊y₂ + 1 / 4⌋ = n₂ from rfl, heq]
    have := hunit (heq ▸ ht₁) ht₂ (by linarith)
    linarith
  · dsimp only [sBExt]
    rw [show ⌊y₁ + 1 / 4⌋ = n₁ from rfl, show ⌊y₂ + 1 / 4⌋ = n₂ from rfl]
    have hℓ := hyperbolicTranslationLength_pos g hg γB hγB hneB
    have hn1 : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast hnl
    nlinarith

private lemma exists_sAExt_eq (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    (r s_z : ℝ) : ∃ t : ℝ, ctx.sAExt r t = s_z := by
  have hℓpos := hyperbolicTranslationLength_pos g hg γA hγA hneA
  let M : ℤ := ⌈(|s_z - ctx.sAExt r 0| / ctx.ℓA)⌉ + 1
  have hM_ge : |s_z - ctx.sAExt r 0| < (M : ℝ) * ctx.ℓA := by
    have h1 := (div_le_iff₀ hℓpos).mp (Int.le_ceil (|s_z - ctx.sAExt r 0| / ctx.ℓA))
    dsimp only [M]; push_cast; nlinarith
  have hlo : ctx.sAExt r (-M) ≤ s_z := by
    have h := ctx.sAExt_add_int r 0 (-M); rw [zero_add] at h
    have := abs_le.mp hM_ge.le; push_cast at h; linarith
  have hhi : s_z ≤ ctx.sAExt r M := by
    have h := ctx.sAExt_add_int r 0 M; rw [zero_add] at h
    have := abs_le.mp hM_ge.le; linarith
  have hM_nn : (-M : ℝ) ≤ (M : ℝ) := by
    have : (0 : ℝ) ≤ (M : ℝ) := by nlinarith [abs_nonneg (s_z - ctx.sAExt r 0)]
    linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hM_nn
    (ctx.continuous_sAExt.comp (continuous_const.prodMk continuous_id)).continuousOn ⟨hlo, hhi⟩
  exact ⟨t, ht⟩

private lemma exists_sBExt_eq (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    (ρ s_w : ℝ) : ∃ t : ℝ, ctx.sBExt ρ t = s_w := by
  have hℓpos := hyperbolicTranslationLength_pos g hg γB hγB hneB
  let M : ℤ := ⌈(|s_w - ctx.sBExt ρ 0| / ctx.ℓB)⌉ + 1
  have hM_ge : |s_w - ctx.sBExt ρ 0| < (M : ℝ) * ctx.ℓB := by
    have h1 := (div_le_iff₀ hℓpos).mp (Int.le_ceil (|s_w - ctx.sBExt ρ 0| / ctx.ℓB))
    dsimp only [M]; push_cast; nlinarith
  have hlo : ctx.sBExt ρ (-M) ≤ s_w := by
    have h := ctx.sBExt_add_int ρ 0 (-M); rw [zero_add] at h
    have := abs_le.mp hM_ge.le; push_cast at h; linarith
  have hhi : s_w ≤ ctx.sBExt ρ M := by
    have h := ctx.sBExt_add_int ρ 0 M; rw [zero_add] at h
    have := abs_le.mp hM_ge.le; linarith
  have hM_nn : (-M : ℝ) ≤ (M : ℝ) := by
    have : (0 : ℝ) ≤ (M : ℝ) := by nlinarith [abs_nonneg (s_w - ctx.sBExt ρ 0)]
    linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hM_nn
    (ctx.continuous_sBExt.comp (continuous_const.prodMk continuous_id)).continuousOn ⟨hlo, hhi⟩
  exact ⟨t, ht⟩

/-- Explicit lifted `A`-strip map `ℝ × ℝ → ℍ`. -/
def liftA (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    (x y : ℝ) : ℍ :=
  geodesicCoordInv ctx.hA (ctx.sAExt (ctx.sigma * (4 * ctx.ε * y)) x, ctx.sigma * (4 * ctx.ε * y))

/-- Explicit lifted `B`-strip map `ℝ × ℝ → ℍ`. -/
def liftB (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    (x y : ℝ) : ℍ :=
  δ₀ • geodesicCoordInv ctx.hB
    (ctx.sBExt (-ctx.sigma * (4 * ctx.δ * x)) y, -ctx.sigma * (4 * ctx.δ * x))

lemma continuous_liftA (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :
    Continuous (fun p : ℝ × ℝ ↦ ctx.liftA p.1 p.2) :=
  (geodesicCoordsHomeo ctx.hA).symm.continuous.comp
    ((ctx.continuous_sAExt.comp
        ((continuous_const.mul (continuous_const.mul continuous_snd)).prodMk continuous_fst)).prodMk
      (continuous_const.mul (continuous_const.mul continuous_snd)))

lemma continuous_liftB (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :
    Continuous (fun p : ℝ × ℝ ↦ ctx.liftB p.1 p.2) :=
  (continuous_const_smul δ₀).comp ((geodesicCoordsHomeo ctx.hB).symm.continuous.comp
    ((ctx.continuous_sBExt.comp
        ((continuous_const.mul (continuous_const.mul continuous_fst)).prodMk continuous_snd)).prodMk
      (continuous_const.mul (continuous_const.mul continuous_fst))))

lemma liftA_eq_liftB_on_square
    (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    {x y : ℝ} (hx : |x| ≤ 1 / 4) (hy : |y| ≤ 1 / 4) :
    ctx.liftA x y = ctx.liftB x y := by
  have hx' := abs_le.mp hx; have hy' := abs_le.mp hy
  dsimp only [liftA, liftB]
  rw [ctx.sAExt_of_mem_Icc _ hx'.1 hx'.2, ctx.sBExt_of_mem_Icc _ hy'.1 hy'.2,
    ctx.coordInv_A, ctx.smul_coordInv_B]

lemma liftA_add_int (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    (x y : ℝ) (n : ℤ) :
    ctx.liftA (x + n) y = ((⟨γA, hγA⟩ : hyperbolicSurfaceGroup g hg) ^ n) • ctx.liftA x y := by
  dsimp only [liftA]
  rw [ctx.sAExt_add_int, geodesicCoordInv_add_zpow_one hg hγA hneA]
  rfl

lemma liftB_add_int (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    (x y : ℝ) (n : ℤ) :
    let gB : hyperbolicSurfaceGroup g hg := ⟨δ₀, ctx.hδ₀⟩ * ⟨γB, hγB⟩ * ⟨δ₀, ctx.hδ₀⟩⁻¹
    ctx.liftB x (y + n) = (gB ^ n) • ctx.liftB x y := by
  intro gB
  dsimp only [liftB]
  rw [ctx.sBExt_add_int, geodesicCoordInv_add_zpow_one hg hγB hneB]
  have hconj : ((gB ^ n : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) = δ₀ * (γB ^ n) * δ₀⁻¹ := by
    have : (gB : PSL(2, ℝ)) = δ₀ * γB * δ₀⁻¹ := rfl
    change (gB : PSL(2, ℝ)) ^ n = _
    rw [this, conj_zpow]
  set w : ℍ := geodesicCoordInv ctx.hB
    (ctx.sBExt (-ctx.sigma * (4 * ctx.δ * x)) y, -ctx.sigma * (4 * ctx.δ * x))
  change δ₀ • ((γB ^ n) • w) = ((gB ^ n : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • (δ₀ • w)
  rw [hconj, mul_smul, mul_smul, inv_smul_smul]

/-- Descended `A`-strip map `AddCircle 1 × ℝ → HyperbolicSurface g hg`. -/
def stripA (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :
    C(AddCircle (1 : ℝ) × ℝ, HyperbolicSurface g hg) :=
  ⟨fun p ↦ Quotient.liftOn' p.1 (fun x ↦ hyperbolicSurfaceProj g hg (ctx.liftA x p.2))
    (fun x₁ x₂ h ↦ by
      rw [QuotientAddGroup.leftRel_apply] at h
      obtain ⟨n, hn⟩ := h
      dsimp only at hn
      rw [zsmul_eq_mul, mul_one] at hn
      have hx : x₂ = x₁ + (n : ℤ) := by linarith
      rw [hx, ctx.liftA_add_int, hyperbolicSurfaceProj_smul]),
    by
      have hq : Topology.IsQuotientMap
          (Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) (@id ℝ)) :=
        (QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
      rw [hq.continuous_iff]
      exact (isCoveringMap_hyperbolicSurfaceProj g hg).continuous.comp ctx.continuous_liftA⟩

/-- Descended `B`-strip map `ℝ × AddCircle 1 → HyperbolicSurface g hg`. -/
def stripB (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :
    C(ℝ × AddCircle (1 : ℝ), HyperbolicSurface g hg) :=
  ⟨fun p ↦ Quotient.liftOn' p.2 (fun y ↦ hyperbolicSurfaceProj g hg (ctx.liftB p.1 y))
    (fun y₁ y₂ h ↦ by
      rw [QuotientAddGroup.leftRel_apply] at h
      obtain ⟨n, hn⟩ := h
      dsimp only at hn
      rw [zsmul_eq_mul, mul_one] at hn
      have hy : y₂ = y₁ + (n : ℤ) := by linarith
      rw [hy, ctx.liftB_add_int, hyperbolicSurfaceProj_smul]),
    by
      have hq : Topology.IsQuotientMap
          (Prod.map (@id ℝ) (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))) :=
        (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
      rw [hq.continuous_iff]
      exact (isCoveringMap_hyperbolicSurfaceProj g hg).continuous.comp ctx.continuous_liftB⟩

@[simp] lemma stripA_apply_coe
    (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) (x y : ℝ) :
    ctx.stripA ((x : AddCircle (1 : ℝ)), y) = hyperbolicSurfaceProj g hg (ctx.liftA x y) := rfl

@[simp] lemma stripB_apply_coe
    (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) (x y : ℝ) :
    ctx.stripB (x, (y : AddCircle (1 : ℝ))) = hyperbolicSurfaceProj g hg (ctx.liftB x y) := rfl

/-- The `A`-collar `CompactAnnulus → HyperbolicSurface g hg` supported on `y ∈ [-1/8, 1/8]`. -/
def collarA (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :
    C(CompactAnnulus, HyperbolicSurface g hg) :=
  ctx.stripA.comp ⟨fun p ↦ (p.1, (2 * p.2.1 - 1) / 8),
    continuous_fst.prodMk
      (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
        continuous_const).div_const 8)⟩

/-- The `B`-collar `CompactAnnulus → HyperbolicSurface g hg` supported on `x ∈ [-1/8, 1/8]`. -/
def collarB (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :
    C(CompactAnnulus, HyperbolicSurface g hg) :=
  ctx.stripB.comp ⟨fun p ↦ ((2 * p.2.1 - 1) / 8, p.1),
    (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
      continuous_const).div_const 8).prodMk continuous_fst⟩

@[simp] lemma collarA_apply_coe
    (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    (t : ℝ) (s : Set.Icc (0 : ℝ) 1) :
    ctx.collarA ((t : AddCircle (1 : ℝ)), s) =
      hyperbolicSurfaceProj g hg (ctx.liftA t ((2 * s.1 - 1) / 8)) := rfl

@[simp] lemma collarB_apply_coe
    (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    (t : ℝ) (s : Set.Icc (0 : ℝ) 1) :
    ctx.collarB ((t : AddCircle (1 : ℝ)), s) =
      hyperbolicSurfaceProj g hg (ctx.liftB ((2 * s.1 - 1) / 8) t) := rfl

lemma injOn_stripA (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :
    Set.InjOn ctx.stripA (Set.univ ×ˢ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) := by
  rintro ⟨u₁, y₁⟩ ⟨-, hy₁⟩ ⟨u₂, y₂⟩ ⟨-, hy₂⟩ heq
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective u₁
  obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective u₂
  rw [ctx.stripA_apply_coe, ctx.stripA_apply_coe] at heq
  have h4ε : (0 : ℝ) < 4 * ctx.ε := mul_pos (by norm_num) ctx.hε
  have hr₁ : |geodesicCoordR ctx.hA (ctx.liftA x₁ y₁)| < 2 * ctx.ε := by
    dsimp only [liftA]; rw [geodesicCoordR_geodesicCoordInv, abs_mul, ctx.abs_sigma, one_mul,
      abs_mul, abs_of_pos h4ε]
    have : |y₁| < 1 / 4 := abs_lt.mpr hy₁
    nlinarith [ctx.hε]
  have hr₂ : |geodesicCoordR ctx.hA (ctx.liftA x₂ y₂)| < 2 * ctx.ε := by
    dsimp only [liftA]; rw [geodesicCoordR_geodesicCoordInv, abs_mul, ctx.abs_sigma, one_mul,
      abs_mul, abs_of_pos h4ε]
    have : |y₂| < 1 / 4 := abs_lt.mpr hy₂
    nlinarith [ctx.hε]
  obtain ⟨hreq, n, hn⟩ := ctx.eq_of_proj_collarA hr₁ hr₂ heq
  dsimp only [liftA] at hreq hn
  rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_geodesicCoordInv] at hreq
  rw [geodesicCoordS_geodesicCoordInv, geodesicCoordS_geodesicCoordInv] at hn
  have hy_eq : y₁ = y₂ := by
    have hne : ctx.sigma * (4 * ctx.ε) ≠ 0 := mul_ne_zero ctx.sigma_ne_zero h4ε.ne'
    exact mul_left_cancel₀ hne (by linarith)
  subst hy_eq
  rw [← ctx.sAExt_add_int] at hn
  have hr_le : |ctx.sigma * (4 * ctx.ε * y₁)| ≤ 2 * ctx.ε := by
    rw [abs_mul, ctx.abs_sigma, one_mul, abs_mul, abs_of_pos h4ε]
    have : |y₁| < 1 / 4 := abs_lt.mpr hy₁
    nlinarith [ctx.hε]
  have hx_eq : x₁ = x₂ + n := (ctx.strictMono_sAExt hr_le).injective hn
  refine Prod.ext ?_ rfl
  change (x₁ : AddCircle (1 : ℝ)) = (x₂ : AddCircle (1 : ℝ))
  have hn0 : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by rw [zsmul_eq_mul, mul_one]⟩
  rw [hx_eq, QuotientAddGroup.mk_add, hn0, add_zero]

lemma injOn_stripB (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :
    Set.InjOn ctx.stripB (Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Set.univ) := by
  rintro ⟨x₁, v₁⟩ ⟨hx₁, -⟩ ⟨x₂, v₂⟩ ⟨hx₂, -⟩ heq
  obtain ⟨y₁, rfl⟩ := QuotientAddGroup.mk_surjective v₁
  obtain ⟨y₂, rfl⟩ := QuotientAddGroup.mk_surjective v₂
  rw [ctx.stripB_apply_coe, ctx.stripB_apply_coe] at heq
  dsimp only [liftB] at heq
  have hsm : ∀ w : ℍ, hyperbolicSurfaceProj g hg (δ₀ • w) = hyperbolicSurfaceProj g hg w :=
    fun w ↦ hyperbolicSurfaceProj_smul g hg ⟨δ₀, ctx.hδ₀⟩ w
  rw [hsm, hsm] at heq
  have h4δ : (0 : ℝ) < 4 * ctx.δ := mul_pos (by norm_num) ctx.hδ
  have hρ₁ : |geodesicCoordR ctx.hB (geodesicCoordInv ctx.hB
      (ctx.sBExt (-ctx.sigma * (4 * ctx.δ * x₁)) y₁,
        -ctx.sigma * (4 * ctx.δ * x₁)))| < 2 * ctx.δ := by
    rw [geodesicCoordR_geodesicCoordInv, abs_mul, abs_neg, ctx.abs_sigma, one_mul, abs_mul,
      abs_of_pos h4δ]
    have : |x₁| < 1 / 4 := abs_lt.mpr hx₁
    nlinarith [ctx.hδ]
  have hρ₂ : |geodesicCoordR ctx.hB (geodesicCoordInv ctx.hB
      (ctx.sBExt (-ctx.sigma * (4 * ctx.δ * x₂)) y₂,
        -ctx.sigma * (4 * ctx.δ * x₂)))| < 2 * ctx.δ := by
    rw [geodesicCoordR_geodesicCoordInv, abs_mul, abs_neg, ctx.abs_sigma, one_mul, abs_mul,
      abs_of_pos h4δ]
    have : |x₂| < 1 / 4 := abs_lt.mpr hx₂
    nlinarith [ctx.hδ]
  obtain ⟨hρeq, n, hn⟩ := ctx.eq_of_proj_collarB hρ₁ hρ₂ heq
  rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_geodesicCoordInv] at hρeq
  rw [geodesicCoordS_geodesicCoordInv, geodesicCoordS_geodesicCoordInv] at hn
  have hx_eq : x₁ = x₂ := by
    have hne : -ctx.sigma * (4 * ctx.δ) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr ctx.sigma_ne_zero) h4δ.ne'
    exact mul_left_cancel₀ hne (by linarith)
  subst hx_eq
  rw [← ctx.sBExt_add_int] at hn
  have hρ_le : |-ctx.sigma * (4 * ctx.δ * x₁)| ≤ 2 * ctx.δ := by
    rw [abs_mul, abs_neg, ctx.abs_sigma, one_mul, abs_mul, abs_of_pos h4δ]
    have : |x₁| < 1 / 4 := abs_lt.mpr hx₁
    nlinarith [ctx.hδ]
  have hy_eq : y₁ = y₂ + n := (ctx.strictMono_sBExt hρ_le).injective hn
  refine Prod.ext rfl ?_
  change (y₁ : AddCircle (1 : ℝ)) = (y₂ : AddCircle (1 : ℝ))
  have hn0 : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by rw [zsmul_eq_mul, mul_one]⟩
  rw [hy_eq, QuotientAddGroup.mk_add, hn0, add_zero]

lemma isAnnularCollar_collarA
    (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :
    IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ctx.collarA := by
  have h4ε : (0 : ℝ) < 4 * ctx.ε := mul_pos (by norm_num) ctx.hε
  refine IsAnnularCollar.of_injective ?_ ?_ (Set.disjoint_empty _)
  · rintro ⟨u₁, s₁⟩ ⟨u₂, s₂⟩ h
    have hs₁0 : (0 : ℝ) ≤ s₁.1 := s₁.2.1; have hs₁1 : s₁.1 ≤ 1 := s₁.2.2
    have hs₂0 : (0 : ℝ) ≤ s₂.1 := s₂.2.1; have hs₂1 : s₂.1 ≤ 1 := s₂.2.2
    have hmem₁ : (u₁, (2 * s₁.1 - 1) / 8) ∈ Set.univ ×ˢ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) :=
      ⟨trivial, by linarith, by linarith⟩
    have hmem₂ : (u₂, (2 * s₂.1 - 1) / 8) ∈ Set.univ ×ˢ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) :=
      ⟨trivial, by linarith, by linarith⟩
    have hp := ctx.injOn_stripA hmem₁ hmem₂ h
    have hu := congrArg Prod.fst hp
    have hs := congrArg Prod.snd hp
    exact Prod.ext hu (Subtype.ext (by linarith))
  · suffices himg : ctx.collarA '' annulusInterior = geodesicCollarSet hg hγA hneA (ctx.ε / 2) by
      rw [himg]; exact isOpen_geodesicCollarSet hg hγA hneA (ctx.ε / 2)
    ext x; constructor
    · rintro ⟨⟨u, s⟩, hs, rfl⟩
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective u
      rw [mem_annulusInterior_iff] at hs
      refine ⟨ctx.liftA t ((2 * s.1 - 1) / 8), ?_, (ctx.collarA_apply_coe t s).symm⟩
      change |geodesicCoordR ctx.hA (ctx.liftA t ((2 * s.1 - 1) / 8))| < ctx.ε / 2
      dsimp only [liftA]; rw [geodesicCoordR_geodesicCoordInv, abs_mul, ctx.abs_sigma, one_mul,
        abs_mul, abs_of_pos h4ε]
      have : |(2 * s.1 - 1) / 8| < 1 / 8 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      nlinarith [ctx.hε]
    · rintro ⟨z, hz, rfl⟩
      set r := geodesicCoordR ctx.hA z
      set s_z := geodesicCoordS ctx.hA z
      have hr_abs : |r| < ctx.ε / 2 := hz
      let y : ℝ := ctx.sigma * r / (4 * ctx.ε)
      have hy_abs : |y| < 1 / 8 := by
        dsimp only [y]
        rw [abs_div, abs_mul, ctx.abs_sigma, one_mul, abs_of_pos h4ε, div_lt_iff₀ h4ε]
        linarith
      let s_val : ℝ := 4 * y + 1 / 2
      have hs0 : 0 < s_val := by have := (abs_lt.mp hy_abs).1; dsimp [s_val]; linarith
      have hs1 : s_val < 1 := by have := (abs_lt.mp hy_abs).2; dsimp [s_val]; linarith
      have hr_eq : ctx.sigma * (4 * ctx.ε * y) = r := by
        dsimp only [y]
        rw [mul_div_cancel₀ _ h4ε.ne', ← mul_assoc, ← sq, ctx.sigma_sq, one_mul]
      obtain ⟨t, ht⟩ := ctx.exists_sAExt_eq r s_z
      refine ⟨((t : AddCircle (1 : ℝ)), ⟨s_val, hs0.le, hs1.le⟩),
        by rw [mem_annulusInterior_iff]; exact ⟨hs0, hs1⟩, ?_⟩
      rw [ctx.collarA_apply_coe]
      have hy_eq : (2 * s_val - 1) / 8 = y := by dsimp [s_val]; ring
      rw [hy_eq]; dsimp only [liftA]; rw [hr_eq, ht, geodesicCoordInv_geodesicCoord]

lemma isAnnularCollar_collarB
    (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :
    IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ctx.collarB := by
  have h4δ : (0 : ℝ) < 4 * ctx.δ := mul_pos (by norm_num) ctx.hδ
  refine IsAnnularCollar.of_injective ?_ ?_ (Set.disjoint_empty _)
  · rintro ⟨v₁, s₁⟩ ⟨v₂, s₂⟩ h
    have hs₁0 : (0 : ℝ) ≤ s₁.1 := s₁.2.1; have hs₁1 : s₁.1 ≤ 1 := s₁.2.2
    have hs₂0 : (0 : ℝ) ≤ s₂.1 := s₂.2.1; have hs₂1 : s₂.1 ≤ 1 := s₂.2.2
    have hmem₁ : ((2 * s₁.1 - 1) / 8, v₁) ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Set.univ :=
      ⟨⟨by linarith, by linarith⟩, trivial⟩
    have hmem₂ : ((2 * s₂.1 - 1) / 8, v₂) ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Set.univ :=
      ⟨⟨by linarith, by linarith⟩, trivial⟩
    have hp := ctx.injOn_stripB hmem₁ hmem₂ h
    have hv := congrArg Prod.snd hp
    have hs := congrArg Prod.fst hp
    exact Prod.ext hv (Subtype.ext (by linarith))
  · suffices himg : ctx.collarB '' annulusInterior = geodesicCollarSet hg hγB hneB (ctx.δ / 2) by
      rw [himg]; exact isOpen_geodesicCollarSet hg hγB hneB (ctx.δ / 2)
    ext x; constructor
    · rintro ⟨⟨v, s⟩, hs, rfl⟩
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective v
      rw [mem_annulusInterior_iff] at hs
      refine ⟨geodesicCoordInv ctx.hB
        (ctx.sBExt (-ctx.sigma * (4 * ctx.δ * ((2 * s.1 - 1) / 8))) t,
          -ctx.sigma * (4 * ctx.δ * ((2 * s.1 - 1) / 8))), ?_, ?_⟩
      · change |geodesicCoordR ctx.hB _| < ctx.δ / 2
        rw [geodesicCoordR_geodesicCoordInv, abs_mul, abs_neg, ctx.abs_sigma, one_mul,
          abs_mul, abs_of_pos h4δ]
        have : |(2 * s.1 - 1) / 8| < 1 / 8 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        nlinarith [ctx.hδ]
      · exact (hyperbolicSurfaceProj_smul g hg ⟨δ₀, ctx.hδ₀⟩ _).symm.trans
          (ctx.collarB_apply_coe t s).symm
    · rintro ⟨w, hw, rfl⟩
      set ρ := geodesicCoordR ctx.hB w
      set s_w := geodesicCoordS ctx.hB w
      have hρ_abs : |ρ| < ctx.δ / 2 := hw
      let x₀ : ℝ := -ctx.sigma * ρ / (4 * ctx.δ)
      have hx_abs : |x₀| < 1 / 8 := by
        dsimp only [x₀]
        rw [abs_div, abs_mul, abs_neg, ctx.abs_sigma, one_mul, abs_of_pos h4δ, div_lt_iff₀ h4δ]
        linarith
      let s_val : ℝ := 4 * x₀ + 1 / 2
      have hs0 : 0 < s_val := by have := (abs_lt.mp hx_abs).1; dsimp [s_val]; linarith
      have hs1 : s_val < 1 := by have := (abs_lt.mp hx_abs).2; dsimp [s_val]; linarith
      have hρ_eq : -ctx.sigma * (4 * ctx.δ * x₀) = ρ := by
        dsimp only [x₀]
        rw [mul_div_cancel₀ _ h4δ.ne', ← mul_assoc, neg_mul_neg, ← sq, ctx.sigma_sq, one_mul]
      obtain ⟨t, ht⟩ := ctx.exists_sBExt_eq ρ s_w
      refine ⟨((t : AddCircle (1 : ℝ)), ⟨s_val, hs0.le, hs1.le⟩),
        by rw [mem_annulusInterior_iff]; exact ⟨hs0, hs1⟩, ?_⟩
      rw [ctx.collarB_apply_coe]
      have hx_eq : (2 * s_val - 1) / 8 = x₀ := by dsimp [s_val]; ring
      rw [hx_eq]; dsimp only [liftB]; rw [hρ_eq, ht, geodesicCoordInv_geodesicCoord]
      exact hyperbolicSurfaceProj_smul g hg ⟨δ₀, ctx.hδ₀⟩ w

lemma range_collarA_subset_U
    (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :
    Set.range ctx.collarA ⊆ U_avoid := by
  have h4ε : (0 : ℝ) < 4 * ctx.ε := mul_pos (by norm_num) ctx.hε
  rintro _ ⟨⟨u, s⟩, rfl⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective u
  refine ctx.hUA ⟨ctx.liftA t ((2 * s.1 - 1) / 8), ?_, (ctx.collarA_apply_coe t s).symm⟩
  change |geodesicCoordR ctx.hA _| < 2 * ctx.ε
  dsimp only [liftA]; rw [geodesicCoordR_geodesicCoordInv, abs_mul, ctx.abs_sigma, one_mul,
    abs_mul, abs_of_pos h4ε]
  have hs0 : (0 : ℝ) ≤ s.1 := s.2.1; have hs1 : s.1 ≤ 1 := s.2.2
  have : |(2 * s.1 - 1) / 8| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [ctx.hε]

lemma range_collarB_subset_U
    (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :
    Set.range ctx.collarB ⊆ U_avoid := by
  have h4δ : (0 : ℝ) < 4 * ctx.δ := mul_pos (by norm_num) ctx.hδ
  rintro _ ⟨⟨v, s⟩, rfl⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective v
  refine ctx.hUB ⟨geodesicCoordInv ctx.hB
    (ctx.sBExt (-ctx.sigma * (4 * ctx.δ * ((2 * s.1 - 1) / 8))) t,
      -ctx.sigma * (4 * ctx.δ * ((2 * s.1 - 1) / 8))), ?_,
    (hyperbolicSurfaceProj_smul g hg ⟨δ₀, ctx.hδ₀⟩ _).symm.trans (ctx.collarB_apply_coe t s).symm⟩
  change |geodesicCoordR ctx.hB _| < 2 * ctx.δ
  rw [geodesicCoordR_geodesicCoordInv, abs_mul, abs_neg, ctx.abs_sigma, one_mul,
    abs_mul, abs_of_pos h4δ]
  have hs0 : (0 : ℝ) ≤ s.1 := s.2.1; have hs1 : s.1 ≤ 1 := s.2.2
  have : |(2 * s.1 - 1) / 8| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [ctx.hδ]

lemma core_collarA_eq
    (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :
    ctx.collarA '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) =
      closedGeodesicSet hg γA hγA hneA := by
  rw [closedGeodesicSet_eq_image_hyperbolicAxis]
  ext x; constructor
  · rintro ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective u
    have hs' : s.1 = 1 / 2 := congrArg Subtype.val hs
    refine ⟨ctx.liftA t ((2 * s.1 - 1) / 8), ?_, (ctx.collarA_apply_coe t s).symm⟩
    rw [hyperbolicAxis_def, mem_range_geodesicLine_iff]
    dsimp only [liftA]; rw [geodesicCoordR_geodesicCoordInv, hs']; ring
  · rintro ⟨z, hz, rfl⟩
    have hrz : geodesicCoordR ctx.hA z = 0 := (mem_range_geodesicLine_iff _ _).mp hz
    obtain ⟨t, ht⟩ := ctx.exists_sAExt_eq 0 (geodesicCoordS ctx.hA z)
    refine ⟨((t : AddCircle (1 : ℝ)), ⟨1 / 2, by norm_num, by norm_num⟩), ⟨trivial, rfl⟩, ?_⟩
    rw [ctx.collarA_apply_coe]; dsimp only [liftA]
    rw [show ctx.sigma * (4 * ctx.ε * ((2 * (1 / 2 : ℝ) - 1) / 8)) = 0 by ring, ht, ← hrz,
      geodesicCoordInv_geodesicCoord]

lemma core_collarB_eq
    (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :
    ctx.collarB '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) =
      closedGeodesicSet hg γB hγB hneB := by
  rw [closedGeodesicSet_eq_image_hyperbolicAxis]
  ext x; constructor
  · rintro ⟨⟨v, s⟩, ⟨-, hs⟩, rfl⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective v
    have hs' : s.1 = 1 / 2 := congrArg Subtype.val hs
    refine ⟨geodesicCoordInv ctx.hB
      (ctx.sBExt (-ctx.sigma * (4 * ctx.δ * ((2 * s.1 - 1) / 8))) t,
        -ctx.sigma * (4 * ctx.δ * ((2 * s.1 - 1) / 8))), ?_,
      (hyperbolicSurfaceProj_smul g hg ⟨δ₀, ctx.hδ₀⟩ _).symm.trans
        (ctx.collarB_apply_coe t s).symm⟩
    rw [hyperbolicAxis_def, mem_range_geodesicLine_iff, geodesicCoordR_geodesicCoordInv, hs']
    ring
  · rintro ⟨w, hw, rfl⟩
    have hrw : geodesicCoordR ctx.hB w = 0 := (mem_range_geodesicLine_iff _ _).mp hw
    obtain ⟨t, ht⟩ := ctx.exists_sBExt_eq 0 (geodesicCoordS ctx.hB w)
    refine ⟨((t : AddCircle (1 : ℝ)), ⟨1 / 2, by norm_num, by norm_num⟩), ⟨trivial, rfl⟩, ?_⟩
    rw [ctx.collarB_apply_coe]; dsimp only [liftB]
    rw [show -ctx.sigma * (4 * ctx.δ * ((2 * (1 / 2 : ℝ) - 1) / 8)) = 0 by ring, ht, ← hrw,
      geodesicCoordInv_geodesicCoord]
    exact hyperbolicSurfaceProj_smul g hg ⟨δ₀, ctx.hδ₀⟩ w

/-- Overlap characterization: `stripA (x, y)` lies in `Set.range collarB` (for `|y| < 1/4`) only
when `x` lies in `[-1/8, 1/8] (mod 1)`. -/
lemma stripA_mem_range_collarB_imp
    (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    {x y : ℝ} (hy : |y| < 1 / 4)
    (hmem : ctx.stripA ((x : AddCircle (1 : ℝ)), y) ∈ Set.range ctx.collarB) :
    ∃ (n : ℤ), |x - n| ≤ 1 / 8 := by
  have h4ε : (0 : ℝ) < 4 * ctx.ε := mul_pos (by norm_num) ctx.hε
  have h4δ : (0 : ℝ) < 4 * ctx.δ := mul_pos (by norm_num) ctx.hδ
  obtain ⟨⟨v, s⟩, hs_eq⟩ := hmem
  obtain ⟨y_b, rfl⟩ := QuotientAddGroup.mk_surjective v
  set x_b : ℝ := (2 * s.1 - 1) / 8
  have hs0 : (0 : ℝ) ≤ s.1 := s.2.1; have hs1 : s.1 ≤ 1 := s.2.2
  have hxb_abs : |x_b| ≤ 1 / 8 :=
    abs_le.mpr ⟨by dsimp only [x_b]; linarith, by dsimp only [x_b]; linarith⟩
  set r_a : ℝ := ctx.sigma * (4 * ctx.ε * y)
  set ρ_b : ℝ := -ctx.sigma * (4 * ctx.δ * x_b)
  have hra_abs : |r_a| < 2 * ctx.ε := by
    dsimp only [r_a]; rw [abs_mul, ctx.abs_sigma, one_mul, abs_mul, abs_of_pos h4ε]
    nlinarith [ctx.hε]
  have hρb_abs : |ρ_b| < 2 * ctx.δ := by
    dsimp only [ρ_b]; rw [abs_mul, abs_neg, ctx.abs_sigma, one_mul, abs_mul, abs_of_pos h4δ]
    nlinarith [ctx.hδ]
  have hinter_mem : ctx.stripA ((x : AddCircle (1 : ℝ)), y) ∈
      geodesicCollarSet hg hγA hneA (2 * ctx.ε) ∩ geodesicCollarSet hg hγB hneB (2 * ctx.δ) := by
    refine ⟨⟨ctx.liftA x y, by
        change |geodesicCoordR ctx.hA _| < 2 * ctx.ε
        dsimp only [liftA]; rwa [geodesicCoordR_geodesicCoordInv],
      (ctx.stripA_apply_coe x y).symm⟩, ?_⟩
    rw [← hs_eq]
    refine ⟨geodesicCoordInv ctx.hB (ctx.sBExt ρ_b y_b, ρ_b), by
      change |geodesicCoordR ctx.hB _| < 2 * ctx.δ
      rwa [geodesicCoordR_geodesicCoordInv],
      (hyperbolicSurfaceProj_smul g hg ⟨δ₀, ctx.hδ₀⟩ _).symm.trans
        (ctx.collarB_apply_coe y_b s).symm⟩
  rw [ctx.hinter] at hinter_mem
  obtain ⟨_, ⟨p, hp, rfl⟩, hpeq⟩ := hinter_mem
  have hp1 : p.1 = r_a := by
    have h := (ctx.eq_of_proj_collarA
      (by rw [geodesicCoordR_crossCoordsHomeo_left]; exact abs_lt.mpr hp.1)
      (by dsimp only [liftA]; rwa [geodesicCoordR_geodesicCoordInv])
      (hpeq.trans (ctx.stripA_apply_coe x y))).1
    rw [geodesicCoordR_crossCoordsHomeo_left] at h
    dsimp only [liftA] at h; rw [geodesicCoordR_geodesicCoordInv] at h; exact h
  have hp2 : p.2 = ρ_b := by
    have hpb : hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (ctx.sB p.1 p.2, p.2)) =
        hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (ctx.sBExt ρ_b y_b, ρ_b)) := by
      calc hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (ctx.sB p.1 p.2, p.2))
          = hyperbolicSurfaceProj g hg (δ₀ • geodesicCoordInv ctx.hB (ctx.sB p.1 p.2, p.2)) :=
            (hyperbolicSurfaceProj_smul g hg ⟨δ₀, ctx.hδ₀⟩ _).symm
        _ = hyperbolicSurfaceProj g hg (ctx.Φ p) := by rw [ctx.smul_coordInv_B]
        _ = ctx.collarB ((y_b : AddCircle (1 : ℝ)), s) := hpeq.trans hs_eq.symm
        _ = hyperbolicSurfaceProj g hg (ctx.liftB x_b y_b) := ctx.collarB_apply_coe y_b s
        _ = hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (ctx.sBExt ρ_b y_b, ρ_b)) :=
            hyperbolicSurfaceProj_smul g hg ⟨δ₀, ctx.hδ₀⟩ _
    have h := (ctx.eq_of_proj_collarB
      (by rw [geodesicCoordR_geodesicCoordInv]; exact abs_lt.mpr hp.2)
      (by rwa [geodesicCoordR_geodesicCoordInv]) hpb).1
    rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_geodesicCoordInv] at h; exact h
  obtain ⟨_, n, hn⟩ := ctx.eq_of_proj_collarA
    (by dsimp only [liftA]; rwa [geodesicCoordR_geodesicCoordInv])
    (by rw [geodesicCoordR_crossCoordsHomeo_left]; exact abs_lt.mpr hp.1)
    ((ctx.stripA_apply_coe x y).symm.trans hpeq.symm)
  dsimp only [liftA] at hn
  rw [geodesicCoordS_geodesicCoordInv] at hn
  have hPhi_eq : geodesicCoordS ctx.hA (ctx.Φ p) = ctx.sAExt r_a x_b := by
    have hp_eq : p = (r_a, ρ_b) := Prod.ext hp1 hp2
    rw [hp_eq]
    have hxb_Icc := abs_le.mp (hxb_abs.trans (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4))
    exact (ctx.sAExt_of_mem_Icc r_a hxb_Icc.1 hxb_Icc.2).symm
  rw [hPhi_eq, ← ctx.sAExt_add_int] at hn
  have hx_eq : x = x_b + n := (ctx.strictMono_sAExt hra_abs.le).injective hn
  exact ⟨n, by rwa [hx_eq, add_sub_cancel_right]⟩

/-- Symmetric overlap characterization: `stripB (x, y)` lies in `Set.range collarA` (for
`|x| < 1/4`) only when `y` lies in `[-1/8, 1/8] (mod 1)`. -/
lemma stripB_mem_range_collarA_imp
    (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    {x y : ℝ} (hx : |x| < 1 / 4)
    (hmem : ctx.stripB (x, (y : AddCircle (1 : ℝ))) ∈ Set.range ctx.collarA) :
    ∃ (n : ℤ), |y - n| ≤ 1 / 8 := by
  have h4ε : (0 : ℝ) < 4 * ctx.ε := mul_pos (by norm_num) ctx.hε
  have h4δ : (0 : ℝ) < 4 * ctx.δ := mul_pos (by norm_num) ctx.hδ
  obtain ⟨⟨u, s⟩, hs_eq⟩ := hmem
  obtain ⟨x_a, rfl⟩ := QuotientAddGroup.mk_surjective u
  set y_a : ℝ := (2 * s.1 - 1) / 8
  have hs0 : (0 : ℝ) ≤ s.1 := s.2.1; have hs1 : s.1 ≤ 1 := s.2.2
  have hya_abs : |y_a| ≤ 1 / 8 :=
    abs_le.mpr ⟨by dsimp only [y_a]; linarith, by dsimp only [y_a]; linarith⟩
  set r_a : ℝ := ctx.sigma * (4 * ctx.ε * y_a)
  set ρ_b : ℝ := -ctx.sigma * (4 * ctx.δ * x)
  have hra_abs : |r_a| < 2 * ctx.ε := by
    dsimp only [r_a]; rw [abs_mul, ctx.abs_sigma, one_mul, abs_mul, abs_of_pos h4ε]
    nlinarith [ctx.hε]
  have hρb_abs : |ρ_b| < 2 * ctx.δ := by
    dsimp only [ρ_b]; rw [abs_mul, abs_neg, ctx.abs_sigma, one_mul, abs_mul, abs_of_pos h4δ]
    nlinarith [ctx.hδ]
  have hinter_mem : ctx.stripB (x, (y : AddCircle (1 : ℝ))) ∈
      geodesicCollarSet hg hγA hneA (2 * ctx.ε) ∩ geodesicCollarSet hg hγB hneB (2 * ctx.δ) := by
    refine ⟨?_, ⟨geodesicCoordInv ctx.hB (ctx.sBExt ρ_b y, ρ_b), by
      change |geodesicCoordR ctx.hB _| < 2 * ctx.δ
      rwa [geodesicCoordR_geodesicCoordInv],
      (hyperbolicSurfaceProj_smul g hg ⟨δ₀, ctx.hδ₀⟩ _).symm.trans
        (ctx.stripB_apply_coe x y).symm⟩⟩
    rw [← hs_eq]
    exact ⟨ctx.liftA x_a y_a, by
      change |geodesicCoordR ctx.hA _| < 2 * ctx.ε
      dsimp only [liftA]; rwa [geodesicCoordR_geodesicCoordInv],
      (ctx.collarA_apply_coe x_a s).symm⟩
  rw [ctx.hinter] at hinter_mem
  obtain ⟨_, ⟨p, hp, rfl⟩, hpeq⟩ := hinter_mem
  have hp1 : p.1 = r_a := by
    have h := (ctx.eq_of_proj_collarA
      (by rw [geodesicCoordR_crossCoordsHomeo_left]; exact abs_lt.mpr hp.1)
      (by dsimp only [liftA]; rwa [geodesicCoordR_geodesicCoordInv])
      ((hpeq.trans hs_eq.symm).trans (ctx.collarA_apply_coe x_a s))).1
    rw [geodesicCoordR_crossCoordsHomeo_left] at h
    dsimp only [liftA] at h; rw [geodesicCoordR_geodesicCoordInv] at h; exact h
  have hpb : hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (ctx.sB p.1 p.2, p.2)) =
      hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (ctx.sBExt ρ_b y, ρ_b)) := by
    calc hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (ctx.sB p.1 p.2, p.2))
        = hyperbolicSurfaceProj g hg (δ₀ • geodesicCoordInv ctx.hB (ctx.sB p.1 p.2, p.2)) :=
          (hyperbolicSurfaceProj_smul g hg ⟨δ₀, ctx.hδ₀⟩ _).symm
      _ = hyperbolicSurfaceProj g hg (ctx.Φ p) := by rw [ctx.smul_coordInv_B]
      _ = ctx.stripB (x, (y : AddCircle (1 : ℝ))) := hpeq
      _ = hyperbolicSurfaceProj g hg (ctx.liftB x y) := ctx.stripB_apply_coe x y
      _ = hyperbolicSurfaceProj g hg (geodesicCoordInv ctx.hB (ctx.sBExt ρ_b y, ρ_b)) :=
          hyperbolicSurfaceProj_smul g hg ⟨δ₀, ctx.hδ₀⟩ _
  have hp2 : p.2 = ρ_b := by
    have h := (ctx.eq_of_proj_collarB
      (by rw [geodesicCoordR_geodesicCoordInv]; exact abs_lt.mpr hp.2)
      (by rwa [geodesicCoordR_geodesicCoordInv]) hpb).1
    rw [geodesicCoordR_geodesicCoordInv, geodesicCoordR_geodesicCoordInv] at h; exact h
  obtain ⟨_, n, hn⟩ := ctx.eq_of_proj_collarB
    (by rwa [geodesicCoordR_geodesicCoordInv])
    (by rw [geodesicCoordR_geodesicCoordInv]; exact abs_lt.mpr hp.2) hpb.symm
  rw [geodesicCoordS_geodesicCoordInv, geodesicCoordS_geodesicCoordInv] at hn
  have hPhi_eq : ctx.sB p.1 p.2 = ctx.sBExt ρ_b y_a := by
    have hp_eq : p = (r_a, ρ_b) := Prod.ext hp1 hp2
    rw [hp_eq]
    have hya_Icc := abs_le.mp (hya_abs.trans (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4))
    exact (ctx.sBExt_of_mem_Icc ρ_b hya_Icc.1 hya_Icc.2).symm
  rw [hPhi_eq, ← ctx.sBExt_add_int] at hn
  have hy_eq : y = y_a + n := (ctx.strictMono_sBExt hρb_abs.le).injective hn
  exact ⟨n, by rwa [hy_eq, add_sub_cancel_right]⟩

end OneCrossRibbon

end RibbonPlumbing

end TopologicalSpace
