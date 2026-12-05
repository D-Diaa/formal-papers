module

public import PaperLib.Analysis.NonlinearKineticDecoupling.DepauwVortex
public import PaperLib.Analysis.NonlinearKineticDecoupling.DiPernaLions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Square-Tiled Depauw Cellular Vortex Fields and Slab Transport

Under standard Lean axioms, tiling of the unit-square Depauw quarter-turn vortex
`MeasureTheory.depauwUnitVortex`
over an arbitrary shifted square lattice of side length $L > 0$ with tile signs
$\sigma : \mathbb{Z} \times \mathbb{Z} \to [-1, 1]$ and angular speed parameter
$\alpha \in \mathbb{R}$.

## Main declarations

- `MeasureTheory.depauwTileAff`, `MeasureTheory.depauwTileIdx0`, `MeasureTheory.depauwTileIdx1`,
  `MeasureTheory.depauwTileLoc`, `MeasureTheory.depauwTileOpen`.
- `MeasureTheory.depauwTiledField`, `MeasureTheory.depauwTiledFlow`.
- `MeasureTheory.norm_depauwTiledField_le`, `MeasureTheory.measurable_depauwTiledField`,
  `MeasureTheory.measurable_depauwTiledFlow`.
- `MeasureTheory.depauwTiled_slab_transport_eq`: exact spacetime slab transport identity for any
  bounded measurable terminal datum and $C^1$ compactly supported test function.
- `MeasureTheory.hasWeakDivergence_depauwTiledField`: distributional incompressibility
  $\mathrm{div}\, b = 0$ on $\mathbb{R}^2$.
-/

public section

open Filter Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

namespace MeasureTheory

section TiledVortex

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def e2Mk (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

private lemma e2Mk_apply_zero (a b : ℝ) : e2Mk a b 0 = a := rfl

private lemma e2Mk_apply_one (a b : ℝ) : e2Mk a b 1 = b := rfl

private lemma continuous_e2Mk : Continuous (fun p : ℝ × ℝ ↦ e2Mk p.1 p.2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])

private noncomputable def e2MeasEquiv : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

private lemma e2MeasEquiv_symm_apply (p : ℝ × ℝ) : e2MeasEquiv.symm p = e2Mk p.1 p.2 := by
  ext i; fin_cases i <;> rfl

private lemma volume_preserving_e2MeasEquiv :
    MeasurePreserving e2MeasEquiv (volume : Measure E2) (volume.prod volume) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma setIntegral_e2_box {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E2 → F) (s t : Set ℝ) :
    ∫ x in {x : E2 | x 0 ∈ s ∧ x 1 ∈ t}, f x =
      ∫ p in s ×ˢ t, f (e2Mk p.1 p.2) ∂(volume.prod volume) := by
  have hpre : e2MeasEquiv.symm ⁻¹' {x : E2 | x 0 ∈ s ∧ x 1 ∈ t} = s ×ˢ t := by
    ext ⟨a, b⟩; simp [e2MeasEquiv_symm_apply, e2Mk]
  rw [← hpre]
  simpa [e2MeasEquiv_symm_apply] using
    (volume_preserving_e2MeasEquiv.symm.setIntegral_preimage_emb
      e2MeasEquiv.symm.measurableEmbedding f {x : E2 | x 0 ∈ s ∧ x 1 ∈ t}).symm

private lemma integrableOn_Ioo_of_bound {f : ℝ → ℝ} {a b C : ℝ} (hm : Measurable f)
    (hb : ∀ x ∈ Set.Ioo a b, |f x| ≤ C) : IntegrableOn f (Set.Ioo a b) volume :=
  Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C))
    hm.aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
      simpa [Real.norm_eq_abs] using hb x hx)

private lemma integrable_Ioo_prod_of_bound {a b c d C : ℝ} {f : ℝ × ℝ → ℝ} (hm : Measurable f)
    (hb : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo c d, |f (x, y)| ≤ C) :
    Integrable f ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo c d))) := by
  have : IsFiniteMeasure
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo c d))) :=
    ⟨by rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
          Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top⟩
  refine Integrable.mono' (integrable_const C) hm.aestronglyMeasurable ?_
  rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
  exact ae_of_all _ fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by simpa [Real.norm_eq_abs] using hb x hx y hy

/-- Derivative formulas and joint continuity for the time derivative and spatial gradient of a
$C^1$ spacetime function $\psi : \mathbb{R} \times \mathbb{R}^2 \to \mathbb{R}$. -/
theorem contDiff_spacetime_derivs_e2 {ψ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) :
    (∀ t y, deriv (fun s ↦ ψ (s, y)) t = fderiv ℝ ψ (t, y) (1, 0)) ∧
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ deriv (fun s ↦ ψ (s, p.2)) p.1) ∧
    (∀ t y, ∇ (fun z ↦ ψ (t, z)) y =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
        ((fderiv ℝ ψ (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))))) ∧
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ∇ (fun z ↦ ψ (p.1, z)) p.2) := by
  have hfd : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  have hdt : ∀ t y, deriv (fun s ↦ ψ (s, y)) t = fderiv ℝ ψ (t, y) (1, 0) := fun t y ↦
    ((hψ.differentiable one_ne_zero (t, y)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv
  have hgrad : ∀ t y, ∇ (fun z ↦ ψ (t, z)) y =
      (InnerProductSpace.toDual ℝ E2).symm
        ((fderiv ℝ ψ (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E2)) := fun t y ↦ by
    have hcomp : HasFDerivAt (fun z : E2 ↦ ψ (t, z))
        ((fderiv ℝ ψ (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E2)) y :=
      (hψ.differentiable one_ne_zero (t, y)).hasFDerivAt.comp y
        ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
    change (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ (fun z ↦ ψ (t, z)) y) = _
    rw [hcomp.fderiv]
  refine ⟨hdt, ?_, hgrad, ?_⟩
  · rw [show (fun p : ℝ × E2 ↦ deriv (fun s ↦ ψ (s, p.2)) p.1) =
        fun p ↦ fderiv ℝ ψ p (1, 0) from funext fun ⟨t, y⟩ ↦ hdt t y]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E2))).continuous.comp hfd
  · rw [show (fun p : ℝ × E2 ↦ ∇ (fun z ↦ ψ (p.1, z)) p.2) = fun p ↦
        (InnerProductSpace.toDual ℝ E2).symm
          ((ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ ℝ E2)) (fderiv ℝ ψ p))
        from funext fun ⟨t, y⟩ ↦ hgrad t y]
    exact (InnerProductSpace.toDual ℝ E2).symm.continuous.comp
      ((ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ ℝ E2)).continuous.comp hfd)

/-- Affine map carrying the unit square $[-1/2, 1/2]^2$ onto the $(m, n)$-tile of side length $L$
anchored at origin $o$. -/
@[expose] noncomputable def depauwTileAff (L : ℝ) (o : EuclideanSpace ℝ (Fin 2)) (m n : ℤ)
    (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![o 0 + ((m : ℝ) + 1 / 2) * L, o 1 + ((n : ℝ) + 1 / 2) * L] + L • y

/-- Definitional unfolding lemma for `depauwTileAff`. -/
theorem depauwTileAff_def (L : ℝ) (o : EuclideanSpace ℝ (Fin 2)) (m n : ℤ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    depauwTileAff L o m n y =
      WithLp.toLp 2 ![o 0 + ((m : ℝ) + 1 / 2) * L, o 1 + ((n : ℝ) + 1 / 2) * L] + L • y := rfl

/-- First coordinate of `depauwTileAff`. -/
@[simp]
theorem depauwTileAff_apply_zero (L : ℝ) (o : EuclideanSpace ℝ (Fin 2)) (m n : ℤ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    depauwTileAff L o m n y 0 = o 0 + ((m : ℝ) + 1 / 2 + y 0) * L := by
  simp [depauwTileAff]; ring

/-- Second coordinate of `depauwTileAff`. -/
@[simp]
theorem depauwTileAff_apply_one (L : ℝ) (o : EuclideanSpace ℝ (Fin 2)) (m n : ℤ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    depauwTileAff L o m n y 1 = o 1 + ((n : ℝ) + 1 / 2 + y 1) * L := by
  simp [depauwTileAff]; ring

/-- Horizontal tile index $\lfloor (x_0 - o_0) / L \rfloor$ in the square lattice. -/
@[expose] noncomputable def depauwTileIdx0 (L : ℝ) (o x : EuclideanSpace ℝ (Fin 2)) : ℤ :=
  ⌊(x 0 - o 0) / L⌋

/-- Definitional unfolding lemma for `depauwTileIdx0`. -/
theorem depauwTileIdx0_def (L : ℝ) (o x : EuclideanSpace ℝ (Fin 2)) :
    depauwTileIdx0 L o x = ⌊(x 0 - o 0) / L⌋ := rfl

/-- Vertical tile index $\lfloor (x_1 - o_1) / L \rfloor$ in the square lattice. -/
@[expose] noncomputable def depauwTileIdx1 (L : ℝ) (o x : EuclideanSpace ℝ (Fin 2)) : ℤ :=
  ⌊(x 1 - o 1) / L⌋

/-- Definitional unfolding lemma for `depauwTileIdx1`. -/
theorem depauwTileIdx1_def (L : ℝ) (o x : EuclideanSpace ℝ (Fin 2)) :
    depauwTileIdx1 L o x = ⌊(x 1 - o 1) / L⌋ := rfl

/-- Local centered coordinates in $[-1/2, 1/2)^2$ inside the tile containing $x$. -/
@[expose] noncomputable def depauwTileLoc (L : ℝ) (o x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(x 0 - o 0) / L - (depauwTileIdx0 L o x : ℝ) - 1 / 2,
                  (x 1 - o 1) / L - (depauwTileIdx1 L o x : ℝ) - 1 / 2]

/-- Definitional unfolding lemma for `depauwTileLoc`. -/
theorem depauwTileLoc_def (L : ℝ) (o x : EuclideanSpace ℝ (Fin 2)) :
    depauwTileLoc L o x =
      WithLp.toLp 2 ![(x 0 - o 0) / L - (depauwTileIdx0 L o x : ℝ) - 1 / 2,
                      (x 1 - o 1) / L - (depauwTileIdx1 L o x : ℝ) - 1 / 2] := rfl

/-- First coordinate of `depauwTileLoc`. -/
@[simp]
theorem depauwTileLoc_apply_zero (L : ℝ) (o x : EuclideanSpace ℝ (Fin 2)) :
    depauwTileLoc L o x 0 = (x 0 - o 0) / L - (depauwTileIdx0 L o x : ℝ) - 1 / 2 := rfl

/-- Second coordinate of `depauwTileLoc`. -/
@[simp]
theorem depauwTileLoc_apply_one (L : ℝ) (o x : EuclideanSpace ℝ (Fin 2)) :
    depauwTileLoc L o x 1 = (x 1 - o 1) / L - (depauwTileIdx1 L o x : ℝ) - 1 / 2 := rfl

/-- Open $(m, n)$-tile of side length $L$ anchored at origin $o$. -/
@[expose] noncomputable def depauwTileOpen (L : ℝ) (o : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) |
    x 0 ∈ Set.Ioo (o 0 + (m : ℝ) * L) (o 0 + ((m : ℝ) + 1) * L) ∧
    x 1 ∈ Set.Ioo (o 1 + (n : ℝ) * L) (o 1 + ((n : ℝ) + 1) * L)}

/-- Definitional unfolding lemma for `depauwTileOpen`. -/
theorem depauwTileOpen_def (L : ℝ) (o : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) :
    depauwTileOpen L o m n =
      {x : EuclideanSpace ℝ (Fin 2) |
        x 0 ∈ Set.Ioo (o 0 + (m : ℝ) * L) (o 0 + ((m : ℝ) + 1) * L) ∧
        x 1 ∈ Set.Ioo (o 1 + (n : ℝ) * L) (o 1 + ((n : ℝ) + 1) * L)} := rfl

/-- Membership characterization for `depauwTileOpen`. -/
@[simp, grind =]
theorem mem_depauwTileOpen_iff (L : ℝ) (o : EuclideanSpace ℝ (Fin 2)) (m n : ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ depauwTileOpen L o m n ↔
      x 0 ∈ Set.Ioo (o 0 + (m : ℝ) * L) (o 0 + ((m : ℝ) + 1) * L) ∧
      x 1 ∈ Set.Ioo (o 1 + (n : ℝ) * L) (o 1 + ((n : ℝ) + 1) * L) := Iff.rfl

/-- Square-tiled cellular vortex vector field with tile size $L$, origin $o$, tile signs $\sigma$,
and angular speed $\alpha$. -/
@[expose] noncomputable def depauwTiledField (L : ℝ) (o : EuclideanSpace ℝ (Fin 2))
    (σ : ℤ → ℤ → ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (σ (depauwTileIdx0 L o x) (depauwTileIdx1 L o x) * α * L) •
    depauwUnitVortex (depauwTileLoc L o x)

/-- Definitional unfolding lemma for `depauwTiledField`. -/
theorem depauwTiledField_def (L : ℝ) (o : EuclideanSpace ℝ (Fin 2)) (σ : ℤ → ℤ → ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    depauwTiledField L o σ α x =
      (σ (depauwTileIdx0 L o x) (depauwTileIdx1 L o x) * α * L) •
        depauwUnitVortex (depauwTileLoc L o x) := rfl

/-- Exact measure-preserving flow of `depauwTiledField` on $\mathbb{R}^2$. -/
@[expose] noncomputable def depauwTiledFlow (L : ℝ) (o : EuclideanSpace ℝ (Fin 2))
    (σ : ℤ → ℤ → ℝ) (α s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let m := depauwTileIdx0 L o x
  let n := depauwTileIdx1 L o x
  depauwTileAff L o m n (depauwUnitFlow (σ m n * α * s) (depauwTileLoc L o x))

/-- Definitional unfolding lemma for `depauwTiledFlow`. -/
theorem depauwTiledFlow_def (L : ℝ) (o : EuclideanSpace ℝ (Fin 2)) (σ : ℤ → ℤ → ℝ) (α s : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    depauwTiledFlow L o σ α s x =
      depauwTileAff L o (depauwTileIdx0 L o x) (depauwTileIdx1 L o x)
        (depauwUnitFlow (σ (depauwTileIdx0 L o x) (depauwTileIdx1 L o x) * α * s)
          (depauwTileLoc L o x)) := rfl

/-- Pointwise norm bound for `depauwTiledField`. -/
theorem norm_depauwTiledField_le {L α : ℝ} {o : EuclideanSpace ℝ (Fin 2)} {σ : ℤ → ℤ → ℝ}
    (hL : 0 ≤ L) (hσ : ∀ m n, |σ m n| ≤ 1) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖depauwTiledField L o σ α x‖ ≤ (1 / 2) * |α| * L := by
  unfold depauwTiledField
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hL]
  calc |σ _ _| * |α| * L * ‖depauwUnitVortex _‖
      ≤ 1 * |α| * L * (1 / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hσ _ _) (abs_nonneg _)) hL)
          (norm_depauwUnitVortex_le _) (norm_nonneg _) (by positivity)
    _ = (1 / 2) * |α| * L := by ring

private lemma measurable_tileIdx0 (L : ℝ) (o : E2) : Measurable (depauwTileIdx0 L o) :=
  Int.measurable_floor.comp
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.sub measurable_const).div_const L)

private lemma measurable_tileIdx1 (L : ℝ) (o : E2) : Measurable (depauwTileIdx1 L o) :=
  Int.measurable_floor.comp
    (((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.sub measurable_const).div_const L)

private lemma measurable_tileLoc (L : ℝ) (o : E2) : Measurable (depauwTileLoc L o) :=
  continuous_e2Mk.measurable.comp
    ((((((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.sub measurable_const).div_const L)
      |>.sub (measurable_from_top.comp (measurable_tileIdx0 L o))).sub measurable_const).prodMk
     (((((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.sub measurable_const).div_const L)
      |>.sub (measurable_from_top.comp (measurable_tileIdx1 L o))).sub measurable_const))

private lemma measurable_pair_int_fun {α : Type*} [MeasurableSpace α] {f g : α → ℤ}
    (hf : Measurable f) (hg : Measurable g) (σ : ℤ → ℤ → ℝ) :
    Measurable (fun x ↦ σ (f x) (g x)) :=
  (measurable_of_countable (fun p : ℤ × ℤ ↦ σ p.1 p.2)).comp (hf.prodMk hg)

/-- Measurability of `depauwTiledField`. -/
theorem measurable_depauwTiledField (L : ℝ) (o : EuclideanSpace ℝ (Fin 2)) (σ : ℤ → ℤ → ℝ)
    (α : ℝ) : Measurable (depauwTiledField L o σ α) := by
  unfold depauwTiledField
  exact (((measurable_pair_int_fun (measurable_tileIdx0 L o) (measurable_tileIdx1 L o) σ).mul
      measurable_const).mul measurable_const).smul
    (measurable_depauwUnitVortex.comp (measurable_tileLoc L o))

/-- Joint measurability of `depauwTiledFlow`. -/
theorem measurable_depauwTiledFlow (L : ℝ) (o : EuclideanSpace ℝ (Fin 2)) (σ : ℤ → ℤ → ℝ)
    (α : ℝ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ depauwTiledFlow L o σ α p.1 p.2) := by
  have hm : Measurable (fun p : ℝ × E2 ↦ depauwTileIdx0 L o p.2) :=
    (measurable_tileIdx0 L o).comp measurable_snd
  have hn : Measurable (fun p : ℝ × E2 ↦ depauwTileIdx1 L o p.2) :=
    (measurable_tileIdx1 L o).comp measurable_snd
  have hσ := measurable_pair_int_fun hm hn σ
  have hfl : Measurable (fun p : ℝ × E2 ↦
      depauwUnitFlow ((σ (depauwTileIdx0 L o p.2) (depauwTileIdx1 L o p.2) * α) * p.1)
        (depauwTileLoc L o p.2)) :=
    measurable_depauwUnitFlow.comp
      (((hσ.mul (measurable_const (a := α))).mul measurable_fst).prodMk
        ((measurable_tileLoc L o).comp measurable_snd))
  unfold depauwTiledFlow depauwTileAff
  exact (continuous_e2Mk.measurable.comp
    ((measurable_const.add (((measurable_from_top.comp hm).add measurable_const).mul
        measurable_const)).prodMk
     (measurable_const.add (((measurable_from_top.comp hn).add measurable_const).mul
        measurable_const)))).add ((continuous_const_smul L).measurable.comp hfl)

/-- Openness of `depauwTileOpen`. -/
theorem isOpen_depauwTileOpen (L : ℝ) (o : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) :
    IsOpen (depauwTileOpen L o m n) :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
  (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)

private lemma measurableSet_tileOpen (L : ℝ) (o : E2) (m n : ℤ) :
    MeasurableSet (depauwTileOpen L o m n) :=
  (isOpen_depauwTileOpen L o m n).measurableSet

private lemma volume_tileOpen_lt_top (L : ℝ) (o : E2) (m n : ℤ) :
    volume (depauwTileOpen L o m n) < ∞ := by
  have hpre : e2MeasEquiv.symm ⁻¹' depauwTileOpen L o m n =
      Set.Ioo (o 0 + (m : ℝ) * L) (o 0 + ((m : ℝ) + 1) * L) ×ˢ
      Set.Ioo (o 1 + (n : ℝ) * L) (o 1 + ((n : ℝ) + 1) * L) := by
    ext ⟨a, b⟩; simp [depauwTileOpen, e2MeasEquiv_symm_apply, e2Mk]
  rw [← volume_preserving_e2MeasEquiv.symm.measure_preimage
      (measurableSet_tileOpen L o m n).nullMeasurableSet, hpre, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top

/-- Any coordinate hyperplane $\{x \in \mathbb{R}^2 : x_i = c\}$ has two-dimensional Lebesgue
measure zero. -/
theorem volume_coord_eq_zero_e2 (i : Fin 2) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 2) | x i = c} = 0 := by
  have hm : MeasurableSet {x : E2 | x i = c} :=
    measurableSet_eq_fun (EuclideanSpace.proj i).continuous.measurable measurable_const
  rw [← volume_preserving_e2MeasEquiv.symm.measure_preimage hm.nullMeasurableSet]
  fin_cases i
  · have hpre : e2MeasEquiv.symm ⁻¹' {x : E2 | x 0 = c} = ({c} : Set ℝ) ×ˢ Set.univ := by
      ext ⟨a, b⟩; simp [e2MeasEquiv_symm_apply, e2Mk]
    change (volume.prod volume) (e2MeasEquiv.symm ⁻¹' {x : E2 | x 0 = c}) = 0
    rw [hpre, Measure.prod_prod, Real.volume_singleton, zero_mul]
  · have hpre : e2MeasEquiv.symm ⁻¹' {x : E2 | x 1 = c} = Set.univ ×ˢ ({c} : Set ℝ) := by
      ext ⟨a, b⟩; simp [e2MeasEquiv_symm_apply, e2Mk]
    change (volume.prod volume) (e2MeasEquiv.symm ⁻¹' {x : E2 | x 1 = c}) = 0
    rw [hpre, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- On the open unit square, `depauwTileAff` recovers tile indices $(m, n)$ and local
coordinate $y$. -/
theorem depauwTileIdx_tileAff {L : ℝ} {o : EuclideanSpace ℝ (Fin 2)} {m n : ℤ}
    {y : EuclideanSpace ℝ (Fin 2)} (hL : 0 < L) (hy : y ∈ depauwUnitOpenSquare) :
    depauwTileIdx0 L o (depauwTileAff L o m n y) = m ∧
    depauwTileIdx1 L o (depauwTileAff L o m n y) = n ∧
    depauwTileLoc L o (depauwTileAff L o m n y) = y := by
  have h0 : (depauwTileAff L o m n y 0 - o 0) / L = (m : ℝ) + 1 / 2 + y 0 := by
    rw [depauwTileAff_apply_zero]; field_simp; ring
  have h1 : (depauwTileAff L o m n y 1 - o 1) / L = (n : ℝ) + 1 / 2 + y 1 := by
    rw [depauwTileAff_apply_one]; field_simp; ring
  have hm : depauwTileIdx0 L o (depauwTileAff L o m n y) = m := by
    unfold depauwTileIdx0; rw [h0]
    exact Int.floor_eq_iff.mpr ⟨by linarith [(abs_lt.mp hy.1).1], by linarith [(abs_lt.mp hy.1).2]⟩
  have hn : depauwTileIdx1 L o (depauwTileAff L o m n y) = n := by
    unfold depauwTileIdx1; rw [h1]
    exact Int.floor_eq_iff.mpr ⟨by linarith [(abs_lt.mp hy.2).1], by linarith [(abs_lt.mp hy.2).2]⟩
  refine ⟨hm, hn, ?_⟩
  unfold depauwTileLoc; rw [h0, h1, hm, hn]; ext i; fin_cases i <;> (simp; ring)

private lemma integral_Ioo_affine {L c : ℝ} (hL : 0 < L) (h : ℝ → ℝ) :
    ∫ u in Set.Ioo (c - L / 2) (c + L / 2), h u =
      L * ∫ y in Set.Ioo (-1 / 2 : ℝ) (1 / 2), h (c + L * y) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : c - L / 2 ≤ c + L / 2),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have hc := intervalIntegral.integral_comp_mul_add (f := h) (a := -1 / 2) (b := 1 / 2)
    (c := L) (d := c) hL.ne'
  simp only [show L * (-1 / 2) + c = c - L / 2 by ring,
    show L * (1 / 2) + c = c + L / 2 by ring, smul_eq_mul] at hc
  rw [show (fun y : ℝ ↦ h (c + L * y)) = fun y ↦ h (L * y + c) from funext fun y ↦ by congr 1; ring,
    hc, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

private lemma setIntegral_tileOpen_eq {L C : ℝ} {o : E2} {m n : ℤ} {f : E2 → ℝ}
    (hL : 0 < L) (hfm : Measurable f) (hfC : ∀ x ∈ depauwTileOpen L o m n, |f x| ≤ C) :
    ∫ x in depauwTileOpen L o m n, f x =
      (L * L) * ∫ y in depauwUnitOpenSquare, f (depauwTileAff L o m n y) := by
  set c₀ := o 0 + ((m : ℝ) + 1 / 2) * L; set c₁ := o 1 + ((n : ℝ) + 1 / 2) * L
  have hT : depauwTileOpen L o m n =
      {x : E2 | x 0 ∈ Set.Ioo (c₀ - L / 2) (c₀ + L / 2) ∧
                x 1 ∈ Set.Ioo (c₁ - L / 2) (c₁ + L / 2)} := by
    ext x; simp only [depauwTileOpen, c₀, c₁, Set.mem_ofPred_eq,
      show o 0 + ((m : ℝ) + 1 / 2) * L - L / 2 = o 0 + (m : ℝ) * L by ring,
      show o 0 + ((m : ℝ) + 1 / 2) * L + L / 2 = o 0 + ((m : ℝ) + 1) * L by ring,
      show o 1 + ((n : ℝ) + 1 / 2) * L - L / 2 = o 1 + (n : ℝ) * L by ring,
      show o 1 + ((n : ℝ) + 1 / 2) * L + L / 2 = o 1 + ((n : ℝ) + 1) * L by ring]
  have hU : depauwUnitOpenSquare =
      {y : E2 | y 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧ y 1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)} := by
    ext y; simp [mem_depauwUnitOpenSquare_iff, abs_lt, neg_div]
  have haff_cont : Continuous (depauwTileAff L o m n) :=
    continuous_const.add (continuous_const_smul L)
  have hiL := integrable_Ioo_prod_of_bound (C := C) (a := c₀ - L / 2) (b := c₀ + L / 2)
    (c := c₁ - L / 2) (d := c₁ + L / 2) (f := fun p : ℝ × ℝ ↦ f (e2Mk p.1 p.2))
    (hfm.comp continuous_e2Mk.measurable)
    fun a ha b hb ↦ hfC (e2Mk a b) (by rw [hT]; exact ⟨ha, hb⟩)
  have hiR := integrable_Ioo_prod_of_bound (C := C) (a := -1 / 2) (b := 1 / 2)
    (c := -1 / 2) (d := 1 / 2) (f := fun p : ℝ × ℝ ↦ f (depauwTileAff L o m n (e2Mk p.1 p.2)))
    (hfm.comp (haff_cont.comp continuous_e2Mk).measurable)
    fun a ha b hb ↦ hfC (depauwTileAff L o m n (e2Mk a b)) (by
      rw [hT]
      refine ⟨?_, ?_⟩
      · rw [depauwTileAff_apply_zero, e2Mk_apply_zero]
        dsimp only [c₀]; constructor <;> nlinarith [ha.1, ha.2]
      · rw [depauwTileAff_apply_one, e2Mk_apply_one]
        dsimp only [c₁]; constructor <;> nlinarith [hb.1, hb.2])
  rw [hT, setIntegral_e2_box, ← Measure.prod_restrict, integral_prod _ hiL,
    hU, setIntegral_e2_box, ← Measure.prod_restrict, integral_prod _ hiR]
  simp_rw [integral_Ioo_affine hL, integral_const_mul]
  rw [← mul_assoc]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun y₀ _ ↦
    setIntegral_congr_fun measurableSet_Ioo fun y₁ _ ↦ ?_
  congr 1; ext i; fin_cases i
  · simp [depauwTileAff, e2Mk, c₀]
  · simp [depauwTileAff, e2Mk, c₁]

private lemma integral_eq_sum_tileOpen {L R C : ℝ} {o : E2} (hL : 0 < L)
    {N : ℕ} (hN0 : |o 0| + max R 0 + 1 < (N : ℝ) * L)
    (hN1 : |o 1| + max R 0 + 1 < (N : ℝ) * L)
    {f : E2 → ℝ} (hfm : Measurable f) (hfC : ∀ x, |f x| ≤ C)
    (hvan : ∀ x : E2, R < max |x 0| |x 1| → f x = 0) :
    ∫ x : E2, f x = ∑ p ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1) ×ˢ
        Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), ∫ x in depauwTileOpen L o p.1 p.2, f x := by
  set G : Finset (ℤ × ℤ) :=
    Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1) ×ˢ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)
  have hi_tile : ∀ p ∈ G, IntegrableOn f (depauwTileOpen L o p.1 p.2) volume := fun p _ ↦
    Integrable.mono' (integrableOn_const (hs := (volume_tileOpen_lt_top L o p.1 p.2).ne)
      (C := C)) hfm.aestronglyMeasurable.restrict
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hfC x)
  have hdisj : (G : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ depauwTileOpen L o p.1 p.2) := by
    intro p _ q _ hpq; refine Set.disjoint_left.mpr fun x hxp hxq ↦ hpq ?_
    ext
    · have h1 : p.1 < q.1 + 1 := by
        exact_mod_cast (by nlinarith [hxp.1.1, hxq.1.2] : (p.1 : ℝ) < (q.1 : ℝ) + 1)
      have h2 : q.1 < p.1 + 1 := by
        exact_mod_cast (by nlinarith [hxq.1.1, hxp.1.2] : (q.1 : ℝ) < (p.1 : ℝ) + 1)
      omega
    · have h1 : p.2 < q.2 + 1 := by
        exact_mod_cast (by nlinarith [hxp.2.1, hxq.2.2] : (p.2 : ℝ) < (q.2 : ℝ) + 1)
      have h2 : q.2 < p.2 + 1 := by
        exact_mod_cast (by nlinarith [hxq.2.1, hxp.2.2] : (q.2 : ℝ) < (p.2 : ℝ) + 1)
      omega
  set S := ⋃ p ∈ G, depauwTileOpen L o p.1 p.2
  have hS_m : MeasurableSet S :=
    Finset.measurableSet_biUnion G fun p _ ↦ measurableSet_tileOpen L o p.1 p.2
  have hae : f =ᵐ[volume] S.indicator f := by
    set Lines : Set E2 := (⋃ k : ℤ, {x : E2 | x 0 = o 0 + (k : ℝ) * L}) ∪
      (⋃ k : ℤ, {x : E2 | x 1 = o 1 + (k : ℝ) * L})
    have hLnull : volume Lines = 0 := measure_union_null
      (measure_iUnion_null fun _ ↦ volume_coord_eq_zero_e2 0 _)
      (measure_iUnion_null fun _ ↦ volume_coord_eq_zero_e2 1 _)
    filter_upwards [ae_iff.mpr (by simpa using hLnull : volume {x | ¬ x ∉ Lines} = 0)] with x hxL
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS]
    · rw [Set.indicator_of_notMem hxS]; apply hvan; by_contra hle; have hle' := not_lt.mp hle
      have h0 : |x 0| ≤ max R 0 := (le_max_left _ _).trans (hle'.trans (le_max_left _ _))
      have h1 : |x 1| ≤ max R 0 := (le_max_right _ _).trans (hle'.trans (le_max_left _ _))
      set m := depauwTileIdx0 L o x; set n := depauwTileIdx1 L o x
      have hm_lt : (m : ℝ) < (x 0 - o 0) / L := lt_of_le_of_ne (Int.floor_le _) fun heq ↦
        hxL (Or.inl (Set.mem_iUnion.mpr ⟨m, by
          change x 0 = o 0 + (m : ℝ) * L; rw [heq]; field_simp; ring⟩))
      have hn_lt : (n : ℝ) < (x 1 - o 1) / L := lt_of_le_of_ne (Int.floor_le _) fun heq ↦
        hxL (Or.inr (Set.mem_iUnion.mpr ⟨n, by
          change x 1 = o 1 + (n : ℝ) * L; rw [heq]; field_simp; ring⟩))
      have hm_hi : (x 0 - o 0) / L < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have hn_hi : (x 1 - o 1) / L < (n : ℝ) + 1 := Int.lt_floor_add_one _
      have hmx_lo : -(N : ℝ) < (x 0 - o 0) / L := by
        rw [lt_div_iff₀ hL]; linarith [(abs_le.mp h0).1, (abs_le.mp (le_refl |o 0|)).2]
      have hmx_hi : (x 0 - o 0) / L < (N : ℝ) := by
        rw [div_lt_iff₀ hL]; linarith [(abs_le.mp h0).2, (abs_le.mp (le_refl |o 0|)).1]
      have hnx_lo : -(N : ℝ) < (x 1 - o 1) / L := by
        rw [lt_div_iff₀ hL]; linarith [(abs_le.mp h1).1, (abs_le.mp (le_refl |o 1|)).2]
      have hnx_hi : (x 1 - o 1) / L < (N : ℝ) := by
        rw [div_lt_iff₀ hL]; linarith [(abs_le.mp h1).2, (abs_le.mp (le_refl |o 1|)).1]
      have hmG : m ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1) := Finset.mem_Icc.mpr
        ⟨Int.le_floor.mpr (by push_cast; linarith),
         by have : m < (N : ℤ) := Int.floor_lt.mpr (by push_cast; exact hmx_hi); omega⟩
      have hnG : n ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1) := Finset.mem_Icc.mpr
        ⟨Int.le_floor.mpr (by push_cast; linarith),
         by have : n < (N : ℤ) := Int.floor_lt.mpr (by push_cast; exact hnx_hi); omega⟩
      refine hxS (Set.mem_biUnion (x := (m, n)) (Finset.mem_product.mpr ⟨hmG, hnG⟩) ?_)
      change x 0 ∈ Set.Ioo (o 0 + (m : ℝ) * L) (o 0 + ((m : ℝ) + 1) * L) ∧
             x 1 ∈ Set.Ioo (o 1 + (n : ℝ) * L) (o 1 + ((n : ℝ) + 1) * L)
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [lt_div_iff₀ hL] at hm_lt; linarith
      · rw [div_lt_iff₀ hL] at hm_hi; linarith
      · rw [lt_div_iff₀ hL] at hn_lt; linarith
      · rw [div_lt_iff₀ hL] at hn_hi; linarith
  rw [integral_congr_ae hae, integral_indicator hS_m,
    integral_biUnion_finset G (fun p _ ↦ measurableSet_tileOpen L o p.1 p.2) hdisj hi_tile]

private noncomputable def tiledIntegrand (b L α : ℝ) (o : E2) (σ : ℤ → ℤ → ℝ)
    (g : E2 → ℝ) (ψ : ℝ × E2 → ℝ) (t : ℝ) (x : E2) : ℝ :=
  g (depauwTiledFlow L o σ α (b - t) x) *
    (deriv (fun s ↦ ψ (s, x)) t +
      ⟪depauwTiledField L o σ α x, ∇ (fun z ↦ ψ (t, z)) x⟫_ℝ)

private lemma tiledVortex_singleTile_eq {a b L α Cg : ℝ} {o : E2} {σ : ℤ → ℤ → ℝ}
    (hab : a ≤ b) (hL : 0 < L)
    {g : E2 → ℝ} (hgm : Measurable g) (hgC : ∀ x, |g x| ≤ Cg)
    {ψ : ℝ × E2 → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {Ctot Cend : ℝ}
    (hF_m : Measurable (Function.uncurry (tiledIntegrand b L α o σ g ψ)))
    (hbd_tot : ∀ t ∈ Set.Ioo a b, ∀ x : E2, |tiledIntegrand b L α o σ g ψ t x| ≤ Ctot)
    (hbd_end : ∀ t ∈ Set.Icc a b, ∀ (F : E2 → E2) (x : E2), |g (F x) * ψ (t, x)| ≤ Cend)
    (m n : ℤ) :
    ∫ t in Set.Ioo a b, ∫ x in depauwTileOpen L o m n, tiledIntegrand b L α o σ g ψ t x =
      (∫ x in depauwTileOpen L o m n, g x * ψ (b, x)) -
        ∫ x in depauwTileOpen L o m n, g (depauwTiledFlow L o σ α (b - a) x) * ψ (a, x) := by
  set T : E2 → E2 := depauwTileAff L o m n
  have hT_cd : ContDiff ℝ 1 T := contDiff_const.add (contDiff_id.const_smul L)
  have hψT : ContDiff ℝ 1 (fun q : ℝ × E2 ↦ ψ (q.1, T q.2)) :=
    hψ.comp (contDiff_fst.prodMk (hT_cd.comp contDiff_snd))
  have hinner : ∀ t : ℝ, ∀ y ∈ depauwUnitOpenSquare,
      ⟪depauwTiledField L o σ α (T y), ∇ (fun z ↦ ψ (t, z)) (T y)⟫_ℝ =
      ⟪(σ m n * α) • depauwUnitVortex y, ∇ (fun z ↦ ψ (t, T z)) y⟫_ℝ := fun t y hy ↦ by
    obtain ⟨hm, hn, hloc⟩ := depauwTileIdx_tileAff (o := o) (m := m) (n := n) hL hy
    have hvf : depauwTiledField L o σ α (T y) = L • ((σ m n * α) • depauwUnitVortex y) := by
      simp [depauwTiledField, T, hm, hn, hloc, mul_assoc, mul_comm L, smul_smul]
    have hdψ : HasFDerivAt (fun z : E2 ↦ ψ (t, z))
        (fderiv ℝ (fun z : E2 ↦ ψ (t, z)) (T y)) (T y) :=
      ((hψ.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable
        one_ne_zero (T y)).hasFDerivAt
    have hdT : HasFDerivAt T (L • ContinuousLinearMap.id ℝ E2) y :=
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul L).const_add _
    have hcomp : HasFDerivAt (fun z : E2 ↦ ψ (t, T z))
        ((fderiv ℝ (fun z : E2 ↦ ψ (t, z)) (T y)).comp (L • ContinuousLinearMap.id ℝ E2)) y :=
      hdψ.comp y hdT
    rw [hvf, real_inner_comm, real_inner_comm (∇ (fun z ↦ ψ (t, T z)) y)]
    simp only [gradient, InnerProductSpace.toDual_symm_apply]
    change fderiv ℝ (fun z ↦ ψ (t, z)) (T y) (L • _) = fderiv ℝ (fun z ↦ ψ (t, T z)) y _
    rw [hcomp.fderiv]; rfl
  have hrew_t : ∀ t ∈ Set.Ioo a b,
      ∫ x in depauwTileOpen L o m n, tiledIntegrand b L α o σ g ψ t x =
      (L * L) * ∫ y in depauwUnitOpenSquare,
        g (T (depauwUnitFlow ((σ m n * α) * (b - t)) y)) *
          (deriv (fun s ↦ ψ (s, T y)) t +
            ⟪(σ m n * α) • depauwUnitVortex y, ∇ (fun z ↦ ψ (t, T z)) y⟫_ℝ) := fun t ht ↦ by
    rw [setIntegral_tileOpen_eq hL (hF_m.of_uncurry_left (x := t)) (fun x _ ↦ hbd_tot t ht x)]
    congr 1; refine setIntegral_congr_fun measurableSet_depauwUnitOpenSquare fun y hy ↦ ?_
    obtain ⟨hm, hn, hloc⟩ := depauwTileIdx_tileAff (o := o) (m := m) (n := n) hL hy
    simp only [tiledIntegrand, hinner t y hy, depauwTiledFlow, T, hm, hn, hloc]
  have hunit := depauwUnitFlow_slab_transport_eq (β := σ m n * α) (g := fun y ↦ g (T y))
    (ψ := fun q : ℝ × E2 ↦ ψ (q.1, T q.2)) hab (hgm.comp hT_cd.continuous.measurable)
    (fun y ↦ hgC (T y)) hψT
  dsimp only at hunit
  rw [setIntegral_congr_fun measurableSet_Ioo hrew_t, integral_const_mul, hunit, mul_sub]
  congr 1
  · have hm_b : Measurable (fun x : E2 ↦ g x * ψ (b, x)) :=
      hgm.mul (hψ.continuous.measurable.comp (measurable_prodMk_left (x := b)))
    exact (setIntegral_tileOpen_eq hL hm_b (fun x _ ↦ hbd_end b ⟨hab, le_rfl⟩ id x)).symm
  · have hm_a : Measurable (fun x : E2 ↦ g (depauwTiledFlow L o σ α (b - a) x) * ψ (a, x)) :=
      (hgm.comp ((measurable_depauwTiledFlow L o σ α).comp
        (measurable_prodMk_left (x := b - a)))).mul
        (hψ.continuous.measurable.comp (measurable_prodMk_left (x := a)))
    rw [setIntegral_tileOpen_eq hL hm_a (fun x _ ↦ hbd_end a ⟨le_rfl, hab⟩ _ x)]
    congr 1; refine setIntegral_congr_fun measurableSet_depauwUnitOpenSquare fun y hy ↦ ?_
    obtain ⟨hm, hn, hloc⟩ := depauwTileIdx_tileAff (o := o) (m := m) (n := n) hL hy
    simp only [depauwTiledFlow, T, hm, hn, hloc]

private lemma norm_le_of_max_abs_le {R : ℝ} {x : E2} (hx : max |x 0| |x 1| ≤ R) :
    ‖x‖ ≤ 2 * max R 0 + 2 := by
  have hM : 0 ≤ max R 0 := le_max_right R 0
  have h0 : |x 0| ≤ max R 0 := (le_max_left _ _).trans (hx.trans (le_max_left _ _))
  have h1 : |x 1| ≤ max R 0 := (le_max_right _ _).trans (hx.trans (le_max_left _ _))
  have hsq0 : x 0 ^ 2 ≤ (max R 0) ^ 2 := by
    rw [← sq_abs (x 0)]; exact sq_le_sq' (by linarith [abs_nonneg (x 0)]) h0
  have hsq1 : x 1 ^ 2 ≤ (max R 0) ^ 2 := by
    rw [← sq_abs (x 1)]; exact sq_le_sq' (by linarith [abs_nonneg (x 1)]) h1
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hsum : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 ≤ (2 * max R 0 + 2) ^ 2 := by
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hsq0, hsq1, sq_nonneg (max R 0)]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by linarith))

/-- Exact spacetime slab transport identity for `depauwTiledField` and `depauwTiledFlow` on
$(a, b) \times \mathbb{R}^2$. -/
theorem depauwTiled_slab_transport_eq {a b L α Cg : ℝ} {o : EuclideanSpace ℝ (Fin 2)}
    {σ : ℤ → ℤ → ℝ} (hab : a ≤ b) (hL : 0 < L) (hσ : ∀ m n, |σ m n| ≤ 1)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hgm : Measurable g) (hgC : ∀ x, |g x| ≤ Cg)
    {ψ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {R : ℝ} (hψ_supp : ∀ t ∈ Set.Icc a b, ∀ x : EuclideanSpace ℝ (Fin 2),
      R < max |x 0| |x 1| → ψ (t, x) = 0) :
    ∫ t in Set.Ioo a b, ∫ x : EuclideanSpace ℝ (Fin 2),
      g (depauwTiledFlow L o σ α (b - t) x) *
        (deriv (fun s ↦ ψ (s, x)) t +
          ⟪depauwTiledField L o σ α x, ∇ (fun z ↦ ψ (t, z)) x⟫_ℝ) =
      (∫ x : EuclideanSpace ℝ (Fin 2), g x * ψ (b, x)) -
        ∫ x : EuclideanSpace ℝ (Fin 2), g (depauwTiledFlow L o σ α (b - a) x) * ψ (a, x) := by
  change ∫ t in Set.Ioo a b, ∫ x : E2, tiledIntegrand b L α o σ g ψ t x = _
  obtain ⟨_, hdt_cont, _, hgrad_cont⟩ := contDiff_spacetime_derivs_e2 hψ
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((|o 0| + max R 0 + 1) / L)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((|o 1| + max R 0 + 1) / L)
  let N : ℕ := max N₀ N₁
  have hN0 : |o 0| + max R 0 + 1 < (N : ℝ) * L :=
    (div_lt_iff₀ hL).mp (hN₀.trans_le (by exact_mod_cast le_max_left N₀ N₁))
  have hN1 : |o 1| + max R 0 + 1 < (N : ℝ) * L :=
    (div_lt_iff₀ hL).mp (hN₁.trans_le (by exact_mod_cast le_max_right N₀ N₁))
  let G : Finset (ℤ × ℤ) :=
    Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1) ×ˢ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)
  have hK : IsCompact (Set.Icc a b ×ˢ Metric.closedBall (0 : E2) (2 * max R 0 + 2)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨Mdt, hMdt⟩ := hK.exists_bound_of_continuousOn hdt_cont.continuousOn
  obtain ⟨Mgr, hMgr⟩ := hK.exists_bound_of_continuousOn hgrad_cont.continuousOn
  obtain ⟨Mψ, hMψ⟩ := hK.exists_bound_of_continuousOn hψ.continuous.continuousOn
  have hmemK : ∀ t ∈ Set.Icc a b, ∀ x : E2, max |x 0| |x 1| ≤ R →
      (t, x) ∈ Set.Icc a b ×ˢ Metric.closedBall (0 : E2) (2 * max R 0 + 2) := fun t ht x hx ↦
    ⟨ht, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact norm_le_of_max_abs_le hx)⟩
  have hdt_van : ∀ t ∈ Set.Ioo a b, ∀ x : E2, R < max |x 0| |x 1| →
      deriv (fun s ↦ ψ (s, x)) t = 0 := fun t ht x hx ↦ by
    have hev : (fun s : ℝ ↦ ψ (s, x)) =ᶠ[𝓝 t] 0 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hψ_supp s (Set.Ioo_subset_Icc_self hs) x hx
    rw [hev.deriv_eq]; simp
  have hgr_van : ∀ t ∈ Set.Ioo a b, ∀ x : E2, R < max |x 0| |x 1| →
      ∇ (fun z ↦ ψ (t, z)) x = 0 := fun t ht x hx ↦ by
    have hopen : IsOpen {z : E2 | R < max |z 0| |z 1|} :=
      isOpen_lt continuous_const
        ((continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).max
         (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous))
    have hev : (fun z : E2 ↦ ψ (t, z)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hx] with z hz
      exact hψ_supp t (Set.Ioo_subset_Icc_self ht) z hz
    simp [gradient, hev.fderiv_eq]
  have hCg0 : 0 ≤ Cg := (abs_nonneg (g 0)).trans (hgC 0)
  let Cvf : ℝ := (1 / 2) * |α| * L
  let Ctot : ℝ := Cg * (max Mdt 0 + Cvf * max Mgr 0)
  have hbd_tot : ∀ t ∈ Set.Ioo a b, ∀ x : E2,
      |tiledIntegrand b L α o σ g ψ t x| ≤ Ctot := fun t ht x ↦ by
    dsimp only [tiledIntegrand]
    by_cases hx : R < max |x 0| |x 1|
    · rw [hdt_van t ht x hx, hgr_van t ht x hx, inner_zero_right, add_zero, mul_zero, abs_zero]
      exact mul_nonneg hCg0 (add_nonneg (le_max_right _ _)
        (mul_nonneg (by positivity) (le_max_right _ _)))
    · have hk := hmemK t (Set.Ioo_subset_Icc_self ht) x (not_lt.mp hx)
      have h1 : |deriv (fun s ↦ ψ (s, x)) t| ≤ max Mdt 0 :=
        (by simpa [Real.norm_eq_abs] using hMdt _ hk : |deriv (fun s ↦ ψ (s, x)) t| ≤ Mdt).trans
          (le_max_left _ _)
      have h2 : |⟪depauwTiledField L o σ α x, ∇ (fun z ↦ ψ (t, z)) x⟫_ℝ| ≤ Cvf * max Mgr 0 :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul
          (norm_depauwTiledField_le hL.le hσ x) ((hMgr _ hk).trans (le_max_left _ _))
          (norm_nonneg _) (by positivity))
      rw [abs_mul]
      exact mul_le_mul (hgC _) ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _) hCg0
  let Cend : ℝ := Cg * max Mψ 0
  have hbd_end : ∀ t ∈ Set.Icc a b, ∀ (F : E2 → E2) (x : E2),
      |g (F x) * ψ (t, x)| ≤ Cend := fun t ht F x ↦ by
    by_cases hx : R < max |x 0| |x 1|
    · rw [hψ_supp t ht x hx, mul_zero, abs_zero]; exact mul_nonneg hCg0 (le_max_right _ _)
    · rw [abs_mul]
      have hbd : |ψ (t, x)| ≤ Mψ := by
        simpa [Real.norm_eq_abs] using hMψ _ (hmemK t ht x (not_lt.mp hx))
      exact mul_le_mul (hgC _) (hbd.trans (le_max_left _ _)) (abs_nonneg _) hCg0
  have hF_m : Measurable (Function.uncurry (tiledIntegrand b L α o σ g ψ)) :=
    (hgm.comp ((measurable_depauwTiledFlow L o σ α).comp
      (((measurable_const (a := b)).sub measurable_fst).prodMk measurable_snd))).mul
      (hdt_cont.measurable.add (continuous_inner.measurable.comp
        (((measurable_depauwTiledField L o σ α).comp measurable_snd).prodMk
          hgrad_cont.measurable)))
  have hsplit_t : ∀ t ∈ Set.Ioo a b,
      ∫ x : E2, tiledIntegrand b L α o σ g ψ t x =
      ∑ p ∈ G, ∫ x in depauwTileOpen L o p.1 p.2, tiledIntegrand b L α o σ g ψ t x := fun t ht ↦
    integral_eq_sum_tileOpen hL hN0 hN1 (hF_m.of_uncurry_left (x := t)) (hbd_tot t ht) fun x hx ↦ by
      dsimp only [tiledIntegrand]
      rw [hdt_van t ht x hx, hgr_van t ht x hx, inner_zero_right, add_zero, mul_zero]
  have hsplit_b : ∫ x : E2, g x * ψ (b, x) =
      ∑ p ∈ G, ∫ x in depauwTileOpen L o p.1 p.2, g x * ψ (b, x) := by
    have hm_b : Measurable (fun x : E2 ↦ g x * ψ (b, x)) :=
      hgm.mul (hψ.continuous.measurable.comp (measurable_prodMk_left (x := b)))
    exact integral_eq_sum_tileOpen hL hN0 hN1 hm_b (hbd_end b ⟨hab, le_rfl⟩ id)
      (fun x hx ↦ by rw [hψ_supp b ⟨hab, le_rfl⟩ x hx, mul_zero])
  have hsplit_a : ∫ x : E2, g (depauwTiledFlow L o σ α (b - a) x) * ψ (a, x) =
      ∑ p ∈ G, ∫ x in depauwTileOpen L o p.1 p.2,
        g (depauwTiledFlow L o σ α (b - a) x) * ψ (a, x) := by
    have hm_a : Measurable (fun x : E2 ↦ g (depauwTiledFlow L o σ α (b - a) x) * ψ (a, x)) :=
      (hgm.comp ((measurable_depauwTiledFlow L o σ α).comp
        (measurable_prodMk_left (x := b - a)))).mul
        (hψ.continuous.measurable.comp (measurable_prodMk_left (x := a)))
    exact integral_eq_sum_tileOpen hL hN0 hN1 hm_a (hbd_end a ⟨le_rfl, hab⟩ _)
      (fun x hx ↦ by rw [hψ_supp a ⟨le_rfl, hab⟩ x hx, mul_zero])
  have hint_sum : ∀ p ∈ G, IntegrableOn (fun t ↦ ∫ x in depauwTileOpen L o p.1 p.2,
      tiledIntegrand b L α o σ g ψ t x) (Set.Ioo a b) volume := fun p _ ↦ by
    refine integrableOn_Ioo_of_bound (C := Ctot * volume.real (depauwTileOpen L o p.1 p.2))
      hF_m.stronglyMeasurable.integral_prod_right'.measurable fun t ht ↦ ?_
    rw [← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (hs := volume_tileOpen_lt_top L o p.1 p.2)
      (C := Ctot) fun x _ ↦ by rw [Real.norm_eq_abs]; exact hbd_tot t ht x
  rw [setIntegral_congr_fun measurableSet_Ioo hsplit_t, hsplit_b, hsplit_a,
    integral_finsetSum G hint_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ ↦
    tiledVortex_singleTile_eq hab hL hgm hgC hψ hF_m hbd_tot hbd_end p.1 p.2

/-- Every square-tiled Depauw cellular vortex field has weak divergence $0$ on $\mathbb{R}^2$. -/
theorem hasWeakDivergence_depauwTiledField {L α : ℝ} {o : EuclideanSpace ℝ (Fin 2)}
    {σ : ℤ → ℤ → ℝ} (hL : 0 < L) (hσ : ∀ m n, |σ m n| ≤ 1) :
    HasWeakDivergence volume (depauwTiledField L o σ α) 0 := by
  refine ⟨(memLp_top_of_bound (measurable_depauwTiledField L o σ α).aestronglyMeasurable
      ((1 / 2) * |α| * L)
      (ae_of_all _ fun x ↦ norm_depauwTiledField_le hL.le hσ x)).locallyIntegrable
      le_top, locallyIntegrable_zero, fun φ ↦ ?_⟩
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : E2)
  have h := depauwTiled_slab_transport_eq (a := 0) (b := 1) (L := L) (o := o) (σ := σ) (α := α)
    (Cg := 1) (R := max R 0) (by norm_num) hL hσ (g := fun _ ↦ 1) measurable_const
    (fun _ ↦ by norm_num) (ψ := fun p : ℝ × E2 ↦ (φ : E2 → ℝ) p.2)
    ((φ.contDiff.of_le (by simp)).comp contDiff_snd)
    fun _ _ x hx ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hxb := hR hmem; rw [Metric.mem_closedBall, dist_zero_right] at hxb
      have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
      have h1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (1 : Fin 2)
      linarith [max_le h0 h1, le_max_left R 0]
  simp only [one_mul, deriv_const, zero_add, sub_self, setIntegral_const,
    Real.volume_real_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1), sub_zero, smul_eq_mul,
    mul_zero, Pi.zero_apply] at h ⊢
  simpa only [real_inner_comm, integral_zero, neg_zero] using h

end TiledVortex

end MeasureTheory
