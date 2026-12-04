module

public import PaperLib.Analysis.Normed.Lp.DirectSumDual
public import PaperLib.MeasureTheory.Function.Lp.Dual
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Subtype
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Dependent `ℓ^p` Duals and One-Dimensional Wiener Amalgam Spaces

Dual representation of dependent `ℓ^q` direct sums `lp E q` and one-dimensional Wiener amalgam
spaces `W(L^p, ℓ^q)(ℝ)` (`MeasureTheory.WienerAmalgam`) for `1 ≤ p, q ≤ ∞` over `RCLike`
scalars `𝕜`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `lp.dualFamilyEquiv*`, `lp.dualFamilyEquivOfEquiv*`.
* `MeasureTheory.wienerCell`, `MeasureTheory.WienerAmalgam`, `toLpCellsEquiv`, `toLpUnitEquiv`,
  `instCompleteSpace`, `summable_cell_norm_rpow`, `norm_rpow_eq_tsum`, `norm_eq_ciSup`,
  `surjective_inclusionInDoubleDual`, `translate*`, `translateInt*`, `chiMul*`, `hasSum_chiMul`,
  `extendUnitIcc*`, `dualEquiv*`, `wienerAmalgam_two_two_witness`.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace lp

private lemma norm_eq_of_norm_apply_eq {ι : Type*} {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedAddCommGroup (F i)] {r : ℝ≥0∞} (hr : r ≠ 0)
    {x : lp E r} {y : lp F r} (h : ∀ i, ‖x i‖ = ‖y i‖) : ‖x‖ = ‖y‖ :=
  le_antisymm (lp.norm_mono hr fun i ↦ (h i).le) (lp.norm_mono hr fun i ↦ (h i).symm.le)

section DualFamily

variable (𝕜 : Type*) {ι : Type*} (E : ι → Type*) [RCLike 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- Isometric dual `lp (fun i ↦ StrongDual 𝕜 (E i)) p ≃ₗᵢ[𝕜] StrongDual 𝕜 (lp E q)`. -/
def dualFamilyEquiv (hq : q ≠ ∞) :
    lp (fun i ↦ StrongDual 𝕜 (E i)) p ≃ₗᵢ[𝕜] StrongDual 𝕜 (lp E q) :=
  directSumDualEquiv 𝕜 E p q hq

variable {𝕜 E p q}

/-- Forward evaluation of `lp.dualFamilyEquiv` as the coordinate series pairing. -/
theorem dualFamilyEquiv_apply (hq : q ≠ ∞)
    (a : lp (fun i ↦ StrongDual 𝕜 (E i)) p) (x : lp E q) :
    dualFamilyEquiv 𝕜 E p q hq a x = ∑' i, a i (x i) := directSumDualEquiv_apply hq a x

/-- Coordinate evaluation of the inverse of `lp.dualFamilyEquiv` on `lp.single`. -/
@[simp] theorem dualFamilyEquiv_symm_apply [DecidableEq ι] (hq : q ≠ ∞)
    (Φ : StrongDual 𝕜 (lp E q)) (i : ι) (x : E i) :
    (dualFamilyEquiv 𝕜 E p q hq).symm Φ i x = Φ (lp.single q i x) := by simp [dualFamilyEquiv]

private def congrFiber {F G : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace 𝕜 (F i)] [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (e : ∀ i, F i ≃ₗᵢ[𝕜] G i) : lp F r ≃ₗᵢ[𝕜] lp G r where
  toFun f := ⟨fun i ↦ e i (f i), (lp.memℓp f).norm.mono (fun i ↦ by simp) |>.of_norm⟩
  invFun g := ⟨fun i ↦ (e i).symm (g i), (lp.memℓp g).norm.mono (fun i ↦ by simp) |>.of_norm⟩
  left_inv f := lp.ext <| funext fun i ↦ (e i).symm_apply_apply (f i)
  right_inv g := lp.ext <| funext fun i ↦ (e i).apply_symm_apply (g i)
  map_add' _ _ := lp.ext <| funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := lp.ext <| funext fun _ ↦ map_smul _ _ _
  norm_map' f := norm_eq_of_norm_apply_eq (zero_lt_one.trans_le Fact.out).ne' fun i ↦ by simp

private lemma congrFiber_apply {F G : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace 𝕜 (F i)] [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (e : ∀ i, F i ≃ₗᵢ[𝕜] G i) (f : lp F r) (i : ι) :
    congrFiber r e f i = e i (f i) := by rfl

end DualFamily

section DualFamilyOfEquiv

variable (𝕜 : Type*) {ι : Type*} (E F : ι → Type*) [RCLike 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
  (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- Isometric dual `lp F p ≃ₗᵢ[𝕜] StrongDual 𝕜 (lp E q)` from fiberwise `≃ₗᵢ[𝕜]`. -/
def dualFamilyEquivOfEquiv (hq : q ≠ ∞) (e : ∀ i, F i ≃ₗᵢ[𝕜] StrongDual 𝕜 (E i)) :
    lp F p ≃ₗᵢ[𝕜] StrongDual 𝕜 (lp E q) := (congrFiber p e).trans (dualFamilyEquiv 𝕜 E p q hq)

variable {𝕜 E F p q}

/-- Forward evaluation of `lp.dualFamilyEquivOfEquiv`. -/
theorem dualFamilyEquivOfEquiv_apply (hq : q ≠ ∞) (e : ∀ i, F i ≃ₗᵢ[𝕜] StrongDual 𝕜 (E i))
    (f : lp F p) (g : lp E q) :
    dualFamilyEquivOfEquiv 𝕜 E F p q hq e f g = ∑' i, e i (f i) (g i) := by
  dsimp [dualFamilyEquivOfEquiv]; rw [dualFamilyEquiv_apply]; rfl

/-- Coordinate evaluation of the inverse of `lp.dualFamilyEquivOfEquiv` on `lp.single`. -/
@[simp] theorem dualFamilyEquivOfEquiv_symm_apply [DecidableEq ι] (hq : q ≠ ∞)
    (e : ∀ i, F i ≃ₗᵢ[𝕜] StrongDual 𝕜 (E i)) (Φ : StrongDual 𝕜 (lp E q)) (i : ι) (x : E i) :
    e i ((dualFamilyEquivOfEquiv 𝕜 E F p q hq e).symm Φ i) x = Φ (lp.single q i x) := by
  change e i ((congrFiber p e).symm ((dualFamilyEquiv 𝕜 E p q hq).symm Φ) i) x = _
  rw [← congrFiber_apply p e, (congrFiber p e).apply_symm_apply, dualFamilyEquiv_symm_apply]

end DualFamilyOfEquiv

end lp

namespace MeasureTheory

/-- The unit interval cell `[m, m + 1]` in `ℝ` indexed by `m : ℤ`. -/
@[expose] def wienerCell (m : ℤ) : Set ℝ := Set.Icc (m : ℝ) ((m : ℝ) + 1)

/-- Definitional unfolding of `MeasureTheory.wienerCell`. -/
theorem wienerCell_def : wienerCell = fun m : ℤ ↦ Set.Icc (m : ℝ) ((m : ℝ) + 1) := rfl

/-- Pointwise formula for `MeasureTheory.wienerCell`. -/
@[simp, grind =]
theorem wienerCell_apply (m : ℤ) : wienerCell m = Set.Icc (m : ℝ) ((m : ℝ) + 1) := rfl

/-- Each Wiener cell `[m, m + 1]` is Borel measurable. -/
theorem measurableSet_wienerCell (m : ℤ) : MeasurableSet (wienerCell m) := measurableSet_Icc

/-- Each Wiener cell `[m, m + 1]` has Lebesgue measure `1`. -/
theorem volume_wienerCell (m : ℤ) : volume (wienerCell m) = 1 := by
  rw [wienerCell_apply, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one]

/-- Restricting Lebesgue measure to `[m, m + 1]` equals restricting it to `[m, m + 1)`. -/
theorem volume_restrict_wienerCell_eq_Ico (m : ℤ) :
    volume.restrict (wienerCell m) = volume.restrict (Set.Ico (m : ℝ) ((m : ℝ) + 1)) :=
  Measure.restrict_congr_set Ico_ae_eq_Icc.symm

private lemma wienerCell_zero : wienerCell 0 = Set.Icc (0 : ℝ) 1 := by simp [wienerCell_apply]

/-- The 1D Wiener amalgam space `W(L^p, ℓ^q)(ℝ)` over `RCLike` scalars `𝕜`: Lebesgue a.e.
classes whose restrictions to `[m, m + 1]` lie in `L^p` with `ℓ^q` local norms. -/
structure WienerAmalgam (𝕜 : Type*) [RCLike 𝕜] (p q : ℝ≥0∞) where
  /-- Underlying `volume`-a.e. equivalence class in `ℝ →ₘ[volume] 𝕜`. -/
  toAEEqFun : ℝ →ₘ[volume] 𝕜
  /-- Local `L^p` membership on every unit cell `[m, m + 1]`. -/
  memLp_cell' : ∀ m : ℤ, MemLp toAEEqFun p (volume.restrict (wienerCell m))
  /-- Global `ℓ^q` summability/boundedness of the cell `L^p` norms. -/
  memℓp_norm' :
    Memℓp (fun m : ℤ ↦ (eLpNorm toAEEqFun p (volume.restrict (wienerCell m))).toReal) q

namespace WienerAmalgam

section Core

variable {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞}

instance instCoeFun : CoeFun (WienerAmalgam 𝕜 p q) (fun _ ↦ ℝ → 𝕜) := ⟨fun f ↦ f.toAEEqFun⟩

/-- Two elements of `WienerAmalgam 𝕜 p q` are equal iff their `AEEqFun` classes coincide. -/
@[ext] theorem ext {f g : WienerAmalgam 𝕜 p q} (h : f.toAEEqFun = g.toAEEqFun) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact h

/-- Two elements of `WienerAmalgam 𝕜 p q` are equal iff they agree `volume`-almost everywhere. -/
theorem ext_ae {f g : WienerAmalgam 𝕜 p q} (h : (f : ℝ → 𝕜) =ᵐ[volume] g) : f = g :=
  ext (AEEqFun.ext h)

/-- Every `WienerAmalgam` element has a strongly measurable representative. -/
@[fun_prop] protected theorem stronglyMeasurable (f : WienerAmalgam 𝕜 p q) :
    StronglyMeasurable f := f.toAEEqFun.stronglyMeasurable

/-- Every `WienerAmalgam` element is `volume`-a.e. strongly measurable. -/
@[fun_prop] protected theorem aestronglyMeasurable (f : WienerAmalgam 𝕜 p q) :
    AEStronglyMeasurable f volume := f.toAEEqFun.aestronglyMeasurable

/-- Every `WienerAmalgam` element belongs to `L^p` on each unit cell `wienerCell m`. -/
theorem memLp_cell (f : WienerAmalgam 𝕜 p q) (m : ℤ) :
    MemLp f p (volume.restrict (wienerCell m)) := f.memLp_cell' m

/-- The sequence of `L^p(wienerCell m)` norms of `f : WienerAmalgam 𝕜 p q` belongs to `ℓ^q(ℤ)`. -/
theorem memℓp_norm (f : WienerAmalgam 𝕜 p q) :
    Memℓp (fun m : ℤ ↦ (eLpNorm f p (volume.restrict (wienerCell m))).toReal) q := f.memℓp_norm'

private lemma toReal_eLpNorm_add_le (f g : WienerAmalgam 𝕜 p q) (m : ℤ) :
    (eLpNorm ⇑(f.toAEEqFun + g.toAEEqFun) p (volume.restrict (wienerCell m))).toReal ≤
      (ENNReal.LpAddConst p).toReal * ((eLpNorm f p (volume.restrict (wienerCell m))).toReal +
        (eLpNorm g p (volume.restrict (wienerCell m))).toReal) := by
  rw [eLpNorm_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_add f.toAEEqFun g.toAEEqFun))]
  rcases eq_or_ne p 0 with rfl | _
  · rw [eLpNorm_exponent_zero ((f.aestronglyMeasurable.add g.aestronglyMeasurable).mono_measure
      Measure.restrict_le_self), ENNReal.toReal_zero]; positivity
  · have hf := (f.memLp_cell m).eLpNorm_ne_top; have hg := (g.memLp_cell m).eLpNorm_ne_top
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.LpAddConst_lt_top p).ne
      (ENNReal.add_ne_top.2 ⟨hf, hg⟩)) (eLpNorm_add_le' p)).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_add hf hg])

instance instZero : Zero (WienerAmalgam 𝕜 p q) where
  zero := ⟨0, fun _ ↦ (MemLp.zero (p := p)).ae_eq (ae_restrict_of_ae AEEqFun.coeFn_zero.symm), by
    rw [show (fun m : ℤ ↦
        (eLpNorm ⇑(0 : ℝ →ₘ[volume] 𝕜) p (volume.restrict (wienerCell m))).toReal) = 0 from
      funext fun _ ↦ by simp [eLpNorm_congr_ae (ae_restrict_of_ae AEEqFun.coeFn_zero)]]
    exact zero_memℓp⟩

instance instAdd : Add (WienerAmalgam 𝕜 p q) where
  add f g := ⟨f.toAEEqFun + g.toAEEqFun,
    fun m ↦ ((f.memLp_cell m).add (g.memLp_cell m)).ae_eq
      (ae_restrict_of_ae (AEEqFun.coeFn_add f.toAEEqFun g.toAEEqFun).symm),
    ((f.memℓp_norm.add g.memℓp_norm).const_mul (ENNReal.LpAddConst p).toReal).mono fun m ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact toReal_eLpNorm_add_le f g m⟩

instance instNeg : Neg (WienerAmalgam 𝕜 p q) where
  neg f := ⟨-f.toAEEqFun,
    fun m ↦ (f.memLp_cell m).neg.ae_eq (ae_restrict_of_ae (AEEqFun.coeFn_neg _).symm),
    by simpa [eLpNorm_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_neg _))] using f.memℓp_norm⟩

instance instSub : Sub (WienerAmalgam 𝕜 p q) where
  sub f g := ⟨f.toAEEqFun - g.toAEEqFun,
    fun m ↦ ((f.memLp_cell m).sub (g.memLp_cell m)).ae_eq
      (ae_restrict_of_ae (AEEqFun.coeFn_sub _ _).symm),
    ((f.memℓp_norm.add (-g).memℓp_norm).const_mul (ENNReal.LpAddConst p).toReal).mono fun m ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, sub_eq_add_neg]
      exact toReal_eLpNorm_add_le f (-g) m⟩

private lemma memLp_const_smul_cell {α : Type*} [NormedRing α] [Module α 𝕜] [IsBoundedSMul α 𝕜]
    (c : α) (f : WienerAmalgam 𝕜 p q) (m : ℤ) :
    MemLp ⇑(c • f.toAEEqFun) p (volume.restrict (wienerCell m)) :=
  ((f.memLp_cell m).const_smul c).ae_eq
    (ae_restrict_of_ae (AEEqFun.coeFn_smul c f.toAEEqFun).symm)

private lemma memℓp_const_smul_norm {α : Type*} [NormedRing α] [Module α 𝕜] [IsBoundedSMul α 𝕜]
    (c : α) (f : WienerAmalgam 𝕜 p q) :
    Memℓp (fun m : ℤ ↦ (eLpNorm ⇑(c • f.toAEEqFun) p (volume.restrict (wienerCell m))).toReal) q :=
  ((f.memℓp_norm).const_mul ‖c‖).mono fun m ↦ by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,
      eLpNorm_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_smul c f.toAEEqFun))]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_lt_top.ne
      (f.memLp_cell m).eLpNorm_ne_top) eLpNorm_const_smul_le).trans_eq
      (by rw [ENNReal.toReal_mul, toReal_eNorm])

instance instSMul {α : Type*} [NormedRing α] [Module α 𝕜] [IsBoundedSMul α 𝕜] :
    SMul α (WienerAmalgam 𝕜 p q) where
  smul c f := ⟨c • f.toAEEqFun, by exact memLp_const_smul_cell c f,
    by exact memℓp_const_smul_norm c f⟩

instance instSMulNat : SMul ℕ (WienerAmalgam 𝕜 p q) where
  smul n f := ⟨n • f.toAEEqFun,
    fun m ↦ by rw [← Nat.cast_smul_eq_nsmul 𝕜]; exact memLp_const_smul_cell (n : 𝕜) f m,
    by rw [← Nat.cast_smul_eq_nsmul 𝕜]; exact memℓp_const_smul_norm (n : 𝕜) f⟩

instance instSMulInt : SMul ℤ (WienerAmalgam 𝕜 p q) where
  smul z f := ⟨z • f.toAEEqFun,
    fun m ↦ by rw [← Int.cast_smul_eq_zsmul 𝕜]; exact memLp_const_smul_cell (z : 𝕜) f m,
    by rw [← Int.cast_smul_eq_zsmul 𝕜]; exact memℓp_const_smul_norm (z : 𝕜) f⟩

instance instAddCommGroup : AddCommGroup (WienerAmalgam 𝕜 p q) :=
  Function.Injective.addCommGroup toAEEqFun (fun _ _ h ↦ ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule {α : Type*} [NormedRing α] [Module α 𝕜] [IsBoundedSMul α 𝕜] :
    Module α (WienerAmalgam 𝕜 p q) :=
  Function.Injective.module α { toFun := toAEEqFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ ext h) (fun _ _ ↦ rfl)

/-- The underlying `AEEqFun` of `0` is `0`. -/
@[simp] theorem toAEEqFun_zero : (0 : WienerAmalgam 𝕜 p q).toAEEqFun = 0 := rfl

/-- The underlying `AEEqFun` of `f + g` is `f.toAEEqFun + g.toAEEqFun`. -/
@[simp] theorem toAEEqFun_add (f g : WienerAmalgam 𝕜 p q) :
    (f + g).toAEEqFun = f.toAEEqFun + g.toAEEqFun := rfl

/-- The underlying `AEEqFun` of `-f` is `-f.toAEEqFun`. -/
@[simp] theorem toAEEqFun_neg (f : WienerAmalgam 𝕜 p q) : (-f).toAEEqFun = -f.toAEEqFun := rfl

/-- The underlying `AEEqFun` of `f - g` is `f.toAEEqFun - g.toAEEqFun`. -/
@[simp] theorem toAEEqFun_sub (f g : WienerAmalgam 𝕜 p q) :
    (f - g).toAEEqFun = f.toAEEqFun - g.toAEEqFun := rfl

/-- The underlying `AEEqFun` of `c • f` is `c • f.toAEEqFun`. -/
@[simp] theorem toAEEqFun_smul {α : Type*} [NormedRing α] [Module α 𝕜] [IsBoundedSMul α 𝕜]
    (c : α) (f : WienerAmalgam 𝕜 p q) : (c • f).toAEEqFun = c • f.toAEEqFun := rfl

/-- The representative of `0 : WienerAmalgam 𝕜 p q` vanishes `volume`-almost everywhere. -/
theorem coeFn_zero : ⇑(0 : WienerAmalgam 𝕜 p q) =ᵐ[volume] 0 := AEEqFun.coeFn_zero

/-- The representative of `f + g` agrees `volume`-a.e. with `⇑f + ⇑g`. -/
theorem coeFn_add (f g : WienerAmalgam 𝕜 p q) : ⇑(f + g) =ᵐ[volume] ⇑f + ⇑g := AEEqFun.coeFn_add _ _

/-- The representative of `-f` agrees `volume`-a.e. with `-⇑f`. -/
theorem coeFn_neg (f : WienerAmalgam 𝕜 p q) : ⇑(-f) =ᵐ[volume] -⇑f := AEEqFun.coeFn_neg _

/-- The representative of `f - g` agrees `volume`-a.e. with `⇑f - ⇑g`. -/
theorem coeFn_sub (f g : WienerAmalgam 𝕜 p q) : ⇑(f - g) =ᵐ[volume] ⇑f - ⇑g := AEEqFun.coeFn_sub _ _

/-- The representative of `c • f` agrees `volume`-a.e. with `c • ⇑f`. -/
theorem coeFn_smul {α : Type*} [NormedRing α] [Module α 𝕜] [IsBoundedSMul α 𝕜]
    (c : α) (f : WienerAmalgam 𝕜 p q) : ⇑(c • f) =ᵐ[volume] c • ⇑f := AEEqFun.coeFn_smul _ _

end Core

section CellDecomposition

variable {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞}

/-- Restrict `f : WienerAmalgam 𝕜 p q` to `Lp 𝕜 p (volume.restrict (wienerCell m))`. -/
def restrictCell (f : WienerAmalgam 𝕜 p q) (m : ℤ) :
    Lp 𝕜 p (volume.restrict (wienerCell m)) := (f.memLp_cell m).toLp f

/-- Almost-everywhere agreement of `restrictCell f m` with `f` on `wienerCell m`. -/
theorem coeFn_restrictCell (f : WienerAmalgam 𝕜 p q) (m : ℤ) :
    (restrictCell f m : ℝ → 𝕜) =ᵐ[volume.restrict (wienerCell m)] f :=
  (f.memLp_cell m).coeFn_toLp

/-- Norm of `restrictCell f m` in `Lp 𝕜 p (volume.restrict (wienerCell m))`. -/
theorem norm_restrictCell (f : WienerAmalgam 𝕜 p q) (m : ℤ) :
    ‖restrictCell f m‖ = (eLpNorm f p (volume.restrict (wienerCell m))).toReal :=
  Lp.norm_toLp _ _

/-- Restriction of `0` to every Wiener cell is `0`. -/
@[simp] theorem restrictCell_zero (m : ℤ) : restrictCell (0 : WienerAmalgam 𝕜 p q) m = 0 :=
  Lp.ext <| (coeFn_restrictCell (0 : WienerAmalgam 𝕜 p q) m).trans <| EventuallyEq.trans
    (ae_restrict_of_ae (coeFn_zero (𝕜 := 𝕜) (p := p) (q := q))) (Lp.coeFn_zero 𝕜 p _).symm

/-- Cell restriction commutes with addition. -/
@[simp] theorem restrictCell_add (f g : WienerAmalgam 𝕜 p q) (m : ℤ) :
    restrictCell (f + g) m = restrictCell f m + restrictCell g m :=
  Lp.ext <| (coeFn_restrictCell (f + g) m).trans <| EventuallyEq.trans
    (ae_restrict_of_ae (coeFn_add f g)) (((coeFn_restrictCell f m).symm.add
      (coeFn_restrictCell g m).symm).trans (Lp.coeFn_add _ _).symm)

/-- Cell restriction commutes with negation. -/
@[simp] theorem restrictCell_neg (f : WienerAmalgam 𝕜 p q) (m : ℤ) :
    restrictCell (-f) m = -restrictCell f m :=
  Lp.ext <| (coeFn_restrictCell (-f) m).trans <| EventuallyEq.trans
    (ae_restrict_of_ae (coeFn_neg f))
    ((coeFn_restrictCell f m).symm.neg.trans (Lp.coeFn_neg _).symm)

/-- Cell restriction commutes with subtraction. -/
@[simp] theorem restrictCell_sub (f g : WienerAmalgam 𝕜 p q) (m : ℤ) :
    restrictCell (f - g) m = restrictCell f m - restrictCell g m := by
  rw [sub_eq_add_neg, restrictCell_add, restrictCell_neg, ← sub_eq_add_neg]

/-- Cell restriction commutes with scalar multiplication. -/
@[simp] theorem restrictCell_smul {α : Type*} [NormedRing α] [Module α 𝕜] [IsBoundedSMul α 𝕜]
    (c : α) (f : WienerAmalgam 𝕜 p q) (m : ℤ) :
    restrictCell (c • f) m = c • restrictCell f m :=
  Lp.ext <| (coeFn_restrictCell (c • f) m).trans <| EventuallyEq.trans
    (ae_restrict_of_ae (coeFn_smul c f))
    (((coeFn_restrictCell f m).symm.const_smul c).trans (Lp.coeFn_smul c _).symm)

variable [Fact (1 ≤ p)]

/-- Map `WienerAmalgam 𝕜 p q` to the `lp` sequence space of its cellwise `L^p` restrictions. -/
def toLpCells (f : WienerAmalgam 𝕜 p q) :
    lp (fun m : ℤ ↦ Lp 𝕜 p (volume.restrict (wienerCell m))) q :=
  ⟨f.restrictCell, by
    change Memℓp f.restrictCell q; rw [← memℓp_norm_iff]
    simpa only [norm_restrictCell] using f.memℓp_norm⟩

/-- Coordinate evaluation of `toLpCells`. -/
@[simp] theorem toLpCells_apply (f : WienerAmalgam 𝕜 p q) (m : ℤ) :
    toLpCells f m = restrictCell f m := by rfl

/-- `toLpCells` maps `0` to `0`. -/
@[simp] theorem toLpCells_zero : toLpCells (0 : WienerAmalgam 𝕜 p q) = 0 :=
  lp.ext <| funext fun m ↦ (toLpCells_apply _ m).trans (restrictCell_zero m)

/-- `toLpCells` preserves addition. -/
@[simp] theorem toLpCells_add (f g : WienerAmalgam 𝕜 p q) :
    toLpCells (f + g) = toLpCells f + toLpCells g :=
  lp.ext <| funext fun m ↦ by simp only [toLpCells_apply, restrictCell_add]; rfl

/-- `toLpCells` preserves negation. -/
@[simp] theorem toLpCells_neg (f : WienerAmalgam 𝕜 p q) : toLpCells (-f) = -toLpCells f :=
  lp.ext <| funext fun m ↦ by simp only [toLpCells_apply, restrictCell_neg]; rfl

/-- `toLpCells` preserves subtraction. -/
@[simp] theorem toLpCells_sub (f g : WienerAmalgam 𝕜 p q) :
    toLpCells (f - g) = toLpCells f - toLpCells g :=
  lp.ext <| funext fun m ↦ by simp only [toLpCells_apply, restrictCell_sub]; rfl

/-- `toLpCells` preserves scalar multiplication. -/
@[simp] theorem toLpCells_smul {α : Type*} [NormedRing α] [Module α 𝕜] [IsBoundedSMul α 𝕜]
    (c : α) (f : WienerAmalgam 𝕜 p q) : toLpCells (c • f) = c • toLpCells f :=
  lp.ext <| funext fun m ↦ by simp only [toLpCells_apply, restrictCell_smul]; rfl

variable (𝕜 p q) in
/-- `toLpCells` as a `𝕜`-linear map. -/
def toLpCellsₗ :
    WienerAmalgam 𝕜 p q →ₗ[𝕜] lp (fun m : ℤ ↦ Lp 𝕜 p (volume.restrict (wienerCell m))) q where
  toFun := toLpCells; map_add' := toLpCells_add; map_smul' := toLpCells_smul

/-- Evaluation of the linear map `toLpCellsₗ`. -/
theorem toLpCellsₗ_apply (f : WienerAmalgam 𝕜 p q) : toLpCellsₗ 𝕜 p q f = toLpCells f := by rfl

/-- Injectivity of `toLpCells`. -/
theorem toLpCells_injective : Function.Injective (toLpCells (𝕜 := 𝕜) (p := p) (q := q)) := by
  intro f g hfg; refine ext_ae <| ae_iff.mpr ?_
  have hcov : {x : ℝ | f x ≠ g x} = ⋃ m : ℤ, wienerCell m ∩ {x : ℝ | f x ≠ g x} := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨⌊x⌋, ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
  rw [hcov]; refine measure_iUnion_null fun m ↦ ?_
  have hm : restrictCell f m = restrictCell g m := congrArg (fun x ↦ x m) hfg
  have h0 := ae_iff.mp ((coeFn_restrictCell f m).symm.trans (hm ▸ coeFn_restrictCell g m))
  rwa [Measure.restrict_apply₀' (measurableSet_wienerCell m).nullMeasurableSet,
    Set.inter_comm] at h0

/-- Surjectivity of `toLpCells` by piecewise assembly over the partition `⋃ m : ℤ, [m, m + 1)`. -/
theorem toLpCells_surjective : Function.Surjective (toLpCells (𝕜 := 𝕜) (p := p) (q := q)) := by
  intro g
  let F : ℝ → 𝕜 := fun x ↦ (g ⌊x⌋ : ℝ → 𝕜) x
  let FN : ℕ → ℝ → 𝕜 := fun N x ↦
    ∑ m ∈ Finset.Icc (-(N : ℤ)) N, (Set.Ico (m : ℝ) ((m : ℝ) + 1)).indicator (g m) x
  have hF_meas : StronglyMeasurable F := stronglyMeasurable_of_tendsto atTop (f := FN)
    (fun N ↦ Finset.stronglyMeasurable_fun_sum _ fun m _ ↦
      (Lp.stronglyMeasurable (g m)).indicator measurableSet_Ico)
    (tendsto_pi_nhds.2 fun x ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ge_atTop ⌊x⌋.natAbs] with N hN
      have hmem : ⌊x⌋ ∈ Finset.Icc (-(N : ℤ)) N := by simp only [Finset.mem_Icc]; omega
      have hxmem : x ∈ Set.Ico (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) :=
        ⟨Int.floor_le x, Int.lt_floor_add_one x⟩
      refine ((Finset.sum_eq_single ⌊x⌋ (fun m _ hm ↦ Set.indicator_of_notMem
        (fun (hxm : x ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1)) ↦ hm (Int.floor_eq_iff.mpr hxm).symm)
        (g m : ℝ → 𝕜)) (fun h ↦ absurd hmem h)).trans
        (Set.indicator_of_mem hxmem (g ⌊x⌋ : ℝ → 𝕜))).symm)
  have hF_cell (m : ℤ) : F =ᵐ[volume.restrict (wienerCell m)] (g m : ℝ → 𝕜) := by
    filter_upwards [ae_restrict_mem (measurableSet_wienerCell m), ae_restrict_of_ae
      (ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ (m : ℝ) + 1} = 0))] with x hx hnx
    dsimp only [F]; rw [Int.floor_eq_iff.mpr ⟨hx.1, lt_of_le_of_ne hx.2 hnx⟩]
  let gAEEq : ℝ →ₘ[volume] 𝕜 := AEEqFun.mk F hF_meas.aestronglyMeasurable
  have hF_ae : ⇑gAEEq =ᵐ[volume] F := AEEqFun.coeFn_mk F hF_meas.aestronglyMeasurable
  have hnorm (m : ℤ) : (eLpNorm ⇑gAEEq p (volume.restrict (wienerCell m))).toReal = ‖g m‖ := by
    rw [eLpNorm_congr_ae ((hF_ae.filter_mono ae_restrict_le).trans (hF_cell m)), Lp.norm_def]
  refine ⟨⟨gAEEq, fun m ↦ ((Lp.memLp (g m)).ae_eq (hF_cell m).symm).ae_eq
      (ae_restrict_of_ae hF_ae.symm), by simp_rw [hnorm]; exact (lp.memℓp g).norm⟩,
    lp.ext <| funext fun m ↦ ?_⟩
  rw [toLpCells_apply]; exact Lp.ext <| (coeFn_restrictCell _ m).trans <|
    EventuallyEq.trans (ae_restrict_of_ae hF_ae) (hF_cell m)

end CellDecomposition

section NormedSpace

variable {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

instance instNormedAddCommGroup : NormedAddCommGroup (WienerAmalgam 𝕜 p q) :=
  NormedAddCommGroup.induced (WienerAmalgam 𝕜 p q) _ (toLpCellsₗ 𝕜 p q)
    (fun f g h ↦ toLpCells_injective
      ((toLpCellsₗ_apply f).symm.trans (h.trans (toLpCellsₗ_apply g))))

/-- The norm on `WienerAmalgam 𝕜 p q` equals the `ℓ^q` norm of its cell restrictions. -/
theorem norm_def (f : WienerAmalgam 𝕜 p q) : ‖f‖ = ‖toLpCells f‖ := by
  change ‖toLpCellsₗ 𝕜 p q f‖ = ‖toLpCells f‖; rw [toLpCellsₗ_apply]

/-- Distance on `WienerAmalgam 𝕜 p q` in terms of norm of the difference. -/
theorem dist_def (f g : WienerAmalgam 𝕜 p q) : dist f g = ‖-f + g‖ := dist_eq_norm_neg_add f g

instance instNormedSpace : NormedSpace 𝕜 (WienerAmalgam 𝕜 p q) where
  norm_smul_le c f := by simp only [norm_def, toLpCells_smul]; exact norm_smul_le c (toLpCells f)

variable (𝕜 p q) in
/-- Isometric equivalence `WienerAmalgam 𝕜 p q ≃ₗᵢ[𝕜] lp (fun m ↦ L^p(wienerCell m)) q`. -/
def toLpCellsEquiv :
    WienerAmalgam 𝕜 p q ≃ₗᵢ[𝕜] lp (fun m : ℤ ↦ Lp 𝕜 p (volume.restrict (wienerCell m))) q :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := toLpCellsₗ 𝕜 p q, norm_map' := fun _ ↦ rfl }
    (fun g ↦ let ⟨f, hf⟩ := toLpCells_surjective g; ⟨f, (toLpCellsₗ_apply f).trans hf⟩)

/-- Under `toLpCellsEquiv`, elements map to `toLpCells f`. -/
theorem toLpCellsEquiv_eq_toLpCells (f : WienerAmalgam 𝕜 p q) :
    toLpCellsEquiv 𝕜 p q f = toLpCells f :=
  (congrFun (LinearIsometryEquiv.coe_ofSurjective _ _) f).trans (toLpCellsₗ_apply f)

/-- Coordinate evaluation of `toLpCellsEquiv`. -/
theorem toLpCellsEquiv_apply (f : WienerAmalgam 𝕜 p q) (m : ℤ) :
    toLpCellsEquiv 𝕜 p q f m = restrictCell f m := by
  rw [toLpCellsEquiv_eq_toLpCells, toLpCells_apply]

/-- `WienerAmalgam 𝕜 p q` is a Banach space for `1 ≤ p, q ≤ ∞`. -/
instance instCompleteSpace : CompleteSpace (WienerAmalgam 𝕜 p q) :=
  (toLpCellsEquiv 𝕜 p q).toIsometryEquiv.completeSpace

private lemma preimage_sub_wienerCell (m k : ℤ) :
    (fun x : ℝ ↦ x - (m : ℝ)) ⁻¹' wienerCell k = wienerCell (k + m) := by
  ext x; simp only [Set.mem_preimage, wienerCell_apply, Set.mem_Icc, Int.cast_add]
  constructor <;> rintro ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma preimage_sub_unit (m : ℤ) :
    (fun x : ℝ ↦ x - (m : ℝ)) ⁻¹' Set.Icc (0 : ℝ) 1 = wienerCell m := by
  rw [← wienerCell_zero, preimage_sub_wienerCell, zero_add]

private lemma preimage_add_cell (m : ℤ) :
    (fun x : ℝ ↦ x + (m : ℝ)) ⁻¹' wienerCell m = Set.Icc (0 : ℝ) 1 := by
  ext x; simp [wienerCell_apply]

private lemma measurePreserving_add_int_unit (m : ℤ) :
    MeasurePreserving (fun x : ℝ ↦ x + (m : ℝ))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (wienerCell m)) := by
  rw [← preimage_add_cell m]
  exact (measurePreserving_add_right volume (m : ℝ)).restrict_preimage_emb
    (measurableEmbedding_addRight (m : ℝ)) (wienerCell m)

private lemma measurePreserving_sub_wienerCell (m k : ℤ) :
    MeasurePreserving (fun x : ℝ ↦ x - (m : ℝ))
      (volume.restrict (wienerCell k)) (volume.restrict (wienerCell (k - m))) := by
  rw [show wienerCell k = (fun x : ℝ ↦ x - (m : ℝ)) ⁻¹' wienerCell (k - m) by
    rw [preimage_sub_wienerCell, sub_add_cancel]]
  exact (measurePreserving_sub_right volume (m : ℝ)).restrict_preimage_emb
    (measurableEmbedding_subRight (m : ℝ)) (wienerCell (k - m))

private def cellToUnitEquiv (m : ℤ) :
    Lp 𝕜 p (volume.restrict (wienerCell m)) ≃ₗᵢ[𝕜] Lp 𝕜 p (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  Lp.compMeasurePreservingₗᵢEquiv 𝕜 (measurePreserving_add_int_unit m)
    (by simpa [sub_self, wienerCell_zero] using measurePreserving_sub_wienerCell m m)
    (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp))

variable (𝕜 p q) in
/-- Isometric identification of `WienerAmalgam 𝕜 p q` with `lp (fun _ : ℤ ↦ L^p([0, 1])) q`. -/
def toLpUnitEquiv : WienerAmalgam 𝕜 p q ≃ₗᵢ[𝕜]
    lp (fun _ : ℤ ↦ Lp 𝕜 p (volume.restrict (Set.Icc (0 : ℝ) 1))) q :=
  (toLpCellsEquiv 𝕜 p q).trans (lp.congrFiber q (cellToUnitEquiv (𝕜 := 𝕜) (p := p)))

/-- Almost-everywhere pointwise formula on `[0, 1]` for the `m`-th component of `toLpUnitEquiv`. -/
theorem coeFn_toLpUnitEquiv (f : WienerAmalgam 𝕜 p q) (m : ℤ) :
    ⇑(toLpUnitEquiv 𝕜 p q f m) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun x : ℝ ↦ f (x + (m : ℝ)) := by
  have heq : toLpUnitEquiv 𝕜 p q f m = cellToUnitEquiv m (restrictCell f m) := by
    dsimp only [toLpUnitEquiv]
    rw [LinearIsometryEquiv.trans_apply, lp.congrFiber_apply, toLpCellsEquiv_apply]
  rw [heq, cellToUnitEquiv]
  exact (Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜 _ _ _ (restrictCell f m)).trans
    ((measurePreserving_add_int_unit m).quasiMeasurePreserving.ae_eq_comp (coeFn_restrictCell f m))

/-- Summability of `‖restrictCell f m‖ ^ q.toReal` when `q ≠ ∞`. -/
theorem summable_cell_norm_rpow (hq : q ≠ ∞) (f : WienerAmalgam 𝕜 p q) :
    Summable fun m : ℤ ↦ ‖restrictCell f m‖ ^ q.toReal :=
  (lp.memℓp (toLpCells f)).summable (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq)

/-- Exact `ℓ^q` norm identity `‖f‖ ^ q.toReal = ∑' m : ℤ, ‖restrictCell f m‖ ^ q.toReal`. -/
theorem norm_rpow_eq_tsum (hq : q ≠ ∞) (f : WienerAmalgam 𝕜 p q) :
    ‖f‖ ^ q.toReal = ∑' m : ℤ, ‖restrictCell f m‖ ^ q.toReal := by
  rw [norm_def, lp.norm_rpow_eq_tsum (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq)]
  rfl

/-- Exact `ℓ^∞` norm identity `‖f‖ = ⨆ m : ℤ, ‖restrictCell f m‖`. -/
theorem norm_eq_ciSup (f : WienerAmalgam 𝕜 p ∞) : ‖f‖ = ⨆ m : ℤ, ‖restrictCell f m‖ := by
  rw [norm_def, lp.norm_eq_ciSup]; rfl

/-- Reflexivity of `WienerAmalgam 𝕜 p q` for `1 < p < ∞` and `1 < q < ∞`. -/
theorem surjective_inclusionInDoubleDual (hp₁ : 1 < p) (hp : p ≠ ∞) (hq₁ : 1 < q) (hq : q ≠ ∞) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (WienerAmalgam 𝕜 p q)) := by
  rw [(toLpCellsEquiv 𝕜 p q).toContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff]
  exact lp.surjective_inclusionInDoubleDual_of_forall hq₁ hq fun _ ↦
    MeasureTheory.Lp.surjective_inclusionInDoubleDual hp₁ hp

end NormedSpace

section Operators

private lemma memℓp_indicator_real {q : ℝ≥0∞} [Fact (1 ≤ q)] (m : ℤ) (r : ℝ) :
    Memℓp (fun k : ℤ ↦ if k = m then r else 0) q := by
  rcases eq_or_ne q ∞ with rfl | hq
  · exact memℓp_infty_iff.mpr ⟨|r|, by rintro _ ⟨k, rfl⟩; dsimp only; split_ifs <;> simp⟩
  · have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
    exact (memℓp_gen_iff hq0).mpr <| summable_of_ne_finset_zero (s := {m}) fun k hk ↦ by
      simp [show k ≠ m by simpa using hk, Real.zero_rpow hq0.ne']

variable {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

private lemma ae_notMem_wienerCell_of_ne {m k : ℤ} (h : m ≠ k) :
    ∀ᵐ x ∂volume.restrict (wienerCell k), x ∉ wienerCell m := by
  filter_upwards [ae_restrict_mem (measurableSet_wienerCell k),
    ae_restrict_of_ae (ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ (m : ℝ)} = 0)),
    ae_restrict_of_ae (ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ (m : ℝ) + 1} = 0))]
    with x hxk hx1 hx2 hxm
  simp only [wienerCell_apply, Set.mem_Icc] at hxk hxm
  have hk1 : k ≤ m + 1 := Int.cast_le.mp (by push_cast; exact hxk.1.trans hxm.2)
  have hm1 : m ≤ k + 1 := Int.cast_le.mp (by push_cast; exact hxm.1.trans hxk.2)
  rcases (show k = m + 1 ∨ m = k + 1 by omega) with rfl | rfl
  · push_cast at hxk; exact hx2 (le_antisymm hxm.2 hxk.1)
  · push_cast at hx1 hxk hxm; exact hx1 (le_antisymm hxk.2 hxm.1)

omit [RCLike 𝕜] [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
private lemma ae_comp_sub (b : ℝ) {g₁ g₂ : ℝ → 𝕜} (h : g₁ =ᵐ[volume] g₂) :
    (fun x ↦ g₁ (x - b)) =ᵐ[volume] fun x ↦ g₂ (x - b) :=
  (measurePreserving_sub_right volume b).quasiMeasurePreserving.ae_eq_comp h

omit [RCLike 𝕜] [Fact (1 ≤ p)] in
private lemma memℓp_shift {u : ℤ → ℝ} (hu : Memℓp u q) (k : ℤ) :
    Memℓp (fun m : ℤ ↦ u (m + k)) q := by
  rcases eq_or_ne q ∞ with rfl | hq
  · rcases memℓp_infty_iff.mp hu with ⟨C, hC⟩
    exact memℓp_infty_iff.mpr ⟨C, by rintro _ ⟨m, rfl⟩; exact hC ⟨m + k, rfl⟩⟩
  · have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
    exact (memℓp_gen_iff hq0).mpr <|
      (Equiv.addRight k).summable_iff.mpr ((memℓp_gen_iff hq0).mp hu)

private def shiftCellNorm (f : WienerAmalgam 𝕜 p q) (k : ℤ) : lp (fun _ : ℤ ↦ ℝ) q :=
  ⟨fun m ↦ ‖restrictCell f (m + k)‖, memℓp_shift (lp.memℓp (toLpCells f)).norm k⟩

private lemma shiftCellNorm_apply (f : WienerAmalgam 𝕜 p q) (k m : ℤ) :
    shiftCellNorm f k m = ‖restrictCell f (m + k)‖ := rfl

private lemma norm_shiftCellNorm (f : WienerAmalgam 𝕜 p q) (k : ℤ) :
    ‖shiftCellNorm f k‖ = ‖f‖ := by
  rw [norm_def]
  have hn (m : ℤ) : ‖shiftCellNorm f k m‖ = ‖toLpCells f (m + k)‖ := by
    rw [shiftCellNorm_apply, Real.norm_of_nonneg (norm_nonneg _), toLpCells_apply]
  rcases eq_or_ne q ∞ with rfl | hq
  · rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup]; simp_rw [hn]
    exact (Equiv.addRight k).iSup_comp (g := fun m ↦ ‖toLpCells f m‖)
  · have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
    refine Real.rpow_left_injOn hq0.ne' (lp.norm_nonneg' _) (lp.norm_nonneg' _) ?_
    dsimp only; rw [lp.norm_rpow_eq_tsum hq0, lp.norm_rpow_eq_tsum hq0]; simp_rw [hn]
    exact (Equiv.addRight k).tsum_eq (fun m ↦ ‖toLpCells f m‖ ^ q.toReal)

omit [Fact (1 ≤ q)] in
private lemma eLpNorm_sub_const_cell_le (a : ℝ) (f : WienerAmalgam 𝕜 p q) (m : ℤ) :
    eLpNorm (fun x : ℝ ↦ f (x - a)) p (volume.restrict (wienerCell m)) ≤
      eLpNorm f p (volume.restrict (wienerCell (m + ⌊-a⌋))) +
        eLpNorm f p (volume.restrict (wienerCell (m + ⌊-a⌋ + 1))) := by
  let T : ℝ → ℝ := (· - a); let k₀ : ℤ := ⌊-a⌋
  let S₁ := T ⁻¹' wienerCell (m + k₀); let S₂ := T ⁻¹' wienerCell (m + k₀ + 1)
  have hs (j : ℤ) : MeasurableSet (T ⁻¹' wienerCell j) :=
    (measurableSet_wienerCell j).preimage (measurable_id.sub_const a)
  have hcov : wienerCell m ⊆ S₁ ∪ S₂ := fun x ⟨_, _⟩ ↦ by
    have := Int.floor_le (-a); have := Int.lt_floor_add_one (-a)
    rcases le_total (x - a) ((m + k₀ : ℝ) + 1) with hle | hge
    · exact Or.inl ⟨by push_cast; linarith, by push_cast; exact hle⟩
    · exact Or.inr ⟨by push_cast; exact hge, by push_cast; linarith⟩
  let h : ℝ → 𝕜 := fun x ↦ f (x - a)
  have hsm : StronglyMeasurable h :=
    f.stronglyMeasurable.comp_measurable (measurable_id.sub_const a)
  have hcell (j : ℤ) : eLpNorm h p (volume.restrict (T ⁻¹' wienerCell j)) =
      eLpNorm f p (volume.restrict (wienerCell j)) :=
    eLpNorm_comp_measurePreserving f.stronglyMeasurable.aestronglyMeasurable
      ((measurePreserving_sub_right volume a).restrict_preimage_emb
        (measurableEmbedding_subRight a) (wienerCell j))
  have hle : eLpNorm ((wienerCell m).indicator h) p volume ≤
      eLpNorm (fun x ↦ ‖S₁.indicator h x‖ + ‖S₂.indicator h x‖) p volume :=
    eLpNorm_mono (hsm.indicator (measurableSet_wienerCell m)).aestronglyMeasurable fun x ↦ by
      rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      by_cases hxm : x ∈ wienerCell m
      · rw [Set.indicator_of_mem hxm]; rcases hcov hxm with hx1 | hx2
        · rw [Set.indicator_of_mem hx1]; exact le_add_of_nonneg_right (norm_nonneg _)
        · rw [Set.indicator_of_mem hx2]; exact le_add_of_nonneg_left (norm_nonneg _)
      · rw [Set.indicator_of_notMem hxm, norm_zero]; positivity
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_wienerCell m).nullMeasurableSet]
  refine hle.trans ((eLpNorm_add_le Fact.out).trans_eq ?_)
  rw [eLpNorm_norm _ (hsm.indicator (hs _)).aestronglyMeasurable,
    eLpNorm_norm _ (hsm.indicator (hs _)).aestronglyMeasurable,
    eLpNorm_indicator_eq_eLpNorm_restrict (hs _).nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict (hs _).nullMeasurableSet, hcell, hcell]

private lemma translateFun_cell_bound (a : ℝ) (f : WienerAmalgam 𝕜 p q) (m : ℤ) :
    (eLpNorm (fun x : ℝ ↦ f (x - a)) p (volume.restrict (wienerCell m))).toReal ≤
      (shiftCellNorm f ⌊-a⌋ + shiftCellNorm f (⌊-a⌋ + 1)) m := by
  have hlt1 := (f.memLp_cell (m + ⌊-a⌋)).eLpNorm_ne_top
  have hlt2 := (f.memLp_cell (m + ⌊-a⌋ + 1)).eLpNorm_ne_top
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hlt1, hlt2⟩)
    (eLpNorm_sub_const_cell_le a f m)).trans_eq ?_
  rw [ENNReal.toReal_add hlt1 hlt2, ← norm_restrictCell, ← norm_restrictCell]
  exact show _ = shiftCellNorm f ⌊-a⌋ m + shiftCellNorm f (⌊-a⌋ + 1) m by
    rw [shiftCellNorm_apply, shiftCellNorm_apply, add_assoc]

private def translateFun (a : ℝ) (f : WienerAmalgam 𝕜 p q) : WienerAmalgam 𝕜 p q :=
  let hmp := measurePreserving_sub_right volume a
  let gAEEq : ℝ →ₘ[volume] 𝕜 := f.toAEEqFun.compMeasurePreserving (fun x ↦ x - a) hmp
  have hg_ae : ⇑gAEEq =ᵐ[volume] fun x ↦ f (x - a) := AEEqFun.coeFn_compMeasurePreserving _ hmp
  ⟨gAEEq, fun m ↦ by
    change eLpNorm ⇑gAEEq p (volume.restrict (wienerCell m)) < ∞
    rw [eLpNorm_congr_ae (ae_restrict_of_ae hg_ae)]
    exact (eLpNorm_sub_const_cell_le a f m).trans_lt <| ENNReal.add_lt_top.2
      ⟨(f.memLp_cell (m + ⌊-a⌋)).eLpNorm_lt_top, (f.memLp_cell (m + ⌊-a⌋ + 1)).eLpNorm_lt_top⟩,
    (lp.memℓp (shiftCellNorm f ⌊-a⌋ + shiftCellNorm f (⌊-a⌋ + 1))).mono fun m ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, eLpNorm_congr_ae (ae_restrict_of_ae hg_ae)]
      exact translateFun_cell_bound a f m⟩

private lemma translateFun_coeFn (a : ℝ) (f : WienerAmalgam 𝕜 p q) :
    ⇑(translateFun a f) =ᵐ[volume] fun x ↦ f (x - a) :=
  AEEqFun.coeFn_compMeasurePreserving _ (measurePreserving_sub_right volume a)

private lemma norm_translateFun_le (a : ℝ) (f : WienerAmalgam 𝕜 p q) :
    ‖translateFun a f‖ ≤ 2 * ‖f‖ := by
  let v := shiftCellNorm f ⌊-a⌋ + shiftCellNorm f (⌊-a⌋ + 1)
  rw [norm_def]
  refine (lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' (x := toLpCells (translateFun a f))
    (y := v) fun m ↦ ?_).trans ((norm_add_le _ _).trans_eq <| by
    rw [norm_shiftCellNorm, norm_shiftCellNorm, two_mul])
  change ‖toLpCells (translateFun a f) m‖ ≤ ‖v m‖
  have hv0 : 0 ≤ v m := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [toLpCells_apply, norm_restrictCell,
    eLpNorm_congr_ae (ae_restrict_of_ae (translateFun_coeFn a f)), Real.norm_of_nonneg hv0]
  exact translateFun_cell_bound a f m

/-- Continuous translation operator `(translate a f)(x) = f(x - a)` on `WienerAmalgam 𝕜 p q`. -/
def translate (a : ℝ) : WienerAmalgam 𝕜 p q ≃L[𝕜] WienerAmalgam 𝕜 p q :=
  let e : WienerAmalgam 𝕜 p q ≃ₗ[𝕜] WienerAmalgam 𝕜 p q :=
    { toFun := translateFun a, invFun := translateFun (-a)
      left_inv := fun f ↦ ext_ae <| (translateFun_coeFn (-a) _).trans <|
        (ae_comp_sub (-a) (translateFun_coeFn a f)).trans <| by filter_upwards; simp
      right_inv := fun f ↦ ext_ae <| (translateFun_coeFn a _).trans <|
        (ae_comp_sub a (translateFun_coeFn (-a) f)).trans <| by filter_upwards; simp
      map_add' := fun f g ↦ ext_ae <| (translateFun_coeFn a (f + g)).trans <|
        (ae_comp_sub a (coeFn_add f g)).trans <|
        ((translateFun_coeFn a f).symm.add (translateFun_coeFn a g).symm).trans
          (coeFn_add _ _).symm
      map_smul' := fun c f ↦ ext_ae <| (translateFun_coeFn a (c • f)).trans <|
        (ae_comp_sub a (coeFn_smul c f)).trans <|
        ((translateFun_coeFn a f).symm.const_smul c).trans (coeFn_smul c _).symm }
  { toLinearEquiv := e
    continuous_toFun := AddMonoidHomClass.continuous_of_bound e 2 (norm_translateFun_le a)
    continuous_invFun :=
      AddMonoidHomClass.continuous_of_bound e.symm 2 (norm_translateFun_le (-a)) }

/-- Almost-everywhere pointwise action of `WienerAmalgam.translate`. -/
theorem translate_coeFn (a : ℝ) (f : WienerAmalgam 𝕜 p q) :
    ⇑(translate a f) =ᵐ[volume] fun x ↦ f (x - a) := translateFun_coeFn a f

/-- Operator bound `‖translate a f‖ ≤ 2 * ‖f‖`. -/
theorem norm_translate_le (a : ℝ) (f : WienerAmalgam 𝕜 p q) :
    ‖translate a f‖ ≤ 2 * ‖f‖ := norm_translateFun_le a f

/-- The inverse of `translate a` is `translate (-a)`. -/
@[simp] theorem translate_symm (a : ℝ) :
    (translate a : WienerAmalgam 𝕜 p q ≃L[𝕜] WienerAmalgam 𝕜 p q).symm = translate (-a) :=
  ContinuousLinearEquiv.ext (funext fun _ ↦ rfl)

/-- Isometric integer translation `(translateInt m f)(x) = f(x - m)` on `WienerAmalgam`. -/
def translateInt (m : ℤ) : WienerAmalgam 𝕜 p q ≃ₗᵢ[𝕜] WienerAmalgam 𝕜 p q where
  toLinearEquiv := (translate (m : ℝ)).toLinearEquiv
  norm_map' f := by
    rw [show (translate (m : ℝ)).toLinearEquiv f = translate (m : ℝ) f from rfl,
      ← norm_shiftCellNorm f (-m), norm_def]
    refine lp.norm_eq_of_norm_apply_eq (zero_lt_one.trans_le Fact.out).ne' fun k ↦ ?_
    change ‖toLpCells (translate (m : ℝ) f) k‖ = ‖shiftCellNorm f (-m) k‖
    rw [toLpCells_apply, norm_restrictCell, shiftCellNorm_apply,
      Real.norm_of_nonneg (norm_nonneg _), ← sub_eq_add_neg, norm_restrictCell,
      eLpNorm_congr_ae (ae_restrict_of_ae (translate_coeFn (m : ℝ) f)),
      ← eLpNorm_comp_measurePreserving f.stronglyMeasurable.aestronglyMeasurable
        (measurePreserving_sub_wienerCell m k)]; rfl

/-- Almost-everywhere pointwise action of `WienerAmalgam.translateInt`. -/
theorem translateInt_coeFn (m : ℤ) (f : WienerAmalgam 𝕜 p q) :
    ⇑(translateInt m f) =ᵐ[volume] fun x ↦ f (x - (m : ℝ)) := translate_coeFn (m : ℝ) f

/-- The inverse of `translateInt m` is `translateInt (-m)`. -/
@[simp] theorem translateInt_symm (m : ℤ) :
    (translateInt m : WienerAmalgam 𝕜 p q ≃ₗᵢ[𝕜] WienerAmalgam 𝕜 p q).symm =
      translateInt (-m) :=
  LinearIsometryEquiv.ext fun f ↦ by
    change (translate (m : ℝ)).symm f = translate ((-m : ℤ) : ℝ) f
    rw [translate_symm, Int.cast_neg]

omit [Fact (1 ≤ p)] in
private def cellSupportFun (m : ℤ) (g : ℝ → 𝕜)
    (hg : MemLp g p (volume.restrict (wienerCell m))) : WienerAmalgam 𝕜 p q :=
  let gAEEq : ℝ →ₘ[volume] 𝕜 := AEEqFun.mk ((wienerCell m).indicator g)
    ((aestronglyMeasurable_indicator_iff (measurableSet_wienerCell m)).mpr hg.aestronglyMeasurable)
  have hg_ae : ⇑gAEEq =ᵐ[volume] (wienerCell m).indicator g := AEEqFun.coeFn_mk _ _
  have hae_ne {k : ℤ} (hkm : k ≠ m) :
      (wienerCell m).indicator g =ᵐ[volume.restrict (wienerCell k)] 0 :=
    (ae_notMem_wienerCell_of_ne (Ne.symm hkm)).mono fun _ hx ↦ Set.indicator_of_notMem hx _
  ⟨gAEEq, fun k ↦ by
    by_cases hkm : k = m
    · subst hkm; exact (hg.indicator (measurableSet_wienerCell k).nullMeasurableSet).ae_eq
        (ae_restrict_of_ae hg_ae.symm)
    · exact (MemLp.zero (p := p)).ae_eq ((hae_ne hkm).symm.trans (ae_restrict_of_ae hg_ae.symm)),
    by
      rw [show (fun k : ℤ ↦ (eLpNorm ⇑gAEEq p (volume.restrict (wienerCell k))).toReal) =
          fun k ↦ if k = m then (eLpNorm g p (volume.restrict (wienerCell m))).toReal else 0 from
        funext fun k ↦ by
          rw [eLpNorm_congr_ae (ae_restrict_of_ae hg_ae)]
          by_cases hkm : k = m
          · subst hkm; rw [eLpNorm_congr_ae ((ae_restrict_mem (measurableSet_wienerCell k)).mono
              fun _ hx ↦ Set.indicator_of_mem hx _)]; simp
          · rw [eLpNorm_congr_ae (hae_ne hkm)]; simp [hkm]]
      exact memℓp_indicator_real m _⟩

omit [Fact (1 ≤ p)] in
private lemma cellSupportFun_coeFn (m : ℤ) (g : ℝ → 𝕜)
    (hg : MemLp g p (volume.restrict (wienerCell m))) :
    ⇑(cellSupportFun (q := q) m g hg) =ᵐ[volume] (wienerCell m).indicator g :=
  AEEqFun.coeFn_mk _ _

private lemma toLpCells_cellSupportFun (m : ℤ) (g : ℝ → 𝕜)
    (hg : MemLp g p (volume.restrict (wienerCell m))) :
    toLpCells (cellSupportFun (q := q) m g hg) = lp.single q m (hg.toLp g) := by
  refine lp.ext (funext fun k ↦ ?_); rw [toLpCells_apply]
  by_cases hkm : k = m
  · subst hkm; rw [lp.coeFn_single, Pi.single_eq_same]; refine Lp.ext ?_
    filter_upwards [coeFn_restrictCell (cellSupportFun (q := q) k g hg) k,
      ae_restrict_of_ae (cellSupportFun_coeFn (q := q) k g hg),
      ae_restrict_mem (measurableSet_wienerCell k), hg.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Set.indicator_of_mem h3, h4]
  · rw [lp.coeFn_single, Pi.single_eq_of_ne hkm]; refine Lp.ext ?_
    filter_upwards [coeFn_restrictCell (cellSupportFun (q := q) m g hg) k,
      ae_restrict_of_ae (cellSupportFun_coeFn (q := q) m g hg),
      ae_notMem_wienerCell_of_ne (Ne.symm hkm),
      Lp.coeFn_zero 𝕜 p (volume.restrict (wienerCell k))] with x h1 h2 h3 h4
    rw [h1, h2, Set.indicator_of_notMem h3, h4, Pi.zero_apply]

private lemma cellSupportFun_add_ae {m : ℤ} {g₁₂ g₁ g₂ : ℝ → 𝕜}
    (h12 : MemLp g₁₂ p (volume.restrict (wienerCell m)))
    (h1 : MemLp g₁ p (volume.restrict (wienerCell m)))
    (h2 : MemLp g₂ p (volume.restrict (wienerCell m)))
    (hae : g₁₂ =ᵐ[volume.restrict (wienerCell m)] g₁ + g₂) :
    cellSupportFun (q := q) m g₁₂ h12 =
      cellSupportFun (q := q) m g₁ h1 + cellSupportFun (q := q) m g₂ h2 :=
  toLpCells_injective <| by
    rw [toLpCells_add, toLpCells_cellSupportFun, toLpCells_cellSupportFun,
      toLpCells_cellSupportFun, ← lp.single_add]
    exact congrArg (lp.single q m) <| Lp.ext <| h12.coeFn_toLp.trans <| hae.trans <|
      (h1.coeFn_toLp.symm.add h2.coeFn_toLp.symm).trans (Lp.coeFn_add _ _).symm

private lemma cellSupportFun_smul_ae {m : ℤ} (c : 𝕜) {g₁ g₂ : ℝ → 𝕜}
    (h1 : MemLp g₁ p (volume.restrict (wienerCell m)))
    (h2 : MemLp g₂ p (volume.restrict (wienerCell m)))
    (hae : g₁ =ᵐ[volume.restrict (wienerCell m)] c • g₂) :
    cellSupportFun (q := q) m g₁ h1 = c • cellSupportFun (q := q) m g₂ h2 :=
  toLpCells_injective <| by
    rw [toLpCells_smul, toLpCells_cellSupportFun, toLpCells_cellSupportFun, ← lp.single_smul]
    exact congrArg (lp.single q m) <| Lp.ext <| h1.coeFn_toLp.trans <| hae.trans <|
      (h2.coeFn_toLp.symm.const_smul c).trans (Lp.coeFn_smul c _).symm

/-- Continuous cell cutoff operator `(chiMul m f)(x) = 1_{[m, m + 1]}(x) * f(x)`. -/
def chiMul (m : ℤ) : WienerAmalgam 𝕜 p q →L[𝕜] WienerAmalgam 𝕜 p q :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ cellSupportFun m f (f.memLp_cell m)
      map_add' := fun f g ↦ cellSupportFun_add_ae _ _ _ (ae_restrict_of_ae (coeFn_add f g))
      map_smul' := fun c f ↦ cellSupportFun_smul_ae c _ _ (ae_restrict_of_ae (coeFn_smul c f)) }
    1 (fun f ↦ by
      rw [one_mul, norm_def]; change ‖toLpCells (cellSupportFun m f (f.memLp_cell m))‖ ≤ _
      rw [toLpCells_cellSupportFun, lp.norm_single (zero_lt_one.trans_le Fact.out), norm_def]
      exact lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' (toLpCells f) m)

/-- Almost-everywhere pointwise action of `WienerAmalgam.chiMul`. -/
theorem chiMul_coeFn (m : ℤ) (f : WienerAmalgam 𝕜 p q) :
    ⇑(chiMul m f) =ᵐ[volume] (wienerCell m).indicator f := cellSupportFun_coeFn m f (f.memLp_cell m)

/-- Image of `chiMul m f` under `toLpCells` is `lp.single q m (restrictCell f m)`. -/
theorem toLpCells_chiMul (m : ℤ) (f : WienerAmalgam 𝕜 p q) :
    toLpCells (chiMul m f) = lp.single q m (restrictCell f m) :=
  toLpCells_cellSupportFun m f (f.memLp_cell m)

/-- Operator norm bound `‖chiMul m‖ ≤ 1`. -/
theorem norm_chiMul_le (m : ℤ) :
    ‖(chiMul m : WienerAmalgam 𝕜 p q →L[𝕜] WienerAmalgam 𝕜 p q)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- For `q ≠ ∞`, every `f : WienerAmalgam 𝕜 p q` is the unconditional sum of `chiMul m f`. -/
theorem hasSum_chiMul (hq : q ≠ ∞) (f : WienerAmalgam 𝕜 p q) :
    HasSum (fun m : ℤ ↦ chiMul m f) f := by
  have hs := (lp.hasSum_single hq (toLpCellsEquiv 𝕜 p q f)).map
    (toLpCellsEquiv 𝕜 p q).symm (toLpCellsEquiv 𝕜 p q).symm.continuous
  have hfn (m : ℤ) : (toLpCellsEquiv 𝕜 p q).symm (lp.single q m (restrictCell f m)) =
      chiMul m f := (toLpCellsEquiv 𝕜 p q).symm_apply_eq.mpr
    ((toLpCellsEquiv_eq_toLpCells (chiMul m f)).trans (toLpCells_chiMul m f)).symm
  simpa only [Function.comp_def, toLpCellsEquiv_apply, hfn,
    (toLpCellsEquiv 𝕜 p q).symm_apply_apply] using hs

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
private lemma memLp_wienerCell_zero (b : Lp 𝕜 p (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    MemLp (b : ℝ → 𝕜) p (volume.restrict (wienerCell 0)) := by
  rw [wienerCell_zero]; exact Lp.memLp b

variable (𝕜 p q) in
/-- Isometric extension by zero of `L^p([0, 1])` into `WienerAmalgam 𝕜 p q`. -/
def extendUnitIcc :
    Lp 𝕜 p (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗᵢ[𝕜] WienerAmalgam 𝕜 p q where
  toFun b := cellSupportFun 0 b (memLp_wienerCell_zero b)
  map_add' b₁ b₂ := cellSupportFun_add_ae _ _ _ (by rw [wienerCell_zero]; exact Lp.coeFn_add b₁ b₂)
  map_smul' c b := cellSupportFun_smul_ae c _ _ (by rw [wienerCell_zero]; exact Lp.coeFn_smul c b)
  norm_map' b := by
    rw [norm_def]; change ‖toLpCells (cellSupportFun 0 b (memLp_wienerCell_zero b))‖ = ‖b‖
    rw [toLpCells_cellSupportFun, lp.norm_single (zero_lt_one.trans_le Fact.out),
      Lp.norm_toLp, wienerCell_zero, ← Lp.norm_def]

/-- Almost-everywhere pointwise action of `WienerAmalgam.extendUnitIcc`. -/
theorem extendUnitIcc_coeFn (b : Lp 𝕜 p (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ⇑(extendUnitIcc 𝕜 p q b) =ᵐ[volume] (Set.Icc (0 : ℝ) 1).indicator b :=
  (cellSupportFun_coeFn (q := q) 0 b (memLp_wienerCell_zero b)).trans
    (Filter.EventuallyEq.of_eq (by rw [wienerCell_zero]))

/-- `extendUnitIcc` is fixed by the `0`-th cell cutoff `chiMul 0`. -/
@[simp] theorem chiMul_zero_extendUnitIcc (b : Lp 𝕜 p (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    chiMul 0 (extendUnitIcc 𝕜 p q b) = extendUnitIcc 𝕜 p q b := ext_ae <| by
  filter_upwards [chiMul_coeFn 0 (extendUnitIcc 𝕜 p q b),
    extendUnitIcc_coeFn (q := q) b] with x h1 h2
  rw [h1, wienerCell_zero]; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx, h2]

/-- Cell restrictions of `extendUnitIcc b` vanish on all cells `m ≠ 0`. -/
theorem restrictCell_extendUnitIcc_ne (b : Lp 𝕜 p (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {m : ℤ} (hm : m ≠ 0) : restrictCell (extendUnitIcc 𝕜 p q b) m = 0 := by
  change toLpCells (cellSupportFun (q := q) 0 b (memLp_wienerCell_zero b)) m = 0
  rw [toLpCells_cellSupportFun, lp.coeFn_single, Pi.single_eq_of_ne hm]

/-- On `wienerCell 0 = [0, 1]`, `restrictCell (extendUnitIcc b) 0` agrees a.e. with `b`. -/
theorem coeFn_restrictCell_extendUnitIcc_zero
    (b : Lp 𝕜 p (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    (restrictCell (extendUnitIcc 𝕜 p q b) 0 : ℝ → 𝕜) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] b := by
  refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
  filter_upwards [(ae_restrict_iff' (measurableSet_wienerCell 0)).mp
      (coeFn_restrictCell (extendUnitIcc 𝕜 p q b) 0),
    extendUnitIcc_coeFn (q := q) b] with x hx1 hx2 hxIcc
  rw [hx1 (by rwa [wienerCell_zero]), hx2, Set.indicator_of_mem hxIcc]

/-- Integer translation intertwines cell cutoffs via
`translateInt m (chiMul n f) = chiMul (n + m) (translateInt m f)`. -/
theorem translateInt_mul_chiMul (m n : ℤ) (f : WienerAmalgam 𝕜 p q) :
    translateInt m (chiMul n f) = chiMul (n + m) (translateInt m f) := ext_ae <| by
  filter_upwards [translateInt_coeFn m (chiMul n f), ae_comp_sub (m : ℝ) (chiMul_coeFn n f),
    chiMul_coeFn (n + m) (translateInt m f), translateInt_coeFn m f] with x h1 h2 h3 h4
  rw [h1, h2, h3]; by_cases hx : x ∈ wienerCell (n + m)
  · have hxm : x - (m : ℝ) ∈ wienerCell n := by
      rwa [← preimage_sub_wienerCell m n, Set.mem_preimage] at hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxm, h4]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem
      (fun h ↦ hx <| by rwa [← preimage_sub_wienerCell m n])]

/-- Reconstructing the `m`-th cell piece `chiMul m f` by translating the unit-cell shift
`toLpUnitEquiv 𝕜 p q f m` back to `[m, m + 1]`. -/
theorem translateInt_extendUnitIcc_toLpUnitEquiv (m : ℤ) (f : WienerAmalgam 𝕜 p q) :
    translateInt m (extendUnitIcc 𝕜 p q (toLpUnitEquiv 𝕜 p q f m)) = chiMul m f := ext_ae <| by
  have hmp : MeasurePreserving (fun x : ℝ ↦ x - (m : ℝ))
      (volume.restrict (wienerCell m)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    simpa [sub_self, wienerCell_zero] using measurePreserving_sub_wienerCell m m
  have hae2 : ∀ᵐ x ∂volume, x ∈ wienerCell m → (toLpUnitEquiv 𝕜 p q f m : ℝ → 𝕜) (x - m) = f x :=
    (ae_restrict_iff' (measurableSet_wienerCell m)).mp <|
      (hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_toLpUnitEquiv f m)).mono fun x hx ↦ by
        simpa [sub_add_cancel] using hx
  filter_upwards [translateInt_coeFn m (extendUnitIcc 𝕜 p q (toLpUnitEquiv 𝕜 p q f m)),
    ae_comp_sub (m : ℝ) (extendUnitIcc_coeFn (q := q) (toLpUnitEquiv 𝕜 p q f m)),
    chiMul_coeFn m f, hae2] with x h1 h2 h3 h4
  rw [h1, h2, h3]; by_cases hx : x ∈ wienerCell m
  · have hxm : x - (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      rwa [← preimage_sub_unit m, Set.mem_preimage] at hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxm, h4 hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem
      (fun h ↦ hx <| by rwa [← preimage_sub_unit m])]

end Operators

section DualRepresentation

private def precompDual {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X ≃ₗᵢ[𝕜] Y) : StrongDual 𝕜 Y ≃ₗᵢ[𝕜] StrongDual 𝕜 X where
  toFun Φ := Φ.comp T.toContinuousLinearEquiv.toContinuousLinearMap
  invFun Ψ := Ψ.comp T.symm.toContinuousLinearEquiv.toContinuousLinearMap
  left_inv _ := ContinuousLinearMap.ext fun _ ↦ by simp
  right_inv _ := ContinuousLinearMap.ext fun _ ↦ by simp
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ by simp
  norm_map' Φ := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun x ↦ by
      simpa [T.norm_map] using Φ.le_opNorm (T x))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
      simpa [T.symm.norm_map] using
        (Φ.comp T.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (T.symm y))

private lemma sigmaFinite_wienerCell (m : ℤ) :
    SigmaFinite (volume.restrict (wienerCell m)) :=
  (⟨by rw [Measure.restrict_apply_univ, volume_wienerCell]; exact ENNReal.one_lt_top⟩ :
    IsFiniteMeasure _).toSigmaFinite

variable (𝕜 : Type*) [RCLike 𝕜] {p p' q q' : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
  [p'.HolderConjugate p] [q'.HolderConjugate q]

/-- Isometric dual `WienerAmalgam 𝕜 p' q' ≃ₗᵢ[𝕜] StrongDual 𝕜 (WienerAmalgam 𝕜 p q)`. -/
def dualEquiv (hp : p ≠ ∞) (hq : q ≠ ∞) :
    WienerAmalgam 𝕜 p' q' ≃ₗᵢ[𝕜] StrongDual 𝕜 (WienerAmalgam 𝕜 p q) :=
  let _ := sigmaFinite_wienerCell
  (toLpCellsEquiv 𝕜 p' q').trans
    ((lp.dualFamilyEquivOfEquiv 𝕜 (fun m : ℤ ↦ Lp 𝕜 p (volume.restrict (wienerCell m)))
        (fun m : ℤ ↦ Lp 𝕜 p' (volume.restrict (wienerCell m))) q' q hq
        (fun m ↦ Lp.dualEquivOfHolderConjugate 𝕜 (volume.restrict (wienerCell m)) p' p hp)).trans
      (precompDual (toLpCellsEquiv 𝕜 p q)))

variable {𝕜}

/-- Pointwise evaluation of `WienerAmalgam.dualEquiv` as the sum of cellwise integrals. -/
theorem dualEquiv_apply (hp : p ≠ ∞) (hq : q ≠ ∞)
    (f : WienerAmalgam 𝕜 p' q') (g : WienerAmalgam 𝕜 p q) :
    dualEquiv 𝕜 hp hq f g = ∑' m : ℤ, ∫ x in wienerCell m, (f : ℝ → 𝕜) x * g x := by
  let _ := sigmaFinite_wienerCell
  dsimp only [dualEquiv]; rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
  change lp.dualFamilyEquivOfEquiv 𝕜 _ _ q' q hq _
      (toLpCellsEquiv 𝕜 p' q' f) (toLpCellsEquiv 𝕜 p q g) = _
  rw [lp.dualFamilyEquivOfEquiv_apply]; refine tsum_congr fun m ↦ ?_
  rw [toLpCellsEquiv_apply, toLpCellsEquiv_apply, Lp.dualEquivOfHolderConjugate_apply]
  exact integral_congr_ae <| (coeFn_restrictCell f m).mul (coeFn_restrictCell g m)

/-- Pairing `translateInt m (extendUnitIcc b)` under `dualEquiv` reduces to cell `m`. -/
theorem dualEquiv_translateInt_extendUnitIcc_cell (hp : p ≠ ∞) (hq : q ≠ ∞)
    (m : ℤ) (b : Lp 𝕜 p' (volume.restrict (Set.Icc (0 : ℝ) 1))) (g : WienerAmalgam 𝕜 p q) :
    dualEquiv 𝕜 hp hq (translateInt m (extendUnitIcc 𝕜 p' q' b)) g =
      ∫ x in wienerCell m, (translateInt m (extendUnitIcc 𝕜 p' q' b) : ℝ → 𝕜) x * g x := by
  rw [dualEquiv_apply]; refine tsum_eq_single m fun k hk ↦ ?_
  have hae : (translateInt m (extendUnitIcc 𝕜 p' q' b) : ℝ → 𝕜) =ᵐ[volume.restrict (wienerCell k)]
      0 := by
    filter_upwards [ae_restrict_of_ae (translateInt_coeFn m (extendUnitIcc 𝕜 p' q' b)),
      ae_restrict_of_ae (ae_comp_sub (m : ℝ) (extendUnitIcc_coeFn (q := q') b)),
      ae_notMem_wienerCell_of_ne hk.symm] with x h1 h2 h3
    have hxm : x - (m : ℝ) ∉ Set.Icc (0 : ℝ) 1 := fun hmem ↦ h3 (preimage_sub_unit m ▸ hmem)
    rw [h1, h2, Set.indicator_of_notMem hxm]; rfl
  exact (integral_congr_ae (hae.mono fun x hx ↦
    show _ * g x = (0 : 𝕜) by rw [hx, Pi.zero_apply, zero_mul])).trans (integral_zero ℝ 𝕜)

/-- Change-of-variables dual pairing formula for `translateInt m (extendUnitIcc b)`. -/
theorem dualEquiv_translateInt_extendUnitIcc (hp : p ≠ ∞) (hq : q ≠ ∞)
    (m : ℤ) (b : Lp 𝕜 p' (volume.restrict (Set.Icc (0 : ℝ) 1))) (g : WienerAmalgam 𝕜 p q) :
    dualEquiv 𝕜 hp hq (translateInt m (extendUnitIcc 𝕜 p' q' b)) g =
      ∫ x in Set.Icc (0 : ℝ) 1, (b : ℝ → 𝕜) x * (translateInt (-m) g : ℝ → 𝕜) x := by
  rw [dualEquiv_translateInt_extendUnitIcc_cell]
  have hint := (measurePreserving_add_right volume (m : ℝ)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (m : ℝ))
    (fun y ↦ (translateInt m (extendUnitIcc 𝕜 p' q' b) : ℝ → 𝕜) y * g y) (wienerCell m)
  rw [preimage_add_cell m] at hint; rw [← hint]; refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae ((measurePreserving_add_right volume
      (m : ℝ)).quasiMeasurePreserving.ae_eq_comp (translateInt_coeFn m (extendUnitIcc 𝕜 p' q' b))),
    ae_restrict_of_ae (extendUnitIcc_coeFn (q := q') b),
    ae_restrict_of_ae (translateInt_coeFn (-m) g), ae_restrict_mem measurableSet_Icc]
    with x hx1 hx2 hx3 hxIcc
  dsimp only [Function.comp_apply] at hx1
  rw [hx1, add_sub_cancel_right, hx2, Set.indicator_of_mem hxIcc, hx3]; simp

end DualRepresentation

section Witness

private lemma unit_Icc_restrict_lt_top :
    volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) ≠ ∞ := by
  rw [Measure.restrict_apply_self]; exact measure_Icc_lt_top.ne

private lemma norm_indicatorConstLp_unit {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ‖indicatorConstLp p (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
      unit_Icc_restrict_lt_top (1 : 𝕜)‖ = 1 := by
  have hμ0 : volume.restrict (Set.Icc (0 : ℝ) 1) ≠ 0 := fun h ↦ by
    simpa using congrArg (fun μ : Measure ℝ ↦ μ univ) h
  have hae : (indicatorConstLp p (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
      unit_Icc_restrict_lt_top (1 : 𝕜) : ℝ → 𝕜) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun _ ↦ (1 : 𝕜) := indicatorConstLp_coeFn.trans
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hx ↦ Set.indicator_of_mem hx _)
  rw [Lp.norm_def, eLpNorm_congr_ae hae,
    eLpNorm_const (1 : 𝕜) (zero_lt_one.trans_le Fact.out).ne' hμ0]; simp

instance instNontrivial {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Nontrivial (WienerAmalgam 𝕜 p q) :=
  let b : Lp 𝕜 p (volume.restrict (Set.Icc (0 : ℝ) 1)) := indicatorConstLp p
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) unit_Icc_restrict_lt_top (1 : 𝕜)
  ⟨⟨extendUnitIcc 𝕜 p q b, 0, fun h ↦ by
    have hn := ((extendUnitIcc 𝕜 p q).norm_map b).trans norm_indicatorConstLp_unit; simp [h] at hn⟩⟩

/-- Concrete witness on `WienerAmalgam ℝ 2 2`: `1_{[0, 1]}` has norm `1`, `translateInt 1`
preserves norm `1`, and `dualEquiv` pairs it with itself to `1`. -/
theorem wienerAmalgam_two_two_witness :
    let b : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      indicatorConstLp 2 (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
        (by rw [Measure.restrict_apply_self]; exact measure_Icc_lt_top.ne) (1 : ℝ)
    let f : WienerAmalgam ℝ 2 2 := extendUnitIcc ℝ 2 2 b
    f ≠ 0 ∧ ‖f‖ = 1 ∧ ‖translateInt 1 f‖ = 1 ∧
      dualEquiv ℝ (by norm_num) (by norm_num) f f = 1 := by
  intro b f
  have hfnorm : ‖f‖ = 1 := ((extendUnitIcc ℝ 2 2).norm_map b).trans norm_indicatorConstLp_unit
  have htr0 : translateInt (0 : ℤ) f = f := ext_ae <| by
    filter_upwards [translateInt_coeFn 0 f] with x hx; simpa using hx
  refine ⟨fun h ↦ by simp [h] at hfnorm, hfnorm, by rw [(translateInt 1).norm_map, hfnorm], ?_⟩
  nth_rw 1 [← htr0, show f = extendUnitIcc ℝ 2 2 b from rfl]
  rw [dualEquiv_translateInt_extendUnitIcc]
  have hae : (fun x : ℝ ↦ (b : ℝ → ℝ) x * (translateInt (-0) f : ℝ → ℝ) x)
      =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [(indicatorConstLp_coeFn : (b : ℝ → ℝ) =ᵐ[_] _),
      ae_restrict_of_ae (translateInt_coeFn (-0) f),
      ae_restrict_of_ae (extendUnitIcc_coeFn (q := 2) b),
      ae_restrict_mem measurableSet_Icc] with x hx1 hx2 hx3 hxIcc
    have hb1 : (b : ℝ → ℝ) x = 1 := hx1.trans (Set.indicator_of_mem hxIcc _)
    rw [show (translateInt (-0) f : ℝ → ℝ) x = (b : ℝ → ℝ) x by
      simpa [f, hx3, Set.indicator_of_mem hxIcc] using hx2, hb1, one_mul]
  rw [integral_congr_ae hae, setIntegral_const]; simp

end Witness

end WienerAmalgam

end MeasureTheory
