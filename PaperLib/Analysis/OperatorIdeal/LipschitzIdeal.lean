module

public import PaperLib.Analysis.NormedSpace.BanachUltraproduct
public import PaperLib.Analysis.NormedSpace.PointedLipschitz
public import PaperLib.Analysis.OperatorIdeal.Factorable
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Lipschitz Operator Ideals and Saadi Composition Ideals

Banach ideal theory of pointed Lipschitz maps on Banach spaces: ultraproducts of pointed
Lipschitz maps, extended Lipschitz gauges, Banach Lipschitz ideals
(Achour–Rueda–Sánchez-Pérez–Yahi 2016), and Saadi's Lipschitz composition ideal
$\mathcal{A} \circ \mathrm{Lip}_0$ (2017).

## Main declarations

* `NormedSpace.PointedLipschitz.ultraproduct`: ultraproduct of uniformly Lipschitz maps.
* `NormedSpace.LipschitzGauge`, `NormedSpace.BanachLipschitzIdeal`: extended gauges and
  Banach Lipschitz ideals with component completeness and LSC constructors.
* `NormedSpace.BanachOperatorIdeal.compPointedLipschitz`: Saadi's ideal
  $\mathcal{A} \circ \mathrm{Lip}_0$.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators ENNReal NNReal

universe u v w

namespace NormedSpace

private lemma enorm_clm_le_one {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : E →L[𝕜] F} (h : ‖T‖ ≤ 1) : ‖T‖ₑ ≤ 1 := by
  rw [← _root_.ofReal_norm]; exact ENNReal.ofReal_le_one.mpr h

/-! ### 1. Lipschitz Ultraproducts -/

namespace PointedLipschitz

section Ultraproduct

variable {I : Type u} (𝒰 : Ultrafilter I) {X : I → Type v} {E : I → Type w}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedAddCommGroup (E i)]

/-- Composition of two uniformly Lipschitz families stays uniformly Lipschitz. -/
theorem bddAbove_norm_comp {F : I → Type*} [∀ i, NormedAddCommGroup (F i)]
    (g : ∀ i, PointedLipschitz (E i) (F i)) (hg : BddAbove (Set.range fun i ↦ ‖g i‖))
    (f : ∀ i, PointedLipschitz (X i) (E i)) (hf : BddAbove (Set.range fun i ↦ ‖f i‖)) :
    BddAbove (Set.range fun i ↦ ‖(g i).comp (f i)‖) := by
  obtain ⟨M₁, hM₁⟩ := hg; obtain ⟨M₂, hM₂⟩ := hf
  refine ⟨max M₁ 0 * max M₂ 0, ?_⟩; rintro _ ⟨i, rfl⟩
  exact ((g i).norm_comp_le (f i)).trans
    (mul_le_mul ((hM₁ ⟨i, rfl⟩).trans (le_max_left M₁ 0))
      ((hM₂ ⟨i, rfl⟩).trans (le_max_left M₂ 0)) (norm_nonneg _) (le_max_right M₁ 0))

/-- Coordinatewise application of a uniformly bounded family preserves `Memℓp · ∞`. -/
theorem memℓp_ultraproduct {f : ∀ i, PointedLipschitz (X i) (E i)}
    (hf : BddAbove (Set.range fun i ↦ ‖f i‖)) (x : lp X ∞) : Memℓp (fun i ↦ f i (x i)) ∞ := by
  obtain ⟨M, hM⟩ := hf; refine memℓp_infty ⟨max M 0 * ‖x‖, ?_⟩; rintro _ ⟨i, rfl⟩
  exact ((f i).norm_apply_le_norm (x i)).trans (mul_le_mul ((hM ⟨i, rfl⟩).trans
    (le_max_left M 0)) (lp.norm_apply_le_norm ENNReal.top_ne_zero x i) (norm_nonneg _)
    (le_max_right M 0))

private lemma ultraproductFun_mk (f : ∀ i, PointedLipschitz (X i) (E i))
    (hf : BddAbove (Set.range fun i ↦ ‖f i‖)) (x : lp X ∞) :
    BanachUltraproduct.mkOfBounded 𝒰
      (fun i ↦ f i (BanachUltraproduct.rep (BanachUltraproduct.mk 𝒰 x) i))
      (memℓp_ultraproduct hf _) =
      BanachUltraproduct.mkOfBounded 𝒰 (fun i ↦ f i (x i)) (memℓp_ultraproduct hf x) := by
  have hrep := BanachUltraproduct.mk_eq_iff.mp
    (BanachUltraproduct.mk_rep (BanachUltraproduct.mk 𝒰 x))
  rw [BanachUltraproduct.mkOfBounded_def, BanachUltraproduct.mkOfBounded_def,
    BanachUltraproduct.mk_eq_iff]
  obtain ⟨M, hM⟩ := hf
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ((f i).norm_sub_apply_le _ _).trans
    (mul_le_mul_of_nonneg_right ((hM ⟨i, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _)))
    (by simpa using hrep.const_mul (max M 0))

/-- Ultraproduct `(f_i)_𝒰` of a uniformly Lipschitz family of pointed Lipschitz maps. -/
def ultraproduct (f : ∀ i, PointedLipschitz (X i) (E i))
    (hf : BddAbove (Set.range fun i ↦ ‖f i‖)) :
    PointedLipschitz (BanachUltraproduct 𝒰 X) (BanachUltraproduct 𝒰 E) := by
  have hne : Nonempty I := Filter.nonempty_of_neBot (f := (𝒰 : Filter I))
  refine mkOfBound (fun z ↦ BanachUltraproduct.mkOfBounded 𝒰
      (fun i ↦ f i (BanachUltraproduct.rep z i)) (memℓp_ultraproduct hf _)) ?_
    ((norm_nonneg (f hne.some)).trans (le_ciSup hf hne.some)) fun z₁ z₂ ↦
    BanachUltraproduct.induction_on z₁ fun x₁ ↦ BanachUltraproduct.induction_on z₂ fun x₂ ↦ ?_
  · rw [← BanachUltraproduct.mk_zero, ultraproductFun_mk 𝒰 f hf]
    simp [BanachUltraproduct.mkOfBounded_eq_zero_iff]
  · rw [ultraproductFun_mk 𝒰 f hf, ultraproductFun_mk 𝒰 f hf, dist_eq_norm, dist_eq_norm,
      BanachUltraproduct.mkOfBounded_def, BanachUltraproduct.mkOfBounded_def,
      ← BanachUltraproduct.mk_sub, ← BanachUltraproduct.mk_sub]
    exact le_of_tendsto_of_tendsto (BanachUltraproduct.tendsto_norm _)
      ((BanachUltraproduct.tendsto_norm (x₁ - x₂)).const_mul (⨆ i, ‖f i‖))
      (Eventually.of_forall fun i ↦ ((f i).norm_sub_apply_le (x₁ i) (x₂ i)).trans
        (mul_le_mul_of_nonneg_right (le_ciSup hf i) (norm_nonneg _)))

@[simp] theorem ultraproduct_mk (f : ∀ i, PointedLipschitz (X i) (E i))
    (hf : BddAbove (Set.range fun i ↦ ‖f i‖)) (x : lp X ∞) :
    ultraproduct 𝒰 f hf (BanachUltraproduct.mk 𝒰 x) =
      BanachUltraproduct.mkOfBounded 𝒰 (fun i ↦ f i (x i)) (memℓp_ultraproduct hf x) := by
  dsimp only [ultraproduct]; rw [mkOfBound_apply]; exact ultraproductFun_mk 𝒰 f hf x

@[simp] theorem ultraproduct_mkOfBounded (f : ∀ i, PointedLipschitz (X i) (E i))
    (hf : BddAbove (Set.range fun i ↦ ‖f i‖)) (x : ∀ i, X i) (hx : Memℓp x ∞) :
    ultraproduct 𝒰 f hf (BanachUltraproduct.mkOfBounded 𝒰 x hx) =
      BanachUltraproduct.mkOfBounded 𝒰 (fun i ↦ f i (x i)) (memℓp_ultraproduct hf ⟨x, hx⟩) := by
  rw [BanachUltraproduct.mkOfBounded_def, ultraproduct_mk]

/-- Eventual Lipschitz norm bound passes to the ultraproduct map. -/
theorem norm_ultraproduct_le_of_eventually (f : ∀ i, PointedLipschitz (X i) (E i))
    (hf : BddAbove (Set.range fun i ↦ ‖f i‖)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (𝒰 : Filter I), ‖f i‖ ≤ C) : ‖ultraproduct 𝒰 f hf‖ ≤ C := by
  refine (norm_le_iff hC).mpr fun z₁ z₂ ↦
    BanachUltraproduct.induction_on z₁ fun x₁ ↦ BanachUltraproduct.induction_on z₂ fun x₂ ↦ ?_
  rw [ultraproduct_mk, ultraproduct_mk, dist_eq_norm, dist_eq_norm,
    BanachUltraproduct.mkOfBounded_def, BanachUltraproduct.mkOfBounded_def,
    ← BanachUltraproduct.mk_sub, ← BanachUltraproduct.mk_sub]
  exact le_of_tendsto_of_tendsto (BanachUltraproduct.tendsto_norm _)
    ((BanachUltraproduct.tendsto_norm (x₁ - x₂)).const_mul C) (h.mono fun i hi ↦
      ((f i).norm_sub_apply_le (x₁ i) (x₂ i)).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _)))

/-- Unconditional Lipschitz norm bound `‖(f_i)_𝒰‖ ≤ ⨆ i, ‖f i‖`. -/
theorem norm_ultraproduct_le (f : ∀ i, PointedLipschitz (X i) (E i))
    (hf : BddAbove (Set.range fun i ↦ ‖f i‖)) : ‖ultraproduct 𝒰 f hf‖ ≤ ⨆ i, ‖f i‖ :=
  let hne : Nonempty I := Filter.nonempty_of_neBot (f := (𝒰 : Filter I))
  norm_ultraproduct_le_of_eventually 𝒰 f hf ((norm_nonneg _).trans (le_ciSup hf hne.some))
    (Eventually.of_forall fun i ↦ le_ciSup hf i)

/-- Functoriality of `ultraproduct` under composition of pointed Lipschitz families. -/
theorem ultraproduct_comp {F : I → Type*} [∀ i, NormedAddCommGroup (F i)]
    (g : ∀ i, PointedLipschitz (E i) (F i)) (hg : BddAbove (Set.range fun i ↦ ‖g i‖))
    (f : ∀ i, PointedLipschitz (X i) (E i)) (hf : BddAbove (Set.range fun i ↦ ‖f i‖))
    (hgf : BddAbove (Set.range fun i ↦ ‖(g i).comp (f i)‖) := bddAbove_norm_comp g hg f hf) :
    (ultraproduct 𝒰 g hg).comp (ultraproduct 𝒰 f hf) =
      ultraproduct 𝒰 (fun i ↦ (g i).comp (f i)) hgf := by
  ext z; exact BanachUltraproduct.induction_on z fun _ ↦ by simp

/-- Compatibility of `ultraproduct` with linear post-composition via `mapCLM`. -/
theorem ultraproduct_mapCLM_left {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : I → Type*} [∀ i, NormedSpace 𝕜 (E i)] [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace 𝕜 (F i)] (T : ∀ i, E i →L[𝕜] F i) (hT : BddAbove (Set.range fun i ↦ ‖T i‖))
    (f : ∀ i, PointedLipschitz (X i) (E i)) (hf : BddAbove (Set.range fun i ↦ ‖f i‖))
    (hTf : BddAbove (Set.range fun i ↦ ‖(T i).toPointedLipschitz.comp (f i)‖) :=
      bddAbove_norm_comp (fun i ↦ (T i).toPointedLipschitz)
        (by simpa only [ContinuousLinearMap.norm_toPointedLipschitz] using hT) f hf) :
    (BanachUltraproduct.mapCLM 𝒰 T hT).toPointedLipschitz.comp (ultraproduct 𝒰 f hf) =
      ultraproduct 𝒰 (fun i ↦ (T i).toPointedLipschitz.comp (f i)) hTf := by
  ext z; exact BanachUltraproduct.induction_on z fun _ ↦ by simp

/-- Compatibility of `ultraproduct` with linear pre-composition via `mapCLM`. -/
theorem ultraproduct_mapCLM_right {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {X₀ : I → Type*} [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, NormedSpace 𝕜 (X₀ i)]
    [∀ i, NormedSpace 𝕜 (X i)]
    (f : ∀ i, PointedLipschitz (X i) (E i)) (hf : BddAbove (Set.range fun i ↦ ‖f i‖))
    (B : ∀ i, X₀ i →L[𝕜] X i) (hB : BddAbove (Set.range fun i ↦ ‖B i‖))
    (hfB : BddAbove (Set.range fun i ↦ ‖(f i).comp (B i).toPointedLipschitz‖) :=
      bddAbove_norm_comp f hf (fun i ↦ (B i).toPointedLipschitz)
        (by simpa only [ContinuousLinearMap.norm_toPointedLipschitz] using hB)) :
    (ultraproduct 𝒰 f hf).comp (BanachUltraproduct.mapCLM 𝒰 B hB).toPointedLipschitz =
      ultraproduct 𝒰 (fun i ↦ (f i).comp (B i).toPointedLipschitz) hfB := by
  ext z; exact BanachUltraproduct.induction_on z fun _ ↦ by simp

/-- Ultraproduct of continuous linear operators equals the pointed wrapper of `mapCLM`. -/
theorem ultraproduct_toPointedLipschitz {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [∀ i, NormedSpace 𝕜 (X i)] [∀ i, NormedSpace 𝕜 (E i)]
    (T : ∀ i, X i →L[𝕜] E i) (hT : BddAbove (Set.range fun i ↦ ‖T i‖))
    (hT' : BddAbove (Set.range fun i ↦ ‖(T i).toPointedLipschitz‖) := by
      simpa only [ContinuousLinearMap.norm_toPointedLipschitz] using hT) :
    ultraproduct 𝒰 (fun i ↦ (T i).toPointedLipschitz) hT' =
      (BanachUltraproduct.mapCLM 𝒰 T hT).toPointedLipschitz := by
  ext z; exact BanachUltraproduct.induction_on z fun _ ↦ by simp

/-- Ultraproduct of a constant pointed Lipschitz map intertwines `constLinearIsometry`. -/
theorem ultraproduct_const {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X₀ : Type v} {E₀ : Type w}
    [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    (f₀ : PointedLipschitz X₀ E₀)
    (hf₀ : BddAbove (Set.range fun _ : I ↦ ‖f₀‖) := ⟨‖f₀‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩) :
    (ultraproduct 𝒰 (fun _ : I ↦ f₀) hf₀).comp
        (BanachUltraproduct.constLinearIsometry 𝕜 𝒰 X₀).toContinuousLinearMap.toPointedLipschitz =
      (BanachUltraproduct.constLinearIsometry 𝕜 𝒰 E₀).toContinuousLinearMap.toPointedLipschitz.comp
        f₀ := by
  ext x; simp only [comp_apply, ContinuousLinearMap.toPointedLipschitz_apply]
  change ultraproduct 𝒰 (fun _ ↦ f₀) hf₀ (BanachUltraproduct.constLinearIsometry 𝕜 𝒰 X₀ x) =
    BanachUltraproduct.constLinearIsometry 𝕜 𝒰 E₀ (f₀ x)
  rw [BanachUltraproduct.constLinearIsometry_apply, BanachUltraproduct.constLinearIsometry_apply,
    BanachUltraproduct.const_eq_mkOfBounded, BanachUltraproduct.const_eq_mkOfBounded,
    ultraproduct_mkOfBounded]

end Ultraproduct

end PointedLipschitz

/-! ### 2. Extended Lipschitz Gauges and Banach Lipschitz Ideals -/

/-- Extended gauge on `PointedLipschitz X E` taking values in `ℝ≥0∞`, dominating `‖·‖ₑ`,
subadditive, and absolutely homogeneous. -/
structure LipschitzGauge (𝕜 : Type*) [NontriviallyNormedField 𝕜] (X E : Type*)
    [MetricSpace X] [Zero X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] where
  /-- Underlying `ℝ≥0∞`-valued gauge function. -/
  toFun : PointedLipschitz X E → ℝ≥0∞
  /-- Subadditivity of the gauge. -/
  map_add_le' : ∀ f g : PointedLipschitz X E, toFun (f + g) ≤ toFun f + toFun g
  /-- Absolute homogeneity of the gauge. -/
  map_smul' : ∀ (c : 𝕜) (f : PointedLipschitz X E), toFun (c • f) = ‖c‖ₑ * toFun f
  /-- Domination of the extended Lipschitz norm. -/
  lip_enorm_le' : ∀ f : PointedLipschitz X E, ‖f‖ₑ ≤ toFun f

namespace LipschitzGauge

section Basic

variable {𝕜 X E : Type*} [NontriviallyNormedField 𝕜] [MetricSpace X] [Zero X]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

instance instFunLike : FunLike (LipschitzGauge 𝕜 X E) (PointedLipschitz X E) ℝ≥0∞ where
  coe g := g.toFun; coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {g₁ g₂ : LipschitzGauge 𝕜 X E} (h : ∀ f, g₁ f = g₂ f) : g₁ = g₂ :=
  DFunLike.ext g₁ g₂ h

theorem coe_mk (φ : PointedLipschitz X E → ℝ≥0∞) (h₁ h₂ h₃) :
    ⇑(⟨φ, h₁, h₂, h₃⟩ : LipschitzGauge 𝕜 X E) = φ := rfl

variable (g : LipschitzGauge 𝕜 X E)

theorem map_add_le (f₁ f₂ : PointedLipschitz X E) : g (f₁ + f₂) ≤ g f₁ + g f₂ := g.map_add_le' f₁ f₂

@[simp] theorem map_smul (c : 𝕜) (f : PointedLipschitz X E) : g (c • f) = ‖c‖ₑ * g f :=
  g.map_smul' c f

theorem lip_enorm_le (f : PointedLipschitz X E) : ‖f‖ₑ ≤ g f := g.lip_enorm_le' f

@[simp] theorem map_zero : g 0 = 0 := by simpa using g.map_smul (0 : 𝕜) 0

@[simp] theorem map_neg (f : PointedLipschitz X E) : g (-f) = g f := by
  simpa using g.map_smul (-1 : 𝕜) f

@[simp] theorem map_eq_zero_iff {f : PointedLipschitz X E} : g f = 0 ↔ f = 0 :=
  ⟨fun hf ↦ eNorm_eq_zero.mp (le_antisymm ((g.lip_enorm_le f).trans hf.le) zero_le),
    fun hf ↦ by simp [hf]⟩

/-- The `𝕜`-submodule of `PointedLipschitz X E` where `g` is finite. -/
def finiteSubmodule : Submodule 𝕜 (PointedLipschitz X E) where
  carrier := {f | g f < ∞}
  add_mem' h₁ h₂ := (g.map_add_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩)
  zero_mem' := by simp
  smul_mem' c {f} hf := by simpa using ENNReal.mul_lt_top eNorm_lt_top hf

@[simp] theorem mem_finiteSubmodule {f : PointedLipschitz X E} :
    f ∈ g.finiteSubmodule ↔ g f < ∞ := Iff.rfl

/-- The normed carrier space `{f : PointedLipschitz X E // g f < ∞}` associated to `g`. -/
@[ext] structure Carrier (g : LipschitzGauge 𝕜 X E) where
  /-- Underlying pointed Lipschitz map. -/
  toPointedLipschitz : PointedLipschitz X E
  /-- Finiteness certificate for the gauge value. -/
  mem_finiteSubmodule : toPointedLipschitz ∈ g.finiteSubmodule

namespace Carrier

variable {g}

theorem gauge_lt_top (f : g.Carrier) : g f.toPointedLipschitz < ∞ := f.mem_finiteSubmodule

theorem toPointedLipschitz_injective :
    Function.Injective (toPointedLipschitz : g.Carrier → PointedLipschitz X E) :=
  fun _ _ ↦ Carrier.ext

instance instZero : Zero g.Carrier := ⟨⟨0, g.finiteSubmodule.zero_mem⟩⟩

instance instAdd : Add g.Carrier := ⟨fun a b ↦ ⟨a.1 + b.1, g.finiteSubmodule.add_mem a.2 b.2⟩⟩

instance instNeg : Neg g.Carrier := ⟨fun a ↦ ⟨-a.1, g.finiteSubmodule.neg_mem a.2⟩⟩

instance instSub : Sub g.Carrier := ⟨fun a b ↦ ⟨a.1 - b.1, g.finiteSubmodule.sub_mem a.2 b.2⟩⟩

instance instSMulNat : SMul ℕ g.Carrier :=
  ⟨fun n a ↦ ⟨n • a.1, g.finiteSubmodule.toAddSubgroup.nsmul_mem a.2 n⟩⟩

instance instSMulInt : SMul ℤ g.Carrier :=
  ⟨fun z a ↦ ⟨z • a.1, g.finiteSubmodule.toAddSubgroup.zsmul_mem a.2 z⟩⟩

instance instSMul : SMul 𝕜 g.Carrier := ⟨fun c a ↦ ⟨c • a.1, g.finiteSubmodule.smul_mem c a.2⟩⟩

@[simp] theorem toPointedLipschitz_zero : (0 : g.Carrier).toPointedLipschitz = 0 := rfl

@[simp] theorem toPointedLipschitz_add (f₁ f₂ : g.Carrier) :
    (f₁ + f₂).toPointedLipschitz = f₁.toPointedLipschitz + f₂.toPointedLipschitz := rfl

@[simp] theorem toPointedLipschitz_neg (f : g.Carrier) :
    (-f).toPointedLipschitz = -f.toPointedLipschitz := rfl

@[simp] theorem toPointedLipschitz_sub (f₁ f₂ : g.Carrier) :
    (f₁ - f₂).toPointedLipschitz = f₁.toPointedLipschitz - f₂.toPointedLipschitz := rfl

@[simp] theorem toPointedLipschitz_smul (c : 𝕜) (f : g.Carrier) :
    (c • f).toPointedLipschitz = c • f.toPointedLipschitz := rfl

instance instAddCommGroup : AddCommGroup g.Carrier :=
  toPointedLipschitz_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module 𝕜 g.Carrier :=
  toPointedLipschitz_injective.module 𝕜 ⟨⟨toPointedLipschitz, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

variable (g) in
/-- Gauge norm as an `AddGroupNorm` on `g.Carrier`. -/
def addGroupNorm : AddGroupNorm g.Carrier where
  toFun f := (g f.toPointedLipschitz).toReal
  map_zero' := by simp
  add_le' f₁ f₂ := by
    rw [← ENNReal.toReal_add f₁.gauge_lt_top.ne f₂.gauge_lt_top.ne]
    exact ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨f₁.gauge_lt_top, f₂.gauge_lt_top⟩).ne
      (g.map_add_le _ _)
  neg' f := by simp
  eq_zero_of_map_eq_zero' f hf := by
    rw [ENNReal.toReal_eq_zero_iff, or_iff_left f.gauge_lt_top.ne, g.map_eq_zero_iff] at hf
    exact Carrier.ext hf

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup g.Carrier :=
  (addGroupNorm g).toNormedAddCommGroup

theorem norm_def (f : g.Carrier) : ‖f‖ = (g f.toPointedLipschitz).toReal := by rfl

@[simp] theorem enorm_eq_gauge (f : g.Carrier) : ‖f‖ₑ = g f.toPointedLipschitz := by
  rw [← _root_.ofReal_norm, norm_def, ENNReal.ofReal_toReal f.gauge_lt_top.ne]

theorem ofReal_norm_eq_gauge (f : g.Carrier) :
    ENNReal.ofReal ‖f‖ = g f.toPointedLipschitz := by rw [_root_.ofReal_norm, enorm_eq_gauge]

noncomputable instance instNormedSpace : NormedSpace 𝕜 g.Carrier where
  norm_smul_le c f := by
    rw [norm_def, norm_def, toPointedLipschitz_smul, g.map_smul, ENNReal.toReal_mul, toReal_eNorm]

theorem norm_toPointedLipschitz_le (f : g.Carrier) : ‖f.toPointedLipschitz‖ ≤ ‖f‖ := by
  rw [← eNorm_le_iff_norm_le, enorm_eq_gauge]; exact g.lip_enorm_le _

variable (g) in
/-- Contractive linear inclusion `g.Carrier →L[𝕜] PointedLipschitz X E`. -/
def toPointedLipschitzL : g.Carrier →L[𝕜] PointedLipschitz X E :=
  LinearMap.mkContinuous ⟨⟨toPointedLipschitz, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    1 (fun f ↦ by simpa using norm_toPointedLipschitz_le f)

@[simp] theorem toPointedLipschitzL_apply (f : g.Carrier) :
    toPointedLipschitzL g f = f.toPointedLipschitz := by rfl

theorem norm_toPointedLipschitzL_le : ‖toPointedLipschitzL g‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end Carrier

/-- Completeness of `g.Carrier` when `E` is complete and `g` is lower semicontinuous. -/
theorem completeSpace_carrier_of_lowerSemicontinuous [CompleteSpace E]
    (h : LowerSemicontinuous g) : CompleteSpace g.Carrier := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete
    ((Carrier.toPointedLipschitzL g).uniformContinuous.comp_cauchySeq hu)
  have hbound : ∀ ε > 0, ∃ N, ∀ n ≥ N, g (f - (u n).toPointedLipschitz) ≤ ENNReal.ofReal ε :=
    fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      refine ⟨N, fun n hn ↦ not_lt.1 fun hlt ↦ ?_⟩
      obtain ⟨m, hm, hmN⟩ :=
        (((hf.sub_const _).eventually (h _ _ hlt)).and (eventually_ge_atTop N)).exists
      have hlt' : ‖u m - u n‖ < ε := by simpa [dist_eq_norm] using hN m hmN n hn
      rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _),
        Carrier.ofReal_norm_eq_gauge] at hlt'
      exact hm.not_gt hlt'
  have hfmem : f ∈ g.finiteSubmodule := by
    obtain ⟨N, hN⟩ := hbound 1 one_pos
    have hsum := g.finiteSubmodule.add_mem ((hN N le_rfl).trans_lt ENNReal.ofReal_lt_top)
      (u N).mem_finiteSubmodule
    rwa [sub_add_cancel] at hsum
  refine ⟨⟨f, hfmem⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hbound (ε / 2) (half_pos hε); refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, ← norm_neg, neg_sub, ← ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _),
    Carrier.ofReal_norm_eq_gauge]
  exact (hN n hn).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε))

end Basic

end LipschitzGauge

/-- A **Banach Lipschitz ideal** over `𝕜` (`ℝ` or `ℂ`) in the sense of
Achour–Rueda–Sánchez-Pérez–Yahi (2016). -/
structure BanachLipschitzIdeal (𝕜 : Type u) [RCLike 𝕜] : Type (max u (v + 1)) where
  /-- Extended ideal gauge on `PointedLipschitz X E`. -/
  enorm : ∀ {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E], PointedLipschitz X E → ℝ≥0∞
  /-- Subadditivity of the ideal gauge. -/
  eNorm_add_le : ∀ {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (f g : PointedLipschitz X E), enorm (f + g) ≤ enorm f + enorm g
  /-- Absolute homogeneity of the ideal gauge. -/
  eNorm_smul : ∀ {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (c : 𝕜) (f : PointedLipschitz X E), enorm (c • f) = ‖c‖ₑ * enorm f
  /-- Domination of the extended Lipschitz norm. -/
  lip_enorm_le : ∀ {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (f : PointedLipschitz X E), ‖f‖ₑ ≤ enorm f
  /-- Cross-norm normalization on rank-one Lipschitz maps `h.smulRight y`. -/
  enorm_smulRight : ∀ {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (h : PointedLipschitz X 𝕜) (y : E), enorm (h.smulRight y) = ‖h‖ₑ * ‖y‖ₑ
  /-- Two-sided ideal inequality under bounded linear post-composition and pointed Lipschitz
  pre-composition. -/
  enorm_comp_le : ∀ {X₀ X E E₀ : Type v}
    [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [CompleteSpace X₀]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [CompleteSpace E₀]
    (T : E →L[𝕜] E₀) (f : PointedLipschitz X E) (h : PointedLipschitz X₀ X),
    enorm ((T.toPointedLipschitz.comp f).comp h) ≤ ‖T‖ₑ * enorm f * ‖h‖ₑ
  /-- Completeness of every finite-gauge component. -/
  complete : ∀ (X E : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
    CompleteSpace (LipschitzGauge.mk (𝕜 := 𝕜) (X := X) (E := E)
      enorm eNorm_add_le eNorm_smul lip_enorm_le).Carrier

namespace BanachLipschitzIdeal

section Basic

variable {𝕜 : Type u} [RCLike 𝕜]

@[ext] theorem ext {𝒜 ℬ : BanachLipschitzIdeal.{u, v} 𝕜}
    (h : ∀ {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
      (f : PointedLipschitz X E), 𝒜.enorm f = ℬ.enorm f) : 𝒜 = ℬ := by
  cases 𝒜; cases ℬ; congr; funext X E _ _ _ _ _ _ f; exact h f

/-- The `LipschitzGauge` on `PointedLipschitz X E` induced by `𝒜`. -/
def gauge (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜) (X E : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] : LipschitzGauge 𝕜 X E :=
  ⟨𝒜.enorm, 𝒜.eNorm_add_le, 𝒜.eNorm_smul, 𝒜.lip_enorm_le⟩

/-- The Banach space component `𝒜(X, E)` of pointed Lipschitz maps with `𝒜.enorm f < ∞`. -/
abbrev Component (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜) (X E : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] : Type v := (𝒜.gauge X E).Carrier

instance instCompleteSpaceComponent (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜) (X E : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] : CompleteSpace (𝒜.Component X E) := 𝒜.complete X E

section Components
variable {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

@[simp] theorem gauge_apply (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜) (f : PointedLipschitz X E) :
    𝒜.gauge X E f = 𝒜.enorm f := by rfl

@[simp] theorem eNorm_zero (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜) :
    𝒜.enorm (0 : PointedLipschitz X E) = 0 := (𝒜.gauge X E).map_zero

@[simp] theorem enorm_neg (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜) (f : PointedLipschitz X E) :
    𝒜.enorm (-f) = 𝒜.enorm f := (𝒜.gauge X E).map_neg f

@[simp] theorem enorm_eq_zero_iff (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜)
    {f : PointedLipschitz X E} : 𝒜.enorm f = 0 ↔ f = 0 := (𝒜.gauge X E).map_eq_zero_iff
end Components

/-- Left ideal inequality `𝒜.enorm (T ∘ f) ≤ ‖T‖ₑ * 𝒜.enorm f`. -/
theorem enorm_comp_left_le (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜)
    {X E E₀ : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [CompleteSpace E₀]
    (T : E →L[𝕜] E₀) (f : PointedLipschitz X E) :
    𝒜.enorm (T.toPointedLipschitz.comp f) ≤ ‖T‖ₑ * 𝒜.enorm f := by
  have hid : (T.toPointedLipschitz.comp f).comp (PointedLipschitz.id X) =
      T.toPointedLipschitz.comp f := by ext; simp
  have hid_norm : ‖PointedLipschitz.id X‖ₑ ≤ 1 := by
    rw [← _root_.ofReal_norm]; exact ENNReal.ofReal_le_one.mpr PointedLipschitz.norm_id_le
  rw [← hid]
  exact (𝒜.enorm_comp_le T f (PointedLipschitz.id X)).trans
    ((mul_le_mul_of_nonneg_left hid_norm zero_le).trans_eq (mul_one _))

/-- Right ideal inequality `𝒜.enorm (f ∘ h) ≤ 𝒜.enorm f * ‖h‖ₑ`. -/
theorem enorm_comp_right_le (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜)
    {X₀ X E : Type v} [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [CompleteSpace X₀]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (f : PointedLipschitz X E) (h : PointedLipschitz X₀ X) :
    𝒜.enorm (f.comp h) ≤ 𝒜.enorm f * ‖h‖ₑ := by
  have hid : ((ContinuousLinearMap.id 𝕜 E).toPointedLipschitz.comp f).comp h = f.comp h := by
    ext; simp
  rw [← hid]
  exact (𝒜.enorm_comp_le (ContinuousLinearMap.id 𝕜 E) f h).trans
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (enorm_clm_le_one ContinuousLinearMap.norm_id_le) zero_le).trans_eq (one_mul _)) zero_le)

/-- Construct a `BanachLipschitzIdeal` from a lower semicontinuous extended gauge. -/
def ofLowerSemicontinuous
    (enorm : ∀ {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E], PointedLipschitz X E → ℝ≥0∞)
    (eNorm_add_le : ∀ {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
      (f g : PointedLipschitz X E), enorm (f + g) ≤ enorm f + enorm g)
    (eNorm_smul : ∀ {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
      (c : 𝕜) (f : PointedLipschitz X E), enorm (c • f) = ‖c‖ₑ * enorm f)
    (lip_enorm_le : ∀ {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
      (f : PointedLipschitz X E), ‖f‖ₑ ≤ enorm f)
    (enorm_smulRight : ∀ {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
      (h : PointedLipschitz X 𝕜) (y : E), enorm (h.smulRight y) = ‖h‖ₑ * ‖y‖ₑ)
    (enorm_comp_le : ∀ {X₀ X E E₀ : Type v} [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
      [CompleteSpace X₀] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup E₀]
      [NormedSpace 𝕜 E₀] [CompleteSpace E₀] (T : E →L[𝕜] E₀) (f : PointedLipschitz X E)
      (h : PointedLipschitz X₀ X),
      enorm ((T.toPointedLipschitz.comp f).comp h) ≤ ‖T‖ₑ * enorm f * ‖h‖ₑ)
    (lsc : ∀ (X E : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
      LowerSemicontinuous (enorm : PointedLipschitz X E → ℝ≥0∞)) :
    BanachLipschitzIdeal.{u, v} 𝕜 where
  enorm := enorm; eNorm_add_le := eNorm_add_le; eNorm_smul := eNorm_smul
  lip_enorm_le := lip_enorm_le; enorm_smulRight := enorm_smulRight
  enorm_comp_le := enorm_comp_le
  complete X E _ _ _ _ _ _ :=
    LipschitzGauge.completeSpace_carrier_of_lowerSemicontinuous
      (g := ⟨enorm, eNorm_add_le, eNorm_smul, lip_enorm_le⟩) (lsc X E)

@[simp] theorem ofLowerSemicontinuous_enorm (enorm) (hadd hsmul hlip hrank hcomp hlsc)
    {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (f : PointedLipschitz X E) :
    (ofLowerSemicontinuous (𝕜 := 𝕜) enorm hadd hsmul hlip hrank hcomp hlsc).enorm f =
      enorm f := by rfl

end Basic

end BanachLipschitzIdeal

/-! ### 3. Saadi's Lipschitz Composition Ideal `𝒜 ∘ Lip_0` -/

namespace BanachOperatorIdeal

section CompPointedLipschitz

variable {𝕜 : Type u} [RCLike 𝕜]

private lemma enorm_pointLip_comp_le {X Y Z : Type*} [MetricSpace X] [Zero X]
    [NormedAddCommGroup Y] [SeminormedAddCommGroup Z]
    (g : PointedLipschitz Y Z) (f : PointedLipschitz X Y) : ‖g.comp f‖ₑ ≤ ‖g‖ₑ * ‖f‖ₑ := by
  rw [← _root_.ofReal_norm, ← _root_.ofReal_norm, ← _root_.ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg g)]
  exact ENNReal.ofReal_le_ofReal (g.norm_comp_le f)

private lemma enorm_toPointedLipschitz {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) : ‖T.toPointedLipschitz‖ₑ = ‖T‖ₑ := by
  rw [← _root_.ofReal_norm, ← _root_.ofReal_norm, T.norm_toPointedLipschitz]

section LocalProps
variable {X E : Type v} [NormedAddCommGroup X] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

/-- Extended gauge of Saadi's Lipschitz composition ideal `𝒜 ∘ Lip_0`. -/
def compPointedLipschitzENorm (𝒜 : BanachOperatorIdeal.{u, v} 𝕜) (f : PointedLipschitz X E) :
    ℝ≥0∞ :=
  sInf {c : ℝ≥0∞ | ∃ (F : Type v) (_ : NormedAddCommGroup F) (_ : NormedSpace 𝕜 F)
    (_ : CompleteSpace F) (S : F →L[𝕜] E) (h : PointedLipschitz X F),
    f = S.toPointedLipschitz.comp h ∧ 𝒜.enorm S * ‖h‖ₑ ≤ c}

theorem compPointedLipschitzENorm_def (𝒜 : BanachOperatorIdeal.{u, v} 𝕜)
    (f : PointedLipschitz X E) :
    compPointedLipschitzENorm 𝒜 f =
      sInf {c : ℝ≥0∞ | ∃ (F : Type v) (_ : NormedAddCommGroup F) (_ : NormedSpace 𝕜 F)
        (_ : CompleteSpace F) (S : F →L[𝕜] E) (h : PointedLipschitz X F),
        f = S.toPointedLipschitz.comp h ∧ 𝒜.enorm S * ‖h‖ₑ ≤ c} := by rfl

/-- Upper bound on `compPointedLipschitzENorm` from an explicit factorization `f = S ∘ h`. -/
theorem compPointedLipschitzENorm_le_of_factorization (𝒜 : BanachOperatorIdeal.{u, v} 𝕜)
    {F : Type v} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {f : PointedLipschitz X E} (S : F →L[𝕜] E) (h : PointedLipschitz X F)
    (hfac : f = S.toPointedLipschitz.comp h) :
    compPointedLipschitzENorm 𝒜 f ≤ 𝒜.enorm S * ‖h‖ₑ :=
  sInf_le ⟨F, inferInstance, inferInstance, inferInstance, S, h, hfac, le_rfl⟩

/-- Domination of `‖·‖ₑ` by `compPointedLipschitzENorm`. -/
theorem lip_enorm_le_compPointedLipschitzENorm (𝒜 : BanachOperatorIdeal.{u, v} 𝕜)
    (f : PointedLipschitz X E) : ‖f‖ₑ ≤ compPointedLipschitzENorm 𝒜 f := by
  refine le_sInf ?_; rintro c ⟨F, _, _, _, S, h, rfl, hc⟩
  refine (enorm_pointLip_comp_le _ _).trans ?_; rw [enorm_toPointedLipschitz]
  exact (mul_le_mul_of_nonneg_right (𝒜.op_enorm_le S) zero_le).trans hc

@[simp] theorem compPointedLipschitzENorm_zero (𝒜 : BanachOperatorIdeal.{u, v} 𝕜) :
    compPointedLipschitzENorm 𝒜 (0 : PointedLipschitz X E) = 0 :=
  le_antisymm (by simpa using (compPointedLipschitzENorm_le_of_factorization 𝒜
    (0 : E →L[𝕜] E) (0 : PointedLipschitz X E) (by ext; simp))) zero_le

private lemma compPointedLipschitzENorm_smul_le (𝒜 : BanachOperatorIdeal.{u, v} 𝕜)
    (c : 𝕜) (f : PointedLipschitz X E) :
    compPointedLipschitzENorm 𝒜 (c • f) ≤ ‖c‖ₑ * compPointedLipschitzENorm 𝒜 f := by
  by_cases hc : c = 0; · subst hc; simp
  have hc0 : ‖c‖ₑ ≠ 0 := by simp [hc]
  rw [mul_comm, ← ENNReal.div_le_iff hc0 eNorm_ne_top]
  refine le_sInf ?_; rintro a ⟨F, _, _, _, S, h, rfl, ha⟩
  rw [ENNReal.div_le_iff hc0 eNorm_ne_top]
  refine (compPointedLipschitzENorm_le_of_factorization 𝒜 (c • S) h (by ext; simp)).trans ?_
  rw [𝒜.eNorm_smul, mul_assoc, mul_comm ‖c‖ₑ]; exact mul_le_mul_of_nonneg_right ha (by positivity)

/-- Absolute homogeneity of `compPointedLipschitzENorm`. -/
theorem compPointedLipschitzENorm_smul (𝒜 : BanachOperatorIdeal.{u, v} 𝕜)
    (c : 𝕜) (f : PointedLipschitz X E) :
    compPointedLipschitzENorm 𝒜 (c • f) = ‖c‖ₑ * compPointedLipschitzENorm 𝒜 f := by
  by_cases hc : c = 0; · subst hc; simp
  refine le_antisymm (compPointedLipschitzENorm_smul_le 𝒜 c f) ?_
  have hc0 : ‖c‖ₑ ≠ 0 := by simp [hc]
  have hinv := compPointedLipschitzENorm_smul_le 𝒜 c⁻¹ (c • f)
  rw [inv_smul_smul₀ hc, ← _root_.ofReal_norm, norm_inv,
    ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hc), _root_.ofReal_norm] at hinv
  have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ≥0∞) ≤ ‖c‖ₑ)
  rwa [← mul_assoc, ENNReal.mul_inv_cancel hc0 eNorm_ne_top, one_mul] at hmul

private lemma exists_normalized_factorization (𝒜 : BanachOperatorIdeal.{u, v} 𝕜)
    {f : PointedLipschitz X E} {b : ℝ≥0∞} (hb : compPointedLipschitzENorm 𝒜 f < b) :
    ∃ (F : Type v) (_ : NormedAddCommGroup F) (_ : NormedSpace 𝕜 F)
      (_ : CompleteSpace F) (S : F →L[𝕜] E) (h : PointedLipschitz X F),
      f = S.toPointedLipschitz.comp h ∧ ‖h‖ ≤ 1 ∧ 𝒜.enorm S < b := by
  obtain ⟨c, ⟨F, _, _, _, S, h, hfac, hc⟩, hcb⟩ := sInf_lt_iff.mp hb
  by_cases hh : ‖h‖ = 0
  · exact ⟨F, inferInstance, inferInstance, inferInstance, 0, 0,
      by ext; simp [hfac, norm_eq_zero.mp hh], by simp, by simpa using lt_of_le_of_lt zero_le hcb⟩
  · have hpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh)
    let r : 𝕜 := (‖h‖ : 𝕜)
    have hr_norm : ‖r‖ = ‖h‖ := by rw [RCLike.norm_ofReal, abs_of_pos hpos]
    have hr0 : r ≠ 0 := fun h0 ↦ hpos.ne' (by simpa [hr_norm] using congrArg norm h0)
    refine ⟨F, inferInstance, inferInstance, inferInstance, r • S, r⁻¹ • h, ?_, ?_, ?_⟩
    · ext x; simp [hfac, smul_smul, inv_mul_cancel₀ hr0]
    · simp [norm_smul, hr_norm, hpos.ne']
    · have hS' : 𝒜.enorm (r • S) = 𝒜.enorm S * ‖h‖ₑ := by
        rw [𝒜.eNorm_smul, ← _root_.ofReal_norm, hr_norm, _root_.ofReal_norm, mul_comm]
      exact hS' ▸ lt_of_le_of_lt hc hcb

/-- Subadditivity of `compPointedLipschitzENorm` (Saadi 2017), via `F₁ × F₂`. -/
theorem compPointedLipschitzENorm_add_le (𝒜 : BanachOperatorIdeal.{u, v} 𝕜)
    (f₁ f₂ : PointedLipschitz X E) :
    compPointedLipschitzENorm 𝒜 (f₁ + f₂) ≤
      compPointedLipschitzENorm 𝒜 f₁ + compPointedLipschitzENorm 𝒜 f₂ := by
  by_cases hinf : compPointedLipschitzENorm 𝒜 f₁ = ∞ ∨ compPointedLipschitzENorm 𝒜 f₂ = ∞
  · rcases hinf with h | h <;> simp [h]
  push Not at hinf; refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
  have hne2 : ENNReal.ofReal ((ε : ℝ) / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hε2).ne'
  obtain ⟨F₁, _, _, _, S₁, h₁, hfac₁, hh₁, hS₁⟩ :=
    exists_normalized_factorization 𝒜 (ENNReal.lt_add_right hinf.1 hne2)
  obtain ⟨F₂, _, _, _, S₂, h₂, hfac₂, hh₂, hS₂⟩ :=
    exists_normalized_factorization 𝒜 (ENNReal.lt_add_right hinf.2 hne2)
  let h : PointedLipschitz X (F₁ × F₂) :=
    PointedLipschitz.mkOfBound (fun x ↦ (h₁ x, h₂ x)) (by simp) zero_le_one fun x y ↦ by
      rw [one_mul, Prod.dist_eq]
      exact max_le ((h₁.dist_apply_le_mul x y).trans (mul_le_of_le_one_left dist_nonneg hh₁))
        ((h₂.dist_apply_le_mul x y).trans (mul_le_of_le_one_left dist_nonneg hh₂))
  let S : F₁ × F₂ →L[𝕜] E :=
    S₁.comp (ContinuousLinearMap.fst 𝕜 F₁ F₂) + S₂.comp (ContinuousLinearMap.snd 𝕜 F₁ F₂)
  have hh_norm : ‖h‖ₑ ≤ 1 := by
    rw [← _root_.ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (PointedLipschitz.norm_mkOfBound_le _ _ _ _)
  have hfst : ‖ContinuousLinearMap.fst 𝕜 F₁ F₂‖ₑ ≤ 1 := enorm_clm_le_one
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp [Prod.norm_def])
  have hsnd : ‖ContinuousLinearMap.snd 𝕜 F₁ F₂‖ₑ ≤ 1 := enorm_clm_le_one
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp [Prod.norm_def])
  have hhalf : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = (ε : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves, ENNReal.ofReal_coe_nnreal]
  calc compPointedLipschitzENorm 𝒜 (f₁ + f₂) ≤ 𝒜.enorm S * ‖h‖ₑ :=
        compPointedLipschitzENorm_le_of_factorization 𝒜 S h (by ext; simp [S, h, hfac₁, hfac₂])
    _ ≤ (𝒜.enorm (S₁.comp (ContinuousLinearMap.fst 𝕜 F₁ F₂)) +
          𝒜.enorm (S₂.comp (ContinuousLinearMap.snd 𝕜 F₁ F₂))) * 1 :=
        mul_le_mul' (𝒜.eNorm_add_le _ _) hh_norm
    _ ≤ (𝒜.enorm S₁ * 1 + 𝒜.enorm S₂ * 1) * 1 := by
        gcongr
        · exact (𝒜.enorm_comp_right_le S₁ _).trans (by gcongr)
        · exact (𝒜.enorm_comp_right_le S₂ _).trans (by gcongr)
    _ ≤ (compPointedLipschitzENorm 𝒜 f₁ + ENNReal.ofReal (ε / 2)) +
          (compPointedLipschitzENorm 𝒜 f₂ + ENNReal.ofReal (ε / 2)) := by
        simpa only [mul_one] using add_le_add hS₁.le hS₂.le
    _ = compPointedLipschitzENorm 𝒜 f₁ + compPointedLipschitzENorm 𝒜 f₂ + (ε : ℝ≥0∞) := by
        rw [← hhalf]; ring

/-- Rank-one normalization `compPointedLipschitzENorm 𝒜 (h.smulRight y) = ‖h‖ₑ * ‖y‖ₑ`. -/
theorem compPointedLipschitzENorm_smulRight (𝒜 : BanachOperatorIdeal.{u, v} 𝕜)
    (h : PointedLipschitz X 𝕜) (y : E) :
    compPointedLipschitzENorm 𝒜 (h.smulRight y) = ‖h‖ₑ * ‖y‖ₑ := by
  refine le_antisymm ?_ ?_
  · by_cases hy : y = 0
    · subst hy; have h0 : h.smulRight (0 : E) = 0 := by ext; simp
      simp [h0]
    · let F := ↥(𝕜 ∙ y)
      have : FiniteDimensional 𝕜 F := FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton y)
      have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
      let S : F →L[𝕜] E := (ContinuousLinearEquiv.coord 𝕜 y hy).smulRight y
      let g : PointedLipschitz X F := PointedLipschitz.mkOfBound
        (fun x ↦ ContinuousLinearEquiv.toSpanNonzeroSingleton 𝕜 y hy (h x))
        (by ext; simp) (mul_nonneg (norm_nonneg h) (norm_nonneg y)) fun x₁ x₂ ↦ by
          rw [dist_eq_norm]; change ‖(h x₁ • y) - (h x₂ • y)‖ ≤ (‖h‖ * ‖y‖) * dist x₁ x₂
          rw [← sub_smul, norm_smul, ← dist_eq_norm]
          exact (mul_le_mul_of_nonneg_right (h.dist_apply_le_mul x₁ x₂) (norm_nonneg y)).trans_eq
            (by ring)
      have hS_norm : 𝒜.enorm S = ‖y‖ₑ⁻¹ * ‖y‖ₑ := by
        rw [𝒜.enorm_smulRight, ← _root_.ofReal_norm, ContinuousLinearEquiv.coord_norm,
          ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hy), _root_.ofReal_norm]
      have hg_norm : ‖g‖ₑ ≤ ‖h‖ₑ * ‖y‖ₑ := by
        rw [← _root_.ofReal_norm, ← _root_.ofReal_norm, ← _root_.ofReal_norm,
          ← ENNReal.ofReal_mul (norm_nonneg h)]
        exact ENNReal.ofReal_le_ofReal (PointedLipschitz.norm_mkOfBound_le _ _ _ _)
      calc compPointedLipschitzENorm 𝒜 (h.smulRight y)
          ≤ 𝒜.enorm S * ‖g‖ₑ := compPointedLipschitzENorm_le_of_factorization 𝒜 S g
            (by
              ext x
              simp only [PointedLipschitz.smulRight_apply, PointedLipschitz.comp_apply,
                ContinuousLinearMap.toPointedLipschitz_apply]
              dsimp only [S, g]
              rw [ContinuousLinearMap.smulRight_apply, PointedLipschitz.mkOfBound_apply]
              exact congrArg (· • y)
                (ContinuousLinearEquiv.coord_toSpanNonzeroSingleton (𝕜 := 𝕜) hy (h x)).symm)
        _ ≤ (‖y‖ₑ⁻¹ * ‖y‖ₑ) * (‖h‖ₑ * ‖y‖ₑ) := by rw [hS_norm]; gcongr
        _ = ‖h‖ₑ * ‖y‖ₑ := by rw [ENNReal.inv_mul_cancel (by simp [hy]) eNorm_ne_top, one_mul]
  · calc ‖h‖ₑ * ‖y‖ₑ = ‖h.smulRight y‖ₑ := by
          rw [← _root_.ofReal_norm, ← _root_.ofReal_norm, ← _root_.ofReal_norm,
            PointedLipschitz.norm_smulRight, ENNReal.ofReal_mul (norm_nonneg h)]
      _ ≤ compPointedLipschitzENorm 𝒜 (h.smulRight y) :=
          lip_enorm_le_compPointedLipschitzENorm 𝒜 _

end LocalProps

/-- Nonlinear ideal composition bound for Saadi's ideal `𝒜 ∘ Lip_0`. -/
theorem compPointedLipschitzENorm_comp_le (𝒜 : BanachOperatorIdeal.{u, v} 𝕜)
    {X₀ X E E₀ : Type v} [NormedAddCommGroup X₀] [NormedAddCommGroup X] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    [CompleteSpace E₀] (A : E →L[𝕜] E₀) (f : PointedLipschitz X E)
    (h₀ : PointedLipschitz X₀ X) :
    compPointedLipschitzENorm 𝒜 ((A.toPointedLipschitz.comp f).comp h₀) ≤
      ‖A‖ₑ * compPointedLipschitzENorm 𝒜 f * ‖h₀‖ₑ := by
  by_cases hA : A = 0
  · subst hA; have h0 : ((0 : E →L[𝕜] E₀).toPointedLipschitz.comp f).comp h₀ = 0 := by ext; simp
    simp [h0]
  by_cases hh₀ : h₀ = 0
  · subst hh₀; have h0 : (A.toPointedLipschitz.comp f).comp (0 : PointedLipschitz X₀ X) = 0 := by
      ext; simp
    simp [h0]
  have hmul0 : ‖A‖ₑ * ‖h₀‖ₑ ≠ 0 := mul_ne_zero (by simp [hA]) (by simp [hh₀])
  have hmultop : ‖A‖ₑ * ‖h₀‖ₑ ≠ ∞ := ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top
  rw [mul_assoc ‖A‖ₑ, mul_comm (compPointedLipschitzENorm 𝒜 f) ‖h₀‖ₑ, ← mul_assoc,
    mul_comm (‖A‖ₑ * ‖h₀‖ₑ), ← ENNReal.div_le_iff hmul0 hmultop]
  refine le_sInf ?_; rintro c ⟨F, _, _, _, S, h, rfl, hc⟩
  rw [ENNReal.div_le_iff hmul0 hmultop]
  refine (compPointedLipschitzENorm_le_of_factorization 𝒜 (A.comp S) (h.comp h₀)
    (by ext; simp)).trans ?_
  calc 𝒜.enorm (A.comp S) * ‖h.comp h₀‖ₑ
      ≤ (‖A‖ₑ * 𝒜.enorm S) * (‖h‖ₑ * ‖h₀‖ₑ) :=
        mul_le_mul' (𝒜.enorm_comp_left_le A S) (enorm_pointLip_comp_le h h₀)
    _ = (𝒜.enorm S * ‖h‖ₑ) * (‖A‖ₑ * ‖h₀‖ₑ) := by ring
    _ ≤ c * (‖A‖ₑ * ‖h₀‖ₑ) := mul_le_mul_of_nonneg_right hc (by positivity)

private lemma extract_fast_subseq {α : Type*} [MetricSpace α] {u : ℕ → α} (hu : CauchySeq u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, dist (u (φ (n + 1))) (u (φ n)) < (1 / 2 : ℝ) ^ n := by
  choose N hN using fun n : ℕ ↦ Metric.cauchySeq_iff.1 hu ((1 / 2 : ℝ) ^ n) (by positivity)
  let φ : ℕ → ℕ := Nat.rec (N 0) fun n prev ↦ max (prev + 1) (N (n + 1))
  have hle : ∀ n, N n ≤ φ n := fun n ↦ by cases n <;> simp [φ]
  refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (le_max_left _ _), fun n ↦ hN n (φ (n + 1)) ((hle n).trans (Nat.le_of_lt
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)))) (φ n) (hle n)⟩

/-- Completeness of `𝒜 ∘ Lip_0` on each pair `(X, E)` (Saadi 2017), via `lp F ∞`. -/
theorem completeSpace_compPointedLipschitz (𝒜 : BanachOperatorIdeal.{u, v} 𝕜)
    (X E : Type v) [NormedAddCommGroup X] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] :
    CompleteSpace (LipschitzGauge.mk (𝕜 := 𝕜) (X := X) (E := E)
      (compPointedLipschitzENorm 𝒜) (compPointedLipschitzENorm_add_le 𝒜)
      (compPointedLipschitzENorm_smul 𝒜) (lip_enorm_le_compPointedLipschitzENorm 𝒜)).Carrier := by
  let g : LipschitzGauge 𝕜 X E :=
    ⟨compPointedLipschitzENorm 𝒜, compPointedLipschitzENorm_add_le 𝒜,
      compPointedLipschitzENorm_smul 𝒜, lip_enorm_le_compPointedLipschitzENorm 𝒜⟩
  change CompleteSpace g.Carrier; refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨φ, hφ_mono, hφ_fast⟩ := extract_fast_subseq hu
  have hstep : ∀ n : ℕ, ∃ (F : Type v) (_ : NormedAddCommGroup F) (_ : NormedSpace 𝕜 F)
      (_ : CompleteSpace F) (S : F →L[𝕜] E) (h : PointedLipschitz X F),
      (u (φ (n + 1)) - u (φ n)).toPointedLipschitz = S.toPointedLipschitz.comp h ∧
        ‖h‖ ≤ 1 ∧ 𝒜.enorm S < ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := fun n ↦ by
    refine exists_normalized_factorization 𝒜 ?_
    rw [show compPointedLipschitzENorm 𝒜 _ = g _ from rfl,
      ← LipschitzGauge.Carrier.ofReal_norm_eq_gauge]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by simpa [dist_eq_norm] using hφ_fast n)
  choose F _ _ _ S h hfac hh_norm hS_enorm using hstep
  let Fsum : Type v := lp F ∞
  let H : PointedLipschitz X Fsum := PointedLipschitz.mkOfBound
    (fun x ↦ ⟨fun n ↦ h n x, memℓp_infty ⟨‖x‖, by
      rintro _ ⟨n, rfl⟩; exact ((h n).norm_apply_le_norm x).trans
        (mul_le_of_le_one_left (norm_nonneg x) (hh_norm n))⟩⟩)
    (by ext n; simp) zero_le_one fun x y ↦ by
      rw [one_mul, dist_eq_norm, dist_eq_norm]
      refine lp.norm_le_of_forall_le (norm_nonneg _) fun n ↦ ?_
      exact ((h n).norm_sub_apply_le x y).trans (mul_le_of_le_one_left (norm_nonneg _) (hh_norm n))
  have hH_enorm : ‖H‖ₑ ≤ 1 := by
    rw [← _root_.ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (PointedLipschitz.norm_mkOfBound_le _ _ _ _)
  have heval_norm : ∀ n : ℕ, ‖lp.evalCLM 𝕜 F ∞ n‖ₑ ≤ 1 := fun n ↦ enorm_clm_le_one
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      change ‖z n‖ ≤ 1 * ‖z‖; rw [one_mul]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero z n)
  let T : ℕ → 𝒜.Component Fsum E := fun n ↦ ⟨(S n).comp (lp.evalCLM 𝕜 F ∞ n), by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule, BanachOperatorIdeal.gauge_apply]
    have hle := (𝒜.enorm_comp_right_le (S n) (lp.evalCLM 𝕜 F ∞ n)).trans
      (mul_le_mul_of_nonneg_left (heval_norm n) zero_le)
    rw [mul_one] at hle; exact (hle.trans_lt (hS_enorm n)).trans ENNReal.ofReal_lt_top⟩
  have hTsummable : Summable T := Summable.of_norm_bounded
    (@summable_geometric_of_lt_one (1 / 2 : ℝ) (by norm_num) (by norm_num)) fun n ↦ by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
        TauCeti.OperatorGauge.Carrier.ofReal_norm_eq_gauge, BanachOperatorIdeal.gauge_apply]
      exact ((𝒜.enorm_comp_right_le (S n) _).trans (mul_le_mul_of_nonneg_left
        (heval_norm n) zero_le)).trans (by rw [mul_one]; exact (hS_enorm n).le)
  let Tsum : 𝒜.Component Fsum E := ∑' n, T n
  let L : g.Carrier := ⟨(u (φ 0)).toPointedLipschitz +
      Tsum.toContinuousLinearMap.toPointedLipschitz.comp H,
    g.mem_finiteSubmodule.mpr ((compPointedLipschitzENorm_add_le 𝒜 _ _).trans_lt
      (ENNReal.add_lt_top.2
        ⟨(u (φ 0)).gauge_lt_top, (compPointedLipschitzENorm_le_of_factorization 𝒜
          Tsum.toContinuousLinearMap H rfl).trans_lt (ENNReal.mul_lt_top
          (by simpa using Tsum.gauge_lt_top) (hH_enorm.trans_lt ENNReal.one_lt_top))⟩))⟩
  have hdiff : ∀ N : ℕ, (L - u (φ N)).toPointedLipschitz =
      (Tsum - ∑ n ∈ Finset.range N, T n).toContinuousLinearMap.toPointedLipschitz.comp H := by
    intro N
    have htel : (u (φ N)).toPointedLipschitz = (u (φ 0)).toPointedLipschitz +
        ∑ n ∈ Finset.range N, (u (φ (n + 1)) - u (φ n)).toPointedLipschitz := by
      induction N with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; ext; simp [sub_eq_add_neg]
    ext x
    have hsum_eval : (∑ n ∈ Finset.range N, (u (φ (n + 1)) - u (φ n)).toPointedLipschitz) x =
        (∑ n ∈ Finset.range N, T n).toContinuousLinearMap (H x) := by
      rw [PointedLipschitz.sum_apply, ← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
        map_sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply, hfac n]; simp [T, H]; rfl
    simp only [LipschitzGauge.Carrier.toPointedLipschitz_sub, PointedLipschitz.sub_apply,
      ContinuousLinearMap.toPointedLipschitz_apply, PointedLipschitz.comp_apply,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub, sub_apply]
    have hL_eval : L.toPointedLipschitz x =
        (u (φ 0)).toPointedLipschitz x + Tsum.toContinuousLinearMap (H x) := by simp [L]
    rw [hL_eval, htel, PointedLipschitz.add_apply, hsum_eval]; abel
  have hsub_tend : Tendsto (fun N ↦ u (φ N)) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hTsummable.hasSum.tendsto_sum_nat ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm, dist_eq_norm, ← ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _),
      LipschitzGauge.Carrier.ofReal_norm_eq_gauge]
    change compPointedLipschitzENorm 𝒜 (L - u (φ n)).toPointedLipschitz < ENNReal.ofReal ε
    rw [hdiff n]
    have hlt : ‖Tsum - ∑ k ∈ Finset.range n, T k‖ < ε := by
      have h0 := hN n hn; rwa [dist_comm, dist_eq_norm] at h0
    have h2 : 𝒜.enorm (Tsum - ∑ k ∈ Finset.range n, T k).toContinuousLinearMap <
        ENNReal.ofReal ε := by
      rw [← BanachOperatorIdeal.gauge_apply, ← TauCeti.OperatorGauge.Carrier.ofReal_norm_eq_gauge]
      exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hlt
    exact (compPointedLipschitzENorm_le_of_factorization 𝒜 _ H rfl).trans_lt
      ((mul_le_mul_of_nonneg_left hH_enorm zero_le).trans_lt (by simpa using h2))
  refine ⟨L, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hsub_tend (ε / 2) (half_pos hε)
  refine ⟨N₁, fun n hn ↦ ?_⟩
  have hφk : N₁ ≤ φ (max N₁ N₂) := (le_max_left N₁ N₂).trans (hφ_mono.id_le _)
  calc dist (u n) L ≤ dist (u n) (u (φ (max N₁ N₂))) + dist (u (φ (max N₁ N₂))) L :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hN₁ n hn _ hφk) (hN₂ _ (le_max_right N₁ N₂))
    _ = ε := add_halves ε

/-- Saadi's Lipschitz composition ideal `𝒜 ∘ Lip_0` bundled as a `BanachLipschitzIdeal`. -/
def compPointedLipschitz (𝒜 : BanachOperatorIdeal.{u, v} 𝕜) : BanachLipschitzIdeal.{u, v} 𝕜 where
  enorm := compPointedLipschitzENorm 𝒜; eNorm_add_le := compPointedLipschitzENorm_add_le 𝒜
  eNorm_smul := compPointedLipschitzENorm_smul 𝒜
  lip_enorm_le := lip_enorm_le_compPointedLipschitzENorm 𝒜
  enorm_smulRight := compPointedLipschitzENorm_smulRight 𝒜
  enorm_comp_le T f h := compPointedLipschitzENorm_comp_le 𝒜 T f h
  complete X E _ _ _ _ _ _ := completeSpace_compPointedLipschitz 𝒜 X E

@[simp] theorem compPointedLipschitz_enorm (𝒜 : BanachOperatorIdeal.{u, v} 𝕜)
    {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (f : PointedLipschitz X E) :
    (compPointedLipschitz 𝒜).enorm f = compPointedLipschitzENorm 𝒜 f := by rfl

end CompPointedLipschitz

end BanachOperatorIdeal


end NormedSpace
