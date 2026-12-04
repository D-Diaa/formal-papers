module

public import PaperLib.Analysis.FunctionSpace.LipschitzSpace.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Geometry.Convex.Cone.Basic

import Mathlib.Order.Zorn

/-!
# Concave Majorants, Supremum Convolution, and Gorokhovik's Lipschitz Criterion

This module develops the convex-analytic structure of Lipschitz spaces over real normed vector
spaces, centering on Gorokhovik's concave-majorant Lipschitz preservation lemma and
Lipschitz-minorant characterization.

We prove that any real-valued concave function on a real normed space that dominates a
$k$-Lipschitz function everywhere is itself $k$-Lipschitz
(`PaperLib.Convex.lipschitzWith_of_le_concaveOn`), along with its extended-real hypograph
counterpart `PaperLib.Convex.toReal_lipschitzWith_of_le_concave_ereal`. We then introduce the
`-k‖·‖`-supremum convolution `PaperLib.Convex.supConvLip` on `X → EReal`, establish its ordering,
convex-hypograph preservation, and Lipschitz regularization properties, and prove Gorokhovik's
criterion characterizing `LipschitzWith k f` via maximal concave `EReal` minorants. Finally, we
package the convex cones `PaperLib.Convex.lipschitzConcaveZeroCone` and
`PaperLib.Convex.lipschitzConvexZeroCone` inside `PaperLib.PointedLipschitzFun X 0` with negation
duality, and provide concrete nontrivial witnesses.

## Main definitions

* `PaperLib.Convex.supConvLip`: supremum convolution of an extended-real function on a normed
  group with the `-k‖·‖` cone kernel.
* `PaperLib.Convex.lipschitzConcaveZeroCone`, `PaperLib.Convex.lipschitzConvexZeroCone`: convex
  cones of globally concave and globally convex pointed Lipschitz functions inside
  `PaperLib.PointedLipschitzFun X 0`.
* `PaperLib.Convex.negMulNormPointed`: pointed concave cone generator `x ↦ -k * ‖x‖` in
  `PaperLib.PointedLipschitzFun X 0`.

## Main results

* `PaperLib.Convex.lipschitzWith_of_le_concaveOn`,
  `PaperLib.Convex.toReal_lipschitzWith_of_le_concave_ereal`: Gorokhovik's concave majorant
  Lipschitz preservation for real and extended-real concave functions.
* `PaperLib.Convex.supConvLip_def`, `PaperLib.Convex.le_supConvLip`,
  `PaperLib.Convex.supConvLip_le_of_lipschitzWith`,
  `PaperLib.Convex.convex_hypograph_supConvLip`, `PaperLib.Convex.lipschitzWith_supConvLip`:
  supremum convolution with `-k‖·‖` and its convex/Lipschitz regularization calculus.
* `PaperLib.Convex.lipschitzWith_iff_forall_maximal_concave_minorant`: Gorokhovik's
  Lipschitz-minorant criterion characterizing global `k`-Lipschitz regularity via maximal concave
  `EReal` minorants.
* `PaperLib.Convex.mem_lipschitzConcaveZeroCone_iff`,
  `PaperLib.Convex.mem_lipschitzConvexZeroCone_iff`,
  `PaperLib.Convex.zero_mem_lipschitzConcaveZeroCone`,
  `PaperLib.Convex.zero_mem_lipschitzConvexZeroCone`,
  `PaperLib.Convex.neg_mem_lipschitzConcaveZeroCone_iff`,
  `PaperLib.Convex.neg_mem_lipschitzConvexZeroCone_iff`: membership, zero closure, and negation
  duality for the concave and convex pointed Lipschitz cones.
* `PaperLib.Convex.lipschitzWith_neg_mul_norm_sub`, `PaperLib.Convex.concaveOn_neg_mul_norm_sub`,
  `PaperLib.Convex.negMulNormPointed_mem_cone`, `PaperLib.Convex.norm_negMulNormPointed`,
  `PaperLib.Convex.abs_lipschitz_not_concave_maximal_minorants`: nontrivial cone and
  maximal-minorant witnesses on general normed spaces and `ℝ`.

## References

* E. J. McShane, *Extension of range of functions*, Bulletin of the American Mathematical Society
  40 (1934), no. 12, 837--842. DOI: `10.1090/s0002-9904-1934-05978-0`.
* J.-B. Hiriart-Urruty, *Extension of Lipschitz functions*, Journal of Mathematical Analysis and
  Applications 77 (1980), no. 2, 539--554. DOI: `10.1016/0022-247x(80)90246-2`.
* R. T. Rockafellar and R. J. B. Wets, *Variational Analysis*, Springer Berlin Heidelberg, 1998.
  DOI: `10.1007/978-3-642-02431-3`.
* M. Bačák, J. M. Borwein, A. Eberhard, and B. S. Mordukhovich, *Infimal Convolutions and
  Lipschitzian Properties of Subdifferentials for Prox-Regular Functions in Hilbert Spaces*,
  Journal of Convex Analysis 17 (2010), no. 3&4, 737--763. DOI: `10.68381/jca17049`.
* Ş. Cobzaş, R. Miculescu, and A. Nicolae, *Lipschitz Functions*, Springer International
  Publishing, 2019. DOI: `10.1007/978-3-030-16489-8`.
-/

public section

open Set
open scoped NNReal

namespace PaperLib

namespace Convex

/-! ### Concave Majorant Lipschitz Preservation -/

section ConcaveMajorant

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Gorokhovik's Concave Majorant Lemma**: if a globally concave function `g : X → ℝ` on a real
normed space dominates a `k`-Lipschitz function `h : X → ℝ` everywhere, then `g` is itself
`k`-Lipschitz. -/
theorem lipschitzWith_of_le_concaveOn {k : ℝ≥0} {h g : X → ℝ}
    (hh : LipschitzWith k h) (hg : ConcaveOn ℝ Set.univ g) (hle : ∀ x, h x ≤ g x) :
    LipschitzWith k g := by
  have hdiff : ∀ x y : X, g x - g y ≤ (k : ℝ) * ‖y - x‖ := by
    intro x y
    by_contra hlt
    push Not at hlt
    let d : ℝ := g x - g y - (k : ℝ) * ‖y - x‖
    have hd : 0 < d := sub_pos.mpr hlt
    have hxgx : 0 ≤ g x - h x := sub_nonneg.mpr (hle x)
    have hpos : 0 < g x - h x + 1 := by linarith
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hd hpos)
    let a : ℝ := (n : ℝ) / ((n : ℝ) + 1)
    let b : ℝ := 1 / ((n : ℝ) + 1)
    let z : X := x + ((n : ℝ) + 1) • (y - x)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    have hab : a + b = 1 := by
      simp only [a, b]
      field_simp
    have hbn : b * ((n : ℝ) + 1) = 1 := by
      simp only [b]
      field_simp
    have hcomb : a • x + b • z = y := by
      simp only [z, smul_add, smul_smul]
      rw [← add_assoc, ← add_smul, hab, one_smul, hbn, one_smul, add_sub_cancel]
    have hconc : a * g x + b * g z ≤ g y := by
      have h' := hg.2 (Set.mem_univ x) (Set.mem_univ z) ha hb hab
      rw [hcomb] at h'
      simpa only [smul_eq_mul] using h'
    have hhz : h x - (k : ℝ) * ‖z - x‖ ≤ h z := by
      have hdist : dist (h x) (h z) ≤ (k : ℝ) * dist x z := hh.dist_le_mul x z
      rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hdist
      have hle_abs : h x - h z ≤ |h x - h z| := le_abs_self _
      linarith
    have hnorm_z : ‖z - x‖ = ((n : ℝ) + 1) * ‖y - x‖ := by
      have hzx : z - x = ((n : ℝ) + 1) • (y - x) := by simp [z]
      rw [hzx, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hgz : h x - (k : ℝ) * (((n : ℝ) + 1) * ‖y - x‖) ≤ g z := by
      rw [hnorm_z] at hhz
      exact hhz.trans (hle z)
    have hineq : a * g x + b * (h x - (k : ℝ) * (((n : ℝ) + 1) * ‖y - x‖)) ≤ g y :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgz hb)).trans hconc
    have hrew : a * g x + b * (h x - (k : ℝ) * (((n : ℝ) + 1) * ‖y - x‖)) =
        g x - b * (g x - h x) - (k : ℝ) * ‖y - x‖ := by
      have ha' : a = 1 - b := eq_sub_of_add_eq hab
      rw [ha']
      calc (1 - b) * g x + b * (h x - (k : ℝ) * (((n : ℝ) + 1) * ‖y - x‖))
        _ = g x - b * (g x - h x) - (b * ((n : ℝ) + 1)) * ((k : ℝ) * ‖y - x‖) := by ring
        _ = g x - b * (g x - h x) - (k : ℝ) * ‖y - x‖ := by rw [hbn, one_mul]
    rw [hrew] at hineq
    have hd_le : d ≤ b * (g x - h x) := by
      simp only [d]
      linarith
    have hlt_d : b * (g x - h x) < d := by
      have h1 : b * (g x - h x) ≤ b * (g x - h x + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hb
      have h2 : b * (g x - h x + 1) < (d / (g x - h x + 1)) * (g x - h x + 1) :=
        mul_lt_mul_of_pos_right hn hpos
      rw [div_mul_cancel₀ _ hpos.ne'] at h2
      exact h1.trans_lt h2
    exact not_lt_of_ge hd_le hlt_d
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  exact ⟨by simpa [norm_sub_rev] using hdiff x y, hdiff y x⟩

/-- Extended-real hypograph version of Gorokhovik's concave majorant lemma: if `g : X → EReal`
has convex hypograph, never takes the value `⊤`, and dominates a `k`-Lipschitz real function `h`,
then `g` never takes the value `⊥` and `x ↦ (g x).toReal` is `k`-Lipschitz. -/
theorem toReal_lipschitzWith_of_le_concave_ereal {k : ℝ≥0}
    {h : X → ℝ} {g : X → EReal} (hh : LipschitzWith k h)
    (hg : Convex ℝ {p : X × ℝ | (p.2 : EReal) ≤ g p.1})
    (htop : ∀ x, g x ≠ ⊤) (hle : ∀ x, (h x : EReal) ≤ g x) :
    (∀ x, g x ≠ ⊥) ∧ LipschitzWith k (fun x ↦ (g x).toReal) := by
  have hbot : ∀ x, g x ≠ ⊥ := fun x ↦ ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hle x)
  have hg_eq : ∀ x, ((g x).toReal : EReal) = g x := fun x ↦ EReal.coe_toReal (htop x) (hbot x)
  have hconc : ConcaveOn ℝ Set.univ (fun x ↦ (g x).toReal) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hx : (x, (g x).toReal) ∈ {p : X × ℝ | (p.2 : EReal) ≤ g p.1} := by simp [hg_eq x]
    have hy : (y, (g y).toReal) ∈ {p : X × ℝ | (p.2 : EReal) ≤ g p.1} := by simp [hg_eq y]
    have hcomb := hg hx hy ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
    rw [← hg_eq (a • x + b • y), EReal.coe_le_coe_iff] at hcomb
    exact hcomb
  have hle' : ∀ x, h x ≤ (g x).toReal := fun x ↦ by
    rw [← EReal.coe_le_coe_iff, hg_eq x]
    exact hle x
  exact ⟨hbot, lipschitzWith_of_le_concaveOn hh hconc hle'⟩

end ConcaveMajorant

/-! ### Supremum Convolution with `-k‖·‖` and Gorokhovik's Criterion -/

section SupConvolution

variable {X : Type*} [NormedAddCommGroup X]

/-- Supremum convolution of `g : X → EReal` with the `-k‖·‖` cone kernel:
`(supConvLip k g) x = ⨆ y, g y - k * ‖x - y‖`. -/
noncomputable def supConvLip (k : ℝ≥0) (g : X → EReal) (x : X) : EReal :=
  ⨆ y : X, g y - ((k : ℝ) * ‖x - y‖ : EReal)

/-- Explicit equational unfolding of `PaperLib.Convex.supConvLip`. -/
theorem supConvLip_def (k : ℝ≥0) (g : X → EReal) (x : X) :
    supConvLip k g x = ⨆ y : X, g y - ((k : ℝ) * ‖x - y‖ : EReal) := by rfl

/-- The supremum convolution `supConvLip k g` always dominates `g`. -/
theorem le_supConvLip (k : ℝ≥0) (g : X → EReal) : g ≤ supConvLip k g := by
  intro x
  rw [supConvLip_def]
  have hx : g x = g x - ((k : ℝ) * ‖x - x‖ : EReal) := by simp
  rw [hx]
  exact le_iSup (fun y ↦ g y - ((k : ℝ) * ‖x - y‖ : EReal)) x

/-- Any `k`-Lipschitz majorant `f : X → ℝ` of `g` also majorizes `supConvLip k g`. -/
theorem supConvLip_le_of_lipschitzWith {k : ℝ≥0} {g : X → EReal} {f : X → ℝ}
    (hf : LipschitzWith k f) (hgf : ∀ x, g x ≤ (f x : EReal)) (x : X) :
    supConvLip k g x ≤ (f x : EReal) := by
  rw [supConvLip_def]
  refine iSup_le fun y ↦ ?_
  have h1 : g y - ((k : ℝ) * ‖x - y‖ : EReal) ≤ (f y : EReal) - ((k : ℝ) * ‖x - y‖ : EReal) :=
    EReal.sub_le_sub (hgf y) le_rfl
  refine h1.trans ?_
  simp only [← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hdist : f y - f x ≤ (k : ℝ) * ‖x - y‖ := by
    have h := hf.dist_le_mul y x
    rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at h
    exact (le_abs_self _).trans h
  linarith

private lemma coe_le_of_forall_pos_sub_le {c : ℝ} {u : EReal}
    (h : ∀ ε > 0, ((c - ε : ℝ) : EReal) ≤ u) : (c : EReal) ≤ u := by
  induction u using EReal.rec with
  | bot =>
    have h1 := h 1 zero_lt_one
    rw [le_bot_iff] at h1
    exact absurd h1 (EReal.coe_ne_bot _)
  | coe s =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := EReal.coe_le_coe_iff.mp (h ε hε)
    linarith
  | top => exact le_top

/-- Supremum convolution with `-k‖·‖` preserves convexity of the hypograph on any real normed
space. -/
theorem convex_hypograph_supConvLip [NormedSpace ℝ X] (k : ℝ≥0) {g : X → EReal}
    (hg : Convex ℝ {p : X × ℝ | (p.2 : EReal) ≤ g p.1}) :
    Convex ℝ {p : X × ℝ | (p.2 : EReal) ≤ supConvLip k g p.1} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
  refine coe_le_of_forall_pos_sub_le fun ε hε ↦ ?_
  have hlt₁ : ((r₁ - ε : ℝ) : EReal) < supConvLip k g x₁ :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hx₁
  have hlt₂ : ((r₂ - ε : ℝ) : EReal) < supConvLip k g x₂ :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hx₂
  rw [supConvLip_def] at hlt₁ hlt₂
  obtain ⟨y₁, hy₁⟩ := lt_iSup_iff.mp hlt₁
  obtain ⟨y₂, hy₂⟩ := lt_iSup_iff.mp hlt₂
  let t₁ : ℝ := r₁ - ε + (k : ℝ) * ‖x₁ - y₁‖
  let t₂ : ℝ := r₂ - ε + (k : ℝ) * ‖x₂ - y₂‖
  have ht₁ : (t₁ : EReal) ≤ g y₁ := by
    simp only [t₁, EReal.coe_add]
    exact EReal.add_le_of_le_sub hy₁.le
  have ht₂ : (t₂ : EReal) ≤ g y₂ := by
    simp only [t₂, EReal.coe_add]
    exact EReal.add_le_of_le_sub hy₂.le
  have hconv := hg (x := (y₁, t₁)) (y := (y₂, t₂)) ht₁ ht₂ ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv
  let x : X := a • x₁ + b • x₂
  let y : X := a • y₁ + b • y₂
  have hnorm : ‖x - y‖ ≤ a * ‖x₁ - y₁‖ + b * ‖x₂ - y₂‖ := by
    have hxy : x - y = a • (x₁ - y₁) + b • (x₂ - y₂) := by
      simp only [x, y, smul_sub]
      abel
    rw [hxy]
    calc ‖a • (x₁ - y₁) + b • (x₂ - y₂)‖
      _ ≤ ‖a • (x₁ - y₁)‖ + ‖b • (x₂ - y₂)‖ := norm_add_le _ _
      _ = a * ‖x₁ - y₁‖ + b * ‖x₂ - y₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hreal : a * r₁ + b * r₂ - ε ≤ a * t₁ + b * t₂ - (k : ℝ) * ‖x - y‖ := by
    have hk : (k : ℝ) * ‖x - y‖ ≤ a * ((k : ℝ) * ‖x₁ - y₁‖) + b * ((k : ℝ) * ‖x₂ - y₂‖) := by
      calc (k : ℝ) * ‖x - y‖
        _ ≤ (k : ℝ) * (a * ‖x₁ - y₁‖ + b * ‖x₂ - y₂‖) :=
          mul_le_mul_of_nonneg_left hnorm k.coe_nonneg
        _ = a * ((k : ℝ) * ‖x₁ - y₁‖) + b * ((k : ℝ) * ‖x₂ - y₂‖) := by ring
    have heq : a * r₁ + b * r₂ - ε =
        a * t₁ + b * t₂ - (a * ((k : ℝ) * ‖x₁ - y₁‖) + b * ((k : ℝ) * ‖x₂ - y₂‖)) := by
      simp only [t₁, t₂]
      calc a * r₁ + b * r₂ - ε
        _ = a * r₁ + b * r₂ - (a + b) * ε := by rw [hab, one_mul]
        _ = a * (r₁ - ε + (k : ℝ) * ‖x₁ - y₁‖) + b * (r₂ - ε + (k : ℝ) * ‖x₂ - y₂‖) -
            (a * ((k : ℝ) * ‖x₁ - y₁‖) + b * ((k : ℝ) * ‖x₂ - y₂‖)) := by ring
    linarith
  have hstep : ((a * r₁ + b * r₂ - ε : ℝ) : EReal) ≤
      g y - ((k : ℝ) * ‖x - y‖ : EReal) := by
    calc ((a * r₁ + b * r₂ - ε : ℝ) : EReal)
      _ ≤ ((a * t₁ + b * t₂ - (k : ℝ) * ‖x - y‖ : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr hreal
      _ = ((a * t₁ + b * t₂ : ℝ) : EReal) - ((k : ℝ) * ‖x - y‖ : EReal) := EReal.coe_sub _ _
      _ ≤ g y - ((k : ℝ) * ‖x - y‖ : EReal) := EReal.sub_le_sub hconv le_rfl
  exact hstep.trans (by
    rw [supConvLip_def]
    exact le_iSup (fun y ↦ g y - ((k : ℝ) * ‖x - y‖ : EReal)) y)

/-- Regularization property of `supConvLip`: whenever `g` is not identically `⊥` and
`supConvLip k g` never hits `⊤`, `supConvLip k g` is finite everywhere and its real representative
is `k`-Lipschitz. -/
theorem lipschitzWith_supConvLip (k : ℝ≥0) {g : X → EReal}
    (hbot : ∃ y₀, g y₀ ≠ ⊥) (htop : ∀ x, supConvLip k g x ≠ ⊤) :
    (∀ x, supConvLip k g x ≠ ⊥) ∧ LipschitzWith k (fun x ↦ (supConvLip k g x).toReal) := by
  obtain ⟨y₀, hy₀_bot⟩ := hbot
  have hy₀_top : g y₀ ≠ ⊤ := ne_top_of_le_ne_top (htop y₀) (le_supConvLip k g y₀)
  have hbot_all : ∀ x, supConvLip k g x ≠ ⊥ := fun x ↦ by
    have hlow : g y₀ - ((k : ℝ) * ‖x - y₀‖ : EReal) ≤ supConvLip k g x := by
      rw [supConvLip_def]
      exact le_iSup (fun y ↦ g y - ((k : ℝ) * ‖x - y‖ : EReal)) y₀
    have hne : g y₀ - ((k : ℝ) * ‖x - y₀‖ : EReal) ≠ ⊥ := by
      rw [← EReal.coe_toReal hy₀_top hy₀_bot]
      simp only [← EReal.coe_mul, ← EReal.coe_sub]
      exact EReal.coe_ne_bot _
    exact ne_bot_of_le_ne_bot hne hlow
  refine ⟨hbot_all, ?_⟩
  have hshift : ∀ x₁ x₂ : X,
      supConvLip k g x₁ ≤ supConvLip k g x₂ + ((k : ℝ) * ‖x₁ - x₂‖ : EReal) := by
    intro x₁ x₂
    rw [supConvLip_def]
    refine iSup_le fun y ↦ ?_
    have hy_top : g y ≠ ⊤ := ne_top_of_le_ne_top (htop y) (le_supConvLip k g y)
    induction hy : g y using EReal.rec with
    | bot => simp
    | top => exact absurd hy hy_top
    | coe u =>
      have htri : (k : ℝ) * ‖x₂ - y‖ ≤ (k : ℝ) * ‖x₁ - y‖ + (k : ℝ) * ‖x₁ - x₂‖ := by
        have hn : ‖x₂ - y‖ ≤ ‖x₁ - y‖ + ‖x₁ - x₂‖ := by
          calc ‖x₂ - y‖
            _ ≤ ‖x₂ - x₁‖ + ‖x₁ - y‖ := norm_sub_le_norm_sub_add_norm_sub x₂ x₁ y
            _ = ‖x₁ - y‖ + ‖x₁ - x₂‖ := by rw [norm_sub_rev, add_comm]
        calc (k : ℝ) * ‖x₂ - y‖
          _ ≤ (k : ℝ) * (‖x₁ - y‖ + ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left hn k.coe_nonneg
          _ = (k : ℝ) * ‖x₁ - y‖ + (k : ℝ) * ‖x₁ - x₂‖ := mul_add _ _ _
      have hreal : u - (k : ℝ) * ‖x₁ - y‖ ≤ u - (k : ℝ) * ‖x₂ - y‖ + (k : ℝ) * ‖x₁ - x₂‖ := by
        linarith
      calc (u : EReal) - ((k : ℝ) * ‖x₁ - y‖ : EReal)
        _ = ((u - (k : ℝ) * ‖x₁ - y‖ : ℝ) : EReal) := by
          simp only [← EReal.coe_mul, ← EReal.coe_sub]
        _ ≤ ((u - (k : ℝ) * ‖x₂ - y‖ + (k : ℝ) * ‖x₁ - x₂‖ : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr hreal
        _ = ((u : EReal) - ((k : ℝ) * ‖x₂ - y‖ : EReal)) + ((k : ℝ) * ‖x₁ - x₂‖ : EReal) := by
          simp only [← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_add]
        _ ≤ supConvLip k g x₂ + ((k : ℝ) * ‖x₁ - x₂‖ : EReal) := by
          refine add_le_add ?_ le_rfl
          rw [← hy, supConvLip_def]
          exact le_iSup (fun z ↦ g z - ((k : ℝ) * ‖x₂ - z‖ : EReal)) y
  have hreal_diff : ∀ x₁ x₂ : X,
      (supConvLip k g x₁).toReal - (supConvLip k g x₂).toReal ≤ (k : ℝ) * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    have hs := hshift x₁ x₂
    rw [← EReal.coe_toReal (htop x₁) (hbot_all x₁),
      ← EReal.coe_toReal (htop x₂) (hbot_all x₂)] at hs
    simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hs
    linarith
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  exact ⟨hreal_diff x₁ x₂, by simpa [norm_sub_rev] using hreal_diff x₂ x₁⟩

/-- **Gorokhovik's Lipschitz-Minorant Criterion**: a real-valued function `f : X → ℝ` on a real
normed space is `k`-Lipschitz if and only if every maximal concave `EReal` minorant of `f` (in the
set of proper-from-below concave `EReal` minorants avoiding `⊤`) is finite everywhere and
`k`-Lipschitz. -/
theorem lipschitzWith_iff_forall_maximal_concave_minorant [NormedSpace ℝ X]
    (k : ℝ≥0) (f : X → ℝ) :
    LipschitzWith k f ↔
      ∀ g : X → EReal,
        Maximal (· ∈ {g : X → EReal |
          (∃ x, g x ≠ ⊥) ∧ (∀ x, g x ≠ ⊤) ∧
            Convex ℝ {p : X × ℝ | (p.2 : EReal) ≤ g p.1} ∧
            ∀ x, g x ≤ (f x : EReal)}) g →
        (∀ x, g x ≠ ⊥) ∧ LipschitzWith k (fun x ↦ (g x).toReal) := by
  let M : Set (X → EReal) :=
    {g : X → EReal |
      (∃ x, g x ≠ ⊥) ∧ (∀ x, g x ≠ ⊤) ∧
        Convex ℝ {p : X × ℝ | (p.2 : EReal) ≤ g p.1} ∧
        ∀ x, g x ≤ (f x : EReal)}
  constructor
  · intro hf g hg
    obtain ⟨⟨hbot, htop_g, hconv, hle⟩, hmax⟩ := hg
    let g' : X → EReal := supConvLip k g
    have hg'_le : ∀ x, g' x ≤ (f x : EReal) :=
      supConvLip_le_of_lipschitzWith hf hle
    have hg'_mem : g' ∈ M := by
      refine ⟨?_, ?_, convex_hypograph_supConvLip k hconv, hg'_le⟩
      · obtain ⟨x₀, hx₀⟩ := hbot
        exact ⟨x₀, ne_bot_of_le_ne_bot hx₀ (le_supConvLip k g x₀)⟩
      · intro x
        exact ne_top_of_le_ne_top (EReal.coe_ne_top (f x)) (hg'_le x)
    have hge : g' ≤ g := hmax hg'_mem (le_supConvLip k g)
    have heq : g' = g := le_antisymm hge (le_supConvLip k g)
    have htop' : ∀ x, supConvLip k g x ≠ ⊤ := fun x ↦ by
      rw [show supConvLip k g x = g' x from rfl, heq]
      exact htop_g x
    have hres := lipschitzWith_supConvLip k hbot htop'
    simpa [g', heq] using hres
  · intro hrhs
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hchain : ∀ c ⊆ M, IsChain (· ≤ ·) c → ∀ g₁ ∈ c, ∃ ub ∈ M, ∀ z ∈ c, z ≤ ub := by
      intro c hcM hc g₁ hg₁
      let ub : X → EReal := fun z ↦ ⨆ g : c, g.1 z
      refine ⟨ub, ⟨?_, ?_, ?_, ?_⟩, fun g hg z ↦ le_iSup (fun w : c ↦ w.1 z) ⟨g, hg⟩⟩
      · obtain ⟨x₀, hx₀⟩ := (hcM hg₁).1
        exact ⟨x₀, ne_bot_of_le_ne_bot hx₀ (le_iSup (fun w : c ↦ w.1 x₀) ⟨g₁, hg₁⟩)⟩
      · intro z
        have hle_f : ub z ≤ (f z : EReal) := iSup_le fun w ↦ (hcM w.2).2.2.2 z
        exact ne_top_of_le_ne_top (EReal.coe_ne_top (f z)) hle_f
      · rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
        simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
        refine coe_le_of_forall_pos_sub_le fun ε hε ↦ ?_
        have hlt₁ : ((r₁ - ε : ℝ) : EReal) < ⨆ w : c, w.1 x₁ :=
          lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hx₁
        have hlt₂ : ((r₂ - ε : ℝ) : EReal) < ⨆ w : c, w.1 x₂ :=
          lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hx₂
        obtain ⟨⟨w₁, hw₁⟩, h₁⟩ := lt_iSup_iff.mp hlt₁
        obtain ⟨⟨w₂, hw₂⟩, h₂⟩ := lt_iSup_iff.mp hlt₂
        have hmem_comb : ∀ (w : X → EReal), w ∈ c →
            ((r₁ - ε : ℝ) : EReal) ≤ w x₁ → ((r₂ - ε : ℝ) : EReal) ≤ w x₂ →
            ((a * r₁ + b * r₂ - ε : ℝ) : EReal) ≤ ub (a • x₁ + b • x₂) := by
          intro w hwc hwx₁ hwx₂
          have hconv := (hcM hwc).2.2.1 (x := (x₁, r₁ - ε)) (y := (x₂, r₂ - ε))
            hwx₁ hwx₂ ha hb hab
          simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv
          have hlin : a * (r₁ - ε) + b * (r₂ - ε) = a * r₁ + b * r₂ - ε := by
            calc a * (r₁ - ε) + b * (r₂ - ε)
              _ = a * r₁ + b * r₂ - (a + b) * ε := by ring
              _ = a * r₁ + b * r₂ - ε := by rw [hab, one_mul]
          rw [hlin] at hconv
          exact hconv.trans (le_iSup (fun z : c ↦ z.1 (a • x₁ + b • x₂)) ⟨w, hwc⟩)
        rcases hc.total hw₁ hw₂ with hle₁₂ | hle₂₁
        · exact hmem_comb w₂ hw₂ (h₁.le.trans (hle₁₂ x₁)) h₂.le
        · exact hmem_comb w₁ hw₁ h₁.le (h₂.le.trans (hle₂₁ x₂))
      · intro z
        exact iSup_le fun w ↦ (hcM w.2).2.2.2 z
    have hsub : ∀ u v : X, f u - f v ≤ (k : ℝ) * dist u v := by
      intro u v
      classical
      let g₀ : X → EReal := fun z ↦ if z = u then (f u : EReal) else ⊥
      have hg₀ : g₀ ∈ M := by
        refine ⟨⟨u, by simp [g₀]⟩, fun z ↦ by by_cases hz : z = u <;> simp [g₀, hz], ?_,
          fun z ↦ by by_cases hz : z = u <;> simp [g₀, hz]⟩
        have hhyp : {p : X × ℝ | (p.2 : EReal) ≤ g₀ p.1} = ({u} : Set X) ×ˢ Set.Iic (f u) := by
          ext ⟨z, r⟩
          by_cases hz : z = u <;> simp [g₀, hz]
        rw [hhyp]
        exact (convex_singleton u).prod (convex_Iic (f u))
      obtain ⟨g, hle_g, hmax⟩ := zorn_le_nonempty₀ M hchain g₀ hg₀
      obtain ⟨hg_bot, hg_lip⟩ := hrhs g hmax
      have hgu : (g u).toReal = f u := by
        have h1 : (f u : EReal) ≤ g u := by simpa [g₀] using hle_g u
        have h2 : g u ≤ (f u : EReal) := hmax.1.2.2.2 u
        have heq : g u = (f u : EReal) := le_antisymm h2 h1
        rw [heq, EReal.toReal_coe]
      have hgv : (g v).toReal ≤ f v := by
        have hle_v := hmax.1.2.2.2 v
        rw [← EReal.coe_toReal (hmax.1.2.1 v) (hg_bot v), EReal.coe_le_coe_iff] at hle_v
        exact hle_v
      have hdist := hg_lip.dist_le_mul u v
      rw [Real.dist_eq, hgu] at hdist
      exact (sub_le_sub_left hgv _).trans ((le_abs_self _).trans hdist)
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨hsub x y, by simpa [dist_comm] using hsub y x⟩

end SupConvolution

/-! ### Cones of Lipschitz Concave and Lipschitz Convex Functions -/

section Cones

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The convex cone of concave functions inside `PointedLipschitzFun X 0`. -/
def lipschitzConcaveZeroCone : ConvexCone ℝ (PointedLipschitzFun X 0) where
  carrier := {f : PointedLipschitzFun X 0 | ConcaveOn ℝ Set.univ f}
  smul_mem' _ hc _ hf := hf.smul hc.le
  add_mem' _ hf _ hg := hf.add hg

/-- The convex cone of convex functions inside `PointedLipschitzFun X 0`. -/
def lipschitzConvexZeroCone : ConvexCone ℝ (PointedLipschitzFun X 0) where
  carrier := {f : PointedLipschitzFun X 0 | ConvexOn ℝ Set.univ f}
  smul_mem' _ hc _ hf := hf.smul hc.le
  add_mem' _ hf _ hg := hf.add hg

variable {X}

@[simp]
theorem mem_lipschitzConcaveZeroCone_iff {f : PointedLipschitzFun X 0} :
    f ∈ lipschitzConcaveZeroCone X ↔ ConcaveOn ℝ Set.univ f :=
  Iff.rfl

@[simp]
theorem mem_lipschitzConvexZeroCone_iff {f : PointedLipschitzFun X 0} :
    f ∈ lipschitzConvexZeroCone X ↔ ConvexOn ℝ Set.univ f :=
  Iff.rfl

/-- The zero function belongs to `lipschitzConcaveZeroCone X`. -/
theorem zero_mem_lipschitzConcaveZeroCone :
    (0 : PointedLipschitzFun X 0) ∈ lipschitzConcaveZeroCone X := by
  rw [mem_lipschitzConcaveZeroCone_iff]
  exact concaveOn_const 0 convex_univ

/-- The zero function belongs to `lipschitzConvexZeroCone X`. -/
theorem zero_mem_lipschitzConvexZeroCone :
    (0 : PointedLipschitzFun X 0) ∈ lipschitzConvexZeroCone X := by
  rw [mem_lipschitzConvexZeroCone_iff]
  exact convexOn_const 0 convex_univ

/-- Negation duality: `-f` belongs to the Lipschitz concave cone if and only if `f` belongs to the
Lipschitz convex cone. -/
theorem neg_mem_lipschitzConcaveZeroCone_iff {f : PointedLipschitzFun X 0} :
    -f ∈ lipschitzConcaveZeroCone X ↔ f ∈ lipschitzConvexZeroCone X := by
  simp only [mem_lipschitzConcaveZeroCone_iff, mem_lipschitzConvexZeroCone_iff]
  have hneg : (⇑(-f) : X → ℝ) = -⇑f := rfl
  rw [hneg]
  exact neg_concaveOn_iff

/-- Negation duality: `-f` belongs to the Lipschitz convex cone if and only if `f` belongs to the
Lipschitz concave cone. -/
theorem neg_mem_lipschitzConvexZeroCone_iff {f : PointedLipschitzFun X 0} :
    -f ∈ lipschitzConvexZeroCone X ↔ f ∈ lipschitzConcaveZeroCone X := by
  simp only [mem_lipschitzConvexZeroCone_iff, mem_lipschitzConcaveZeroCone_iff]
  have hneg : (⇑(-f) : X → ℝ) = -⇑f := rfl
  rw [hneg]
  exact neg_convexOn_iff

end Cones

/-! ### Nontrivial Witnesses -/

section Witnesses

/-- Every shifted negative norm cone function `x ↦ -k * ‖x - y‖` on a normed additive commutative
group is `k`-Lipschitz. -/
theorem lipschitzWith_neg_mul_norm_sub {X : Type*} [NormedAddCommGroup X]
    (k : ℝ≥0) (y : X) :
    LipschitzWith k (fun x : X ↦ -(k : ℝ) * ‖x - y‖) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  have h : -(k : ℝ) * ‖x₁ - y‖ - (-(k : ℝ) * ‖x₂ - y‖) = (k : ℝ) * (‖x₂ - y‖ - ‖x₁ - y‖) := by
    ring
  rw [h, abs_mul, abs_of_nonneg k.coe_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ k.coe_nonneg
  calc |‖x₂ - y‖ - ‖x₁ - y‖|
    _ ≤ ‖(x₂ - y) - (x₁ - y)‖ := abs_norm_sub_norm_le _ _
    _ = ‖x₁ - x₂‖ := by rw [sub_sub_sub_cancel_right, norm_sub_rev]

/-- Every shifted negative norm cone function `x ↦ -k * ‖x - y‖` on a real normed space is
globally concave. -/
theorem concaveOn_neg_mul_norm_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (k : ℝ≥0) (y : X) :
    ConcaveOn ℝ Set.univ (fun x : X ↦ -(k : ℝ) * ‖x - y‖) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : ‖(a • x₁ + b • x₂) - y‖ ≤ a * ‖x₁ - y‖ + b * ‖x₂ - y‖ := by
    have hdecomp : (a • x₁ + b • x₂) - y = a • (x₁ - y) + b • (x₂ - y) := by
      calc (a • x₁ + b • x₂) - y
        _ = (a • x₁ + b • x₂) - (a + b) • y := by rw [hab, one_smul]
        _ = a • (x₁ - y) + b • (x₂ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hdecomp]
    calc ‖a • (x₁ - y) + b • (x₂ - y)‖
      _ ≤ ‖a • (x₁ - y)‖ + ‖b • (x₂ - y)‖ := norm_add_le _ _
      _ = a * ‖x₁ - y‖ + b * ‖x₂ - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hmul : (k : ℝ) * ‖(a • x₁ + b • x₂) - y‖ ≤
      a * ((k : ℝ) * ‖x₁ - y‖) + b * ((k : ℝ) * ‖x₂ - y‖) :=
    (mul_le_mul_of_nonneg_left htri k.coe_nonneg).trans_eq (by ring)
  linarith

/-- The pointed concave cone generator `x ↦ -k * ‖x‖` in `PointedLipschitzFun X 0`. -/
def negMulNormPointed {X : Type*} [NormedAddCommGroup X] (k : ℝ≥0) :
    PointedLipschitzFun X 0 where
  toFun x := -(k : ℝ) * ‖x‖
  isLipschitz := by
    simpa only [sub_zero] using (lipschitzWith_neg_mul_norm_sub k (0 : X)).isLipschitz
  map_basepoint' := by simp

@[simp]
theorem negMulNormPointed_apply {X : Type*} [NormedAddCommGroup X] (k : ℝ≥0) (x : X) :
    negMulNormPointed k x = -(k : ℝ) * ‖x‖ := by rfl

/-- On any real normed space, `negMulNormPointed k` lies in `lipschitzConcaveZeroCone X`. -/
theorem negMulNormPointed_mem_cone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (k : ℝ≥0) :
    negMulNormPointed k ∈ lipschitzConcaveZeroCone X := by
  rw [mem_lipschitzConcaveZeroCone_iff]
  have hfn : (⇑(negMulNormPointed k : PointedLipschitzFun X 0) : X → ℝ) =
      fun x : X ↦ -(k : ℝ) * ‖x - 0‖ := by
    ext x
    simp
  rw [hfn]
  exact concaveOn_neg_mul_norm_sub k (0 : X)

/-- On any nontrivial normed additive commutative group, `negMulNormPointed k` attains exact
norm `k`. -/
theorem norm_negMulNormPointed {X : Type*} [NormedAddCommGroup X] [Nontrivial X] (k : ℝ≥0) :
    ‖(negMulNormPointed k : PointedLipschitzFun X 0)‖ = k := by
  refine le_antisymm ?_ ?_
  · rw [PointedLipschitzFun.norm_le_iff_lipschitzWith]
    have hfn : (⇑(negMulNormPointed k : PointedLipschitzFun X 0) : X → ℝ) =
        fun x : X ↦ -(k : ℝ) * ‖x - 0‖ := by
      ext x
      simp
    rw [hfn]
    exact lipschitzWith_neg_mul_norm_sub k (0 : X)
  · obtain ⟨x, hx⟩ := exists_ne (0 : X)
    have hpos : 0 < dist x (0 : X) := dist_pos.mpr hx
    rw [PointedLipschitzFun.norm_def]
    refine Metric.le_lipschitzSeminorm_of_mul_dist_le (negMulNormPointed k).isLipschitz hpos ?_
    simp [dist_zero_right, abs_of_nonneg k.coe_nonneg]

/-- Nontrivial witness on `ℝ`: `abs` is `1`-Lipschitz and non-concave on `Set.univ`, and every
affine function `x ↦ a * x` with `|a| ≤ 1` is a maximal concave `EReal` minorant of `abs`. -/
theorem abs_lipschitz_not_concave_maximal_minorants :
    LipschitzWith 1 (abs : ℝ → ℝ) ∧
    ¬ ConcaveOn ℝ Set.univ (abs : ℝ → ℝ) ∧
    ∀ a : ℝ, |a| ≤ 1 →
      Maximal (· ∈ {g : ℝ → EReal |
        (∃ x, g x ≠ ⊥) ∧ (∀ x, g x ≠ ⊤) ∧
          Convex ℝ {p : ℝ × ℝ | (p.2 : EReal) ≤ g p.1} ∧
          ∀ x, g x ≤ ((|x| : ℝ) : EReal)})
        (fun x : ℝ ↦ ((a * x : ℝ) : EReal)) := by
  refine ⟨lipschitzWith_one_norm, ?_, ?_⟩
  · intro hconc
    have h := hconc.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    norm_num at h
  · intro a ha
    refine ⟨⟨⟨0, by simp⟩, fun x ↦ EReal.coe_ne_top _, ?_, fun x ↦ ?_⟩, ?_⟩
    · intro ⟨x₁, r₁⟩ hr₁ ⟨x₂, r₂⟩ hr₂ u v hu hv _
      simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
        EReal.coe_le_coe_iff] at hr₁ hr₂ ⊢
      have h1 : u * r₁ + v * r₂ ≤ u * (a * x₁) + v * (a * x₂) :=
        add_le_add (mul_le_mul_of_nonneg_left hr₁ hu) (mul_le_mul_of_nonneg_left hr₂ hv)
      linarith
    · rw [EReal.coe_le_coe_iff]
      calc a * x
        _ ≤ |a * x| := le_abs_self _
        _ = |a| * |x| := abs_mul a x
        _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right ha (abs_nonneg x)
        _ = |x| := one_mul _
    · intro g ⟨_, hg_top, hg_conv, hg_le⟩ hle x
      have hg_bot : ∀ z, g z ≠ ⊥ := fun z ↦ ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hle z)
      have hg_eq : ∀ z, ((g z).toReal : EReal) = g z :=
        fun z ↦ EReal.coe_toReal (hg_top z) (hg_bot z)
      have hg_real_le : ∀ z, (g z).toReal ≤ |z| := fun z ↦ by
        rw [← EReal.coe_le_coe_iff, hg_eq z]
        exact hg_le z
      have hg_real_ge : ∀ z, a * z ≤ (g z).toReal := fun z ↦ by
        rw [← EReal.coe_le_coe_iff, hg_eq z]
        exact hle z
      have hg0 : (g 0).toReal = 0 := by
        have hlo : a * 0 ≤ (g 0).toReal := hg_real_ge 0
        have hhi : (g 0).toReal ≤ |(0 : ℝ)| := hg_real_le 0
        norm_num at hlo hhi
        linarith
      have hmid : ((1 / 2 : ℝ) * (g x).toReal + (1 / 2 : ℝ) * (g (-x)).toReal : ℝ) ≤
          (g 0).toReal := by
        have hx : (x, (g x).toReal) ∈ {p : ℝ × ℝ | (p.2 : EReal) ≤ g p.1} := by simp [hg_eq x]
        have hnx : (-x, (g (-x)).toReal) ∈ {p : ℝ × ℝ | (p.2 : EReal) ≤ g p.1} := by
          simp [hg_eq (-x)]
        have hcomb := hg_conv hx hnx (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
        have hzero : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * (-x) = 0 := by ring
        rw [hzero, ← hg_eq 0, EReal.coe_le_coe_iff] at hcomb
        exact hcomb
      have hneg : a * (-x) ≤ (g (-x)).toReal := hg_real_ge (-x)
      rw [← hg_eq x, EReal.coe_le_coe_iff]
      linarith

end Witnesses

end Convex

end PaperLib
