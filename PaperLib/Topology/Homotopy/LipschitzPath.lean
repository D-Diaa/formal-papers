module

public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Subpath
public import TauCeti.CategoryTheory.Codiscrete

/-!
# Bundled Lipschitz Paths, Lipschitz Homotopies, and Lipschitz Groupoids

This module develops bundled Lipschitz paths (`PaperLib.LipschitzPath`), fixed-endpoint Lipschitz
homotopies (`PaperLib.LipschitzPath.Homotopy`), Lipschitz-thin loops and Lipschitz-thin equivalence
(`PaperLib.LipschitzPath.IsThinLoop`, `PaperLib.LipschitzPath.ThinEquiv`), and the groupoids
`PaperLib.LipschitzFundamentalGroupoid` and `PaperLib.LipschitzThinGroupoid` on extended
pseudometric spaces. On pseudometric spaces we establish sharp `Metric.lipschitzSeminorm` bounds
for reversal, concatenation, and affine subpaths (`PaperLib.LipschitzPath.lipNorm`), together with
the optimal `ℓ¹` Lipschitz seminorm `PaperLib.LipschitzPath.Homotopy.l1LipNorm` controlling
horizontal/vertical increments and slice seminorms. On `ℝ`, both groupoids collapse to
`CategoryTheory.Codiscrete ℝ`, while `PaperLib.LipschitzPath.sqrtPath` witnesses a continuous
non-Lipschitz path. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.LipschitzPath`, `PaperLib.LipschitzPath.ofLipschitzWith`,
  `PaperLib.LipschitzPath.refl`, `PaperLib.LipschitzPath.symm`, `PaperLib.LipschitzPath.trans`,
  `PaperLib.LipschitzPath.subpath`, `PaperLib.LipschitzPath.reparam`,
  `PaperLib.LipschitzPath.map`, `PaperLib.LipschitzPath.lineMap`,
  `PaperLib.LipschitzPath.lipNorm`.
* `PaperLib.LipschitzPath.Homotopy`, `PaperLib.LipschitzPath.Homotopy.l1LipNorm`,
  `PaperLib.LipschitzPath.Homotopic`, `PaperLib.LipschitzPath.lipschitzHomotopicSetoid`.
* `PaperLib.LipschitzPath.IsThinLoop`, `PaperLib.LipschitzPath.ThinEquiv`,
  `PaperLib.LipschitzPath.lipschitzThinEquivSetoid`.
* `PaperLib.LipschitzFundamentalGroupoid`,
  `PaperLib.LipschitzFundamentalGroupoid.toFundamentalGroupoid`,
  `PaperLib.LipschitzThinGroupoid`,
  `PaperLib.LipschitzThinGroupoid.toLipschitzFundamentalGroupoid`.
* `PaperLib.LipschitzPath.sqrtPath`.

## Main results

* `PaperLib.LipschitzPath.lipschitzWith_convexComb_unitInterval`,
  `PaperLib.LipschitzPath.lipNorm_refl`, `PaperLib.LipschitzPath.lipNorm_symm`,
  `PaperLib.LipschitzPath.lipNorm_trans_le`, `PaperLib.LipschitzPath.lipNorm_subpath_le`.
* `PaperLib.LipschitzPath.Homotopy.exists_lipschitzWith_iff_l1`,
  `PaperLib.LipschitzPath.Homotopy.dist_le_l1LipNorm_mul`,
  `PaperLib.LipschitzPath.Homotopy.lipNorm_slice_le_l1LipNorm`.
* `PaperLib.LipschitzPath.thinEquiv_reparam`, `PaperLib.LipschitzPath.isThinLoop_real`,
  `PaperLib.LipschitzPath.thinEquiv_real`.
* `PaperLib.LipschitzFundamentalGroupoid.realEquivCodiscrete`,
  `PaperLib.LipschitzThinGroupoid.realEquivCodiscrete`.
* `PaperLib.LipschitzPath.not_exists_lipschitzWith_sqrtPath`.

## References

* N. DeJarnette, P. Hajłasz, A. Lukyanenko, and J. T. Tyson, *On the lack of density of Lipschitz
  mappings in Sobolev spaces with Heisenberg target*, Conform. Geom. Dyn. 18 (2014), 119–156.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2001.
* Ş. Cobzaş, R. Miculescu, and A. Nicolae, *Lipschitz Functions*, Springer, 2019.
  DOI: `10.1007/978-3-030-16489-8`.
* J. W. Barrett, *Holonomy and path structures in general relativity and Yang-Mills theory*,
  Int. J. Theor. Phys. 30 (1991), 1171–1215. DOI: `10.1007/bf00671007`.
* A. Caetano and R. F. Picken, *An axiomatic definition of holonomy*, Int. J. Math. 5 (1994),
  835–848. DOI: `10.1142/s0129167x94000425`.
-/

public section
noncomputable section

open CategoryTheory Set unitInterval
open scoped NNReal ENNReal

namespace PaperLib

universe u v

/-! ### Auxiliary metric and gluing lemmas on the unit interval -/

private lemma coe_zero_I : ((0 : unitInterval) : ℝ) = 0 := rfl
private lemma coe_one_I : ((1 : unitInterval) : ℝ) = 1 := rfl

private lemma isometry_unitInterval_symm :
    Isometry (unitInterval.symm : unitInterval → unitInterval) :=
  Isometry.of_dist_eq fun s t ↦ by
    simp only [Subtype.dist_eq, Real.dist_eq, unitInterval.coe_symm_eq]; rw [← abs_neg]; ring_nf

private lemma lipschitzWith_lineInterp {f g : unitInterval → ℝ} {Kf Kg M : ℝ≥0}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) (hfg : ∀ t, |g t - f t| ≤ (M : ℝ)) :
    LipschitzWith (Kf + Kg + M)
      (fun x : unitInterval × unitInterval ↦ (1 - (x.1 : ℝ)) * f x.2 + (x.1 : ℝ) * g x.2) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [Real.dist_eq, NNReal.coe_add]
  have h1x0 : 0 ≤ 1 - (x.1 : ℝ) := sub_nonneg.mpr x.1.2.2
  have h1x1 : 1 - (x.1 : ℝ) ≤ 1 := by linarith [x.1.2.1]
  have hf_lip : |f x.2 - f y.2| ≤ (Kf : ℝ) * dist x y :=
    (Real.dist_eq _ _ ▸ hf.dist_le_mul x.2 y.2).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) Kf.coe_nonneg)
  have hg_lip : |g x.2 - g y.2| ≤ (Kg : ℝ) * dist x y :=
    (Real.dist_eq _ _ ▸ hg.dist_le_mul x.2 y.2).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) Kg.coe_nonneg)
  have hd1 : |(x.1 : ℝ) - (y.1 : ℝ)| ≤ dist x y := le_max_left _ _
  rw [show ((1 - (x.1 : ℝ)) * f x.2 + (x.1 : ℝ) * g x.2) -
      ((1 - (y.1 : ℝ)) * f y.2 + (y.1 : ℝ) * g y.2) =
      (1 - (x.1 : ℝ)) * (f x.2 - f y.2) + (x.1 : ℝ) * (g x.2 - g y.2) +
        ((x.1 : ℝ) - (y.1 : ℝ)) * (g y.2 - f y.2) by ring]
  refine (by linarith [abs_add_le ((1 - (x.1 : ℝ)) * (f x.2 - f y.2) +
      (x.1 : ℝ) * (g x.2 - g y.2)) (((x.1 : ℝ) - (y.1 : ℝ)) * (g y.2 - f y.2)),
      abs_add_le ((1 - (x.1 : ℝ)) * (f x.2 - f y.2)) ((x.1 : ℝ) * (g x.2 - g y.2))] :
      _ ≤ |(1 - (x.1 : ℝ)) * (f x.2 - f y.2)| + |(x.1 : ℝ) * (g x.2 - g y.2)| +
        |((x.1 : ℝ) - (y.1 : ℝ)) * (g y.2 - f y.2)|).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1x0, abs_of_nonneg x.1.2.1]
  refine (add_le_add (add_le_add (mul_le_mul h1x1 hf_lip (abs_nonneg _) zero_le_one)
    (mul_le_mul x.1.2.2 hg_lip (abs_nonneg _) zero_le_one))
    (mul_le_mul hd1 (hfg y.2) (abs_nonneg _) dist_nonneg)).trans_eq (by ring)

private def scaleLeft (s : unitInterval) (hs : (s : ℝ) ≤ 1 / 2) : unitInterval :=
  ⟨2 * s, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩
private def scaleRight (s : unitInterval) (hs : 1 / 2 ≤ (s : ℝ)) : unitInterval :=
  ⟨2 * s - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨hs, s.2.2⟩⟩

private lemma edist_le_max_of_dist_le {P : Type u} [PseudoEMetricSpace P]
    {F : unitInterval × unitInterval → P} {K M : ℝ≥0} (hK : K ≤ M) (hF : LipschitzWith K F)
    {x y : unitInterval × unitInterval} {c : ℝ} (hd : dist x y ≤ c) :
    edist (F x) (F y) ≤ (M : ℝ≥0) * ENNReal.ofReal c :=
  (hF x y).trans (edist_dist x y ▸
    mul_le_mul' (ENNReal.coe_le_coe.mpr hK) (ENNReal.ofReal_le_ofReal hd))

private lemma lipschitzWith_glue_fst {P : Type u} [PseudoEMetricSpace P]
    {H F G : unitInterval × unitInterval → P} {K₁ K₂ : ℝ≥0}
    (hF : LipschitzWith K₁ F) (hG : LipschitzWith K₂ G)
    (hL : ∀ x : unitInterval × unitInterval, (h : (x.1 : ℝ) ≤ 1 / 2) →
      H x = F (scaleLeft x.1 h, x.2))
    (hR_lt : ∀ x : unitInterval × unitInterval, (h : 1 / 2 < (x.1 : ℝ)) →
      H x = G (scaleRight x.1 h.le, x.2))
    (hmid : ∀ t : unitInterval, F (1, t) = G (0, t)) :
    LipschitzWith (2 * max K₁ K₂) H := by
  have hR : ∀ x : unitInterval × unitInterval, (h : 1 / 2 ≤ (x.1 : ℝ)) →
      H x = G (scaleRight x.1 h, x.2) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with hhalf | hlt
    · rw [hL x hhalf.symm.le]
      have h1 : scaleLeft x.1 hhalf.symm.le = 1 := by ext; simp [scaleLeft, ← hhalf]
      have h0 : scaleRight x.1 hx = 0 := by ext; simp [scaleRight, ← hhalf]
      rw [h1, h0, hmid]
    · exact hR_lt x hlt
  have htwo_eq : ∀ d : ℝ, 0 ≤ d →
      ((max K₁ K₂ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (2 * d) =
        ↑(2 * max K₁ K₂) * ENNReal.ofReal d := fun d _ ↦ by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.coe_mul, ENNReal.coe_ofNat]
    ring
  let halfPt : unitInterval := ⟨1 / 2, by norm_num⟩
  intro p q
  wlog hpq : (p.1 : ℝ) ≤ (q.1 : ℝ) generalizing p q
  · rw [edist_comm (H p) (H q), edist_comm p q]; exact this q p (le_of_not_ge hpq)
  have hsnd_le : dist p.2 q.2 ≤ 2 * dist p q := by
    rw [Prod.dist_eq]
    linarith [dist_nonneg (x := p.2) (y := q.2), le_max_right (dist p.1 q.1) (dist p.2 q.2)]
  by_cases hq : (q.1 : ℝ) ≤ 1 / 2
  · have hp : (p.1 : ℝ) ≤ 1 / 2 := hpq.trans hq
    rw [hL p hp, hL q hq, edist_dist, ← htwo_eq _ dist_nonneg]
    refine edist_le_max_of_dist_le (le_max_left K₁ K₂) hF (max_le ?_ hsnd_le)
    simp only [Subtype.dist_eq, Real.dist_eq, scaleLeft]
    rw [show 2 * (p.1 : ℝ) - 2 * (q.1 : ℝ) = 2 * ((p.1 : ℝ) - (q.1 : ℝ)) by ring,
      abs_mul, abs_of_pos zero_lt_two]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two
  · push Not at hq
    by_cases hp : 1 / 2 ≤ (p.1 : ℝ)
    · rw [hR p hp, hR q hq.le, edist_dist, ← htwo_eq _ dist_nonneg]
      refine edist_le_max_of_dist_le (le_max_right K₁ K₂) hG (max_le ?_ hsnd_le)
      simp only [Subtype.dist_eq, Real.dist_eq, scaleRight]
      rw [show (2 * (p.1 : ℝ) - 1) - (2 * (q.1 : ℝ) - 1) = 2 * ((p.1 : ℝ) - (q.1 : ℝ)) by ring,
        abs_mul, abs_of_pos zero_lt_two]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two
    · push Not at hp
      have hdenom : 0 < (q.1 : ℝ) - (p.1 : ℝ) := by linarith
      let r : ℝ := (1 / 2 - (p.1 : ℝ)) / ((q.1 : ℝ) - (p.1 : ℝ))
      have hr0 : 0 ≤ r := div_nonneg (by linarith) hdenom.le
      have hr1 : r ≤ 1 := (div_le_one hdenom).mpr (by linarith)
      have h1r0 : 0 ≤ 1 - r := sub_nonneg.mpr hr1
      have hr_mul : r * ((q.1 : ℝ) - (p.1 : ℝ)) = 1 / 2 - (p.1 : ℝ) :=
        div_mul_cancel₀ _ hdenom.ne'
      let m : unitInterval × unitInterval := (halfPt, Set.Icc.convexComb p.2 q.2 ⟨r, hr0, hr1⟩)
      have hdL : dist (scaleLeft p.1 hp.le, p.2) (scaleLeft m.1 le_rfl, m.2) ≤
          2 * r * dist p q := by
        simp only [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, scaleLeft, m, halfPt,
          Set.Icc.coe_convexComb]
        refine max_le ?_ ?_
        · rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith) (a := (p.1 : ℝ) - (q.1 : ℝ))]
          exact (show -(2 * (p.1 : ℝ) - 2 * (1 / 2 : ℝ)) = 2 * r * -((p.1 : ℝ) - (q.1 : ℝ)) by
            linarith) ▸ mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        · rw [show (p.2 : ℝ) - ((1 - r) * (p.2 : ℝ) + r * (q.2 : ℝ)) =
            r * ((p.2 : ℝ) - (q.2 : ℝ)) by ring, abs_mul, abs_of_nonneg hr0]
          exact (by nlinarith [abs_nonneg ((p.2 : ℝ) - (q.2 : ℝ))] :
            r * |(p.2 : ℝ) - (q.2 : ℝ)| ≤ 2 * r * |(p.2 : ℝ) - (q.2 : ℝ)|).trans
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      have hdR : dist (scaleRight m.1 le_rfl, m.2) (scaleRight q.1 hq.le, q.2) ≤
          2 * (1 - r) * dist p q := by
        simp only [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, scaleRight, m, halfPt,
          Set.Icc.coe_convexComb]
        refine max_le ?_ ?_
        · rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith) (a := (p.1 : ℝ) - (q.1 : ℝ))]
          exact (show -((2 * (1 / 2 : ℝ) - 1) - (2 * (q.1 : ℝ) - 1)) =
            2 * (1 - r) * -((p.1 : ℝ) - (q.1 : ℝ)) by linarith) ▸
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        · rw [show ((1 - r) * (p.2 : ℝ) + r * (q.2 : ℝ)) - (q.2 : ℝ) =
            (1 - r) * ((p.2 : ℝ) - (q.2 : ℝ)) by ring, abs_mul, abs_of_nonneg h1r0]
          exact (by nlinarith [abs_nonneg ((p.2 : ℝ) - (q.2 : ℝ))] :
            (1 - r) * |(p.2 : ℝ) - (q.2 : ℝ)| ≤ 2 * (1 - r) * |(p.2 : ℝ) - (q.2 : ℝ)|).trans
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      calc edist (H p) (H q)
        _ ≤ edist (H p) (H m) + edist (H m) (H q) := edist_triangle _ _ _
        _ = edist (F (scaleLeft p.1 hp.le, p.2)) (F (scaleLeft m.1 le_rfl, m.2)) +
            edist (G (scaleRight m.1 le_rfl, m.2)) (G (scaleRight q.1 hq.le, q.2)) := by
          rw [hL p hp.le, ← hL m le_rfl, hR m le_rfl, hR q hq.le]
        _ ≤ (max K₁ K₂ : ℝ≥0) * ENNReal.ofReal (2 * r * dist p q) +
            (max K₁ K₂ : ℝ≥0) * ENNReal.ofReal (2 * (1 - r) * dist p q) :=
          add_le_add (edist_le_max_of_dist_le (le_max_left K₁ K₂) hF hdL)
            (edist_le_max_of_dist_le (le_max_right K₁ K₂) hG hdR)
        _ = ↑(2 * max K₁ K₂) * edist p q := by
          rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
            show 2 * r * dist p q + 2 * (1 - r) * dist p q = 2 * dist p q by ring,
            htwo_eq _ dist_nonneg, ← edist_dist]

/-! ### Bundled Lipschitz paths -/

/-- A bundled Lipschitz path from `a` to `b` in a pseudo-extended-metric space `P`. -/
structure LipschitzPath {P : Type u} [PseudoEMetricSpace P] (a b : P) extends Path a b where
  /-- Existence of a finite Lipschitz constant for the path on the unit interval. -/
  isLipschitz' : ∃ K : ℝ≥0, LipschitzWith K toFun

namespace LipschitzPath

/-- `Set.Icc.convexComb t₀ t₁` on `unitInterval` is `Real.toNNReal |t₁ - t₀|`-Lipschitz. -/
lemma lipschitzWith_convexComb_unitInterval (t₀ t₁ : unitInterval) :
    LipschitzWith (Real.toNNReal |(t₁ : ℝ) - (t₀ : ℝ)|) (Set.Icc.convexComb t₀ t₁) :=
  LipschitzWith.of_dist_le_mul fun s s' ↦ by
    rw [Real.coe_toNNReal _ (abs_nonneg _), Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq,
      Real.dist_eq, Set.Icc.coe_convexComb, Set.Icc.coe_convexComb,
      show ((1 - (s : ℝ)) * t₀ + s * t₁) - ((1 - (s' : ℝ)) * t₀ + s' * t₁) =
        ((t₁ : ℝ) - t₀) * ((s : ℝ) - s') by ring, abs_mul]

section PseudoEMetricSpace
variable {P : Type u} [PseudoEMetricSpace P] {a b c d : P}

/-- Coercion of a `LipschitzPath` to `unitInterval → P`. -/
instance instFunLike : FunLike (LipschitzPath a b) unitInterval P where
  coe γ := ⇑γ.toPath
  coe_injective | ⟨⟨⟨_, _⟩, _, _⟩, _⟩, ⟨⟨⟨_, _⟩, _, _⟩, _⟩, rfl => rfl
/-- Every `LipschitzPath` is continuous on `unitInterval`. -/
instance instContinuousMapClass : ContinuousMapClass (LipschitzPath a b) unitInterval P where
  map_continuous γ := γ.toPath.continuous
@[ext] protected theorem ext {γ₁ γ₂ : LipschitzPath a b} (h : ∀ t, γ₁ t = γ₂ t) : γ₁ = γ₂ :=
  DFunLike.ext γ₁ γ₂ h
/-- Two `LipschitzPath`s are equal if their underlying `Path`s are equal. -/
theorem toPath_injective : Function.Injective (toPath : LipschitzPath a b → Path a b)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
@[simp, grind =] theorem coe_toPath (γ : LipschitzPath a b) : (γ.toPath : unitInterval → P) = γ :=
  rfl
@[simp, grind =] theorem coe_mk (p : Path a b) (h : ∃ K : ℝ≥0, LipschitzWith K p) :
    ((⟨p, h⟩ : LipschitzPath a b) : unitInterval → P) = p := rfl
@[simp, grind =] theorem source (γ : LipschitzPath a b) : γ 0 = a := γ.toPath.source
@[simp, grind =] theorem target (γ : LipschitzPath a b) : γ 1 = b := γ.toPath.target
/-- Every `LipschitzPath` admits a finite `ℝ≥0` Lipschitz constant on `unitInterval`. -/
theorem exists_lipschitzWith (γ : LipschitzPath a b) : ∃ K : ℝ≥0, LipschitzWith K γ :=
  γ.isLipschitz'

/-- Construct a `LipschitzPath a b` from `f : unitInterval → P`, `LipschitzWith K f`, and
endpoints. -/
@[expose] def ofLipschitzWith {K : ℝ≥0} (f : unitInterval → P) (hf : LipschitzWith K f)
    (h0 : f 0 = a) (h1 : f 1 = b) : LipschitzPath a b where
  toPath := { toFun := f, continuous_toFun := hf.continuous, source' := h0, target' := h1 }
  isLipschitz' := ⟨K, hf⟩
lemma ofLipschitzWith_def {K : ℝ≥0} (f : unitInterval → P) (hf : LipschitzWith K f)
    (h0 : f 0 = a) (h1 : f 1 = b) : (ofLipschitzWith f hf h0 h1 : unitInterval → P) = f := rfl
@[simp, grind =] theorem ofLipschitzWith_apply {K : ℝ≥0} (f : unitInterval → P)
    (hf : LipschitzWith K f) (h0 : f 0 = a) (h1 : f 1 = b) (t : unitInterval) :
    ofLipschitzWith f hf h0 h1 t = f t := rfl
/-- Cast a `LipschitzPath a b` along endpoint equalities `a' = a` and `b' = b`. -/
@[expose]
def cast (γ : LipschitzPath a b) {a' b' : P} (ha : a' = a) (hb : b' = b) : LipschitzPath a' b' :=
  ⟨γ.toPath.cast ha hb, γ.isLipschitz'⟩
lemma cast_def (γ : LipschitzPath a b) {a' b' : P} (ha : a' = a) (hb : b' = b) :
    (γ.cast ha hb).toPath = γ.toPath.cast ha hb := rfl
@[simp, grind =] theorem cast_apply (γ : LipschitzPath a b) {a' b' : P} (ha : a' = a) (hb : b' = b)
    (t : unitInterval) : γ.cast ha hb t = γ t := rfl
@[simp] theorem cast_rfl_rfl (γ : LipschitzPath a b) : γ.cast rfl rfl = γ := rfl
@[simp] theorem toPath_cast (γ : LipschitzPath a b) {a' b' : P} (ha : a' = a) (hb : b' = b) :
    (γ.cast ha hb).toPath = γ.toPath.cast ha hb := rfl
/-- The constant Lipschitz path at `a : P`. -/
@[expose] def refl (a : P) : LipschitzPath a a := ⟨Path.refl a, ⟨0, LipschitzWith.const a⟩⟩
lemma refl_def (a : P) : (refl a).toPath = Path.refl a := rfl
@[simp, grind =] theorem refl_apply (a : P) (t : unitInterval) : refl a t = a := rfl
@[simp] theorem toPath_refl (a : P) : (refl a).toPath = Path.refl a := rfl
@[simp] theorem range_refl (a : P) : Set.range (refl a) = {a} := Path.refl_range
/-- Reversal of a `K`-Lipschitz path is `K`-Lipschitz. -/
theorem lipschitzWith_symm {p : Path a b} {K : ℝ≥0} (hp : LipschitzWith K p) :
    LipschitzWith K p.symm := by
  change LipschitzWith K (p ∘ σ)
  simpa only [mul_one] using hp.comp isometry_unitInterval_symm.lipschitzWith
/-- The reversed Lipschitz path `t ↦ γ (1 - t)` from `b` to `a`. -/
@[expose] def symm (γ : LipschitzPath a b) : LipschitzPath b a where
  toPath := γ.toPath.symm
  isLipschitz' := let ⟨K, hK⟩ := γ.exists_lipschitzWith; ⟨K, lipschitzWith_symm hK⟩
lemma symm_def (γ : LipschitzPath a b) : γ.symm.toPath = γ.toPath.symm := rfl
@[simp, grind =] theorem symm_apply (γ : LipschitzPath a b) (t : unitInterval) :
    γ.symm t = γ (σ t) := rfl
@[simp] theorem toPath_symm (γ : LipschitzPath a b) : γ.symm.toPath = γ.toPath.symm := rfl
@[simp] theorem symm_symm (γ : LipschitzPath a b) : γ.symm.symm = γ :=
  toPath_injective γ.toPath.symm_symm
@[simp] theorem refl_symm (a : P) : (refl a).symm = refl a := rfl
@[simp] theorem range_symm (γ : LipschitzPath a b) : Set.range γ.symm = Set.range γ :=
  γ.toPath.symm_range
/-- Concatenation of a `K₁`-Lipschitz path and a `K₂`-Lipschitz path is
`(2 * max K₁ K₂)`-Lipschitz. -/
theorem lipschitzWith_trans {γ : Path a b} {γ' : Path b c} {K₁ K₂ : ℝ≥0}
    (h₁ : LipschitzWith K₁ γ) (h₂ : LipschitzWith K₂ γ') :
    LipschitzWith (2 * max K₁ K₂) (γ.trans γ') := by
  have h₁' : LipschitzWith K₁ (⇑γ ∘ Prod.fst : unitInterval × unitInterval → P) := by
    simpa only [mul_one] using h₁.comp LipschitzWith.prod_fst
  have h₂' : LipschitzWith K₂ (⇑γ' ∘ Prod.fst : unitInterval × unitInterval → P) := by
    simpa only [mul_one] using h₂.comp LipschitzWith.prod_fst
  have hprod := lipschitzWith_glue_fst (H := ⇑(γ.trans γ') ∘ Prod.fst) h₁' h₂'
    (fun x hx ↦ by simp only [Function.comp_apply, Path.trans_apply, hx, dite_true, scaleLeft])
    (fun x hx ↦ by
      simp only [Function.comp_apply, Path.trans_apply, not_le.mpr hx, dite_false, scaleRight])
    (fun _ ↦ by simp [γ.target, γ'.source])
  change LipschitzWith (2 * max K₁ K₂)
    ((⇑(γ.trans γ') ∘ Prod.fst) ∘ fun t : unitInterval ↦ (t, (0 : unitInterval)))
  simpa only [mul_one] using hprod.comp
    (Isometry.lipschitzWith (Isometry.of_dist_eq fun _ _ ↦ by simp [Prod.dist_eq]))
/-- Concatenation of two composable Lipschitz paths `γ` and `γ'`. -/
@[expose] def trans (γ : LipschitzPath a b) (γ' : LipschitzPath b c) : LipschitzPath a c where
  toPath := γ.toPath.trans γ'.toPath
  isLipschitz' :=
    let ⟨K₁, h₁⟩ := γ.exists_lipschitzWith; let ⟨K₂, h₂⟩ := γ'.exists_lipschitzWith
    ⟨2 * max K₁ K₂, lipschitzWith_trans h₁ h₂⟩
lemma trans_def (γ : LipschitzPath a b) (γ' : LipschitzPath b c) :
    (γ.trans γ').toPath = γ.toPath.trans γ'.toPath := rfl
@[simp] theorem toPath_trans (γ : LipschitzPath a b) (γ' : LipschitzPath b c) :
    (γ.trans γ').toPath = γ.toPath.trans γ'.toPath := rfl
theorem trans_apply (γ : LipschitzPath a b) (γ' : LipschitzPath b c) (t : unitInterval) :
    (γ.trans γ') t = γ.toPath.trans γ'.toPath t := rfl
@[simp] theorem trans_symm (γ : LipschitzPath a b) (γ' : LipschitzPath b c) :
    (γ.trans γ').symm = γ'.symm.trans γ.symm := toPath_injective (γ.toPath.trans_symm γ'.toPath)
/-- The range of a concatenated Lipschitz path is the union of the ranges of its pieces. -/
theorem range_trans (γ : LipschitzPath a b) (γ' : LipschitzPath b c) :
    Set.range (γ.trans γ') = Set.range γ ∪ Set.range γ' := γ.toPath.trans_range γ'.toPath

/-- The affine subpath of a `K`-Lipschitz path between `t₀` and `t₁` is
`(Real.toNNReal |t₁ - t₀| * K)`-Lipschitz. -/
theorem lipschitzWith_subpath {γ : Path a b} {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (t₀ t₁ : unitInterval) :
    LipschitzWith (Real.toNNReal |(t₁ : ℝ) - (t₀ : ℝ)| * K) (γ.subpath t₀ t₁) := by
  rw [mul_comm]; exact hγ.comp (lipschitzWith_convexComb_unitInterval t₀ t₁)

/-- The affine subpath of `γ : LipschitzPath a b` from `t₀` to `t₁`. -/
@[expose]
def subpath (γ : LipschitzPath a b) (t₀ t₁ : unitInterval) : LipschitzPath (γ t₀) (γ t₁) where
  toPath := γ.toPath.subpath t₀ t₁
  isLipschitz' :=
    let ⟨K, hK⟩ := γ.exists_lipschitzWith
    ⟨Real.toNNReal |(t₁ : ℝ) - (t₀ : ℝ)| * K, lipschitzWith_subpath hK t₀ t₁⟩
lemma subpath_def (γ : LipschitzPath a b) (t₀ t₁ : unitInterval) :
    (γ.subpath t₀ t₁).toPath = γ.toPath.subpath t₀ t₁ := rfl
@[simp] theorem toPath_subpath (γ : LipschitzPath a b) (t₀ t₁ : unitInterval) :
    (γ.subpath t₀ t₁).toPath = γ.toPath.subpath t₀ t₁ := rfl
@[simp, grind =] theorem subpath_apply (γ : LipschitzPath a b) (t₀ t₁ s : unitInterval) :
    γ.subpath t₀ t₁ s = γ (Set.Icc.convexComb t₀ t₁ s) := rfl
@[simp] theorem symm_subpath (γ : LipschitzPath a b) (t₀ t₁ : unitInterval) :
    (γ.subpath t₀ t₁).symm = γ.subpath t₁ t₀ := toPath_injective (γ.toPath.symm_subpath t₀ t₁)
@[simp] theorem subpath_self (γ : LipschitzPath a b) (t : unitInterval) :
    γ.subpath t t = refl (γ t) := toPath_injective (γ.toPath.subpath_self t)
@[simp] theorem subpath_zero_one (γ : LipschitzPath a b) :
    γ.subpath 0 1 = γ.cast γ.source γ.target := toPath_injective γ.toPath.subpath_zero_one

/-- Reparametrizing `γ : LipschitzPath a b` along a Lipschitz self-map `φ` of `unitInterval`
fixing `0` and `1`. -/
@[expose] def reparam (γ : LipschitzPath a b) (φ : unitInterval → unitInterval) {Kφ : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) : LipschitzPath a b where
  toPath := γ.toPath.reparam φ hφ.continuous h0 h1
  isLipschitz' := let ⟨K, hK⟩ := γ.exists_lipschitzWith; ⟨K * Kφ, hK.comp hφ⟩
lemma reparam_def (γ : LipschitzPath a b) (φ : unitInterval → unitInterval) {Kφ : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    (γ.reparam φ hφ h0 h1).toPath = γ.toPath.reparam φ hφ.continuous h0 h1 := rfl
@[simp] theorem toPath_reparam (γ : LipschitzPath a b) (φ : unitInterval → unitInterval) {Kφ : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    (γ.reparam φ hφ h0 h1).toPath = γ.toPath.reparam φ hφ.continuous h0 h1 := rfl
@[simp, grind =] theorem reparam_apply (γ : LipschitzPath a b) (φ : unitInterval → unitInterval)
    {Kφ : ℝ≥0} (hφ : LipschitzWith Kφ φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (t : unitInterval) :
    γ.reparam φ hφ h0 h1 t = γ (φ t) := rfl

/-- Pushforward of a `LipschitzPath` along a `K`-Lipschitz map `f : P → Q`. -/
@[expose] def map {Q : Type v} [PseudoEMetricSpace Q] (γ : LipschitzPath a b) {f : P → Q} {K : ℝ≥0}
    (hf : LipschitzWith K f) : LipschitzPath (f a) (f b) where
  toPath := γ.toPath.map hf.continuous
  isLipschitz' := let ⟨Kγ, hγ⟩ := γ.exists_lipschitzWith; ⟨K * Kγ, hf.comp hγ⟩
lemma map_def {Q : Type v} [PseudoEMetricSpace Q] (γ : LipschitzPath a b) {f : P → Q} {K : ℝ≥0}
    (hf : LipschitzWith K f) : (γ.map hf).toPath = γ.toPath.map hf.continuous := rfl
@[simp] theorem toPath_map {Q : Type v} [PseudoEMetricSpace Q] (γ : LipschitzPath a b) {f : P → Q}
    {K : ℝ≥0} (hf : LipschitzWith K f) : (γ.map hf).toPath = γ.toPath.map hf.continuous := rfl
@[simp, grind =] theorem map_apply {Q : Type v} [PseudoEMetricSpace Q] (γ : LipschitzPath a b)
    {f : P → Q} {K : ℝ≥0} (hf : LipschitzWith K f) (t : unitInterval) : γ.map hf t = f (γ t) := rfl
@[simp] theorem map_refl {Q : Type v} [PseudoEMetricSpace Q] (a : P) {f : P → Q} {K : ℝ≥0}
    (hf : LipschitzWith K f) : (refl a).map hf = refl (f a) := rfl
@[simp] theorem map_symm {Q : Type v} [PseudoEMetricSpace Q] (γ : LipschitzPath a b) {f : P → Q}
    {K : ℝ≥0} (hf : LipschitzWith K f) : (γ.map hf).symm = γ.symm.map hf := rfl
@[simp] theorem map_trans {Q : Type v} [PseudoEMetricSpace Q] (γ : LipschitzPath a b)
    (γ' : LipschitzPath b c) {f : P → Q} {K : ℝ≥0} (hf : LipschitzWith K f) :
    (γ.trans γ').map hf = (γ.map hf).trans (γ'.map hf) :=
  toPath_injective (γ.toPath.map_trans γ'.toPath hf.continuous)

end PseudoEMetricSpace

section NormedSpace
variable {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine straight-line Lipschitz path `t ↦ AffineMap.lineMap a b (t : ℝ)`. -/
@[expose] def lineMap (a b : E) : LipschitzPath a b :=
  ofLipschitzWith (K := ‖b - a‖₊) (fun t : unitInterval ↦ AffineMap.lineMap a b (t : ℝ))
    (LipschitzWith.of_dist_le_mul fun s t ↦ by
      rw [Subtype.dist_eq, Real.dist_eq, dist_eq_norm, AffineMap.lineMap_apply_module,
        AffineMap.lineMap_apply_module, show ((1 - (s : ℝ)) • a + (s : ℝ) • b) -
          ((1 - (t : ℝ)) • a + (t : ℝ) • b) = ((s : ℝ) - (t : ℝ)) • (b - a) by module,
        norm_smul, Real.norm_eq_abs, coe_nnNorm, mul_comm])
    (AffineMap.lineMap_apply_zero a b) (AffineMap.lineMap_apply_one a b)
lemma lineMap_def (a b : E) (t : unitInterval) : lineMap a b t = AffineMap.lineMap a b (t : ℝ) :=
  rfl
@[simp, grind =] theorem lineMap_apply (a b : E) (t : unitInterval) :
    lineMap a b t = AffineMap.lineMap a b (t : ℝ) := rfl

end NormedSpace

section PseudoMetricSpace
variable {P : Type u} [PseudoMetricSpace P] {a b c : P}

/-- Every `LipschitzPath` in a pseudometric space satisfies `Metric.IsLipschitz`. -/
theorem isLipschitz (γ : LipschitzPath a b) : Metric.IsLipschitz (γ : unitInterval → P) :=
  γ.exists_lipschitzWith
/-- The optimal real Lipschitz seminorm of a `LipschitzPath` on `unitInterval`. -/
@[expose]
def lipNorm (γ : LipschitzPath a b) : ℝ := Metric.lipschitzSeminorm (γ : unitInterval → P)
lemma lipNorm_def (γ : LipschitzPath a b) :
    γ.lipNorm = Metric.lipschitzSeminorm (γ : unitInterval → P) := rfl
/-- The optimal Lipschitz seminorm of a `LipschitzPath` is nonnegative. -/
theorem lipNorm_nonneg (γ : LipschitzPath a b) : 0 ≤ γ.lipNorm := Metric.lipschitzSeminorm_nonneg _
/-- Every `LipschitzPath` is `LipschitzWith` with its optimal Lipschitz seminorm `γ.lipNorm`. -/
theorem lipschitzWith_lipNorm (γ : LipschitzPath a b) :
    LipschitzWith (Real.toNNReal γ.lipNorm) γ := by
  have h := γ.isLipschitz.lipschitzWith_lipschitzSeminorm
  have hK : (⟨γ.lipNorm, γ.lipNorm_nonneg⟩ : ℝ≥0) = Real.toNNReal γ.lipNorm := by
    ext; exact (Real.coe_toNNReal _ γ.lipNorm_nonneg).symm
  rwa [← hK]
/-- Optimal Lipschitz increment bound `dist (γ s) (γ t) ≤ γ.lipNorm * dist s t`. -/
theorem dist_le_lipNorm_mul (γ : LipschitzPath a b) (s t : unitInterval) :
    dist (γ s) (γ t) ≤ γ.lipNorm * dist s t :=
  Metric.dist_le_lipschitzSeminorm_mul_dist γ.isLipschitz s t
/-- If `γ` is `LipschitzWith K`, then `γ.lipNorm ≤ K`. -/
theorem lipNorm_le_coe (γ : LipschitzPath a b) {K : ℝ≥0} (hK : LipschitzWith K γ) :
    γ.lipNorm ≤ K := Metric.lipschitzSeminorm_le_coe hK
/-- Characterization of upper bounds `γ.lipNorm ≤ L` for `0 ≤ L`. -/
theorem lipNorm_le_iff (γ : LipschitzPath a b) {L : ℝ} (hL : 0 ≤ L) :
    γ.lipNorm ≤ L ↔ ∀ s t : unitInterval, dist (γ s) (γ t) ≤ L * dist s t :=
  Metric.lipschitzSeminorm_le_iff γ.isLipschitz hL
/-- Endpoint distance bound `dist a b ≤ γ.lipNorm`. -/
theorem dist_endpoints_le_lipNorm (γ : LipschitzPath a b) : dist a b ≤ γ.lipNorm := by
  have h := γ.dist_le_lipNorm_mul 0 1
  simpa only [source, target, show dist (0 : unitInterval) 1 = 1 by simp [Subtype.dist_eq],
    mul_one] using h
/-- The constant Lipschitz path has Lipschitz seminorm `0`. -/
@[simp] theorem lipNorm_refl (a : P) : (refl a).lipNorm = 0 := Metric.lipschitzSeminorm_const a
/-- Path reversal preserves the optimal Lipschitz seminorm. -/
@[simp] theorem lipNorm_symm (γ : LipschitzPath a b) : γ.symm.lipNorm = γ.lipNorm := by
  have hle : ∀ {x y : P} (δ : LipschitzPath x y), δ.symm.lipNorm ≤ δ.lipNorm := fun δ ↦
    (δ.symm.lipNorm_le_coe (lipschitzWith_symm (p := δ.toPath) δ.lipschitzWith_lipNorm)).trans_eq
      (Real.coe_toNNReal _ δ.lipNorm_nonneg)
  exact le_antisymm (hle γ) (by simpa only [symm_symm] using hle γ.symm)
/-- Concatenation doubles at most the maximum of the two optimal Lipschitz seminorms. -/
theorem lipNorm_trans_le (γ : LipschitzPath a b) (γ' : LipschitzPath b c) :
    (γ.trans γ').lipNorm ≤ 2 * max γ.lipNorm γ'.lipNorm := by
  refine ((γ.trans γ').lipNorm_le_coe (lipschitzWith_trans (γ := γ.toPath) (γ' := γ'.toPath)
    γ.lipschitzWith_lipNorm γ'.lipschitzWith_lipNorm)).trans_eq ?_
  rw [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_max,
    Real.coe_toNNReal _ γ.lipNorm_nonneg, Real.coe_toNNReal _ γ'.lipNorm_nonneg]
/-- Affine subpath rescaling scales the optimal Lipschitz seminorm by at most `|t₁ - t₀|`. -/
theorem lipNorm_subpath_le (γ : LipschitzPath a b) (t₀ t₁ : unitInterval) :
    (γ.subpath t₀ t₁).lipNorm ≤ |(t₁ : ℝ) - (t₀ : ℝ)| * γ.lipNorm := by
  refine ((γ.subpath t₀ t₁).lipNorm_le_coe
    (lipschitzWith_subpath (γ := γ.toPath) γ.lipschitzWith_lipNorm t₀ t₁)).trans_eq ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg _), Real.coe_toNNReal _ γ.lipNorm_nonneg]
end PseudoMetricSpace

/-! ### Lipschitz homotopies and optimal `ℓ¹` Lipschitz seminorm -/

/-- A fixed-endpoint Lipschitz homotopy between two bundled Lipschitz paths `γ₀` and `γ₁`. -/
structure Homotopy {P : Type u} [PseudoEMetricSpace P] {a b : P}
    (γ₀ γ₁ : LipschitzPath a b) extends Path.Homotopy γ₀.toPath γ₁.toPath where
  /-- Existence of a finite Lipschitz constant on `unitInterval × unitInterval`. -/
  isLipschitz' : ∃ K : ℝ≥0, LipschitzWith K toFun

namespace Homotopy

section PseudoEMetricSpace
variable {P : Type u} [PseudoEMetricSpace P] {a b c d : P} {γ₀ γ₁ γ₂ : LipschitzPath a b}

/-- Underlying `Path.Homotopy` of a `LipschitzPath.Homotopy`. -/
abbrev toPathHomotopy (H : Homotopy γ₀ γ₁) : Path.Homotopy γ₀.toPath γ₁.toPath := H.toHomotopyWith
/-- Coercion of a `LipschitzPath.Homotopy` to `unitInterval × unitInterval → P`. -/
instance instFunLike : FunLike (Homotopy γ₀ γ₁) (unitInterval × unitInterval) P where
  coe H := ⇑H.toHomotopy
  coe_injective | ⟨⟨⟨⟨_, _⟩, _, _⟩, _⟩, _⟩, ⟨⟨⟨⟨_, _⟩, _, _⟩, _⟩, _⟩, rfl => rfl
/-- Every `LipschitzPath.Homotopy` is continuous on `unitInterval × unitInterval`. -/
instance instContinuousMapClass :
    ContinuousMapClass (Homotopy γ₀ γ₁) (unitInterval × unitInterval) P where
  map_continuous H := H.toHomotopy.continuous
@[ext] protected theorem ext {H₁ H₂ : Homotopy γ₀ γ₁} (h : ∀ x, H₁ x = H₂ x) : H₁ = H₂ :=
  DFunLike.ext H₁ H₂ h
@[simp, grind =] theorem coe_toHomotopy (H : Homotopy γ₀ γ₁) :
    (H.toHomotopy : unitInterval × unitInterval → P) = H := rfl
@[simp, grind =] theorem coe_toPathHomotopy (H : Homotopy γ₀ γ₁) :
    (H.toPathHomotopy : unitInterval × unitInterval → P) = H := rfl
@[simp] theorem apply_zero_left (H : Homotopy γ₀ γ₁) (t : unitInterval) : H (0, t) = γ₀ t :=
  H.toPathHomotopy.apply_zero t
@[simp] theorem apply_one_left (H : Homotopy γ₀ γ₁) (t : unitInterval) : H (1, t) = γ₁ t :=
  H.toPathHomotopy.apply_one t
@[simp] theorem source (H : Homotopy γ₀ γ₁) (s : unitInterval) : H (s, 0) = a :=
  H.toPathHomotopy.source s
@[simp] theorem target (H : Homotopy γ₀ γ₁) (s : unitInterval) : H (s, 1) = b :=
  H.toPathHomotopy.target s
/-- Every `LipschitzPath.Homotopy` admits a finite Lipschitz constant on
`unitInterval × unitInterval`. -/
theorem exists_lipschitzWith (H : Homotopy γ₀ γ₁) : ∃ K : ℝ≥0, LipschitzWith K H := H.isLipschitz'

/-- Evaluating a Lipschitz homotopy `H` at `s : unitInterval` yields the slice `LipschitzPath a b`
given by `t ↦ H (s, t)`. -/
@[expose] def slice (H : Homotopy γ₀ γ₁) (s : unitInterval) : LipschitzPath a b where
  toPath := H.toPathHomotopy.eval s
  isLipschitz' := by
    obtain ⟨K, hK⟩ := H.exists_lipschitzWith
    refine ⟨K, ?_⟩; change LipschitzWith K (⇑H ∘ fun t : unitInterval ↦ (s, t))
    simpa only [mul_one] using hK.comp
      (Isometry.lipschitzWith (Isometry.of_dist_eq fun _ _ ↦ by simp [Prod.dist_eq]))
lemma slice_def (H : Homotopy γ₀ γ₁) (s : unitInterval) :
    (H.slice s).toPath = H.toPathHomotopy.eval s := rfl
@[simp, grind =] theorem slice_apply (H : Homotopy γ₀ γ₁) (s t : unitInterval) :
    H.slice s t = H (s, t) := rfl
@[simp] theorem slice_zero (H : Homotopy γ₀ γ₁) : H.slice 0 = γ₀ := by ext t; simp
@[simp] theorem slice_one (H : Homotopy γ₀ γ₁) : H.slice 1 = γ₁ := by ext t; simp

/-- Constant Lipschitz homotopy `H (s, t) = γ t` from `γ` to itself. -/
@[expose] def refl (γ : LipschitzPath a b) : Homotopy γ γ where
  toHomotopyWith := Path.Homotopy.refl γ.toPath
  isLipschitz' := by
    obtain ⟨K, hK⟩ := γ.exists_lipschitzWith
    refine ⟨K, ?_⟩; change LipschitzWith K (⇑γ ∘ Prod.snd)
    simpa only [mul_one] using hK.comp LipschitzWith.prod_snd
@[simp] theorem refl_apply (γ : LipschitzPath a b) (x : unitInterval × unitInterval) :
    Homotopy.refl γ x = γ x.2 := rfl
/-- Time-reversed Lipschitz homotopy `H (1 - s, t)` from `γ₁` to `γ₀`. -/
@[expose] def symm (H : Homotopy γ₀ γ₁) : Homotopy γ₁ γ₀ where
  toHomotopyWith := H.toPathHomotopy.symm
  isLipschitz' := by
    obtain ⟨K, hK⟩ := H.exists_lipschitzWith
    refine ⟨K, ?_⟩
    change LipschitzWith K (⇑H ∘ fun x : unitInterval × unitInterval ↦ (σ x.1, x.2))
    simpa only [mul_one] using hK.comp (Isometry.lipschitzWith (Isometry.of_dist_eq fun _ _ ↦ by
      simp [Prod.dist_eq, isometry_unitInterval_symm.dist_eq]))
@[simp] theorem symm_apply (H : Homotopy γ₀ γ₁) (x : unitInterval × unitInterval) :
    H.symm x = H (σ x.1, x.2) := rfl
/-- Vertical concatenation of `K₁`- and `K₂`-Lipschitz path homotopies is
`(2 * max K₁ K₂)`-Lipschitz. -/
theorem lipschitzWith_trans {p₀ p₁ p₂ : Path a b} {F : Path.Homotopy p₀ p₁}
    {G : Path.Homotopy p₁ p₂} {K₁ K₂ : ℝ≥0}
    (hF : LipschitzWith K₁ F) (hG : LipschitzWith K₂ G) :
    LipschitzWith (2 * max K₁ K₂) (F.trans G) :=
  lipschitzWith_glue_fst hF hG
    (fun x hx ↦ by simp only [Path.Homotopy.trans_apply, hx, dite_true, scaleLeft])
    (fun x hx ↦ by simp only [Path.Homotopy.trans_apply, not_le.mpr hx, dite_false, scaleRight])
    (fun _ ↦ by rw [F.apply_one, G.apply_zero])
/-- Vertical concatenation of two Lipschitz homotopies `H₁` and `H₂`. -/
def trans (H₁ : Homotopy γ₀ γ₁) (H₂ : Homotopy γ₁ γ₂) : Homotopy γ₀ γ₂ where
  toHomotopyWith := H₁.toPathHomotopy.trans H₂.toPathHomotopy
  isLipschitz' :=
    let ⟨K₁, h₁⟩ := H₁.exists_lipschitzWith
    let ⟨K₂, h₂⟩ := H₂.exists_lipschitzWith
    ⟨2 * max K₁ K₂, lipschitzWith_trans h₁ h₂⟩
private lemma range_trans_subset (H₁ : Homotopy γ₀ γ₁) (H₂ : Homotopy γ₁ γ₂) :
    Set.range (H₁.trans H₂) ⊆ Set.range H₁ ∪ Set.range H₂ := by
  rintro _ ⟨x, rfl⟩; change (H₁.toPathHomotopy.trans H₂.toPathHomotopy) x ∈ _
  rw [Path.Homotopy.trans_apply]; split_ifs; · exact Or.inl ⟨_, rfl⟩
  exact Or.inr ⟨_, rfl⟩
/-- Cast a `LipschitzPath.Homotopy` along path equalities `γ₀ = δ₀` and `γ₁ = δ₁`. -/
@[expose]
def cast {δ₀ δ₁ : LipschitzPath a b} (H : Homotopy γ₀ γ₁) (h₀ : γ₀ = δ₀) (h₁ : γ₁ = δ₁) :
    Homotopy δ₀ δ₁ where
  toHomotopyWith := H.toPathHomotopy.cast (congrArg LipschitzPath.toPath h₀)
    (congrArg LipschitzPath.toPath h₁)
  isLipschitz' := H.isLipschitz'
@[simp] theorem cast_apply {δ₀ δ₁ : LipschitzPath a b} (H : Homotopy γ₀ γ₁) (h₀ : γ₀ = δ₀)
    (h₁ : γ₁ = δ₁) (x : unitInterval × unitInterval) : H.cast h₀ h₁ x = H x := rfl
/-- Transport a `LipschitzPath.Homotopy` along endpoint equalities `a' = a` and `b' = b`. -/
@[expose] def pathCast {a' b' : P} (H : Homotopy γ₀ γ₁) (ha : a' = a) (hb : b' = b) :
    Homotopy (γ₀.cast ha hb) (γ₁.cast ha hb) where
  toHomotopyWith := H.toPathHomotopy
  isLipschitz' := H.isLipschitz'
@[simp] theorem pathCast_apply {a' b' : P} (H : Homotopy γ₀ γ₁) (ha : a' = a) (hb : b' = b)
    (x : unitInterval × unitInterval) : H.pathCast ha hb x = H x := rfl
/-- Path-reversed Lipschitz homotopy `H (s, 1 - t)` between `γ₀.symm` and `γ₁.symm`. -/
@[expose] def symm₂ (H : Homotopy γ₀ γ₁) : Homotopy γ₀.symm γ₁.symm where
  toHomotopyWith := H.toPathHomotopy.symm₂
  isLipschitz' := by
    obtain ⟨K, hK⟩ := H.exists_lipschitzWith
    refine ⟨K, ?_⟩
    change LipschitzWith K (⇑H ∘ fun x : unitInterval × unitInterval ↦ (x.1, σ x.2))
    simpa only [mul_one] using hK.comp (Isometry.lipschitzWith (Isometry.of_dist_eq fun _ _ ↦ by
      simp [Prod.dist_eq, isometry_unitInterval_symm.dist_eq]))
@[simp] theorem symm₂_apply (H : Homotopy γ₀ γ₁) (x : unitInterval × unitInterval) :
    H.symm₂ x = H (x.1, σ x.2) := rfl
/-- Horizontal concatenation of `K₁`- and `K₂`-Lipschitz homotopies is
`(2 * max K₁ K₂)`-Lipschitz. -/
theorem lipschitzWith_hcomp {p₀ q₀ : Path a b} {p₁ q₁ : Path b c}
    {F : Path.Homotopy p₀ q₀} {G : Path.Homotopy p₁ q₁} {K₁ K₂ : ℝ≥0}
    (hF : LipschitzWith K₁ F) (hG : LipschitzWith K₂ G) :
    LipschitzWith (2 * max K₁ K₂) (F.hcomp G) := by
  have hswap : LipschitzWith 1 (Prod.swap : unitInterval × unitInterval → _) :=
    Isometry.lipschitzWith (Isometry.of_dist_eq fun _ _ ↦ by simp [Prod.dist_eq, max_comm])
  have hF' : LipschitzWith K₁ (⇑F ∘ Prod.swap) := by simpa only [mul_one] using hF.comp hswap
  have hG' : LipschitzWith K₂ (⇑G ∘ Prod.swap) := by simpa only [mul_one] using hG.comp hswap
  have hglued := lipschitzWith_glue_fst (H := ⇑(F.hcomp G) ∘ Prod.swap) hF' hG'
    (fun ⟨s, t⟩ hs ↦ by
      have hs' : (s : ℝ) ≤ 1 / 2 := hs
      simp only [Function.comp_apply, Prod.swap_prod_mk, Path.Homotopy.hcomp_apply, hs',
        dite_true, Path.Homotopy.eval_apply, scaleLeft]; rfl)
    (fun ⟨s, t⟩ hs ↦ by
      have hs' : ¬ ((s : ℝ) ≤ 1 / 2) := not_le.mpr hs
      simp only [Function.comp_apply, Prod.swap_prod_mk, Path.Homotopy.hcomp_apply, hs',
        dite_false, Path.Homotopy.eval_apply, scaleRight]; rfl)
    (fun t ↦ by dsimp only [Function.comp_apply, Prod.swap_prod_mk]; rw [F.target, G.source])
  change LipschitzWith (2 * max K₁ K₂) ((⇑(F.hcomp G) ∘ Prod.swap) ∘ Prod.swap)
  simpa only [mul_one] using hglued.comp hswap
/-- Horizontal concatenation of Lipschitz homotopies along composable Lipschitz paths. -/
def hcomp {δ₀ δ₁ : LipschitzPath b c} (H₁ : Homotopy γ₀ γ₁) (H₂ : Homotopy δ₀ δ₁) :
    Homotopy (γ₀.trans δ₀) (γ₁.trans δ₁) where
  toHomotopyWith := H₁.toPathHomotopy.hcomp H₂.toPathHomotopy
  isLipschitz' :=
    let ⟨K₁, h₁⟩ := H₁.exists_lipschitzWith
    let ⟨K₂, h₂⟩ := H₂.exists_lipschitzWith
    ⟨2 * max K₁ K₂, lipschitzWith_hcomp h₁ h₂⟩
private lemma range_hcomp_subset {δ₀ δ₁ : LipschitzPath b c} (H₁ : Homotopy γ₀ γ₁)
    (H₂ : Homotopy δ₀ δ₁) : Set.range (H₁.hcomp H₂) ⊆ Set.range H₁ ∪ Set.range H₂ := by
  rintro _ ⟨x, rfl⟩; change (H₁.toPathHomotopy.hcomp H₂.toPathHomotopy) x ∈ _
  rw [Path.Homotopy.hcomp_apply]; split_ifs; · exact Or.inl ⟨_, rfl⟩
  exact Or.inr ⟨_, rfl⟩
/-- Pushforward of a `LipschitzPath.Homotopy` along a `K`-Lipschitz map `f : P → Q`. -/
@[expose] def map {Q : Type v} [PseudoEMetricSpace Q] (H : Homotopy γ₀ γ₁) {f : P → Q} {K : ℝ≥0}
    (hf : LipschitzWith K f) : Homotopy (γ₀.map hf) (γ₁.map hf) where
  toHomotopyWith := H.toPathHomotopy.map ⟨f, hf.continuous⟩
  isLipschitz' := let ⟨KH, hH⟩ := H.exists_lipschitzWith; ⟨K * KH, hf.comp hH⟩
@[simp] theorem map_apply {Q : Type v} [PseudoEMetricSpace Q] (H : Homotopy γ₀ γ₁) {f : P → Q}
    {K : ℝ≥0} (hf : LipschitzWith K f) (x : unitInterval × unitInterval) :
    H.map hf x = f (H x) := rfl
/-- Linear convex-combination Lipschitz homotopy in `unitInterval` between Lipschitz paths sharing
endpoints. -/
def unitIntervalHomotopy {u v : unitInterval} (α β : LipschitzPath u v) : Homotopy α β where
  toHomotopyWith :=
    { toFun := fun x ↦ Set.Icc.convexComb (α x.2) (β x.2) x.1
      continuous_toFun := Set.Icc.continuous_convexComb_prod.comp
        ((α.continuous.comp continuous_snd).prodMk
          ((β.continuous.comp continuous_snd).prodMk continuous_fst))
      map_zero_left := fun _ ↦ by simp, map_one_left := fun _ ↦ by simp
      prop' := fun _ t ht ↦ by
        rcases ht with rfl | ht; · simp
        rw [Set.mem_singleton_iff] at ht; subst ht; simp }
  isLipschitz' := by
    obtain ⟨Kα, hα⟩ := α.exists_lipschitzWith
    obtain ⟨Kβ, hβ⟩ := β.exists_lipschitzWith
    have hlipR := lipschitzWith_lineInterp (M := 1)
      ((LipschitzWith.subtype_val unitInterval).comp hα)
      ((LipschitzWith.subtype_val unitInterval).comp hβ)
      (fun t ↦ by
        simp only [Function.comp_apply, NNReal.coe_one]
        exact abs_le.mpr ⟨by linarith [(β t).2.1, (α t).2.2],
          by linarith [(β t).2.2, (α t).2.1]⟩)
    exact ⟨1 * Kα + 1 * Kβ + 1, LipschitzWith.of_dist_le_mul fun x y ↦ hlipR.dist_le_mul x y⟩
/-- Affine segment in `unitInterval` from `t₀` to `t₁` as a `LipschitzPath`. -/
def unitSegment (t₀ t₁ : unitInterval) : LipschitzPath t₀ t₁ :=
  LipschitzPath.ofLipschitzWith (Set.Icc.convexComb t₀ t₁)
    (lipschitzWith_convexComb_unitInterval t₀ t₁)
    (Set.Icc.convexComb_zero t₀ t₁) (Set.Icc.convexComb_one t₀ t₁)
private lemma map_unitSegment (γ : LipschitzPath a b) {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (t₀ t₁ : unitInterval) : (unitSegment t₀ t₁).map hγ = γ.subpath t₀ t₁ := by
  ext s; simp [unitSegment]
/-- Mapping the identity segment `[0, 1]` through `γ` recovers `γ` up to endpoint cast. -/
lemma map_unitSegment_zero_one (γ : LipschitzPath a b) {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    ((unitSegment 0 1).map hγ).cast γ.source.symm γ.target.symm = γ := by ext t; simp [unitSegment]
/-- Convex parameter interpolation makes `γ` Lipschitz-homotopic to `γ.reparam φ hφ h0 h1`. -/
def reparam (γ : LipschitzPath a b) (φ : unitInterval → unitInterval) {Kφ : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) : Homotopy γ (γ.reparam φ hφ h0 h1) :=
  let hγ := Classical.choose_spec γ.exists_lipschitzWith
  (((unitIntervalHomotopy (unitSegment 0 1)
    (LipschitzPath.ofLipschitzWith φ hφ h0 h1)).map hγ).pathCast
    γ.source.symm γ.target.symm).cast (map_unitSegment_zero_one γ hγ) (by ext t; rfl)
private lemma range_reparam_subset (γ : LipschitzPath a b) (φ : unitInterval → unitInterval)
    {Kφ : ℝ≥0} (hφ : LipschitzWith Kφ φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    Set.range (reparam γ φ hφ h0 h1) ⊆ Set.range γ := by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩
/-- Right-unit reparametrization path `(unitSegment 0 1).trans (refl 1)` in `unitInterval`. -/
def transReflPhi : LipschitzPath (0 : unitInterval) 1 :=
  (unitSegment 0 1).trans (LipschitzPath.refl 1)
/-- Right-unit identity expressing `γ.trans (refl b)` as a reparametrization by `transReflPhi`. -/
lemma trans_refl_eq_reparam (γ : LipschitzPath a b) :
    γ.trans (LipschitzPath.refl b) =
      γ.reparam transReflPhi (Classical.choose_spec transReflPhi.exists_lipschitzWith)
        transReflPhi.source transReflPhi.target := by
  ext t
  simp only [transReflPhi, LipschitzPath.trans_apply, Path.trans_apply, LipschitzPath.coe_toPath,
    LipschitzPath.toPath_refl, Path.refl_apply, LipschitzPath.reparam_apply]
  split_ifs <;> simp [unitSegment, γ.target]
/-- Right-unit Lipschitz homotopy from `γ.trans (refl b)` to `γ`. -/
def transRefl (γ : LipschitzPath a b) : Homotopy (γ.trans (LipschitzPath.refl b)) γ :=
  (reparam γ transReflPhi (Classical.choose_spec transReflPhi.exists_lipschitzWith)
    transReflPhi.source transReflPhi.target).symm.cast (trans_refl_eq_reparam γ).symm rfl
/-- Left-unit Lipschitz homotopy from `(refl a).trans γ` to `γ`. -/
def reflTrans (γ : LipschitzPath a b) : Homotopy ((LipschitzPath.refl a).trans γ) γ :=
  (transRefl γ.symm).symm₂.cast (by simp) (by simp)
private lemma range_reflTrans_subset (γ : LipschitzPath a b) :
    Set.range (reflTrans γ) ⊆ Set.range γ := by
  rintro _ ⟨x, rfl⟩
  have h : (transRefl γ.symm) (x.1, σ x.2) ∈ Set.range γ.symm := ⟨_, rfl⟩
  rwa [LipschitzPath.range_symm] at h
/-- Mapping the unit backtracking loop `(0→1) * (1→0)` through `γ` yields `γ.trans γ.symm`. -/
lemma map_u01_trans_symm (γ : LipschitzPath a b) {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    (((unitSegment 0 1).trans (unitSegment 0 1).symm).map hγ).cast γ.source.symm γ.source.symm =
      γ.trans γ.symm := by
  ext t
  simp only [LipschitzPath.cast_apply, LipschitzPath.trans_apply, LipschitzPath.map_trans,
    Path.trans_apply, LipschitzPath.coe_toPath, LipschitzPath.toPath_symm, Path.symm_apply]
  split_ifs
  · simp [unitSegment]
  · simp only [LipschitzPath.map_apply, LipschitzPath.symm_apply, unitSegment,
      LipschitzPath.ofLipschitzWith_apply, Function.comp_apply]
    apply congrArg (γ : unitInterval → P); ext; simp [unitInterval.coe_symm_eq]
/-- Right-inverse Lipschitz homotopy contracting `γ.trans γ.symm` to `refl a` within
`Set.range γ`. -/
def transSymm (γ : LipschitzPath a b) : Homotopy (γ.trans γ.symm) (LipschitzPath.refl a) :=
  let hγ := Classical.choose_spec γ.exists_lipschitzWith
  (((unitIntervalHomotopy ((unitSegment 0 1).trans (unitSegment 0 1).symm)
    (LipschitzPath.refl 0)).map hγ).pathCast γ.source.symm γ.source.symm).cast
    (map_u01_trans_symm γ hγ) (by ext t; simp [γ.source])
private lemma range_transSymm_subset (γ : LipschitzPath a b) :
    Set.range (transSymm γ) ⊆ Set.range γ := by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩
/-- Piecewise-linear reassociation parameter path in `unitInterval` from `0` to `1`. -/
def transAssocPhi : LipschitzPath (0 : unitInterval) 1 :=
  ((unitSegment 0 ⟨1 / 2, by norm_num⟩).trans
    (unitSegment ⟨1 / 2, by norm_num⟩ ⟨3 / 4, by norm_num⟩)).trans
    (unitSegment ⟨3 / 4, by norm_num⟩ 1)
/-- Associativity identity expressing `(γ.trans γ').trans γ''` via reparametrization. -/
lemma trans_assoc_eq_reparam (γ : LipschitzPath a b) (γ' : LipschitzPath b c)
    (γ'' : LipschitzPath c d) :
    (γ.trans γ').trans γ'' =
      (γ.trans (γ'.trans γ'')).reparam transAssocPhi
        (Classical.choose_spec transAssocPhi.exists_lipschitzWith)
        transAssocPhi.source transAssocPhi.target := by
  ext t
  simp only [LipschitzPath.trans_apply, Path.trans_apply, LipschitzPath.toPath_trans,
    LipschitzPath.coe_toPath, LipschitzPath.reparam_apply]
  by_cases h14 : (t : ℝ) ≤ 1 / 4
  · have ht12 : (t : ℝ) ≤ 1 / 2 := by linarith
    have h2t12 : 2 * (t : ℝ) ≤ 1 / 2 := by linarith
    have hphi : (transAssocPhi t : ℝ) = 2 * (t : ℝ) := by
      simp only [transAssocPhi, LipschitzPath.trans_apply, Path.trans_apply,
        LipschitzPath.toPath_trans, LipschitzPath.coe_toPath, ht12, dite_true, h2t12, unitSegment,
        LipschitzPath.ofLipschitzWith_apply, Set.Icc.coe_convexComb, coe_zero_I]; ring
    simp only [ht12, dite_true, h2t12, show (transAssocPhi t : ℝ) ≤ 1 / 2 by linarith]
    apply congrArg (γ : unitInterval → P); ext; simp [hphi]
  · push Not at h14
    by_cases h12 : (t : ℝ) ≤ 1 / 2
    · have h2t12 : ¬ (2 * (t : ℝ) ≤ 1 / 2) := by linarith
      have hphi : (transAssocPhi t : ℝ) = (t : ℝ) + 1 / 4 := by
        simp only [transAssocPhi, LipschitzPath.trans_apply, Path.trans_apply,
          LipschitzPath.toPath_trans, LipschitzPath.coe_toPath, h12, dite_true, h2t12, dite_false,
          unitSegment, LipschitzPath.ofLipschitzWith_apply, Set.Icc.coe_convexComb]; ring
      simp only [h12, dite_true, h2t12, dite_false,
        show ¬ ((transAssocPhi t : ℝ) ≤ 1 / 2) by linarith,
        show 2 * (transAssocPhi t : ℝ) - 1 ≤ 1 / 2 by linarith]
      apply congrArg (γ' : unitInterval → P); ext; simp only [hphi]; ring
    · have hphi : (transAssocPhi t : ℝ) = 1 / 2 * ((t : ℝ) + 1) := by
        simp only [transAssocPhi, LipschitzPath.trans_apply, Path.trans_apply,
          LipschitzPath.coe_toPath, h12, dite_false, unitSegment,
          LipschitzPath.ofLipschitzWith_apply, Set.Icc.coe_convexComb, coe_one_I]; ring
      simp only [h12, dite_false, show ¬ ((transAssocPhi t : ℝ) ≤ 1 / 2) by linarith,
        show ¬ (2 * (transAssocPhi t : ℝ) - 1 ≤ 1 / 2) by linarith]
      apply congrArg (γ'' : unitInterval → P); ext; simp only [hphi]; ring
/-- Associativity Lipschitz homotopy from `(γ.trans γ').trans γ''` to
`γ.trans (γ'.trans γ'')`. -/
def transAssoc (γ : LipschitzPath a b) (γ' : LipschitzPath b c) (γ'' : LipschitzPath c d) :
    Homotopy ((γ.trans γ').trans γ'') (γ.trans (γ'.trans γ'')) :=
  (reparam (γ.trans (γ'.trans γ'')) transAssocPhi
    (Classical.choose_spec transAssocPhi.exists_lipschitzWith)
    transAssocPhi.source transAssocPhi.target).symm.cast
    (trans_assoc_eq_reparam γ γ' γ'').symm rfl
private lemma range_transAssoc_subset (γ : LipschitzPath a b) (γ' : LipschitzPath b c)
    (γ'' : LipschitzPath c d) :
    Set.range (transAssoc γ γ' γ'') ⊆ Set.range γ ∪ Set.range γ' ∪ Set.range γ'' := by
  rintro _ ⟨x, rfl⟩
  have h := range_reparam_subset (γ.trans (γ'.trans γ'')) transAssocPhi
    (Classical.choose_spec transAssocPhi.exists_lipschitzWith)
    transAssocPhi.source transAssocPhi.target ⟨(σ x.1, x.2), rfl⟩
  rw [LipschitzPath.range_trans, LipschitzPath.range_trans] at h
  exact h.elim (Or.inl ∘ Or.inl) (·.elim (Or.inl ∘ Or.inr) Or.inr)

end PseudoEMetricSpace

section PseudoMetricSpace
variable {P : Type u} [PseudoMetricSpace P] {a b : P} {γ₀ γ₁ : LipschitzPath a b}

/-- `ℓ¹` characterization of Lipschitz homotopies on `unitInterval × unitInterval`. -/
theorem exists_lipschitzWith_iff_l1 {p₀ p₁ : Path a b} (H : Path.Homotopy p₀ p₁) :
    (∃ K : ℝ≥0, LipschitzWith K H.toFun) ↔
      ∃ L : ℝ, 0 ≤ L ∧ ∀ p q : unitInterval × unitInterval,
        dist (H p) (H q) ≤ L * (|(q.2 : ℝ) - (p.2 : ℝ)| + |(q.1 : ℝ) - (p.1 : ℝ)|) := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K, K.coe_nonneg, fun p q ↦ (hK.dist_le_mul p q).trans
      (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)⟩
    simp only [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]
    rw [abs_sub_comm (p.1 : ℝ) (q.1 : ℝ), abs_sub_comm (p.2 : ℝ) (q.2 : ℝ)]
    exact max_le (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _))
  · rintro ⟨L, hL0, hL⟩
    refine ⟨⟨2 * L, by positivity⟩, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
    have hd : |(q.2 : ℝ) - (p.2 : ℝ)| + |(q.1 : ℝ) - (p.1 : ℝ)| ≤ 2 * dist p q := by
      simp only [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]
      rw [abs_sub_comm (q.1 : ℝ) (p.1 : ℝ), abs_sub_comm (q.2 : ℝ) (p.2 : ℝ)]
      linarith [le_max_left (|(p.1 : ℝ) - (q.1 : ℝ)|) (|(p.2 : ℝ) - (q.2 : ℝ)|),
        le_max_right (|(p.1 : ℝ) - (q.1 : ℝ)|) (|(p.2 : ℝ) - (q.2 : ℝ)|)]
    refine (hL p q).trans ((mul_le_mul_of_nonneg_left hd hL0).trans_eq ?_)
    change L * (2 * dist p q) = (2 * L) * dist p q; ring

/-- Optimal `ℓ¹` Lipschitz seminorm of a `LipschitzPath.Homotopy`. -/
@[expose] def l1LipNorm (H : Homotopy γ₀ γ₁) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ ∀ p q : unitInterval × unitInterval,
    dist (H p) (H q) ≤ L * (|(q.2 : ℝ) - (p.2 : ℝ)| + |(q.1 : ℝ) - (p.1 : ℝ)|)}
lemma l1LipNorm_def (H : Homotopy γ₀ γ₁) :
    H.l1LipNorm = sInf {L : ℝ | 0 ≤ L ∧ ∀ p q : unitInterval × unitInterval,
      dist (H p) (H q) ≤ L * (|(q.2 : ℝ) - (p.2 : ℝ)| + |(q.1 : ℝ) - (p.1 : ℝ)|)} := rfl

/-- The optimal `ℓ¹` Lipschitz seminorm of a Lipschitz homotopy is nonnegative. -/
theorem l1LipNorm_nonneg (H : Homotopy γ₀ γ₁) : 0 ≤ H.l1LipNorm := Real.sInf_nonneg fun _ hL ↦ hL.1

/-- Any nonnegative `ℓ¹` Lipschitz constant bounds `H.l1LipNorm` from above. -/
theorem l1LipNorm_le_of_forall (H : Homotopy γ₀ γ₁) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ p q : unitInterval × unitInterval,
      dist (H p) (H q) ≤ L * (|(q.2 : ℝ) - (p.2 : ℝ)| + |(q.1 : ℝ) - (p.1 : ℝ)|)) :
    H.l1LipNorm ≤ L := csInf_le ⟨0, fun _ hM ↦ hM.1⟩ ⟨hL0, hL⟩

/-- Attainment of the optimal `ℓ¹` Lipschitz constant on `unitInterval × unitInterval`. -/
theorem dist_le_l1LipNorm_mul (H : Homotopy γ₀ γ₁) (p q : unitInterval × unitInterval) :
    dist (H p) (H q) ≤ H.l1LipNorm * (|(q.2 : ℝ) - (p.2 : ℝ)| + |(q.1 : ℝ) - (p.1 : ℝ)|) := by
  obtain ⟨L₀, hL₀_nonneg, hL₀⟩ := (exists_lipschitzWith_iff_l1 H.toPathHomotopy).mp H.isLipschitz'
  have hne : {L : ℝ | 0 ≤ L ∧ ∀ x y : unitInterval × unitInterval,
      dist (H x) (H y) ≤ L * (|(y.2 : ℝ) - (x.2 : ℝ)| + |(y.1 : ℝ) - (x.1 : ℝ)|)}.Nonempty :=
    ⟨L₀, hL₀_nonneg, hL₀⟩
  set d : ℝ := |(q.2 : ℝ) - (p.2 : ℝ)| + |(q.1 : ℝ) - (p.1 : ℝ)|
  rcases eq_or_lt_of_le (by positivity : 0 ≤ d) with h0 | hpos
  · have hHp : dist (H p) (H q) = 0 :=
      le_antisymm (by simpa [← h0, d] using hL₀ p q) dist_nonneg
    simp [hHp, ← h0]
  · exact (div_le_iff₀ hpos).mp (le_csInf hne fun L hL ↦ (div_le_iff₀ hpos).mpr (hL.2 p q))

/-- Every intermediate slice path `H.slice s` satisfies `(H.slice s).lipNorm ≤ H.l1LipNorm`. -/
theorem lipNorm_slice_le_l1LipNorm (H : Homotopy γ₀ γ₁) (s : unitInterval) :
    (H.slice s).lipNorm ≤ H.l1LipNorm := by
  rw [LipschitzPath.lipNorm_le_iff (H.slice s) H.l1LipNorm_nonneg]; intro t₁ t₂
  simpa only [slice_apply, sub_self, abs_zero, add_zero, Subtype.dist_eq, Real.dist_eq,
    abs_sub_comm (t₂ : ℝ) (t₁ : ℝ)] using H.dist_le_l1LipNorm_mul (s, t₁) (s, t₂)

/-- Endpoint distance bound `dist a b ≤ H.l1LipNorm`. -/
theorem dist_endpoints_le_l1LipNorm (H : Homotopy γ₀ γ₁) : dist a b ≤ H.l1LipNorm :=
  (H.slice 0).dist_endpoints_le_lipNorm.trans (H.lipNorm_slice_le_l1LipNorm 0)

end PseudoMetricSpace
end Homotopy

/-! ### Lipschitz homotopy equivalence relation -/

section Homotopic
variable {P : Type u} [PseudoEMetricSpace P] {a b c d : P}

/-- Two Lipschitz paths `γ₀, γ₁ : LipschitzPath a b` are *Lipschitz-homotopic* if there exists a
`LipschitzPath.Homotopy γ₀ γ₁`. -/
@[expose] def Homotopic (γ₀ γ₁ : LipschitzPath a b) : Prop := Nonempty (Homotopy γ₀ γ₁)
lemma homotopic_def (γ₀ γ₁ : LipschitzPath a b) : Homotopic γ₀ γ₁ = Nonempty (Homotopy γ₀ γ₁) := rfl
@[simp, grind =] theorem homotopic_iff {γ₀ γ₁ : LipschitzPath a b} :
    Homotopic γ₀ γ₁ ↔ Nonempty (Homotopy γ₀ γ₁) := Iff.rfl

namespace Homotopic
/-- Lipschitz homotopy implies ordinary topological path homotopy. -/
theorem toPathHomotopic {γ₀ γ₁ : LipschitzPath a b} (h : Homotopic γ₀ γ₁) :
    Path.Homotopic γ₀.toPath γ₁.toPath := h.map Homotopy.toPathHomotopy
/-- Reflexivity of `LipschitzPath.Homotopic`. -/
@[refl] theorem refl (γ : LipschitzPath a b) : Homotopic γ γ := ⟨Homotopy.refl γ⟩
/-- Symmetry of `LipschitzPath.Homotopic`. -/
@[symm] theorem symm {γ₀ γ₁ : LipschitzPath a b} (h : Homotopic γ₀ γ₁) : Homotopic γ₁ γ₀ :=
  h.map Homotopy.symm
/-- Transitivity of `LipschitzPath.Homotopic`. -/
@[trans] theorem trans {γ₀ γ₁ γ₂ : LipschitzPath a b} (h₁ : Homotopic γ₀ γ₁)
    (h₂ : Homotopic γ₁ γ₂) : Homotopic γ₀ γ₂ := h₁.map2 Homotopy.trans h₂
/-- `LipschitzPath.Homotopic` is an equivalence relation on `LipschitzPath a b`. -/
theorem equivalence : Equivalence (@Homotopic P _ a b) :=
  ⟨refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- Reversal preserves Lipschitz homotopy. -/
theorem symm₂ {γ₀ γ₁ : LipschitzPath a b} (h : Homotopic γ₀ γ₁) :
    Homotopic γ₀.symm γ₁.symm := h.map Homotopy.symm₂
/-- Concatenation respects Lipschitz homotopy in both arguments. -/
theorem hcomp {γ₀ γ₁ : LipschitzPath a b} {δ₀ δ₁ : LipschitzPath b c}
    (hγ : Homotopic γ₀ γ₁) (hδ : Homotopic δ₀ δ₁) :
    Homotopic (γ₀.trans δ₀) (γ₁.trans δ₁) := hγ.map2 Homotopy.hcomp hδ
/-- Pushforward along a Lipschitz map preserves Lipschitz homotopy. -/
nonrec theorem map {Q : Type v} [PseudoEMetricSpace Q] {γ₀ γ₁ : LipschitzPath a b}
    (h : Homotopic γ₀ γ₁) {f : P → Q} {K : ℝ≥0} (hf : LipschitzWith K f) :
    Homotopic (γ₀.map hf) (γ₁.map hf) := h.map fun H ↦ Homotopy.map H hf
/-- Every Lipschitz path is Lipschitz-homotopic to any Lipschitz reparametrization. -/
theorem reparam (γ : LipschitzPath a b) (φ : unitInterval → unitInterval) {Kφ : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    Homotopic γ (γ.reparam φ hφ h0 h1) := ⟨Homotopy.reparam γ φ hφ h0 h1⟩
/-- Right-unit law up to Lipschitz homotopy. -/
theorem trans_refl (γ : LipschitzPath a b) :
    Homotopic (γ.trans (LipschitzPath.refl b)) γ := ⟨Homotopy.transRefl γ⟩
/-- Left-unit law up to Lipschitz homotopy. -/
theorem refl_trans (γ : LipschitzPath a b) :
    Homotopic ((LipschitzPath.refl a).trans γ) γ := ⟨Homotopy.reflTrans γ⟩
/-- Associativity of path concatenation up to Lipschitz homotopy. -/
theorem trans_assoc (γ : LipschitzPath a b) (γ' : LipschitzPath b c) (γ'' : LipschitzPath c d) :
    Homotopic ((γ.trans γ').trans γ'') (γ.trans (γ'.trans γ'')) := ⟨Homotopy.transAssoc γ γ' γ''⟩
/-- Right-inverse law up to Lipschitz homotopy. -/
theorem trans_symm (γ : LipschitzPath a b) :
    Homotopic (γ.trans γ.symm) (LipschitzPath.refl a) := ⟨Homotopy.transSymm γ⟩
/-- Left-inverse law up to Lipschitz homotopy. -/
theorem symm_trans (γ : LipschitzPath a b) :
    Homotopic (γ.symm.trans γ) (LipschitzPath.refl b) :=
  ⟨(Homotopy.transSymm γ.symm).cast (by simp) rfl⟩
/-- Subpath concatenation law up to Lipschitz homotopy. -/
theorem subpath_trans_subpath (γ : LipschitzPath a b) (t₀ t₁ t₂ : unitInterval) :
    Homotopic ((γ.subpath t₀ t₁).trans (γ.subpath t₁ t₂)) (γ.subpath t₀ t₂) :=
  let hγ := Classical.choose_spec γ.exists_lipschitzWith
  ⟨((Homotopy.unitIntervalHomotopy
    ((Homotopy.unitSegment t₀ t₁).trans (Homotopy.unitSegment t₁ t₂))
    (Homotopy.unitSegment t₀ t₂)).map hγ).cast
    (by rw [LipschitzPath.map_trans, Homotopy.map_unitSegment, Homotopy.map_unitSegment])
    (Homotopy.map_unitSegment γ hγ t₀ t₂)⟩
end Homotopic
/-- Setoid of Lipschitz paths from `a` to `b` modulo `LipschitzPath.Homotopic`. -/
@[expose] def lipschitzHomotopicSetoid (a b : P) : Setoid (LipschitzPath a b) :=
  ⟨Homotopic, Homotopic.equivalence⟩
end Homotopic

/-! ### Thin Lipschitz loops and Lipschitz-thin equivalence -/

section ThinEquiv
variable {P : Type u} [PseudoEMetricSpace P] {a b c d : P}

/-- A Lipschitz loop `γ` is *Lipschitz-thin* if it admits a Lipschitz homotopy to `refl a` staying
within `Set.range γ`. -/
@[expose] def IsThinLoop (γ : LipschitzPath a a) : Prop :=
  ∃ H : Homotopy γ (refl a), Set.range H.toHomotopy ⊆ Set.range γ
lemma isThinLoop_def (γ : LipschitzPath a a) :
    IsThinLoop γ = ∃ H : Homotopy γ (refl a), Set.range H.toHomotopy ⊆ Set.range γ := rfl
@[grind =] theorem isThinLoop_iff {γ : LipschitzPath a a} :
    IsThinLoop γ ↔ ∃ H : Homotopy γ (refl a), Set.range H.toHomotopy ⊆ Set.range γ := Iff.rfl

/-- Every thin Lipschitz loop is Lipschitz-homotopic to `refl a`. -/
theorem IsThinLoop.homotopic_refl {γ : LipschitzPath a a} (h : IsThinLoop γ) :
    Homotopic γ (refl a) := let ⟨H, _⟩ := h; ⟨H⟩
/-- The constant loop `refl a` is Lipschitz-thin. -/
@[simp] theorem isThinLoop_refl (a : P) : IsThinLoop (refl a) :=
  ⟨Homotopy.refl (refl a), by rintro _ ⟨x, rfl⟩; exact ⟨x.2, rfl⟩⟩
/-- Reversing a thin Lipschitz loop yields a thin Lipschitz loop. -/
theorem IsThinLoop.symm {γ : LipschitzPath a a} (h : IsThinLoop γ) : IsThinLoop γ.symm := by
  obtain ⟨H, hH⟩ := h
  refine ⟨H.symm₂, ?_⟩; rw [range_symm]; rintro _ ⟨x, rfl⟩; exact hH ⟨(x.1, σ x.2), rfl⟩
/-- Pushing a thin Lipschitz loop forward along a Lipschitz map yields a thin Lipschitz loop. -/
theorem IsThinLoop.map {Q : Type v} [PseudoEMetricSpace Q] {γ : LipschitzPath a a}
    (h : IsThinLoop γ) {f : P → Q} {K : ℝ≥0} (hf : LipschitzWith K f) :
    IsThinLoop (γ.map hf) := by
  obtain ⟨H, hH⟩ := h
  refine ⟨H.map hf, ?_⟩; rintro _ ⟨x, rfl⟩; obtain ⟨t, ht⟩ := hH ⟨x, rfl⟩
  exact ⟨t, congrArg f ht⟩

/-- Reparametrizing a thin Lipschitz loop by a Lipschitz map fixing `0` and `1` preserves
`IsThinLoop`. -/
theorem IsThinLoop.reparam {γ : LipschitzPath a a} (h : IsThinLoop γ)
    (φ : unitInterval → unitInterval) {Kφ : ℝ≥0} (hφ : LipschitzWith Kφ φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) : IsThinLoop (γ.reparam φ hφ h0 h1) := by
  obtain ⟨H, hH⟩ := h
  have hsurj : Function.Surjective φ := fun u ↦ by
    let g : ℝ → ℝ := fun r ↦ (φ (Set.projIcc 0 1 zero_le_one r) : ℝ)
    have hg : Continuous g := continuous_subtype_val.comp (hφ.continuous.comp continuous_projIcc)
    have hg0 : g 0 = 0 := by
      change (φ (Set.projIcc 0 1 zero_le_one 0) : ℝ) = 0
      rw [Set.projIcc_left]; change (φ 0 : ℝ) = 0; rw [h0]; rfl
    have hg1 : g 1 = 1 := by
      change (φ (Set.projIcc 0 1 zero_le_one 1) : ℝ) = 1
      rw [Set.projIcc_right]; change (φ 1 : ℝ) = 1; rw [h1]; rfl
    obtain ⟨r, hr, hgr⟩ :=
      intermediate_value_Icc zero_le_one hg.continuousOn (by rw [hg0, hg1]; exact u.2)
    exact ⟨⟨r, hr⟩, Subtype.ext (by simpa only [g, Set.projIcc_of_mem zero_le_one hr] using hgr)⟩
  have hrange : Set.range γ ⊆ Set.range (γ.reparam φ hφ h0 h1) := by
    rintro _ ⟨t, rfl⟩; obtain ⟨s, rfl⟩ := hsurj t; exact ⟨s, rfl⟩
  refine ⟨(Homotopy.symm (Homotopy.reparam γ φ hφ h0 h1)).trans H,
    (Homotopy.range_trans_subset _ _).trans (Set.union_subset ?_ (hH.trans hrange))⟩
  rintro _ ⟨x, rfl⟩
  exact hrange (Homotopy.range_reparam_subset γ φ hφ h0 h1 ⟨(σ x.1, x.2), rfl⟩)

/-- Every back-and-forth loop `γ.trans γ.symm` is Lipschitz-thin. -/
theorem isThinLoop_trans_symm (γ : LipschitzPath a b) : IsThinLoop (γ.trans γ.symm) := by
  refine ⟨Homotopy.transSymm γ, ?_⟩
  rw [range_trans, range_symm, Set.union_self]; exact Homotopy.range_transSymm_subset γ
/-- Every reversed back-and-forth loop `γ.symm.trans γ` is Lipschitz-thin. -/
theorem isThinLoop_symm_trans (γ : LipschitzPath a b) : IsThinLoop (γ.symm.trans γ) := by
  simpa only [symm_symm] using isThinLoop_trans_symm γ.symm

private lemma mem_range_of_convex_real {x₀ : ℝ} (p : Path x₀ x₀) (s t : unitInterval) :
    (1 - (s : ℝ)) * p t + (s : ℝ) * x₀ ∈ Set.range p := by
  have hmem : (1 - (s : ℝ)) * p t + (s : ℝ) * x₀ ∈ uIcc (p.extend 0) (p.extend t) := by
    rw [Path.extend_zero, p.extend_extends', uIcc_comm]
    exact convex_uIcc (p t) x₀ left_mem_uIcc right_mem_uIcc
      (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel 1 _)
  rw [← p.extend_range]
  exact Set.image_subset_range _ _ (intermediate_value_uIcc p.continuous_extend.continuousOn hmem)

/-- Every Lipschitz loop in `ℝ` is Lipschitz-thin via affine contraction to its basepoint. -/
theorem isThinLoop_real {x₀ : ℝ} (α : LipschitzPath x₀ x₀) : IsThinLoop α := by
  obtain ⟨K, hK⟩ := α.exists_lipschitzWith
  let Hfun : unitInterval × unitInterval → ℝ :=
    fun x ↦ (1 - (x.1 : ℝ)) * α x.2 + (x.1 : ℝ) * x₀
  have hLip : LipschitzWith (K + 0 + K) Hfun :=
    lipschitzWith_lineInterp hK (LipschitzWith.const x₀) fun t ↦ by
      have h0 := hK.dist_le_mul t 0
      rw [α.source, Real.dist_eq, Subtype.dist_eq, Real.dist_eq, coe_zero_I, sub_zero,
        abs_of_nonneg t.2.1, abs_sub_comm] at h0
      exact h0.trans (mul_le_of_le_one_right K.coe_nonneg t.2.2)
  let Hrel : Path.Homotopy α.toPath (refl x₀).toPath :=
    { toFun := Hfun, continuous_toFun := hLip.continuous
      map_zero_left := fun _ ↦ by simp [Hfun], map_one_left := fun _ ↦ by simp [Hfun]
      prop' := fun _ t ht ↦ by
        change Hfun (_, t) = α t
        rcases ht with rfl | ht; · simp only [Hfun, α.source]; ring
        rw [Set.mem_singleton_iff] at ht; subst ht; simp only [Hfun, α.target]; ring }
  exact ⟨⟨Hrel, ⟨K + 0 + K, hLip⟩⟩, fun _ ⟨x, hx⟩ ↦ hx ▸ mem_range_of_convex_real α.toPath x.1 x.2⟩
/-- Every Lipschitz loop in `unitInterval` is Lipschitz-thin. -/
theorem isThinLoop_unitInterval {x₀ : unitInterval} (α : LipschitzPath x₀ x₀) : IsThinLoop α :=
  ⟨Homotopy.unitIntervalHomotopy α (refl x₀), fun _ ⟨x, hx⟩ ↦ by
    subst hx
    obtain ⟨t, ht⟩ := mem_range_of_convex_real
      (α.map (LipschitzWith.subtype_val unitInterval)).toPath x.1 x.2
    exact ⟨t, Subtype.ext ht⟩⟩

/-- Two Lipschitz paths `γ₀, γ₁ : LipschitzPath a b` are *Lipschitz-thin-equivalent* if connected
by a finite chain of Lipschitz paths with thin consecutive differences. -/
@[expose] def ThinEquiv (γ₀ γ₁ : LipschitzPath a b) : Prop :=
  ∃ (k : ℕ) (β : Fin (k + 1) → LipschitzPath a b),
    β 0 = γ₀ ∧ β (Fin.last k) = γ₁ ∧
      ∀ j : Fin k, IsThinLoop ((β j.castSucc).trans (β j.succ).symm)
lemma thinEquiv_def (γ₀ γ₁ : LipschitzPath a b) :
    ThinEquiv γ₀ γ₁ = ∃ (k : ℕ) (β : Fin (k + 1) → LipschitzPath a b),
      β 0 = γ₀ ∧ β (Fin.last k) = γ₁ ∧
        ∀ j : Fin k, IsThinLoop ((β j.castSucc).trans (β j.succ).symm) := rfl
@[grind =] theorem thinEquiv_iff {γ₀ γ₁ : LipschitzPath a b} :
    ThinEquiv γ₀ γ₁ ↔ ∃ (k : ℕ) (β : Fin (k + 1) → LipschitzPath a b),
      β 0 = γ₀ ∧ β (Fin.last k) = γ₁ ∧
        ∀ j : Fin k, IsThinLoop ((β j.castSucc).trans (β j.succ).symm) := Iff.rfl
/-- Single-step criterion: if `γ₀.trans γ₁.symm` is a thin loop, then `ThinEquiv γ₀ γ₁`. -/
theorem ThinEquiv.of_isThinLoop {γ₀ γ₁ : LipschitzPath a b}
    (h : IsThinLoop (γ₀.trans γ₁.symm)) : ThinEquiv γ₀ γ₁ :=
  ⟨1, ![γ₀, γ₁], rfl, rfl, fun j ↦ by fin_cases j; exact h⟩

namespace ThinEquiv
/-- Reflexivity of `LipschitzPath.ThinEquiv`. -/
@[refl] theorem refl (γ : LipschitzPath a b) : ThinEquiv γ γ :=
  ⟨0, fun _ ↦ γ, rfl, rfl, fun j ↦ j.elim0⟩
/-- Symmetry of `LipschitzPath.ThinEquiv`. -/
@[symm] theorem symm {γ₀ γ₁ : LipschitzPath a b} (h : ThinEquiv γ₀ γ₁) : ThinEquiv γ₁ γ₀ := by
  obtain ⟨k, β, h0, hlast, hthin⟩ := h
  refine ⟨k, fun i ↦ β (Fin.rev i), by simpa using hlast, by simpa using h0, fun j ↦ ?_⟩
  let j' : Fin k := Fin.rev j
  have hstep := (hthin j').symm
  rw [LipschitzPath.trans_symm, LipschitzPath.symm_symm] at hstep
  have hcast : j'.castSucc = Fin.rev j.succ := by ext; simp [j', Fin.val_rev, Fin.val_castSucc]
  have hsucc : j'.succ = Fin.rev j.castSucc := by
    ext; simp [j', Fin.val_rev, Fin.val_castSucc]; omega
  simpa only [hcast, hsucc] using hstep
private lemma snoc_step {γ₀ γ₁ γ₂ : LipschitzPath a b} (h₁ : ThinEquiv γ₀ γ₁)
    (h₂ : IsThinLoop (γ₁.trans γ₂.symm)) : ThinEquiv γ₀ γ₂ := by
  obtain ⟨k, β, h0, hlast, hthin⟩ := h₁
  let β' : Fin (k + 2) → LipschitzPath a b := @Fin.snoc (k + 1) (fun _ ↦ LipschitzPath a b) β γ₂
  refine ⟨k + 1, β', ?_, by simp [β'], fun j ↦ ?_⟩
  · simpa only [β', ← Fin.castSucc_zero, Fin.snoc_castSucc] using h0
  · refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [β', Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, hlast]; exact h₂
    · simp only [β', Fin.succ_castSucc, Fin.snoc_castSucc]; exact hthin i
/-- Transitivity of `LipschitzPath.ThinEquiv`. -/
@[trans] theorem trans {γ₀ γ₁ γ₂ : LipschitzPath a b} (h₁ : ThinEquiv γ₀ γ₁)
    (h₂ : ThinEquiv γ₁ γ₂) : ThinEquiv γ₀ γ₂ := by
  obtain ⟨k₂, β₂, h₂0, h₂last, h₂thin⟩ := h₂
  have hchain : ∀ (m : ℕ) (α : Fin (m + 1) → LipschitzPath a b), ThinEquiv γ₀ (α 0) →
      (∀ j : Fin m, IsThinLoop ((α j.castSucc).trans (α j.succ).symm)) →
      ThinEquiv γ₀ (α (Fin.last m)) := by
    intro m; induction m with
    | zero => intro α hstart _; exact hstart
    | succ m ih =>
      intro α hstart hα
      exact snoc_step (ih (fun i ↦ α i.castSucc) hstart (fun j ↦ hα j.castSucc)) (hα (Fin.last m))
  rw [← h₂last]; exact hchain k₂ β₂ (h₂0 ▸ h₁) h₂thin
/-- `LipschitzPath.ThinEquiv` is an equivalence relation on `LipschitzPath a b`. -/
theorem equivalence : Equivalence (@ThinEquiv P _ a b) :=
  ⟨refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- Endpoint casting preserves `LipschitzPath.ThinEquiv`. -/
theorem cast {a' b' : P} {γ₀ γ₁ : LipschitzPath a b} (h : ThinEquiv γ₀ γ₁)
    (ha : a' = a) (hb : b' = b) : ThinEquiv (γ₀.cast ha hb) (γ₁.cast ha hb) := by
  subst ha hb; exact h
/-- Every pair of Lipschitz-thin-equivalent paths is Lipschitz-homotopic. -/
theorem homotopic {γ₀ γ₁ : LipschitzPath a b} (h : ThinEquiv γ₀ γ₁) : Homotopic γ₀ γ₁ := by
  obtain ⟨k, β, h0, hlast, hthin⟩ := h
  have hstep : ∀ (m : ℕ) (α : Fin (m + 1) → LipschitzPath a b),
      (∀ j : Fin m, IsThinLoop ((α j.castSucc).trans (α j.succ).symm)) →
      Homotopic (α 0) (α (Fin.last m)) := by
    intro m; induction m with
    | zero => intro α _; exact Homotopic.refl (α 0)
    | succ m ih =>
      intro α hα
      let u := α (Fin.castSucc (Fin.last m))
      let v := α (Fin.succ (Fin.last m))
      have huv : Homotopic u v :=
        ((((Homotopic.trans_refl u).symm.trans
          (Homotopic.hcomp (Homotopic.refl u) (Homotopic.symm_trans v).symm)).trans
          (Homotopic.trans_assoc u v.symm v).symm).trans
          (Homotopic.hcomp (hα (Fin.last m)).homotopic_refl (Homotopic.refl v))).trans
          (Homotopic.refl_trans v)
      exact congrArg α (Fin.succ_last m) ▸
        (ih (fun i ↦ α i.castSucc) (fun j ↦ hα j.castSucc)).trans huv
  simpa only [h0, hlast] using hstep k β hthin
/-- Pushforward of `LipschitzPath.ThinEquiv` along any `K`-Lipschitz map. -/
theorem map {Q : Type v} [PseudoEMetricSpace Q] {γ₀ γ₁ : LipschitzPath a b}
    (h : ThinEquiv γ₀ γ₁) {f : P → Q} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ThinEquiv (γ₀.map hf) (γ₁.map hf) := by
  obtain ⟨k, β, h0, hlast, hthin⟩ := h
  refine ⟨k, fun i ↦ (β i).map hf, by dsimp only; rw [h0], by dsimp only; rw [hlast], fun j ↦ ?_⟩
  dsimp only; have hstep := (hthin j).map hf
  rwa [LipschitzPath.map_trans, ← LipschitzPath.map_symm] at hstep
end ThinEquiv

/-- Setoid of Lipschitz paths from `a` to `b` modulo `LipschitzPath.ThinEquiv`. -/
@[expose] def lipschitzThinEquivSetoid (a b : P) : Setoid (LipschitzPath a b) :=
  ⟨ThinEquiv, ThinEquiv.equivalence⟩
/-- In `ℝ`, any two Lipschitz paths sharing endpoints are Lipschitz-thin-equivalent. -/
theorem thinEquiv_real {x y : ℝ} (γ₀ γ₁ : LipschitzPath x y) : ThinEquiv γ₀ γ₁ :=
  ThinEquiv.of_isThinLoop (isThinLoop_real (γ₀.trans γ₁.symm))
/-- In `unitInterval`, any two Lipschitz paths sharing endpoints are Lipschitz-thin-equivalent. -/
theorem thinEquiv_unitInterval {x y : unitInterval} (γ₀ γ₁ : LipschitzPath x y) :
    ThinEquiv γ₀ γ₁ := ThinEquiv.of_isThinLoop (isThinLoop_unitInterval (γ₀.trans γ₁.symm))
/-- Lipschitz-thin equivalence is invariant under Lipschitz reparametrizations fixing `0` and
`1`. -/
theorem thinEquiv_reparam (γ : LipschitzPath a b) (φ : unitInterval → unitInterval) {Kφ : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    ThinEquiv γ (γ.reparam φ hφ h0 h1) := by
  let hγ := Classical.choose_spec γ.exists_lipschitzWith
  let α₀ : LipschitzPath (0 : unitInterval) 1 := ofLipschitzWith id LipschitzWith.id rfl rfl
  let α₁ : LipschitzPath (0 : unitInterval) 1 := ofLipschitzWith φ hφ h0 h1
  have hthin := ((thinEquiv_unitInterval α₀ α₁).map hγ).cast γ.source.symm γ.target.symm
  have hα₀ : (α₀.map hγ).cast γ.source.symm γ.target.symm = γ := by ext t; rfl
  have hα₁ : (α₁.map hγ).cast γ.source.symm γ.target.symm = γ.reparam φ hφ h0 h1 := by ext t; rfl
  rwa [hα₀, hα₁] at hthin

namespace ThinEquiv

private lemma range_trans5_subset {γ₀ γ₁ γ₂ γ₃ γ₄ γ₅ : LipschitzPath a b} {S : Set P}
    {G₁ : Homotopy γ₀ γ₁} {G₂ : Homotopy γ₁ γ₂} {G₃ : Homotopy γ₂ γ₃}
    {G₄ : Homotopy γ₃ γ₄} {G₅ : Homotopy γ₄ γ₅}
    (h₁ : Set.range G₁ ⊆ S) (h₂ : Set.range G₂ ⊆ S) (h₃ : Set.range G₃ ⊆ S)
    (h₄ : Set.range G₄ ⊆ S) (h₅ : Set.range G₅ ⊆ S) :
    Set.range ((((G₁.trans G₂).trans G₃).trans G₄).trans G₅) ⊆ S :=
  (Homotopy.range_trans_subset _ _).trans (Set.union_subset
    ((Homotopy.range_trans_subset _ _).trans (Set.union_subset
      ((Homotopy.range_trans_subset _ _).trans (Set.union_subset
        ((Homotopy.range_trans_subset _ _).trans (Set.union_subset h₁ h₂)) h₃)) h₄)) h₅)

private lemma range_refl_hcomp_subset {δ₀ δ₁ : LipschitzPath b c} {S : Set P}
    (η : LipschitzPath a b) (H : Homotopy δ₀ δ₁) (hη : Set.range η ⊆ S)
    (hH : Set.range H ⊆ S) : Set.range ((Homotopy.refl η).hcomp H) ⊆ S :=
  (Homotopy.range_hcomp_subset _ _).trans
    (Set.union_subset (fun _ ⟨x, hx⟩ ↦ hx ▸ hη ⟨x.2, rfl⟩) hH)

private lemma isThinLoop_whisker_left {γ₀ γ₁ : LipschitzPath b c}
    (h : IsThinLoop (γ₀.trans γ₁.symm)) (η : LipschitzPath a b) :
    IsThinLoop ((η.trans γ₀).trans (η.trans γ₁).symm) := by
  obtain ⟨H, hH⟩ := h
  let M₀ : LipschitzPath a a := (η.trans γ₀).trans (γ₁.symm.trans η.symm)
  have hM : (η.trans γ₀).trans (η.trans γ₁).symm = M₀ := by simp [M₀]
  rw [hM]
  have hrange : Set.range M₀ = Set.range η ∪ Set.range γ₀ ∪ Set.range γ₁ := by
    simp only [M₀, range_trans, range_symm]; ext x; simp only [Set.mem_union]; tauto
  have hsub_η : Set.range η ⊆ Set.range M₀ := fun _ hx ↦ hrange ▸ Or.inl (Or.inl hx)
  refine ⟨((((Homotopy.transAssoc η γ₀ (γ₁.symm.trans η.symm)).trans
    ((Homotopy.refl η).hcomp (Homotopy.symm (Homotopy.transAssoc γ₀ γ₁.symm η.symm)))).trans
    ((Homotopy.refl η).hcomp (H.hcomp (Homotopy.refl η.symm)))).trans
    ((Homotopy.refl η).hcomp (Homotopy.reflTrans η.symm))).trans (Homotopy.transSymm η),
    range_trans5_subset ?_ ?_ ?_ ?_ ((Homotopy.range_transSymm_subset η).trans hsub_η)⟩
  · refine (Homotopy.range_transAssoc_subset η γ₀ (γ₁.symm.trans η.symm)).trans ?_
    rw [range_trans, range_symm, range_symm, hrange]; grind
  · refine range_refl_hcomp_subset η _ hsub_η fun _ ⟨x, hx⟩ ↦ ?_
    subst hx
    have hmem := Homotopy.range_transAssoc_subset γ₀ γ₁.symm η.symm ⟨(σ x.1, x.2), rfl⟩
    rw [range_symm, range_symm] at hmem; rw [hrange]; exact hmem.elim (·.elim
      (Or.inl ∘ Or.inr) Or.inr) (Or.inl ∘ Or.inl)
  · refine range_refl_hcomp_subset η _ hsub_η ((Homotopy.range_hcomp_subset _ _).trans
      (Set.union_subset (hH.trans ?_) fun _ ⟨x, hx⟩ ↦ hx ▸ hsub_η ⟨σ x.2, rfl⟩))
    rw [range_trans, range_symm, hrange]; grind
  · exact range_refl_hcomp_subset η _ hsub_η
      ((Homotopy.range_reflTrans_subset η.symm).trans (by rw [range_symm]; exact hsub_η))

private lemma isThinLoop_whisker_right {γ₀ γ₁ : LipschitzPath a b}
    (h : IsThinLoop (γ₀.trans γ₁.symm)) (δ : LipschitzPath b c) :
    IsThinLoop ((γ₀.trans δ).trans (γ₁.trans δ).symm) := by
  obtain ⟨H, hH⟩ := h
  let M₀ : LipschitzPath a a := (γ₀.trans δ).trans (δ.symm.trans γ₁.symm)
  have hM : (γ₀.trans δ).trans (γ₁.trans δ).symm = M₀ := by simp [M₀]
  rw [hM]
  have hrange : Set.range M₀ = Set.range γ₀ ∪ Set.range δ ∪ Set.range γ₁ := by
    simp only [M₀, range_trans, range_symm]; ext x; simp only [Set.mem_union]; tauto
  have hsub_γ₀ : Set.range γ₀ ⊆ Set.range M₀ := fun _ hx ↦ hrange ▸ Or.inl (Or.inl hx)
  refine ⟨((((Homotopy.transAssoc γ₀ δ (δ.symm.trans γ₁.symm)).trans
    ((Homotopy.refl γ₀).hcomp (Homotopy.symm (Homotopy.transAssoc δ δ.symm γ₁.symm)))).trans
    ((Homotopy.refl γ₀).hcomp ((Homotopy.transSymm δ).hcomp (Homotopy.refl γ₁.symm)))).trans
    ((Homotopy.refl γ₀).hcomp (Homotopy.reflTrans γ₁.symm))).trans H,
    range_trans5_subset ?_ ?_ ?_ ?_ ?_⟩
  · refine (Homotopy.range_transAssoc_subset γ₀ δ (δ.symm.trans γ₁.symm)).trans ?_
    rw [range_trans, range_symm, range_symm, hrange]; grind
  · refine range_refl_hcomp_subset γ₀ _ hsub_γ₀ fun _ ⟨x, hx⟩ ↦ ?_
    subst hx
    have hmem := Homotopy.range_transAssoc_subset δ δ.symm γ₁.symm ⟨(σ x.1, x.2), rfl⟩
    rw [range_symm, range_symm] at hmem; rw [hrange]; exact hmem.elim (·.elim
      (Or.inl ∘ Or.inr) (Or.inl ∘ Or.inr)) Or.inr
  · exact range_refl_hcomp_subset γ₀ _ hsub_γ₀ ((Homotopy.range_hcomp_subset _ _).trans
      (Set.union_subset
        ((Homotopy.range_transSymm_subset δ).trans fun _ hx ↦ hrange ▸ Or.inl (Or.inr hx))
        fun _ ⟨x, hx⟩ ↦ hx ▸ hrange ▸ Or.inr ⟨σ x.2, rfl⟩))
  · exact range_refl_hcomp_subset γ₀ _ hsub_γ₀ ((Homotopy.range_reflTrans_subset γ₁.symm).trans
      (by rw [range_symm, hrange]; exact fun _ hx ↦ Or.inr hx))
  · refine hH.trans ?_; rw [range_trans, range_symm, hrange]; grind

/-- Left whiskering of `LipschitzPath.ThinEquiv` by a fixed prefix path `η`. -/
theorem whisker_left (η : LipschitzPath a b) {γ₀ γ₁ : LipschitzPath b c}
    (h : ThinEquiv γ₀ γ₁) : ThinEquiv (η.trans γ₀) (η.trans γ₁) := by
  obtain ⟨k, β, h0, hlast, hthin⟩ := h
  exact ⟨k, fun i ↦ η.trans (β i), by dsimp only; rw [h0], by dsimp only; rw [hlast],
    fun j ↦ isThinLoop_whisker_left (hthin j) η⟩
/-- Right whiskering of `LipschitzPath.ThinEquiv` by a fixed suffix path `δ`. -/
theorem whisker_right {γ₀ γ₁ : LipschitzPath a b} (h : ThinEquiv γ₀ γ₁)
    (δ : LipschitzPath b c) : ThinEquiv (γ₀.trans δ) (γ₁.trans δ) := by
  obtain ⟨k, β, h0, hlast, hthin⟩ := h
  exact ⟨k, fun i ↦ (β i).trans δ, by dsimp only; rw [h0], by dsimp only; rw [hlast],
    fun j ↦ isThinLoop_whisker_right (hthin j) δ⟩
/-- Horizontal composition compatibility of `LipschitzPath.ThinEquiv`. -/
theorem hcomp {γ₀ γ₁ : LipschitzPath a b} {δ₀ δ₁ : LipschitzPath b c}
    (hγ : ThinEquiv γ₀ γ₁) (hδ : ThinEquiv δ₀ δ₁) : ThinEquiv (γ₀.trans δ₀) (γ₁.trans δ₁) :=
  (hγ.whisker_right δ₀).trans (whisker_left γ₁ hδ)
/-- Right-unit law for `LipschitzPath.ThinEquiv`. -/
theorem trans_refl (γ : LipschitzPath a b) : ThinEquiv (γ.trans (LipschitzPath.refl b)) γ := by
  rw [Homotopy.trans_refl_eq_reparam γ]; exact (thinEquiv_reparam γ _ _ _ _).symm
/-- Right-inverse law for `LipschitzPath.ThinEquiv`. -/
theorem trans_symm (γ : LipschitzPath a b) : ThinEquiv (γ.trans γ.symm) (LipschitzPath.refl a) := by
  refine ThinEquiv.of_isThinLoop ?_
  rw [LipschitzPath.refl_symm, Homotopy.trans_refl_eq_reparam (γ.trans γ.symm)]
  exact (isThinLoop_trans_symm γ).reparam _ _ _ _
/-- Left-inverse law for `LipschitzPath.ThinEquiv`. -/
theorem symm_trans (γ : LipschitzPath a b) : ThinEquiv (γ.symm.trans γ) (LipschitzPath.refl b) := by
  simpa only [LipschitzPath.symm_symm] using trans_symm γ.symm
/-- Associativity of concatenation up to `LipschitzPath.ThinEquiv`. -/
theorem trans_assoc (γ : LipschitzPath a b) (γ' : LipschitzPath b c) (γ'' : LipschitzPath c d) :
    ThinEquiv ((γ.trans γ').trans γ'') (γ.trans (γ'.trans γ'')) := by
  rw [Homotopy.trans_assoc_eq_reparam γ γ' γ'']
  exact (thinEquiv_reparam (γ.trans (γ'.trans γ'')) _ _ _ _).symm
/-- Left-unit law for `LipschitzPath.ThinEquiv`. -/
theorem refl_trans (γ : LipschitzPath a b) : ThinEquiv ((LipschitzPath.refl a).trans γ) γ :=
  ((((trans_symm γ).symm.whisker_right γ).trans (trans_assoc γ γ.symm γ)).trans
    (whisker_left γ (symm_trans γ))).trans (trans_refl γ)
/-- Path reversal respects `LipschitzPath.ThinEquiv`. -/
theorem symm₂ {γ₀ γ₁ : LipschitzPath a b} (h : ThinEquiv γ₀ γ₁) : ThinEquiv γ₀.symm γ₁.symm :=
  ((((((trans_refl γ₀.symm).symm.trans (whisker_left γ₀.symm (trans_symm γ₁).symm)).trans
    (trans_assoc γ₀.symm γ₁ γ₁.symm).symm).trans
    ((whisker_left γ₀.symm h.symm).whisker_right γ₁.symm)).trans
    ((symm_trans γ₀).whisker_right γ₁.symm)).trans (refl_trans γ₁.symm))
/-- Subpath concatenation law up to `LipschitzPath.ThinEquiv`. -/
theorem subpath_trans_subpath (γ : LipschitzPath a b) (t₀ t₁ t₂ : unitInterval) :
    ThinEquiv ((γ.subpath t₀ t₁).trans (γ.subpath t₁ t₂)) (γ.subpath t₀ t₂) := by
  let hγ := Classical.choose_spec γ.exists_lipschitzWith
  have hthin := (thinEquiv_unitInterval
    ((Homotopy.unitSegment t₀ t₁).trans (Homotopy.unitSegment t₁ t₂))
    (Homotopy.unitSegment t₀ t₂)).map hγ
  rwa [LipschitzPath.map_trans, Homotopy.map_unitSegment, Homotopy.map_unitSegment,
    Homotopy.map_unitSegment] at hthin
end ThinEquiv
end ThinEquiv

/-! ### Continuous non-Lipschitz path witness on `ℝ` -/

/-- The square-root path `t ↦ √t` from `0` to `1` in `ℝ`. -/
@[expose] def sqrtPath : Path (0 : ℝ) 1 where
  toFun := fun t : unitInterval ↦ Real.sqrt (t : ℝ)
  continuous_toFun := Real.continuous_sqrt.comp continuous_subtype_val
  source' := by simp
  target' := by simp
lemma sqrtPath_def (t : unitInterval) : sqrtPath t = Real.sqrt (t : ℝ) := rfl
@[simp, grind =] theorem sqrtPath_apply (t : unitInterval) : sqrtPath t = Real.sqrt (t : ℝ) := rfl

/-- The continuous path `sqrtPath : Path (0 : ℝ) 1` admits no finite Lipschitz constant on
`unitInterval`. -/
theorem not_exists_lipschitzWith_sqrtPath : ¬ ∃ K : ℝ≥0, LipschitzWith K sqrtPath := by
  rintro ⟨K, hK⟩
  have hpos : 0 < (K : ℝ) + 1 := by linarith [K.coe_nonneg]
  have hsq_ge : 1 ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith [K.coe_nonneg]
  have hsq_pos : 0 < ((K : ℝ) + 1) ^ 2 := by positivity
  let r : unitInterval :=
    ⟨1 / ((K : ℝ) + 1) ^ 2, div_nonneg zero_le_one hsq_pos.le, (div_le_one hsq_pos).mpr hsq_ge⟩
  have h := hK.dist_le_mul r 0
  have hL : dist (sqrtPath r) (sqrtPath 0) = 1 / ((K : ℝ) + 1) := by
    rw [sqrtPath_apply, sqrtPath.source, Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    change Real.sqrt (1 / ((K : ℝ) + 1) ^ 2) = 1 / ((K : ℝ) + 1)
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hpos.le]
  have hR : dist r (0 : unitInterval) = 1 / ((K : ℝ) + 1) ^ 2 := by
    rw [Subtype.dist_eq, Real.dist_eq, coe_zero_I, sub_zero]
    exact abs_of_pos (one_div_pos.mpr hsq_pos)
  rw [hL, hR] at h
  have hmul := mul_le_mul_of_nonneg_left h hsq_pos.le
  have h1 : ((K : ℝ) + 1) ^ 2 * (1 / ((K : ℝ) + 1)) = (K : ℝ) + 1 := by field_simp [hpos.ne']
  have h2 : ((K : ℝ) + 1) ^ 2 * ((K : ℝ) * (1 / ((K : ℝ) + 1) ^ 2)) = (K : ℝ) := by
    field_simp [hpos.ne']
  linarith

end LipschitzPath

/-! ### The Lipschitz fundamental groupoid -/

/-- Wrapper around `P` carrying the `CategoryTheory.Groupoid` of `LipschitzPath`s modulo
`LipschitzPath.Homotopic`. -/
@[ext] structure LipschitzFundamentalGroupoid (P : Type u) where
  /-- Underlying point in `P`. -/
  as : P

namespace LipschitzFundamentalGroupoid
/-- Equivalence between `LipschitzFundamentalGroupoid P` and its underlying type `P`. -/
@[expose, simps] def equiv (P : Type u) : LipschitzFundamentalGroupoid P ≃ P :=
  { toFun := (·.as), invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

section Groupoid
variable {P : Type u} [PseudoEMetricSpace P]
/-- Groupoid structure on `LipschitzFundamentalGroupoid P` with Lipschitz homotopy classes of
Lipschitz paths as morphisms. -/
instance instGroupoid : Groupoid (LipschitzFundamentalGroupoid P) where
  Hom x y := Quotient (LipschitzPath.lipschitzHomotopicSetoid x.as y.as)
  id x := Quotient.mk (LipschitzPath.lipschitzHomotopicSetoid x.as x.as) (LipschitzPath.refl x.as)
  comp := Quotient.map₂ LipschitzPath.trans
    (fun _ _ hp _ _ hq ↦ LipschitzPath.Homotopic.hcomp hp hq)
  id_comp := by rintro _ _ ⟨γ⟩; exact Quotient.sound (LipschitzPath.Homotopic.refl_trans γ)
  comp_id := by rintro _ _ ⟨γ⟩; exact Quotient.sound (LipschitzPath.Homotopic.trans_refl γ)
  assoc := by
    rintro _ _ _ _ ⟨γ⟩ ⟨γ'⟩ ⟨γ''⟩
    exact Quotient.sound (LipschitzPath.Homotopic.trans_assoc γ γ' γ'')
  inv := Quotient.map LipschitzPath.symm (fun _ _ h ↦ LipschitzPath.Homotopic.symm₂ h)
  inv_comp := by rintro _ _ ⟨γ⟩; exact Quotient.sound (LipschitzPath.Homotopic.symm_trans γ)
  comp_inv := by rintro _ _ ⟨γ⟩; exact Quotient.sound (LipschitzPath.Homotopic.trans_symm γ)

/-- Canonical morphism in `LipschitzFundamentalGroupoid P` associated with a `LipschitzPath`. -/
@[expose] def quotMk {x y : P} (γ : LipschitzPath x y) : mk x ⟶ mk y :=
  Quotient.mk (LipschitzPath.lipschitzHomotopicSetoid x y) γ
theorem quotMk_eq_iff {x y : P} {γ₀ γ₁ : LipschitzPath x y} :
    quotMk γ₀ = quotMk γ₁ ↔ LipschitzPath.Homotopic γ₀ γ₁ := Quotient.eq
@[simp] theorem id_eq (x : P) : (𝟙 (mk x) : mk x ⟶ mk x) = quotMk (LipschitzPath.refl x) := rfl
@[simp] theorem comp_eq {x y z : P} (γ : LipschitzPath x y) (γ' : LipschitzPath y z) :
    quotMk γ ≫ quotMk γ' = quotMk (γ.trans γ') := rfl
@[simp] theorem inv_eq {x y : P} (γ : LipschitzPath x y) :
    Groupoid.inv (quotMk γ) = quotMk γ.symm := rfl
@[simp] theorem quotMk_subpath_trans {a b : P} (γ : LipschitzPath a b) (s t u : unitInterval) :
    quotMk ((γ.subpath s t).trans (γ.subpath t u)) = quotMk (γ.subpath s u) :=
  Quotient.sound (LipschitzPath.Homotopic.subpath_trans_subpath γ s t u)
/-- Composition of consecutive affine subpath classes in `LipschitzFundamentalGroupoid P` equals
the class of the outer affine subpath. -/
theorem quotient_subpath_comp {a b : P} (γ : LipschitzPath a b) (s t u : unitInterval) :
    quotMk (γ.subpath s t) ≫ quotMk (γ.subpath t u) = quotMk (γ.subpath s u) :=
  quotMk_subpath_trans γ s t u
/-- Canonical forgetful functor `LipschitzFundamentalGroupoid P ⥤ FundamentalGroupoid P`. -/
@[expose]
def toFundamentalGroupoid : LipschitzFundamentalGroupoid P ⥤ FundamentalGroupoid P where
  obj x := ⟨x.as⟩
  map := Quotient.lift (fun γ ↦ Path.Homotopic.Quotient.mk γ.toPath)
    (fun _ _ h ↦ Quotient.sound (LipschitzPath.Homotopic.toPathHomotopic h))
  map_id _ := rfl
  map_comp := by rintro _ _ _ ⟨_⟩ ⟨_⟩; rfl
@[simp] theorem toFundamentalGroupoid_obj (x : LipschitzFundamentalGroupoid P) :
    (toFundamentalGroupoid.obj x).as = x.as := rfl
@[simp] theorem toFundamentalGroupoid_map_quotMk {x y : P} (γ : LipschitzPath x y) :
    toFundamentalGroupoid.map (quotMk γ) = Path.Homotopic.Quotient.mk γ.toPath := rfl
end Groupoid

/-- Unique morphism instance between any two objects of `LipschitzFundamentalGroupoid ℝ`. -/
instance uniqueHomReal (x y : LipschitzFundamentalGroupoid ℝ) : Unique (x ⟶ y) where
  default := quotMk (LipschitzPath.lineMap x.as y.as)
  uniq := by rintro ⟨γ⟩; exact Quotient.sound (LipschitzPath.thinEquiv_real γ _).homotopic
/-- Equivalence of categories `LipschitzFundamentalGroupoid ℝ ≌ CategoryTheory.Codiscrete ℝ`. -/
def realEquivCodiscrete : LipschitzFundamentalGroupoid ℝ ≌ CategoryTheory.Codiscrete ℝ where
  functor := Codiscrete.functor fun x ↦ x.as
  inverse :=
    { obj := fun x ↦ ⟨x.as⟩, map := fun {x y} _ ↦ quotMk (LipschitzPath.lineMap x.as y.as)
      map_id := fun _ ↦ Subsingleton.elim _ _, map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  unitIso := NatIso.ofComponents (fun x ↦ Iso.refl x) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := Codiscrete.natIso
end LipschitzFundamentalGroupoid

/-! ### The Lipschitz-thin groupoid -/

/-- Wrapper around `P` carrying the `CategoryTheory.Groupoid` of `LipschitzPath`s modulo
`LipschitzPath.ThinEquiv`. -/
@[ext] structure LipschitzThinGroupoid (P : Type u) where
  /-- Underlying point in `P`. -/
  as : P

namespace LipschitzThinGroupoid
/-- Equivalence between `LipschitzThinGroupoid P` and its underlying type `P`. -/
@[expose, simps] def equiv (P : Type u) : LipschitzThinGroupoid P ≃ P :=
  { toFun := (·.as), invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

section Groupoid
variable {P : Type u} [PseudoEMetricSpace P]
/-- Groupoid structure on `LipschitzThinGroupoid P` with Lipschitz-thin equivalence classes of
Lipschitz paths as morphisms. -/
instance instGroupoid : Groupoid (LipschitzThinGroupoid P) where
  Hom x y := Quotient (LipschitzPath.lipschitzThinEquivSetoid x.as y.as)
  id x := Quotient.mk (LipschitzPath.lipschitzThinEquivSetoid x.as x.as) (LipschitzPath.refl x.as)
  comp := Quotient.map₂ LipschitzPath.trans
    (fun _ _ hp _ _ hq ↦ LipschitzPath.ThinEquiv.hcomp hp hq)
  id_comp := by rintro _ _ ⟨γ⟩; exact Quotient.sound (LipschitzPath.ThinEquiv.refl_trans γ)
  comp_id := by rintro _ _ ⟨γ⟩; exact Quotient.sound (LipschitzPath.ThinEquiv.trans_refl γ)
  assoc := by
    rintro _ _ _ _ ⟨γ⟩ ⟨γ'⟩ ⟨γ''⟩
    exact Quotient.sound (LipschitzPath.ThinEquiv.trans_assoc γ γ' γ'')
  inv := Quotient.map LipschitzPath.symm (fun _ _ h ↦ LipschitzPath.ThinEquiv.symm₂ h)
  inv_comp := by rintro _ _ ⟨γ⟩; exact Quotient.sound (LipschitzPath.ThinEquiv.symm_trans γ)
  comp_inv := by rintro _ _ ⟨γ⟩; exact Quotient.sound (LipschitzPath.ThinEquiv.trans_symm γ)

/-- Canonical morphism in `LipschitzThinGroupoid P` associated with a `LipschitzPath`. -/
@[expose] def quotMk {x y : P} (γ : LipschitzPath x y) : mk x ⟶ mk y :=
  Quotient.mk (LipschitzPath.lipschitzThinEquivSetoid x y) γ
theorem quotMk_eq_iff {x y : P} {γ₀ γ₁ : LipschitzPath x y} :
    quotMk γ₀ = quotMk γ₁ ↔ LipschitzPath.ThinEquiv γ₀ γ₁ := Quotient.eq
@[simp] theorem id_eq (x : P) : (𝟙 (mk x) : mk x ⟶ mk x) = quotMk (LipschitzPath.refl x) := rfl
@[simp] theorem comp_eq {x y z : P} (γ : LipschitzPath x y) (γ' : LipschitzPath y z) :
    quotMk γ ≫ quotMk γ' = quotMk (γ.trans γ') := rfl
@[simp] theorem inv_eq {x y : P} (γ : LipschitzPath x y) :
    Groupoid.inv (quotMk γ) = quotMk γ.symm := rfl
@[simp] theorem quotMk_subpath_trans {a b : P} (γ : LipschitzPath a b) (s t u : unitInterval) :
    quotMk ((γ.subpath s t).trans (γ.subpath t u)) = quotMk (γ.subpath s u) :=
  Quotient.sound (LipschitzPath.ThinEquiv.subpath_trans_subpath γ s t u)
/-- Composition of consecutive affine subpath classes in `LipschitzThinGroupoid P` equals the
class of the outer affine subpath. -/
theorem quotient_subpath_comp {a b : P} (γ : LipschitzPath a b) (s t u : unitInterval) :
    quotMk (γ.subpath s t) ≫ quotMk (γ.subpath t u) = quotMk (γ.subpath s u) :=
  quotMk_subpath_trans γ s t u
/-- Canonical quotient functor `LipschitzThinGroupoid P ⥤ LipschitzFundamentalGroupoid P`. -/
@[expose]
def toLipschitzFundamentalGroupoid : LipschitzThinGroupoid P ⥤ LipschitzFundamentalGroupoid P where
  obj x := ⟨x.as⟩
  map := Quotient.lift (fun γ ↦ LipschitzFundamentalGroupoid.quotMk γ)
    (fun _ _ h ↦ Quotient.sound (LipschitzPath.ThinEquiv.homotopic h))
  map_id _ := rfl
  map_comp := by rintro _ _ _ ⟨_⟩ ⟨_⟩; rfl
@[simp] theorem toLipschitzFundamentalGroupoid_obj (x : LipschitzThinGroupoid P) :
    toLipschitzFundamentalGroupoid.obj x = ⟨x.as⟩ := rfl
@[simp] theorem toLipschitzFundamentalGroupoid_map_quotMk {x y : P} (γ : LipschitzPath x y) :
    toLipschitzFundamentalGroupoid.map (quotMk γ) = LipschitzFundamentalGroupoid.quotMk γ := rfl
end Groupoid

/-- Unique morphism instance between any two objects of `LipschitzThinGroupoid ℝ`. -/
instance uniqueHomReal (x y : LipschitzThinGroupoid ℝ) : Unique (x ⟶ y) where
  default := quotMk (LipschitzPath.lineMap x.as y.as)
  uniq := by rintro ⟨γ⟩; exact Quotient.sound (LipschitzPath.thinEquiv_real γ _)
/-- Equivalence of categories `LipschitzThinGroupoid ℝ ≌ CategoryTheory.Codiscrete ℝ`. -/
def realEquivCodiscrete : LipschitzThinGroupoid ℝ ≌ CategoryTheory.Codiscrete ℝ where
  functor := Codiscrete.functor fun x ↦ x.as
  inverse :=
    { obj := fun x ↦ ⟨x.as⟩, map := fun {x y} _ ↦ quotMk (LipschitzPath.lineMap x.as y.as)
      map_id := fun _ ↦ Subsingleton.elim _ _, map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  unitIso := NatIso.ofComponents (fun x ↦ Iso.refl x) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := Codiscrete.natIso
end LipschitzThinGroupoid

end PaperLib

end
