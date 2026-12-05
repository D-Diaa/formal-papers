module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Absolute norms on $\mathbb{R}^2$

This module introduces absolute norms on $\mathbb{R}^2$, the associated two-dimensional Banach
space `WithAbsoluteNorm a`, the dual absolute norm `AbsoluteNorm.dual`, biduality, the isometric
identification of `StrongDual ℝ (WithAbsoluteNorm a)` with `WithAbsoluteNorm a.dual`, and the
concrete $\ell_p$ family ($1 \le p \le \infty$).

## Main declarations

* `PaperLib.BishopPhelpsBollobas.AbsoluteNorm`: An absolute norm $|\cdot|_a$ on
  $\mathbb{R} \times \mathbb{R}$ normalized by $|(1, 0)|_a = |(0, 1)|_a = 1$ with
  $|(s, t)|_a = |(|s|, |t|)|_a$.
* `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.mono`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.apply_fst_zero_lt`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.apply_lt_smul`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.max_le`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.le_add`:
  Coordinatewise/strict monotonicity and the bounds $\max(|s|, |t|) \le |(s, t)|_a \le |s| + |t|$.
* `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.continuous`: Continuity (via 2-Lipschitzness) of any
  absolute norm on $\mathbb{R} \times \mathbb{R}$.
* `PaperLib.BishopPhelpsBollobas.WithAbsoluteNorm`: The Banach space $(\mathbb{R}^2, |\cdot|_a)$,
  endowed with `NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`, and `FiniteDimensional ℝ`.
* `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.dual`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.dual_dual`,
  `PaperLib.BishopPhelpsBollobas.WithAbsoluteNorm.dualLinearIsometryEquiv`: The dual absolute norm
  $|\cdot|_{a^*}$, biduality $(a^*)^* = a$, and the canonical linear isometry equivalence
  $(\mathbb{R}^2, |\cdot|_{a^*}) \simeq_{\mathrm{li}} (\mathbb{R}^2, |\cdot|_a)^*$.
* `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.l1`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.l2`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.linfty`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteNorm.lp`: The $\ell_p$ family of absolute norms on
  $\mathbb{R}^2$, their dual identities, and distinctness witnesses.
-/

public section

namespace PaperLib.BishopPhelpsBollobas

section AbsoluteNormBasic

/-- An absolute norm on $\mathbb{R}^2$ is a norm $|\cdot|_a$ on $\mathbb{R} \times \mathbb{R}$
satisfying $|(1, 0)|_a = |(0, 1)|_a = 1$ and $|(s, t)|_a = |(|s|, |t|)|_a$ for all
$s, t \in \mathbb{R}$. -/
structure AbsoluteNorm where
  /-- The underlying norm function on $\mathbb{R} \times \mathbb{R}$. -/
  toFun : ℝ × ℝ → ℝ
  /-- An absolute norm is nonnegative everywhere. -/
  nonneg' (p : ℝ × ℝ) : 0 ≤ toFun p
  /-- An absolute norm vanishes only at the origin. -/
  eq_zero_iff' (p : ℝ × ℝ) : toFun p = 0 ↔ p = 0
  /-- An absolute norm is positively homogeneous with respect to real scaling. -/
  map_smul' (c : ℝ) (p : ℝ × ℝ) : toFun (c • p) = |c| * toFun p
  /-- An absolute norm satisfies the triangle inequality. -/
  add_le' (p q : ℝ × ℝ) : toFun (p + q) ≤ toFun p + toFun q
  /-- Normalization at the first standard basis vector $(1, 0)$. -/
  map_one_zero' : toFun (1, 0) = 1
  /-- Normalization at the second standard basis vector $(0, 1)$. -/
  map_zero_one' : toFun (0, 1) = 1
  /-- Absoluteness: the norm depends only on the absolute values of the coordinates. -/
  map_abs' (s t : ℝ) : toFun (|s|, |t|) = toFun (s, t)

namespace AbsoluteNorm

/-- `FunLike` instance allowing an `AbsoluteNorm` to be applied directly to pairs in
`ℝ × ℝ`. -/
instance instFunLike : FunLike AbsoluteNorm (ℝ × ℝ) ℝ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
lemma toFun_eq_coe (a : AbsoluteNorm) : a.toFun = a := rfl

/-- Two absolute norms are equal if they agree on all pairs `(s, t) : ℝ × ℝ`. -/
@[ext]
lemma ext {a b : AbsoluteNorm} (h : ∀ s t : ℝ, a (s, t) = b (s, t)) : a = b :=
  DFunLike.ext a b fun ⟨s, t⟩ ↦ h s t

/-- An absolute norm is nonnegative on every pair `p : ℝ × ℝ`. -/
lemma apply_nonneg (a : AbsoluteNorm) (p : ℝ × ℝ) : 0 ≤ a p :=
  a.nonneg' p

@[simp]
lemma map_eq_zero_iff (a : AbsoluteNorm) (p : ℝ × ℝ) : a p = 0 ↔ p = 0 :=
  a.eq_zero_iff' p

@[simp]
lemma map_zero (a : AbsoluteNorm) : a 0 = 0 :=
  (a.map_eq_zero_iff 0).mpr rfl

/-- An absolute norm is strictly positive at `p` if and only if `p ≠ 0`. -/
lemma apply_pos_iff (a : AbsoluteNorm) (p : ℝ × ℝ) : 0 < a p ↔ p ≠ 0 :=
  (a.apply_nonneg p).lt_iff_ne'.trans (not_congr (a.map_eq_zero_iff p))

/-- Homogeneity of an absolute norm: `a (c • p) = |c| * a p`. -/
lemma map_smul (a : AbsoluteNorm) (c : ℝ) (p : ℝ × ℝ) : a (c • p) = |c| * a p :=
  a.map_smul' c p

/-- Coordinatewise homogeneity of an absolute norm: `a (c * s, c * t) = |c| * a (s, t)`. -/
lemma map_smul_mk (a : AbsoluteNorm) (c s t : ℝ) : a (c * s, c * t) = |c| * a (s, t) :=
  a.map_smul' c (s, t)

/-- Triangle inequality for an absolute norm. -/
lemma map_add_le (a : AbsoluteNorm) (p q : ℝ × ℝ) : a (p + q) ≤ a p + a q :=
  a.add_le' p q

/-- Coordinatewise triangle inequality for an absolute norm. -/
lemma map_add_mk_le (a : AbsoluteNorm) (s₁ t₁ s₂ t₂ : ℝ) :
    a (s₁ + s₂, t₁ + t₂) ≤ a (s₁, t₁) + a (s₂, t₂) :=
  a.add_le' (s₁, t₁) (s₂, t₂)

/-- Normalization of an absolute norm at `(1, 0)`. -/
lemma map_one_zero (a : AbsoluteNorm) : a (1, 0) = 1 :=
  a.map_one_zero'

/-- Normalization of an absolute norm at `(0, 1)`. -/
lemma map_zero_one (a : AbsoluteNorm) : a (0, 1) = 1 :=
  a.map_zero_one'

/-- Absoluteness of `a`: `a (|s|, |t|) = a (s, t)`. -/
lemma map_abs (a : AbsoluteNorm) (s t : ℝ) : a (|s|, |t|) = a (s, t) :=
  a.map_abs' s t

@[simp]
lemma map_abs_fst (a : AbsoluteNorm) (s t : ℝ) : a (|s|, t) = a (s, t) := by
  rw [← a.map_abs |s| t, abs_abs, a.map_abs]

@[simp]
lemma map_abs_snd (a : AbsoluteNorm) (s t : ℝ) : a (s, |t|) = a (s, t) := by
  rw [← a.map_abs s |t|, abs_abs, a.map_abs]

@[simp]
lemma map_neg_fst (a : AbsoluteNorm) (s t : ℝ) : a (-s, t) = a (s, t) := by
  rw [← a.map_abs_fst (-s) t, abs_neg, a.map_abs_fst]

@[simp]
lemma map_neg_snd (a : AbsoluteNorm) (s t : ℝ) : a (s, -t) = a (s, t) := by
  rw [← a.map_abs_snd s (-t), abs_neg, a.map_abs_snd]

@[simp]
lemma map_neg (a : AbsoluteNorm) (p : ℝ × ℝ) : a (-p) = a p := by
  rcases p with ⟨s, t⟩
  change a (-s, -t) = a (s, t)
  rw [map_neg_fst, map_neg_snd]

@[simp]
lemma map_fst_zero (a : AbsoluteNorm) (s : ℝ) : a (s, 0) = |s| := by
  have h : (s, (0 : ℝ)) = s • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
  rw [h, a.map_smul, a.map_one_zero, mul_one]

@[simp]
lemma map_zero_snd (a : AbsoluteNorm) (t : ℝ) : a (0, t) = |t| := by
  have h : ((0 : ℝ), t) = t • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [h, a.map_smul, a.map_zero_one, mul_one]

private lemma convex_le_of_eq (a : AbsoluteNorm) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {p q : ℝ × ℝ} (heq : a q = a p) : a (c • p + (1 - c) • q) ≤ a p := by
  calc
    a (c • p + (1 - c) • q) ≤ a (c • p) + a ((1 - c) • q) := a.map_add_le _ _
    _ = |c| * a p + |1 - c| * a q := by rw [a.map_smul, a.map_smul]
    _ = c * a p + (1 - c) * a p := by
      rw [heq, abs_of_nonneg hc0, abs_of_nonneg (sub_nonneg.mpr hc1)]
    _ = a p := by ring

/-- An absolute norm is monotone in the absolute value of the first coordinate. -/
lemma mono_fst (a : AbsoluteNorm) {s₁ s₂ : ℝ} (t : ℝ) (hs : |s₁| ≤ |s₂|) :
    a (s₁, t) ≤ a (s₂, t) := by
  rw [← a.map_abs_fst s₁ t, ← a.map_abs_fst s₂ t]
  rcases eq_or_lt_of_le (abs_nonneg s₂) with h0 | hpos
  · have hs₁ : |s₁| = 0 := le_antisymm (hs.trans h0.symm.le) (abs_nonneg s₁)
    rw [hs₁, ← h0]
  · set c := (|s₁| / |s₂| + 1) / 2
    have hc1 : c ≤ 1 := by
      have : |s₁| / |s₂| ≤ 1 := (div_le_one hpos).mpr hs
      dsimp [c]; linarith
    have hcomb : (|s₁|, t) = c • (|s₂|, t) + (1 - c) • (-|s₂|, t) := by
      ext <;> dsimp [c]
      · field_simp; ring
      · ring
    rw [hcomb]
    exact a.convex_le_of_eq (by positivity) hc1 (a.map_neg_fst _ _)

/-- An absolute norm is monotone in the absolute value of the second coordinate. -/
lemma mono_snd (a : AbsoluteNorm) (s : ℝ) {t₁ t₂ : ℝ} (ht : |t₁| ≤ |t₂|) :
    a (s, t₁) ≤ a (s, t₂) := by
  rw [← a.map_abs_snd s t₁, ← a.map_abs_snd s t₂]
  rcases eq_or_lt_of_le (abs_nonneg t₂) with h0 | hpos
  · have ht₁ : |t₁| = 0 := le_antisymm (ht.trans h0.symm.le) (abs_nonneg t₁)
    rw [ht₁, ← h0]
  · set c := (|t₁| / |t₂| + 1) / 2
    have hc1 : c ≤ 1 := by
      have : |t₁| / |t₂| ≤ 1 := (div_le_one hpos).mpr ht
      dsimp [c]; linarith
    have hcomb : (s, |t₁|) = c • (s, |t₂|) + (1 - c) • (s, -|t₂|) := by
      ext <;> dsimp [c]
      · ring
      · field_simp; ring
    rw [hcomb]
    exact a.convex_le_of_eq (by positivity) hc1 (a.map_neg_snd _ _)

/-- Monotonicity of an absolute norm in both coordinates with respect to absolute values. -/
lemma mono (a : AbsoluteNorm) {s₁ s₂ t₁ t₂ : ℝ} (hs : |s₁| ≤ |s₂|) (ht : |t₁| ≤ |t₂|) :
    a (s₁, t₁) ≤ a (s₂, t₂) :=
  (a.mono_fst t₁ hs).trans (a.mono_snd s₂ ht)

/-- Monotonicity of an absolute norm on the nonnegative quadrant $\mathbb{R}_+^2$. -/
lemma mono_nonneg (a : AbsoluteNorm) {s₁ s₂ t₁ t₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    a (s₁, t₁) ≤ a (s₂, t₂) := by
  apply a.mono
  · rwa [abs_of_nonneg hs₁, abs_of_nonneg (hs₁.trans hs)]
  · rwa [abs_of_nonneg ht₁, abs_of_nonneg (ht₁.trans ht)]

/-- Strict monotonicity along the nonnegative first coordinate axis:
`0 ≤ s₁ < s₂ → a (s₁, 0) < a (s₂, 0)`. -/
theorem apply_fst_zero_lt (a : AbsoluteNorm) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ < s₂) :
    a (s₁, 0) < a (s₂, 0) := by
  rw [a.map_fst_zero, a.map_fst_zero, abs_of_nonneg hs₁, abs_of_pos (hs₁.trans_lt hs)]
  exact hs

/-- Strict monotonicity along the nonnegative second coordinate axis:
`0 ≤ t₁ < t₂ → a (0, t₁) < a (0, t₂)`. -/
theorem apply_zero_snd_lt (a : AbsoluteNorm) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) :
    a (0, t₁) < a (0, t₂) := by
  rw [a.map_zero_snd, a.map_zero_snd, abs_of_nonneg ht₁, abs_of_pos (ht₁.trans_lt ht)]
  exact ht

/-- Strict radial monotonicity of an absolute norm: if `p ≠ 0` and `1 < r`, then
`a p < a (r • p)`. -/
theorem apply_lt_smul (a : AbsoluteNorm) {p : ℝ × ℝ} (hp : p ≠ 0) {r : ℝ} (hr : 1 < r) :
    a p < a (r • p) := by
  rw [a.map_smul, abs_of_pos (zero_lt_one.trans hr)]
  exact lt_mul_of_one_lt_left ((a.apply_pos_iff p).mpr hp) hr

/-- Strict radial monotonicity of an absolute norm in coordinates: if `0 < s ^ 2 + t ^ 2` and
`1 < r`, then `a (s, t) < a (r * s, r * t)`. -/
theorem apply_lt_mul_of_sq_add_sq_pos (a : AbsoluteNorm) {s t r : ℝ}
    (hst : 0 < s ^ 2 + t ^ 2) (hr : 1 < r) : a (s, t) < a (r * s, r * t) := by
  have hp : (s, t) ≠ 0 := by
    intro h
    rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
    norm_num at hst
  exact a.apply_lt_smul hp hr

/-- The first coordinate is bounded in absolute value by the absolute norm: `|s| ≤ a (s, t)`. -/
lemma abs_fst_le (a : AbsoluteNorm) (s t : ℝ) : |s| ≤ a (s, t) := by
  rw [← a.map_fst_zero s]
  exact a.mono_snd s (by simp)

/-- The second coordinate is bounded in absolute value by the absolute norm: `|t| ≤ a (s, t)`. -/
lemma abs_snd_le (a : AbsoluteNorm) (s t : ℝ) : |t| ≤ a (s, t) := by
  rw [← a.map_zero_snd t]
  exact a.mono_fst t (by simp)

/-- Lower bound for any absolute norm on $\mathbb{R}^2$: $\max(|s|, |t|) \le |(s, t)|_a$. -/
theorem max_le (a : AbsoluteNorm) (s t : ℝ) : max |s| |t| ≤ a (s, t) :=
  max_le_iff.mpr ⟨a.abs_fst_le s t, a.abs_snd_le s t⟩

/-- Upper bound for any absolute norm on $\mathbb{R}^2$: $|(s, t)|_a \le |s| + |t|$. -/
theorem le_add (a : AbsoluteNorm) (s t : ℝ) : a (s, t) ≤ |s| + |t| := by
  calc
    a (s, t) = a ((s, 0) + (0, t)) := by simp
    _ ≤ a (s, 0) + a (0, t) := a.map_add_le (s, 0) (0, t)
    _ = |s| + |t| := by rw [a.map_fst_zero, a.map_zero_snd]

/-- For every `b : ℝ`, `1 ≤ a (1, b)`. -/
lemma one_le_apply_one (a : AbsoluteNorm) (b : ℝ) : 1 ≤ a (1, b) := by
  simpa using a.abs_fst_le 1 b

/-- For every `b : ℝ`, `1 ≤ a (b, 1)`. -/
lemma one_le_apply_snd_one (a : AbsoluteNorm) (b : ℝ) : 1 ≤ a (b, 1) := by
  simpa using a.abs_snd_le b 1

/-- Reverse triangle inequality for an absolute norm: `|a p - a q| ≤ a (p - q)`. -/
lemma abs_sub_le (a : AbsoluteNorm) (p q : ℝ × ℝ) : |a p - a q| ≤ a (p - q) := by
  rw [_root_.abs_sub_le_iff]
  constructor
  · have h := a.map_add_le (p - q) q
    rw [sub_add_cancel] at h
    linarith
  · have h := a.map_add_le (q - p) p
    rw [sub_add_cancel, ← neg_sub p q, a.map_neg] at h
    linarith

/-- Every absolute norm on $\mathbb{R} \times \mathbb{R}$ is $2$-Lipschitz with respect to the
product metric. -/
lemma lipschitzWith (a : AbsoluteNorm) : LipschitzWith 2 a := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Real.dist_eq, NNReal.coe_ofNat]
  calc
    |a p - a q| ≤ a (p - q) := a.abs_sub_le p q
    _ ≤ |p.1 - q.1| + |p.2 - q.2| := a.le_add (p.1 - q.1) (p.2 - q.2)
    _ = dist p.1 q.1 + dist p.2 q.2 := by rw [Real.dist_eq, Real.dist_eq]
    _ ≤ dist p q + dist p q := by
      rw [Prod.dist_eq]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = 2 * dist p q := by ring

/-- Every absolute norm on $\mathbb{R} \times \mathbb{R}$ is continuous. -/
theorem continuous (a : AbsoluteNorm) : Continuous a :=
  a.lipschitzWith.continuous

end AbsoluteNorm

end AbsoluteNormBasic


section WithAbsoluteNorm

/-- Type synonym for $\mathbb{R} \times \mathbb{R}$ equipped with the normed space structure
induced by an absolute norm `a : AbsoluteNorm`. -/
structure WithAbsoluteNorm (a : AbsoluteNorm) where
  /-- Constructs an element of `WithAbsoluteNorm a` from a pair in `ℝ × ℝ`. -/
  ofProd ::
  /-- Extracts the underlying pair in `ℝ × ℝ` from `WithAbsoluteNorm a`. -/
  ofNorm : ℝ × ℝ

namespace WithAbsoluteNorm

variable {a : AbsoluteNorm}

/-- Embeds a pair `x : ℝ × ℝ` into `WithAbsoluteNorm a` with explicit norm parameter `a`. -/
@[expose] def toNorm (a : AbsoluteNorm) (x : ℝ × ℝ) : WithAbsoluteNorm a :=
  ofProd x

/-- Definitional equality relating `toNorm` and `ofProd`. -/
lemma toNorm_def (a : AbsoluteNorm) (x : ℝ × ℝ) : toNorm a x = ofProd x := rfl

/-- The first coordinate of an element of `WithAbsoluteNorm a`. -/
@[expose] def fst (p : WithAbsoluteNorm a) : ℝ := p.ofNorm.1

/-- The second coordinate of an element of `WithAbsoluteNorm a`. -/
@[expose] def snd (p : WithAbsoluteNorm a) : ℝ := p.ofNorm.2

/-- Extensionality for `WithAbsoluteNorm a` in terms of `fst` and `snd`. -/
@[ext]
lemma ext {p q : WithAbsoluteNorm a} (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) : p = q := by
  rcases p with ⟨⟨p₁, p₂⟩⟩
  rcases q with ⟨⟨q₁, q₂⟩⟩
  change p₁ = q₁ at h₁
  change p₂ = q₂ at h₂
  subst h₁ h₂
  rfl

@[simp] lemma ofNorm_ofProd (x : ℝ × ℝ) : (ofProd (a := a) x).ofNorm = x := rfl

@[simp] lemma ofProd_ofNorm (p : WithAbsoluteNorm a) : ofProd p.ofNorm = p := rfl

@[simp] lemma ofNorm_toNorm (a : AbsoluteNorm) (x : ℝ × ℝ) : (toNorm a x).ofNorm = x := rfl

@[simp] lemma toNorm_ofNorm (p : WithAbsoluteNorm a) : toNorm a p.ofNorm = p := rfl

@[simp] lemma ofProd_fst (s t : ℝ) : (ofProd (a := a) (s, t)).fst = s := rfl

@[simp] lemma ofProd_snd (s t : ℝ) : (ofProd (a := a) (s, t)).snd = t := rfl

@[simp] lemma toNorm_fst (a : AbsoluteNorm) (s t : ℝ) : (toNorm a (s, t)).fst = s := rfl

@[simp] lemma toNorm_snd (a : AbsoluteNorm) (s t : ℝ) : (toNorm a (s, t)).snd = t := rfl

@[simp] lemma mk_fst_snd (p : WithAbsoluteNorm a) : (p.fst, p.snd) = p.ofNorm := rfl

variable (a) in
/-- Equivalence between `WithAbsoluteNorm a` and `ℝ × ℝ`. -/
@[expose, simps]
def equivProd : WithAbsoluteNorm a ≃ ℝ × ℝ where
  toFun := ofNorm
  invFun := ofProd
  left_inv _ := rfl
  right_inv _ := rfl

/-- `AddCommGroup` instance on `WithAbsoluteNorm a` transported from `ℝ × ℝ`. -/
instance instAddCommGroup : AddCommGroup (WithAbsoluteNorm a) :=
  (equivProd a).addCommGroup

/-- `SMul ℝ` instance on `WithAbsoluteNorm a` transported from `ℝ × ℝ`. -/
instance instSMul : SMul ℝ (WithAbsoluteNorm a) :=
  (equivProd a).smul ℝ

/-- `Nontrivial` instance on `WithAbsoluteNorm a`. -/
instance instNontrivial : Nontrivial (WithAbsoluteNorm a) :=
  (equivProd a).nontrivial

/-- `Norm` instance on `WithAbsoluteNorm a` given by `a`. -/
instance instNorm : Norm (WithAbsoluteNorm a) where
  norm p := a p.ofNorm

@[simp] lemma ofNorm_zero : (0 : WithAbsoluteNorm a).ofNorm = 0 := rfl

@[simp] lemma ofProd_zero : ofProd (a := a) 0 = 0 := rfl

@[simp] lemma toNorm_zero (a : AbsoluteNorm) : toNorm a 0 = 0 := rfl

@[simp] lemma ofNorm_add (p q : WithAbsoluteNorm a) : (p + q).ofNorm = p.ofNorm + q.ofNorm := rfl

@[simp] lemma ofProd_add (x y : ℝ × ℝ) : ofProd (a := a) (x + y) = ofProd x + ofProd y := rfl

@[simp] lemma toNorm_add (a : AbsoluteNorm) (x y : ℝ × ℝ) :
    toNorm a (x + y) = toNorm a x + toNorm a y := rfl

@[simp] lemma ofNorm_neg (p : WithAbsoluteNorm a) : (-p).ofNorm = -p.ofNorm := rfl

@[simp] lemma ofProd_neg (x : ℝ × ℝ) : ofProd (a := a) (-x) = -ofProd x := rfl

@[simp] lemma toNorm_neg (a : AbsoluteNorm) (x : ℝ × ℝ) : toNorm a (-x) = -toNorm a x := rfl

@[simp] lemma ofNorm_sub (p q : WithAbsoluteNorm a) : (p - q).ofNorm = p.ofNorm - q.ofNorm := rfl

@[simp] lemma ofProd_sub (x y : ℝ × ℝ) : ofProd (a := a) (x - y) = ofProd x - ofProd y := rfl

@[simp] lemma toNorm_sub (a : AbsoluteNorm) (x y : ℝ × ℝ) :
    toNorm a (x - y) = toNorm a x - toNorm a y := rfl

@[simp] lemma ofNorm_smul (c : ℝ) (p : WithAbsoluteNorm a) : (c • p).ofNorm = c • p.ofNorm := rfl

@[simp] lemma ofProd_smul (c : ℝ) (x : ℝ × ℝ) : ofProd (a := a) (c • x) = c • ofProd x := rfl

@[simp] lemma toNorm_smul (a : AbsoluteNorm) (c : ℝ) (x : ℝ × ℝ) :
    toNorm a (c • x) = c • toNorm a x := rfl

/-- `Module ℝ` instance on `WithAbsoluteNorm a` transported from `ℝ × ℝ`. -/
instance instModule : Module ℝ (WithAbsoluteNorm a) :=
  ({ toEquiv := equivProd a, map_add' := fun _ _ ↦ rfl } : WithAbsoluteNorm a ≃+ ℝ × ℝ).module ℝ

variable (a) in
/-- Linear equivalence between `WithAbsoluteNorm a` and `ℝ × ℝ`. -/
@[expose, simps! apply symm_apply]
def linearEquivProd : WithAbsoluteNorm a ≃ₗ[ℝ] ℝ × ℝ where
  toFun := ofNorm
  invFun := ofProd
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma zero_fst : (0 : WithAbsoluteNorm a).fst = 0 := rfl

@[simp] lemma zero_snd : (0 : WithAbsoluteNorm a).snd = 0 := rfl

@[simp] lemma add_fst (p q : WithAbsoluteNorm a) : (p + q).fst = p.fst + q.fst := rfl

@[simp] lemma add_snd (p q : WithAbsoluteNorm a) : (p + q).snd = p.snd + q.snd := rfl

@[simp] lemma neg_fst (p : WithAbsoluteNorm a) : (-p).fst = -p.fst := rfl

@[simp] lemma neg_snd (p : WithAbsoluteNorm a) : (-p).snd = -p.snd := rfl

@[simp] lemma sub_fst (p q : WithAbsoluteNorm a) : (p - q).fst = p.fst - q.fst := rfl

@[simp] lemma sub_snd (p q : WithAbsoluteNorm a) : (p - q).snd = p.snd - q.snd := rfl

@[simp] lemma smul_fst (c : ℝ) (p : WithAbsoluteNorm a) : (c • p).fst = c * p.fst := rfl

@[simp] lemma smul_snd (c : ℝ) (p : WithAbsoluteNorm a) : (c • p).snd = c * p.snd := rfl

/-- The norm of `p : WithAbsoluteNorm a` is `a p.ofNorm`. -/
lemma norm_def (p : WithAbsoluteNorm a) : ‖p‖ = a p.ofNorm := rfl

/-- The norm of `p : WithAbsoluteNorm a` in terms of its coordinates `p.fst` and `p.snd`. -/
lemma norm_eq (p : WithAbsoluteNorm a) : ‖p‖ = a (p.fst, p.snd) := rfl

@[simp] lemma norm_ofProd (x : ℝ × ℝ) : ‖ofProd (a := a) x‖ = a x := rfl

@[simp] lemma norm_toNorm (a : AbsoluteNorm) (x : ℝ × ℝ) : ‖toNorm a x‖ = a x := rfl

/-- `NormedSpace.Core` witness for `WithAbsoluteNorm a` over `ℝ`. -/
lemma normedSpaceCore (a : AbsoluteNorm) : NormedSpace.Core ℝ (WithAbsoluteNorm a) where
  norm_nonneg p := a.apply_nonneg p.ofNorm
  norm_eq_zero_iff p := by
    rw [norm_def, a.map_eq_zero_iff]
    exact ⟨fun h ↦ by cases p; congr, fun h ↦ by subst h; rfl⟩
  norm_smul c p := by
    rw [norm_def, norm_def, ofNorm_smul, Real.norm_eq_abs, a.map_smul]
  norm_triangle p q := a.map_add_le p.ofNorm q.ofNorm

/-- `NormedAddCommGroup` instance on `WithAbsoluteNorm a` induced by `a`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WithAbsoluteNorm a) :=
  NormedAddCommGroup.ofCore (normedSpaceCore a)

/-- `NormedSpace ℝ` instance on `WithAbsoluteNorm a` induced by `a`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (WithAbsoluteNorm a) :=
  NormedSpace.ofCore (normedSpaceCore a)

/-- `FiniteDimensional ℝ` instance on `WithAbsoluteNorm a`. -/
instance instFiniteDimensional : FiniteDimensional ℝ (WithAbsoluteNorm a) :=
  Module.Finite.equiv (linearEquivProd a).symm

/-- `CompleteSpace` instance on `WithAbsoluteNorm a`. -/
instance instCompleteSpace : CompleteSpace (WithAbsoluteNorm a) :=
  FiniteDimensional.completeSpace ℝ (WithAbsoluteNorm a)

/-- Every element of `WithAbsoluteNorm a` decomposes along `(1, 0)` and `(0, 1)`. -/
lemma eq_fst_smul_add_snd_smul (p : WithAbsoluteNorm a) :
    p = p.fst • toNorm a (1, 0) + p.snd • toNorm a (0, 1) := by
  ext <;> simp

/-- Two continuous linear maps from `WithAbsoluteNorm a` agree if they agree on `(1, 0)` and
`(0, 1)`. -/
lemma continuousLinearMap_ext {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : WithAbsoluteNorm a →L[ℝ] E}
    (h₁ : f (toNorm a (1, 0)) = g (toNorm a (1, 0)))
    (h₂ : f (toNorm a (0, 1)) = g (toNorm a (0, 1))) : f = g := by
  ext p
  rw [eq_fst_smul_add_snd_smul p, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h₁, h₂]

private lemma abs_pair_le (a : AbsoluteNorm) (q : ℝ × ℝ) (p : WithAbsoluteNorm a) :
    |q.1 * p.fst + q.2 * p.snd| ≤ (|q.1| + |q.2|) * ‖p‖ := by
  rw [norm_eq]
  calc
    |q.1 * p.fst + q.2 * p.snd| ≤ |q.1 * p.fst| + |q.2 * p.snd| := abs_add_le _ _
    _ = |q.1| * |p.fst| + |q.2| * |p.snd| := by rw [abs_mul, abs_mul]
    _ ≤ |q.1| * a (p.fst, p.snd) + |q.2| * a (p.fst, p.snd) := by
      gcongr
      · exact a.abs_fst_le p.fst p.snd
      · exact a.abs_snd_le p.fst p.snd
    _ = (|q.1| + |q.2|) * a (p.fst, p.snd) := by ring

/-- The continuous linear functional on `WithAbsoluteNorm a` given by
`(s, t) ↦ q.1 * s + q.2 * t`. -/
@[expose] noncomputable def toDualCLM (a : AbsoluteNorm) (q : ℝ × ℝ) :
    StrongDual ℝ (WithAbsoluteNorm a) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ q.1 * p.fst + q.2 * p.snd
      map_add' := fun _ _ ↦ by simp only [add_fst, add_snd]; ring
      map_smul' := fun _ _ ↦ by
        simp only [smul_fst, smul_snd, RingHom.id_apply, smul_eq_mul]; ring }
    (|q.1| + |q.2|) (fun p ↦ by exact abs_pair_le a q p)

@[simp]
lemma toDualCLM_apply (a : AbsoluteNorm) (q : ℝ × ℝ) (p : WithAbsoluteNorm a) :
    toDualCLM a q p = q.1 * p.fst + q.2 * p.snd := rfl

@[simp]
lemma toDualCLM_zero (a : AbsoluteNorm) : toDualCLM a 0 = 0 := by
  ext p
  simp

@[simp]
lemma toDualCLM_add (a : AbsoluteNorm) (q₁ q₂ : ℝ × ℝ) :
    toDualCLM a (q₁ + q₂) = toDualCLM a q₁ + toDualCLM a q₂ := by
  ext p
  simp only [toDualCLM_apply, Prod.fst_add, Prod.snd_add, FunLike.coe_add, Pi.add_apply]
  ring

@[simp]
lemma toDualCLM_smul (a : AbsoluteNorm) (c : ℝ) (q : ℝ × ℝ) :
    toDualCLM a (c • q) = c • toDualCLM a q := by
  ext p
  simp only [toDualCLM_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, FunLike.coe_smul,
    Pi.smul_apply]
  ring

/-- The coordinate pairing `toDualCLM a` is injective. -/
lemma toDualCLM_injective (a : AbsoluteNorm) : Function.Injective (toDualCLM a) := by
  intro q₁ q₂ h
  have h₁ := ContinuousLinearMap.ext_iff.mp h (toNorm a (1, 0))
  have h₂ := ContinuousLinearMap.ext_iff.mp h (toNorm a (0, 1))
  simp only [toDualCLM_apply, toNorm_fst, toNorm_snd, mul_one, mul_zero, add_zero, zero_add]
    at h₁ h₂
  exact Prod.ext h₁ h₂

/-- Every continuous linear functional on `WithAbsoluteNorm a` is represented by `toDualCLM a`. -/
lemma eq_toDualCLM (a : AbsoluteNorm) (f : StrongDual ℝ (WithAbsoluteNorm a)) :
    f = toDualCLM a (f (toNorm a (1, 0)), f (toNorm a (0, 1))) := by
  apply continuousLinearMap_ext <;> simp

end WithAbsoluteNorm

end WithAbsoluteNorm


section DualNorm

namespace AbsoluteNorm

open WithAbsoluteNorm

private lemma norm_toDualCLM_one_zero (a : AbsoluteNorm) : ‖toDualCLM a (1, 0)‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
    rw [norm_eq]
    simpa using a.abs_fst_le p.fst p.snd
  · simpa using (toDualCLM a (1, 0)).le_opNorm (toNorm a (1, 0))

private lemma norm_toDualCLM_zero_one (a : AbsoluteNorm) : ‖toDualCLM a (0, 1)‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
    rw [norm_eq]
    simpa using a.abs_snd_le p.fst p.snd
  · simpa using (toDualCLM a (0, 1)).le_opNorm (toNorm a (0, 1))

private lemma norm_toDualCLM_abs (a : AbsoluteNorm) (u v : ℝ) :
    ‖toDualCLM a (|u|, |v|)‖ = ‖toDualCLM a (u, v)‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p ↦ ?_
    let s' := if 0 ≤ u then |p.fst| else -|p.fst|
    let t' := if 0 ≤ v then |p.snd| else -|p.snd|
    have hs' : u * s' = |u| * |p.fst| := by
      dsimp [s']
      split_ifs with hu
      · rw [abs_of_nonneg hu]
      · rw [abs_of_neg (not_le.mp hu), mul_neg, neg_mul]
    have ht' : v * t' = |v| * |p.snd| := by
      dsimp [t']
      split_ifs with hv
      · rw [abs_of_nonneg hv]
      · rw [abs_of_neg (not_le.mp hv), mul_neg, neg_mul]
    have hnorm : ‖toNorm a (s', t')‖ = ‖p‖ := by
      change a (s', t') = a (p.fst, p.snd)
      rw [← a.map_abs s' t']
      have habs₁ : |s'| = |p.fst| := by dsimp [s']; split_ifs <;> simp
      have habs₂ : |t'| = |p.snd| := by dsimp [t']; split_ifs <;> simp
      rw [habs₁, habs₂, a.map_abs]
    have hval : |(|u| * p.fst + |v| * p.snd)| ≤ |toDualCLM a (u, v) (toNorm a (s', t'))| := by
      simp only [toDualCLM_apply, toNorm_fst, toNorm_snd, hs', ht']
      have hnn : 0 ≤ |u| * |p.fst| + |v| * |p.snd| := by positivity
      rw [abs_of_nonneg hnn]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_abs, abs_abs])
    exact hval.trans (by rw [← hnorm]; exact (toDualCLM a (u, v)).le_opNorm _)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p ↦ ?_
    let p_abs := toNorm a (|p.fst|, |p.snd|)
    have hval : |u * p.fst + v * p.snd| ≤ |toDualCLM a (|u|, |v|) p_abs| := by
      simp only [p_abs, toDualCLM_apply, toNorm_fst, toNorm_snd]
      have hnn : 0 ≤ |u| * |p.fst| + |v| * |p.snd| := by positivity
      rw [abs_of_nonneg hnn]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    have hnorm : ‖p_abs‖ = ‖p‖ := a.map_abs p.fst p.snd
    exact hval.trans (by rw [← hnorm]; exact (toDualCLM a (|u|, |v|)).le_opNorm _)

/-- The dual absolute norm $|\cdot|_{a^*}$ on $\mathbb{R} \times \mathbb{R}$ associated to an
absolute norm $|\cdot|_a$, defined as the operator norm of the linear functional
$(s, t) \mapsto u s + v t$ on `WithAbsoluteNorm a`. -/
@[expose] noncomputable def dual (a : AbsoluteNorm) : AbsoluteNorm where
  toFun q := ‖toDualCLM a q‖
  nonneg' _ := norm_nonneg _
  eq_zero_iff' q := by
    rw [norm_eq_zero]
    exact ⟨fun h ↦ toDualCLM_injective a (h.trans (toDualCLM_zero a).symm),
      fun h ↦ by rw [h, toDualCLM_zero]⟩
  map_smul' c q := by
    rw [toDualCLM_smul, norm_smul, Real.norm_eq_abs]
  add_le' q₁ q₂ := by
    rw [toDualCLM_add]
    exact norm_add_le _ _
  map_one_zero' := by exact norm_toDualCLM_one_zero a
  map_zero_one' := by exact norm_toDualCLM_zero_one a
  map_abs' u v := by exact norm_toDualCLM_abs a u v

/-- Evaluation of `a.dual` at a pair `q : ℝ × ℝ`. -/
lemma dual_def (a : AbsoluteNorm) (q : ℝ × ℝ) : a.dual q = ‖toDualCLM a q‖ := rfl

/-- Evaluation of `a.dual` at `(u, v)`. -/
lemma dual_apply (a : AbsoluteNorm) (u v : ℝ) : a.dual (u, v) = ‖toDualCLM a (u, v)‖ := rfl

/-- Hölder inequality for an absolute norm and its dual:
$|s u + t v| \le |(s, t)|_a |(u, v)|_{a^*}$. -/
lemma abs_inner_le_mul_dual (a : AbsoluteNorm) (s t u v : ℝ) :
    |s * u + t * v| ≤ a (s, t) * a.dual (u, v) := by
  have h := (toDualCLM a (u, v)).le_opNorm (toNorm a (s, t))
  rw [← dual_apply a u v] at h
  simpa [mul_comm] using h

/-- Absolute Hölder inequality for an absolute norm and its dual:
$|s| |u| + |t| |v| \le |(s, t)|_a |(u, v)|_{a^*}$. -/
lemma abs_mul_add_abs_mul_le_mul_dual (a : AbsoluteNorm) (s t u v : ℝ) :
    |s| * |u| + |t| * |v| ≤ a (s, t) * a.dual (u, v) := by
  have h := a.abs_inner_le_mul_dual |s| |t| |u| |v|
  rwa [abs_of_nonneg (by positivity), a.map_abs, a.dual.map_abs] at h

/-- Nonnegative Hölder inequality for an absolute norm and its dual: for $s, t, u, v \ge 0$,
$s u + t v \le |(s, t)|_a |(u, v)|_{a^*}$. -/
lemma mul_add_mul_le_mul_dual (a : AbsoluteNorm) {s t u v : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    s * u + t * v ≤ a (s, t) * a.dual (u, v) := by
  have h := a.abs_mul_add_abs_mul_le_mul_dual s t u v
  rwa [abs_of_nonneg hs, abs_of_nonneg ht, abs_of_nonneg hu, abs_of_nonneg hv] at h

/-- Upper bound characterization of the dual absolute norm: for $0 \le C$,
$|(u, v)|_{a^*} \le C$ if and only if $|s u + t v| \le C |(s, t)|_a$ for all
$s, t \in \mathbb{R}$. -/
lemma dual_le_iff (a : AbsoluteNorm) (u v : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    a.dual (u, v) ≤ C ↔ ∀ s t : ℝ, |s * u + t * v| ≤ C * a (s, t) := by
  rw [dual_apply, ContinuousLinearMap.opNorm_le_iff hC]
  refine ⟨fun h s t ↦ ?_, fun h p ↦ ?_⟩
  · simpa [mul_comm] using h (toNorm a (s, t))
  · rw [norm_eq]
    simpa [mul_comm] using h p.fst p.snd

/-- Pairing a vector in the unit ball of `a` with `(u, v)` bounds `a.dual (u, v)` from below:
if `a (s, t) ≤ 1`, then `|s * u + t * v| ≤ a.dual (u, v)`. -/
lemma le_dual_of_le_one (a : AbsoluteNorm) {s t : ℝ} (h : a (s, t) ≤ 1) (u v : ℝ) :
    |s * u + t * v| ≤ a.dual (u, v) := by
  calc
    |s * u + t * v| ≤ a (s, t) * a.dual (u, v) := a.abs_inner_le_mul_dual s t u v
    _ ≤ 1 * a.dual (u, v) := by gcongr; exact a.dual.apply_nonneg (u, v)
    _ = a.dual (u, v) := one_mul _

/-- Hahn–Banach dual attainment on $\mathbb{R}^2$: for every $(s, t) \in \mathbb{R}^2$, there exists
a unit dual vector $(u, v)$ with $|(u, v)|_{a^*} = 1$ and $s u + t v = |(s, t)|_a$. -/
theorem exists_dual_eq_one_and_inner_eq (a : AbsoluteNorm) (s t : ℝ) :
    ∃ u v : ℝ, a.dual (u, v) = 1 ∧ s * u + t * v = a (s, t) := by
  obtain ⟨f, hf_norm, hf_eq⟩ := exists_dual_vector' ℝ (toNorm a (s, t))
  refine ⟨f (toNorm a (1, 0)), f (toNorm a (0, 1)), ?_, ?_⟩
  · rw [dual_apply, ← eq_toDualCLM a f, hf_norm]
  · have h1 : f (toNorm a (s, t)) = a (s, t) := by simpa using hf_eq
    rw [← h1, eq_toDualCLM a f]
    simp [mul_comm]

/-- Biduality of absolute norms: $(a^*)^* = a$. -/
@[simp]
theorem dual_dual (a : AbsoluteNorm) : a.dual.dual = a := by
  ext s t
  apply le_antisymm
  · rw [dual_le_iff a.dual s t (a.apply_nonneg (s, t))]
    intro u v
    simpa [mul_comm] using a.abs_inner_le_mul_dual s t u v
  · obtain ⟨u, v, huv, hval⟩ := a.exists_dual_eq_one_and_inner_eq s t
    have hle := a.dual.le_dual_of_le_one huv.le s t
    rw [mul_comm u s, mul_comm v t, hval, abs_of_nonneg (a.apply_nonneg (s, t))] at hle
    exact hle

end AbsoluteNorm

namespace WithAbsoluteNorm

/-- The canonical linear isometry equivalence from `WithAbsoluteNorm a.dual` to the topological
dual `StrongDual ℝ (WithAbsoluteNorm a)` given by `(u, v) ↦ ((s, t) ↦ u * s + v * t)`. -/
@[expose] noncomputable def dualLinearIsometryEquiv (a : AbsoluteNorm) :
    WithAbsoluteNorm a.dual ≃ₗᵢ[ℝ] StrongDual ℝ (WithAbsoluteNorm a) where
  toFun q := toDualCLM a q.ofNorm
  map_add' q₁ q₂ := toDualCLM_add a q₁.ofNorm q₂.ofNorm
  map_smul' c q := toDualCLM_smul a c q.ofNorm
  invFun f := toNorm a.dual (f (toNorm a (1, 0)), f (toNorm a (0, 1)))
  left_inv q := by ext <;> simp
  right_inv f := (eq_toDualCLM a f).symm
  norm_map' _ := rfl

@[simp]
lemma dualLinearIsometryEquiv_apply (a : AbsoluteNorm) (q : WithAbsoluteNorm a.dual)
    (p : WithAbsoluteNorm a) :
    dualLinearIsometryEquiv a q p = q.fst * p.fst + q.snd * p.snd := rfl

@[simp]
lemma dualLinearIsometryEquiv_symm_apply (a : AbsoluteNorm)
    (f : StrongDual ℝ (WithAbsoluteNorm a)) :
    (dualLinearIsometryEquiv a).symm f =
      toNorm a.dual (f (toNorm a (1, 0)), f (toNorm a (0, 1))) := rfl

end WithAbsoluteNorm

end DualNorm


section Examples

namespace AbsoluteNorm

/-- The $\ell_1$ absolute norm on $\mathbb{R}^2$, given by $|(s, t)|_1 = |s| + |t|$. -/
@[expose] noncomputable def l1 : AbsoluteNorm where
  toFun p := |p.1| + |p.2|
  nonneg' _ := by positivity
  eq_zero_iff' p := by
    rcases p with ⟨s, t⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hs : |s| = 0 := by linarith [abs_nonneg s, abs_nonneg t]
      have ht : |t| = 0 := by linarith [abs_nonneg s, abs_nonneg t]
      exact Prod.ext (abs_eq_zero.mp hs) (abs_eq_zero.mp ht)
    · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
      simp
  map_smul' c p := by
    rcases p with ⟨s, t⟩
    change |c * s| + |c * t| = |c| * (|s| + |t|)
    rw [abs_mul, abs_mul, mul_add]
  add_le' p q := by
    rcases p with ⟨s₁, t₁⟩
    rcases q with ⟨s₂, t₂⟩
    change |s₁ + s₂| + |t₁ + t₂| ≤ (|s₁| + |t₁|) + (|s₂| + |t₂|)
    linarith [abs_add_le s₁ s₂, abs_add_le t₁ t₂]
  map_one_zero' := by simp
  map_zero_one' := by simp
  map_abs' _ _ := by simp

@[simp]
lemma l1_apply (s t : ℝ) : l1 (s, t) = |s| + |t| := rfl

/-- The $\ell_\infty$ absolute norm on $\mathbb{R}^2$, given by
$|(s, t)|_\infty = \max(|s|, |t|)$. -/
@[expose] noncomputable def linfty : AbsoluteNorm where
  toFun p := max |p.1| |p.2|
  nonneg' p := le_max_of_le_left (abs_nonneg p.1)
  eq_zero_iff' p := by
    rcases p with ⟨s, t⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hs : |s| ≤ 0 := (le_max_left |s| |t|).trans h.le
      have ht : |t| ≤ 0 := (le_max_right |s| |t|).trans h.le
      exact Prod.ext (abs_nonpos_iff.mp hs) (abs_nonpos_iff.mp ht)
    · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
      simp
  map_smul' c p := by
    rcases p with ⟨s, t⟩
    change max |c * s| |c * t| = |c| * max |s| |t|
    rw [abs_mul, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg c)]
  add_le' p q := by
    rcases p with ⟨s₁, t₁⟩
    rcases q with ⟨s₂, t₂⟩
    change max |s₁ + s₂| |t₁ + t₂| ≤ max |s₁| |t₁| + max |s₂| |t₂|
    refine _root_.max_le ?_ ?_
    · linarith [abs_add_le s₁ s₂, le_max_left |s₁| |t₁|, le_max_left |s₂| |t₂|]
    · linarith [abs_add_le t₁ t₂, le_max_right |s₁| |t₁|, le_max_right |s₂| |t₂|]
  map_one_zero' := by simp
  map_zero_one' := by simp
  map_abs' _ _ := by simp

@[simp]
lemma linfty_apply (s t : ℝ) : linfty (s, t) = max |s| |t| := rfl

private lemma sqrt_add_sq_le (s₁ t₁ s₂ t₂ : ℝ) :
    Real.sqrt ((s₁ + s₂) ^ 2 + (t₁ + t₂) ^ 2) ≤
      Real.sqrt (s₁ ^ 2 + t₁ ^ 2) + Real.sqrt (s₂ ^ 2 + t₂ ^ 2) := by
  have hcs : s₁ * s₂ + t₁ * t₂ ≤ Real.sqrt (s₁ ^ 2 + t₁ ^ 2) * Real.sqrt (s₂ ^ 2 + t₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    have hdiff : 0 ≤ (s₁ * t₂ - t₁ * s₂) ^ 2 := sq_nonneg _
    linarith
  have hsum_nn : 0 ≤ Real.sqrt (s₁ ^ 2 + t₁ ^ 2) + Real.sqrt (s₂ ^ 2 + t₂ ^ 2) := by positivity
  rw [← Real.sqrt_sq hsum_nn]
  apply Real.sqrt_le_sqrt
  have hsq₁ : Real.sqrt (s₁ ^ 2 + t₁ ^ 2) ^ 2 = s₁ ^ 2 + t₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hsq₂ : Real.sqrt (s₂ ^ 2 + t₂ ^ 2) ^ 2 = s₂ ^ 2 + t₂ ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith

/-- The $\ell_2$ (Euclidean) absolute norm on $\mathbb{R}^2$, given by
$|(s, t)|_2 = \sqrt{s^2 + t^2}$. -/
@[expose] noncomputable def l2 : AbsoluteNorm where
  toFun p := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  nonneg' _ := Real.sqrt_nonneg _
  eq_zero_iff' p := by
    rcases p with ⟨s, t⟩
    rw [Real.sqrt_eq_zero (by positivity)]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hs : s ^ 2 = 0 := by linarith [sq_nonneg s, sq_nonneg t]
      have ht : t ^ 2 = 0 := by linarith [sq_nonneg s, sq_nonneg t]
      exact Prod.ext (sq_eq_zero_iff.mp hs) (sq_eq_zero_iff.mp ht)
    · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
      simp
  map_smul' c p := by
    rcases p with ⟨s, t⟩
    change Real.sqrt ((c * s) ^ 2 + (c * t) ^ 2) = |c| * Real.sqrt (s ^ 2 + t ^ 2)
    have h : (c * s) ^ 2 + (c * t) ^ 2 = c ^ 2 * (s ^ 2 + t ^ 2) := by ring
    rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  add_le' p q := by exact sqrt_add_sq_le p.1 p.2 q.1 q.2
  map_one_zero' := by simp
  map_zero_one' := by simp
  map_abs' _ _ := by simp

@[simp]
lemma l2_apply (s t : ℝ) : l2 (s, t) = Real.sqrt (s ^ 2 + t ^ 2) := rfl

private lemma norm_toLp_ofReal (p : ℝ) (hp : 1 ≤ p) (x : ℝ × ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal p) x‖ = (|x.1| ^ p + |x.2| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal (zero_le_one.trans hp)]
    exact zero_lt_one.trans_le hp
  rw [WithLp.prod_norm_eq_add hp_pos, ENNReal.toReal_ofReal (zero_le_one.trans hp),
    WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, Real.norm_eq_abs]

/-- The $\ell_p$ absolute norm on $\mathbb{R}^2$ for $1 \le p < \infty$, given by
$|(s, t)|_p = (|s|^p + |t|^p)^{1/p}$. -/
@[expose] noncomputable def lp (p : ℝ) (hp : 1 ≤ p) : AbsoluteNorm where
  toFun x := (|x.1| ^ p + |x.2| ^ p) ^ (1 / p)
  nonneg' _ := by positivity
  eq_zero_iff' x := by
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    rw [← norm_toLp_ofReal p hp x, norm_eq_zero, WithLp.toLp_eq_zero]
  map_smul' c x := by
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    rw [← norm_toLp_ofReal p hp (c • x), ← norm_toLp_ofReal p hp x, WithLp.toLp_smul, norm_smul,
      Real.norm_eq_abs]
  add_le' x y := by
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    rw [← norm_toLp_ofReal p hp (x + y), ← norm_toLp_ofReal p hp x, ← norm_toLp_ofReal p hp y,
      WithLp.toLp_add]
    exact norm_add_le _ _
  map_one_zero' := by
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    rw [← norm_toLp_ofReal p hp (1, 0), WithLp.norm_toLp_fst, norm_one]
  map_zero_one' := by
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    rw [← norm_toLp_ofReal p hp (0, 1), WithLp.norm_toLp_snd, norm_one]
  map_abs' _ _ := by
    dsimp
    rw [abs_abs, abs_abs]

@[simp]
lemma lp_apply (p : ℝ) (hp : 1 ≤ p) (s t : ℝ) :
    lp p hp (s, t) = (|s| ^ p + |t| ^ p) ^ (1 / p) := rfl

@[simp]
lemma lp_one (h : (1 : ℝ) ≤ 1) : lp 1 h = l1 := by
  ext s t
  simp

@[simp]
lemma lp_two (h : (1 : ℝ) ≤ 2) : lp 2 h = l2 := by
  ext s t
  simp only [lp_apply, l2_apply, Real.sqrt_eq_rpow]
  congr 1
  rw [Real.rpow_two, Real.rpow_two, sq_abs, sq_abs]

/-- The dual of the $\ell_1$ absolute norm is the $\ell_\infty$ absolute norm. -/
@[simp]
theorem dual_l1 : l1.dual = linfty := by
  ext u v
  apply le_antisymm
  · rw [dual_le_iff l1 u v (linfty.apply_nonneg (u, v))]
    intro s t
    calc
      |s * u + t * v| ≤ |s * u| + |t * v| := abs_add_le _ _
      _ = |s| * |u| + |t| * |v| := by rw [abs_mul, abs_mul]
      _ ≤ |s| * max |u| |v| + |t| * max |u| |v| := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
      _ = linfty (u, v) * l1 (s, t) := by
        rw [linfty_apply, l1_apply]
        ring
  · rw [linfty_apply]
    exact l1.dual.max_le u v

/-- The dual of the $\ell_\infty$ absolute norm is the $\ell_1$ absolute norm. -/
@[simp]
theorem dual_linfty : linfty.dual = l1 := by
  rw [← dual_l1, dual_dual]

/-- The $\ell_2$ absolute norm is self-dual: `l2.dual = l2`. -/
@[simp]
theorem dual_l2 : l2.dual = l2 := by
  ext u v
  apply le_antisymm
  · rw [dual_le_iff l2 u v (l2.apply_nonneg (u, v))]
    intro s t
    change |s * u + t * v| ≤ Real.sqrt (u ^ 2 + v ^ 2) * Real.sqrt (s ^ 2 + t ^ 2)
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have hdiff : 0 ≤ (s * v - t * u) ^ 2 := sq_nonneg _
    linarith
  · have h := l2.abs_inner_le_mul_dual u v u v
    have hsq : |u * u + v * v| = l2 (u, v) ^ 2 := by
      have h1 : u * u + v * v = u ^ 2 + v ^ 2 := by ring
      rw [h1, abs_of_nonneg (by positivity), l2_apply, Real.sq_sqrt (by positivity)]
    rw [hsq, sq] at h
    rcases eq_or_lt_of_le (l2.apply_nonneg (u, v)) with h0 | hpos
    · have hu0 : (u, v) = (0, 0) := (l2.map_eq_zero_iff (u, v)).mp h0.symm
      simp [hu0]
    · exact le_of_mul_le_mul_left h hpos

/-- The $\ell_1$ and $\ell_\infty$ absolute norms on $\mathbb{R}^2$ are distinct. -/
theorem l1_ne_linfty : l1 ≠ linfty := by
  intro h
  have h1 := DFunLike.congr_fun h (1, 1)
  norm_num [l1_apply, linfty_apply] at h1

/-- The $\ell_1$ and $\ell_2$ absolute norms on $\mathbb{R}^2$ are distinct. -/
theorem l1_ne_l2 : l1 ≠ l2 := by
  intro h
  have h1 := DFunLike.congr_fun h (1, 1)
  simp only [l1_apply, l2_apply, abs_one, one_pow] at h1
  have hsq : ((1 : ℝ) + 1) ^ 2 = Real.sqrt (1 + 1) ^ 2 := congrArg (· ^ 2) h1
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- The $\ell_2$ and $\ell_\infty$ absolute norms on $\mathbb{R}^2$ are distinct. -/
theorem l2_ne_linfty : l2 ≠ linfty := by
  intro h
  have h1 := DFunLike.congr_fun h (1, 1)
  simp only [l2_apply, linfty_apply, abs_one, one_pow, max_self] at h1
  have hsq : Real.sqrt ((1 : ℝ) + 1) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h1
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- `AbsoluteNorm` is nontrivial (witnessed by `l1 ≠ linfty`). -/
instance instNontrivial : Nontrivial AbsoluteNorm :=
  ⟨⟨l1, linfty, l1_ne_linfty⟩⟩

end AbsoluteNorm

end Examples

end PaperLib.BishopPhelpsBollobas
