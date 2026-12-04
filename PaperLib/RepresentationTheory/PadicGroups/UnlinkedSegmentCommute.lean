module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bernstein-Zelevinsky Steinberg Segments, Linkedness, and Parabolic Induction Commutativity

Develops A. V. Zelevinsky's theory of Steinberg segments and normalized parabolic induction on
$\mathrm{GL}_n(F_v)$, covering discrete valuation scales with $1 < q_v$ and determinant characters
$|\det g|_v > 0$, Steinberg segments, precedence, linkedness, union/intersection conservation, and
strict unlinkedness, quadratic concentration jump $\Delta Q \ge 2$ and coassociative Jacquet Hopf
comultiplication, and Zelevinsky's exact irreducibility and permutation-commutativity theorems.
Reference: A. V. Zelevinsky (1980), Ann. Sci. École Norm. Sup. (4) **13**, 165–210.
-/

@[expose] public section
namespace RepresentationTheory.PadicGroups.UnlinkedSegmentCommute
/-! ### Section 1: Non-Archimedean Valuation Scales and Determinant Norm Characters -/
/-- Discrete non-Archimedean valuation scale with $q_v > 1$ and uniformizer step $e_v \ge 1$. -/
structure PadicValScale where
  /-- Residue field cardinality $q_v$ of the local non-Archimedean place. -/
  resCard : ℕ
  /-- Strict lower bound $1 < q_v$ on the residue field cardinality. -/
  hResCard : 1 < resCard
  /-- Positive valuation step $e_v \ge 1$ normalizing a uniformizer element. -/
  unifStep : ℕ
  /-- Lower bound $1 \le e_v$ on the uniformizer valuation step. -/
  hUnifStep : 1 ≤ unifStep
/-- Ground unramified ternary local valuation scale ($q_v = 3$, $e_v = 1$). -/
def padicScaleQ3 : PadicValScale := ⟨3, by decide, 1, by decide⟩
/-- Ground ramified degree-two nonary valuation scale ($q_v = 9$, $e_v = 2$). -/
def padicScaleQ9Ram2 : PadicValScale := ⟨9, by decide, 2, by decide⟩
/-- Default inhabited instance on `PadicValScale` witnessed by `padicScaleQ3`. -/
scoped instance instInhabPadicScale : Inhabited PadicValScale := ⟨padicScaleQ3⟩
/-- Unramified determinant norm character $q^{-v} \in \mathbb{R}$ evaluated in units. -/
noncomputable def detNorm (q : ℕ) (hq : 1 < q) (valDet : ℤ) : ℝ :=
  ((Units.mk0 (q : ℝ) (Nat.cast_ne_zero.mpr (by omega)) ^ (-valDet) : ℝˣ) : ℝ)
/-- Integer-power evaluation formula for `detNorm`. -/
@[scoped simp] theorem detNorm_eq_zpow (q : ℕ) (hq : 1 < q) (valDet : ℤ) :
    detNorm q hq valDet = (q : ℝ) ^ (-valDet) := Units.val_zpow_eq_zpow_val _ (-valDet)
/-- Normalization `detNorm q hq 0 = 1` at valuation zero. -/
@[scoped simp] theorem detNorm_zero (q : ℕ) (hq : 1 < q) : detNorm q hq 0 = 1 := by
  simp only [detNorm_eq_zpow, neg_zero, zpow_zero]
/-- Strict positivity, valuation multiplicativity, and inverse pairing of `detNorm`. -/
theorem detNorm_add (q : ℕ) (hq : 1 < q) (v₁ v₂ : ℤ) :
    0 < detNorm q hq v₁ ∧ detNorm q hq (v₁ + v₂) = detNorm q hq v₁ * detNorm q hq v₂ ∧
      detNorm q hq (-v₁) * detNorm q hq v₁ = 1 := by
  have hp : 0 < detNorm q hq v₁ := (detNorm_eq_zpow q hq v₁).symm ▸
    zpow_pos (by exact_mod_cast lt_trans Nat.zero_lt_one hq) (-v₁)
  have hm : ∀ a b : ℤ, detNorm q hq (a + b) = detNorm q hq a * detNorm q hq b := fun a b ↦ by
    unfold detNorm
    rw [show -(a + b) = -a + -b by omega, zpow_add, Units.val_mul]
  exact ⟨hp, hm v₁ v₂, by rw [← hm (-v₁) v₁, neg_add_cancel, detNorm_zero]⟩
/-- Strict antitonicity of `detNorm q hq` in the discrete valuation when $1 < q$. -/
theorem detNorm_strictAnti (q : ℕ) (hq : 1 < q) : StrictAnti (detNorm q hq) := fun _ _ hv ↦ by
  rw [detNorm_eq_zpow, detNorm_eq_zpow]
  exact zpow_right_strictMono₀ (by exact_mod_cast hq) (neg_lt_neg hv)
/-- Real power twist $|\det|_v^s = (q^{-v})^s$ of the unramified determinant character. -/
noncomputable def detNormTwist (q : ℕ) (hq : 1 < q) (valDet : ℤ) (s : ℝ) : ℝ :=
  Real.rpow (detNorm q hq valDet) s
/-- Strict positivity, exponent additivity, and valuation multiplicativity of `detNormTwist`. -/
theorem detNormTwist_laws (q : ℕ) (hq : 1 < q) (v₁ v₂ : ℤ) (s₁ s₂ : ℝ) :
    0 < detNormTwist q hq v₁ s₁ ∧
      detNormTwist q hq v₁ (s₁ + s₂) = detNormTwist q hq v₁ s₁ * detNormTwist q hq v₁ s₂ ∧
      detNormTwist q hq (v₁ + v₂) s₁ = detNormTwist q hq v₁ s₁ * detNormTwist q hq v₂ s₁ := by
  have hp1 := (detNorm_add q hq v₁ 0).1
  have hp2 := (detNorm_add q hq v₂ 0).1
  refine ⟨Real.rpow_pos_of_pos hp1 s₁, Real.rpow_add hp1 s₁ s₂, ?_⟩
  unfold detNormTwist
  exact (detNorm_add q hq v₁ v₂).2.1.symm ▸ Real.mul_rpow (le_of_lt hp1) (le_of_lt hp2)
/-- Normalized local valuation scale norm $q_v^{-e_v \cdot m}$ associated to `PadicValScale`. -/
noncomputable def scaleDetNorm (v : PadicValScale) (valDet : ℤ) : ℝ :=
  detNorm v.resCard v.hResCard ((v.unifStep : ℤ) * valDet)
/-- Explicit formula for `scaleDetNorm` via `detNorm` and `unifStep`. -/
theorem scaleDetNorm_def (v : PadicValScale) (valDet : ℤ) :
    scaleDetNorm v valDet = detNorm v.resCard v.hResCard ((v.unifStep : ℤ) * valDet) := rfl
/-- Strict positivity and valuation multiplicativity of `scaleDetNorm`. -/
theorem scaleDetNorm_pos_mul (v : PadicValScale) (a b : ℤ) :
    0 < scaleDetNorm v a ∧ scaleDetNorm v (a + b) = scaleDetNorm v a * scaleDetNorm v b :=
  ⟨(detNorm_add v.resCard v.hResCard _ 0).1, by
    simp only [scaleDetNorm, mul_add, (detNorm_add v.resCard v.hResCard _ _).2.1]⟩
/-- Every positive valuation element has normalized scale norm strictly below $1$. -/
theorem scaleDetNorm_lt_one (v : PadicValScale) {valDet : ℤ} (hv : 1 ≤ valDet) :
    scaleDetNorm v valDet < 1 := by
  have h1 : (1 : ℤ) ≤ (v.unifStep : ℤ) * valDet :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast v.hUnifStep) hv
  simpa only [scaleDetNorm, detNorm_zero] using
    detNorm_strictAnti v.resCard v.hResCard (by omega : (0 : ℤ) < (v.unifStep : ℤ) * valDet)
/-- Unramified determinant character $\nu(g) = |\det g|_v$ on $\mathrm{GL}_n(R)$. -/
noncomputable def glDetNorm {n : ℕ} {R : Type*} [CommRing R]
    (v : PadicValScale) (valHom : Rˣ →* Multiplicative ℤ)
    (g : Matrix.GeneralLinearGroup (Fin n) R) : ℝ :=
  scaleDetNorm v (Multiplicative.toAdd (valHom (Matrix.GeneralLinearGroup.det g)))
/-- Explicit formula for `glDetNorm` via `scaleDetNorm` and `valHom`. -/
theorem glDetNorm_def {n : ℕ} {R : Type*} [CommRing R] (v : PadicValScale)
    (valHom : Rˣ →* Multiplicative ℤ) (g : Matrix.GeneralLinearGroup (Fin n) R) :
    glDetNorm v valHom g =
      scaleDetNorm v (Multiplicative.toAdd (valHom (Matrix.GeneralLinearGroup.det g))) := rfl
/-- Identity normalization `glDetNorm v valHom 1 = 1` on $\mathrm{GL}_n(R)$. -/
@[scoped simp] theorem glDetNorm_one {n : ℕ} {R : Type*} [CommRing R] (v : PadicValScale)
    (valHom : Rˣ →* Multiplicative ℤ) :
    glDetNorm v valHom (1 : Matrix.GeneralLinearGroup (Fin n) R) = 1 := by
  simp only [glDetNorm, scaleDetNorm, map_one, toAdd_one, mul_zero, detNorm_zero]
/-- Positivity and multiplicativity of `glDetNorm` on $\mathrm{GL}_n(R)$. -/
theorem glDetNorm_hom {n : ℕ} {R : Type*} [CommRing R] (v : PadicValScale)
    (valHom : Rˣ →* Multiplicative ℤ) (g h : Matrix.GeneralLinearGroup (Fin n) R) :
    0 < glDetNorm v valHom g ∧
      glDetNorm v valHom (g * h) = glDetNorm v valHom g * glDetNorm v valHom h :=
  ⟨(scaleDetNorm_pos_mul v _ 0).1, by
    simp only [glDetNorm, map_mul, toAdd_mul, (scaleDetNorm_pos_mul v _ _).2]⟩
/-- Diagonal matrix $\mathrm{diag}(u, 1, \dots, 1) \in \mathrm{GL}_n(R)$ for $n \ge 2$. -/
noncomputable def glFirstDiag {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] (u : Rˣ) :
    Matrix.GeneralLinearGroup (Fin n) R :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal fun i : Fin n ↦ if i.1 = 0 then (u : R) else 1)
    (by
      rw [Matrix.det_diagonal, Finset.prod_eq_single (⟨0, by omega⟩ : Fin n)]
      · simp only [ite_true, Units.isUnit]
      · exact fun b _ hb ↦ ite_eq_right_iff.mpr fun hEq ↦ absurd (Fin.ext hEq) hb
      · exact fun hi0 ↦ absurd (Finset.mem_univ _) hi0)
/-- Evaluation of `glDetNorm` and the $(1,1)$ entry on `glFirstDiag` for $n \ge 2$. -/
theorem glDetNorm_firstEntry {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (v : PadicValScale) (valHom : Rˣ →* Multiplicative ℤ) (u : Rˣ) :
    glDetNorm v valHom (glFirstDiag hn u) = scaleDetNorm v (Multiplicative.toAdd (valHom u)) ∧
      (glFirstDiag hn u).val ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := by
  refine ⟨?_, ?_⟩
  · have hdet : Matrix.GeneralLinearGroup.det (glFirstDiag hn u) = u := Units.ext (by
      change Matrix.det (Matrix.diagonal fun i : Fin n ↦ if i.1 = 0 then (u : R) else 1) = (u : R)
      rw [Matrix.det_diagonal, Finset.prod_eq_single (⟨0, by omega⟩ : Fin n)]
      · simp only [ite_true]
      · exact fun b _ hb ↦ ite_eq_right_iff.mpr fun hEq ↦ absurd (Fin.ext hEq) hb
      · exact fun hi0 ↦ absurd (Finset.mem_univ _) hi0)
    rw [glDetNorm, hdet]
  · change (Matrix.diagonal fun i : Fin n ↦ if i.1 = 0 then (u : R) else 1) ⟨1, _⟩ ⟨1, _⟩ = 1
    rw [Matrix.diagonal_apply_eq]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h Nat.one_ne_zero
/-- Ground scale checks on `padicScaleQ3` and `padicScaleQ9Ram2`. -/
theorem padicScale_ground : scaleDetNorm padicScaleQ3 1 * 3 = 1 ∧
    scaleDetNorm padicScaleQ9Ram2 1 < scaleDetNorm padicScaleQ3 1 := by
  norm_num [scaleDetNorm, padicScaleQ3, padicScaleQ9Ram2, detNorm_eq_zpow]
/-! ### Section 2: Steinberg Segments, Support, Precedence, Linkedness, Union and Intersection -/
/-- Steinberg segment $\mathrm{St}([\rho \nu^a, \rho \nu^{a+k-1}])$ on $\mathrm{GL}_{d k}(F_v)$. -/
structure SteinbergSeg where
  /-- Identifier of the unitary supercuspidal twist line. -/
  cuspLine : ℕ
  /-- Rank $d \ge 1$ of the underlying supercuspidal representation on $\mathrm{GL}_d(F_v)$. -/
  cuspDeg : ℕ
  /-- Positivity guard $1 \le d$ on the supercuspidal rank. -/
  hDeg : 1 ≤ cuspDeg
  /-- Initial Zelevinsky twist exponent $a \in \mathbb{Z}$. -/
  baseExp : ℤ
  /-- Number of supercuspidal factors $k \ge 1$ in the segment. -/
  segLen : ℕ
  /-- Positivity guard $1 \le k$ on the segment length. -/
  hLen : 1 ≤ segLen
/-- Extensionality criterion for `SteinbergSeg` across its four defining invariants. -/
theorem steinbergSeg_ext {s₁ s₂ : SteinbergSeg}
    (hLine : s₁.cuspLine = s₂.cuspLine) (hDeg : s₁.cuspDeg = s₂.cuspDeg)
    (hBase : s₁.baseExp = s₂.baseExp) (hLen : s₁.segLen = s₂.segLen) : s₁ = s₂ := by
  rcases s₁ with ⟨l₁, d₁, _, b₁, k₁, _⟩
  rcases s₂ with ⟨l₂, d₂, _, b₂, k₂, _⟩
  simp only at hLine hDeg hBase hLen
  subst hLine hDeg hBase hLen
  rfl
/-- Decidable equality on `SteinbergSeg`. -/
scoped instance instDecEqSteinbergSeg : DecidableEq SteinbergSeg := fun s₁ s₂ ↦
  if h : s₁.cuspLine = s₂.cuspLine ∧ s₁.cuspDeg = s₂.cuspDeg ∧
      s₁.baseExp = s₂.baseExp ∧ s₁.segLen = s₂.segLen then
    isTrue (steinbergSeg_ext h.1 h.2.1 h.2.2.1 h.2.2.2)
  else isFalse fun hEq ↦ h (hEq ▸ ⟨rfl, rfl, rfl, rfl⟩)
/-- Ground Steinberg segment on supercuspidal line $1$ of degree $2$, base $-2$, and length $3$. -/
def segLine1BaseNeg2 : SteinbergSeg := ⟨1, 2, by decide, -2, 3, by decide⟩
/-- Ground Steinberg segment on supercuspidal line $1$ of degree $2$, base $-1$, and length $4$. -/
def segLine1BaseNeg1 : SteinbergSeg := ⟨1, 2, by decide, -1, 4, by decide⟩
/-- Ground Steinberg segment on supercuspidal line $4$ of degree $3$, base $2$, and length $5$. -/
def segLine4Base2 : SteinbergSeg := ⟨4, 3, by decide, 2, 5, by decide⟩
/-- Default inhabited instance on `SteinbergSeg` witnessed by `segLine1BaseNeg2`. -/
scoped instance instInhabSteinbergSeg : Inhabited SteinbergSeg := ⟨segLine1BaseNeg2⟩
/-- Length-one supercuspidal segment $[\rho \nu^a]$ on line `line` of degree `deg`. -/
def mkUnitSeg (line deg : ℕ) (hDeg : 1 ≤ deg) (a : ℤ) : SteinbergSeg :=
  ⟨line, deg, hDeg, a, 1, le_rfl⟩
/-- Right-endpoint twist exponent $b = a + k - 1 \in \mathbb{Z}$ of a Steinberg segment. -/
def topExp (s : SteinbergSeg) : ℤ := s.baseExp + (s.segLen : ℤ) - 1
/-- Explicit endpoint formula `topExp s = s.baseExp + (s.segLen : ℤ) - 1`. -/
theorem topExp_def (s : SteinbergSeg) : topExp s = s.baseExp + (s.segLen : ℤ) - 1 := rfl
/-- Guarded natural-subtraction formula `topExp s = s.baseExp + ↑(s.segLen - 1)` using `1 ≤ k`. -/
theorem topExp_nat_sub (s : SteinbergSeg) :
    topExp s = s.baseExp + ((s.segLen - 1 : ℕ) : ℤ) ∧ s.baseExp ≤ topExp s := by
  unfold topExp
  have hsub : ((s.segLen - 1 : ℕ) : ℤ) = (s.segLen : ℤ) - 1 := Int.ofNat_sub s.hLen
  exact ⟨by omega, by omega⟩
/-- Ambient general linear group rank $d \cdot k$ of a Steinberg segment. -/
def glRank (s : SteinbergSeg) : ℕ := s.cuspDeg * s.segLen
/-- Cuspidal support multiset $\{(l, d, a + j) : 0 \le j < k\}$ of a Steinberg segment. -/
def segSupport (s : SteinbergSeg) : Multiset (ℕ × ℕ × ℤ) :=
  (Multiset.range s.segLen).map fun j : ℕ ↦ (s.cuspLine, s.cuspDeg, s.baseExp + (j : ℤ))
/-- Explicit range-map formula for `segSupport`. -/
theorem segSupport_def (s : SteinbergSeg) : segSupport s =
    (Multiset.range s.segLen).map fun j : ℕ ↦ (s.cuspLine, s.cuspDeg, s.baseExp + (j : ℤ)) := rfl
/-- The cuspidal support of a Steinberg segment has cardinality equal to `s.segLen`. -/
@[scoped simp] theorem card_segSupport (s : SteinbergSeg) : (segSupport s).card = s.segLen := by
  simp only [segSupport, Multiset.card_map, Multiset.card_range]
/-- Every Steinberg segment has multiplicity-free cuspidal support. -/
theorem nodup_segSupport (s : SteinbergSeg) : (segSupport s).Nodup :=
  Multiset.Nodup.map (fun _ _ hEq ↦ by
    simp only [Prod.mk.injEq] at hEq
    omega) (Multiset.nodup_range s.segLen)
/-- Interval characterization of membership in `segSupport s`. -/
theorem mem_segSupport_iff (s : SteinbergSeg) (p : ℕ × ℕ × ℤ) :
    p ∈ segSupport s ↔
      p.1 = s.cuspLine ∧ p.2.1 = s.cuspDeg ∧ s.baseExp ≤ p.2.2 ∧ p.2.2 ≤ topExp s := by
  rcases p with ⟨l, d, x⟩
  unfold segSupport topExp
  simp only [Multiset.mem_map, Multiset.mem_range, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, hl, hd, _⟩ ↦ ⟨hl.symm, hd.symm, by omega, by omega⟩,
    fun ⟨hl, hd, _, _⟩ ↦ ⟨(x - s.baseExp).toNat, by omega, hl.symm, hd.symm, by omega⟩⟩
/-- Support injectivity, degree-sum rank identity, and rank positivity of Steinberg segments. -/
theorem segSupport_inj_deg (s₁ s₂ : SteinbergSeg) :
    (segSupport s₁ = segSupport s₂ → s₁ = s₂) ∧
      ((segSupport s₁).map fun p ↦ p.2.1).sum = glRank s₁ ∧ 1 ≤ glRank s₁ := by
  refine ⟨fun h ↦ ?_, ?_, Nat.mul_le_mul s₁.hDeg s₁.hLen⟩
  · have hLen : s₁.segLen = s₂.segLen := by rw [← card_segSupport s₁, h, card_segSupport s₂]
    have hm1 := (mem_segSupport_iff s₂ _).mp (h ▸ (mem_segSupport_iff s₁
      (s₁.cuspLine, s₁.cuspDeg, s₁.baseExp)).mpr ⟨rfl, rfl, le_rfl, (topExp_nat_sub s₁).2⟩)
    have hm2 := (mem_segSupport_iff s₁ _).mp (h.symm ▸ (mem_segSupport_iff s₂
      (s₂.cuspLine, s₂.cuspDeg, s₂.baseExp)).mpr ⟨rfl, rfl, le_rfl, (topExp_nat_sub s₂).2⟩)
    exact steinbergSeg_ext hm1.1 hm1.2.1 (le_antisymm hm2.2.2.1 hm1.2.2.1) hLen
  · unfold segSupport glRank
    rw [Multiset.map_map]
    simp only [Function.comp_apply]
    rw [Multiset.map_const' (Multiset.range s₁.segLen) s₁.cuspDeg, Multiset.card_range,
      Multiset.sum_replicate, smul_eq_mul, mul_comm]
/-- Coincidence of supercuspidal twist line and rank for two Steinberg segments. -/
def SameCuspLine (a b : SteinbergSeg) : Prop := a.cuspLine = b.cuspLine ∧ a.cuspDeg = b.cuspDeg
/-- Decidability of `SameCuspLine`. -/
scoped instance instDecSameCuspLine : DecidableRel SameCuspLine := fun s₁ s₂ ↦
  inferInstanceAs (Decidable (s₁.cuspLine = s₂.cuspLine ∧ s₁.cuspDeg = s₂.cuspDeg))
/-- Symmetry and transitivity of `SameCuspLine`. -/
theorem sameCuspLine_symm_trans (s₁ s₂ s₃ : SteinbergSeg) :
    (SameCuspLine s₁ s₂ → SameCuspLine s₂ s₁) ∧
      (SameCuspLine s₁ s₂ → SameCuspLine s₂ s₃ → SameCuspLine s₁ s₃) :=
  ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩⟩
/-- Zelevinsky's strict precedence relation $\Delta_1 \prec \Delta_2$. -/
def SegPrecedes (s₁ s₂ : SteinbergSeg) : Prop :=
  SameCuspLine s₁ s₂ ∧ s₁.baseExp < s₂.baseExp ∧
    s₂.baseExp ≤ topExp s₁ + 1 ∧ topExp s₁ < topExp s₂
/-- Decidability of Zelevinsky segment precedence `SegPrecedes`. -/
scoped instance instDecSegPrecedes : DecidableRel SegPrecedes := fun s₁ s₂ ↦
  inferInstanceAs (Decidable (SameCuspLine s₁ s₂ ∧ s₁.baseExp < s₂.baseExp ∧
    s₂.baseExp ≤ topExp s₁ + 1 ∧ topExp s₁ < topExp s₂))
/-- Symmetric segment linkedness ($\Delta_1 \prec \Delta_2$ or $\Delta_2 \prec \Delta_1$). -/
def SegLinked (s₁ s₂ : SteinbergSeg) : Prop := SegPrecedes s₁ s₂ ∨ SegPrecedes s₂ s₁
/-- Decidability of Zelevinsky segment linkedness `SegLinked`. -/
scoped instance instDecSegLinked : DecidableRel SegLinked := fun s₁ s₂ ↦
  inferInstanceAs (Decidable (SegPrecedes s₁ s₂ ∨ SegPrecedes s₂ s₁))
/-- Irreflexivity of `SegPrecedes`. -/
@[scoped simp] theorem segPrecedes_irrefl (s : SteinbergSeg) : ¬ SegPrecedes s s :=
  fun h ↦ lt_irrefl _ h.2.1
/-- Strict asymmetry of `SegPrecedes`. -/
theorem segPrecedes_asymm {s₁ s₂ : SteinbergSeg} (h : SegPrecedes s₁ s₂) :
    ¬ SegPrecedes s₂ s₁ := fun h' ↦ lt_asymm h.2.1 h'.2.1
/-- Irreflexivity of `SegLinked`. -/
@[scoped simp] theorem segLinked_irrefl (s : SteinbergSeg) : ¬ SegLinked s s :=
  fun h ↦ h.elim (segPrecedes_irrefl s) (segPrecedes_irrefl s)
/-- Symmetry of `SegLinked`. -/
theorem segLinked_symm {s₁ s₂ : SteinbergSeg} (h : SegLinked s₁ s₂) : SegLinked s₂ s₁ := h.symm
/-- Union segment $\Delta_1 \cup \Delta_2$ spanning $[\min(a_1, a_2), \max(b_1, b_2)]$. -/
def segUnion (s₁ s₂ : SteinbergSeg) : SteinbergSeg :=
  ⟨s₁.cuspLine, s₁.cuspDeg, s₁.hDeg, min s₁.baseExp s₂.baseExp,
    (max (topExp s₁) (topExp s₂) - min s₁.baseExp s₂.baseExp + 1).toNat, by
      have hlo := le_trans (min_le_left s₁.baseExp s₂.baseExp) (topExp_nat_sub s₁).2
      have hhi := le_max_left (topExp s₁) (topExp s₂)
      omega⟩
/-- Optional intersection segment $\Delta_1 \cap \Delta_2$ on a common cuspidal line. -/
def segInterOpt (s₁ s₂ : SteinbergSeg) : Option SteinbergSeg :=
  if h : s₁.cuspLine = s₂.cuspLine ∧ s₁.cuspDeg = s₂.cuspDeg ∧
      max s₁.baseExp s₂.baseExp ≤ min (topExp s₁) (topExp s₂) then
    some ⟨s₁.cuspLine, s₁.cuspDeg, s₁.hDeg, max s₁.baseExp s₂.baseExp,
      (min (topExp s₁) (topExp s₂) - max s₁.baseExp s₂.baseExp + 1).toNat, by
        have hle := h.2.2
        omega⟩
  else none
/-- Elementary-linked replacement list for $(\Delta_1, \Delta_2)$. -/
def linkPairList (s₁ s₂ : SteinbergSeg) : List SteinbergSeg :=
  match segInterOpt s₁ s₂ with
  | none => [segUnion s₁ s₂]
  | some t => [segUnion s₁ s₂, t]
private theorem topExp_segUnion (s₁ s₂ : SteinbergSeg) :
    topExp (segUnion s₁ s₂) = max (topExp s₁) (topExp s₂) := by
  change min s₁.baseExp s₂.baseExp +
      ↑(max (topExp s₁) (topExp s₂) - min s₁.baseExp s₂.baseExp + 1).toNat - 1 = _
  have hlo := le_trans (min_le_left s₁.baseExp s₂.baseExp) (topExp_nat_sub s₁).2
  have hhi := le_max_left (topExp s₁) (topExp s₂)
  rw [Int.toNat_of_nonneg (by linarith)]
  linarith
private theorem nodup_sub_le {m t : Multiset (ℕ × ℕ × ℤ)} (hm : m.Nodup) (h : m ⊆ t) : m ≤ t := by
  rw [Multiset.le_iff_count]
  intro x
  by_cases hx : x ∈ m
  · rw [Multiset.count_eq_one_of_mem hm hx]
    exact Nat.succ_le_of_lt (Multiset.count_pos.mpr (h hx))
  · simp only [Multiset.count_eq_zero.mpr hx, Nat.zero_le]
/-- Symmetry of `segUnion` and `segInterOpt` on linked segments. -/
theorem segUnion_inter_comm {s₁ s₂ : SteinbergSeg} (h : SegLinked s₁ s₂) :
    segUnion s₁ s₂ = segUnion s₂ s₁ ∧ segInterOpt s₁ s₂ = segInterOpt s₂ s₁ := by
  have hSame : SameCuspLine s₁ s₂ :=
    h.elim (fun hp ↦ hp.1) (fun hp ↦ (sameCuspLine_symm_trans s₂ s₁ s₁).1 hp.1)
  refine ⟨steinbergSeg_ext hSame.1 hSame.2 (min_comm _ _)
    (by simp only [segUnion, max_comm (topExp s₁) (topExp s₂), min_comm s₁.baseExp s₂.baseExp]), ?_⟩
  unfold segInterOpt
  have hmc : max s₁.baseExp s₂.baseExp = max s₂.baseExp s₁.baseExp := max_comm _ _
  have hnc : min (topExp s₁) (topExp s₂) = min (topExp s₂) (topExp s₁) := min_comm _ _
  by_cases h1 : s₁.cuspLine = s₂.cuspLine ∧ s₁.cuspDeg = s₂.cuspDeg ∧
      max s₁.baseExp s₂.baseExp ≤ min (topExp s₁) (topExp s₂)
  · have h2 : s₂.cuspLine = s₁.cuspLine ∧ s₂.cuspDeg = s₁.cuspDeg ∧
        max s₂.baseExp s₁.baseExp ≤ min (topExp s₂) (topExp s₁) :=
      ⟨hSame.1.symm, hSame.2.symm, by linarith [h1.2.2]⟩
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
    exact congrArg some (steinbergSeg_ext hSame.1 hSame.2 hmc (by simp only [hmc, hnc]))
  · have h2 : ¬ (s₂.cuspLine = s₁.cuspLine ∧ s₂.cuspDeg = s₁.cuspDeg ∧
        max s₂.baseExp s₁.baseExp ≤ min (topExp s₂) (topExp s₁)) :=
      fun hc ↦ h1 ⟨hSame.1, hSame.2, by linarith [hc.2.2]⟩
    rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
private theorem precedes_cont {s₁ s₂ : SteinbergSeg} (h : SegPrecedes s₁ s₂) :
    (∀ p, p ∈ segSupport (segUnion s₁ s₂) ↔ p ∈ segSupport s₁ ∨ p ∈ segSupport s₂) ∧
      ¬ segSupport s₁ ≤ segSupport s₂ ∧ ¬ segSupport s₂ ≤ segSupport s₁ := by
  refine ⟨fun p ↦ ?_, fun hle ↦ ?_, fun hle ↦ ?_⟩
  · rw [mem_segSupport_iff, mem_segSupport_iff, mem_segSupport_iff, topExp_segUnion]
    change (p.1 = s₁.cuspLine ∧ p.2.1 = s₁.cuspDeg ∧
        min s₁.baseExp s₂.baseExp ≤ p.2.2 ∧ p.2.2 ≤ max (topExp s₁) (topExp s₂)) ↔ _
    refine ⟨fun ⟨hl, hd, _, hhi⟩ ↦ ?_, fun hp ↦ hp.elim
      (fun ⟨hl, hd, hlo, hhi⟩ ↦
        ⟨hl, hd, le_trans (min_le_left _ _) hlo, le_trans hhi (le_max_left _ _)⟩)
      (fun ⟨hl, hd, hlo, hhi⟩ ↦ ⟨hl.trans h.1.1.symm, hd.trans h.1.2.symm,
        le_trans (min_le_right _ _) hlo, le_trans hhi (le_max_right _ _)⟩)⟩
    by_cases hx : p.2.2 ≤ topExp s₁
    · exact Or.inl ⟨hl, hd, by linarith [min_eq_left_of_lt h.2.1], hx⟩
    · exact Or.inr ⟨hl.trans h.1.1, hd.trans h.1.2, by linarith [h.2.2.1],
        by linarith [max_eq_right_of_lt h.2.2.2]⟩
  · have hp := Multiset.subset_of_le hle ((mem_segSupport_iff s₁
      (s₁.cuspLine, s₁.cuspDeg, s₁.baseExp)).mpr ⟨rfl, rfl, le_rfl, (topExp_nat_sub s₁).2⟩)
    linarith [h.2.1, ((mem_segSupport_iff s₂ _).mp hp).2.2.1]
  · have hp := Multiset.subset_of_le hle ((mem_segSupport_iff s₂
      (s₂.cuspLine, s₂.cuspDeg, topExp s₂)).mpr ⟨rfl, rfl, (topExp_nat_sub s₂).2, le_rfl⟩)
    linarith [h.2.2.2, ((mem_segSupport_iff s₁ _).mp hp).2.2.2]
/-- Zelevinsky's union-and-noncontainment characterization of `SegLinked`. -/
theorem segLinked_iff_cont (s₁ s₂ : SteinbergSeg) :
    SegLinked s₁ s₂ ↔
      (∃ u : SteinbergSeg, ∀ p, p ∈ segSupport u ↔ p ∈ segSupport s₁ ∨ p ∈ segSupport s₂) ∧
        ¬ segSupport s₁ ≤ segSupport s₂ ∧ ¬ segSupport s₂ ≤ segSupport s₁ := by
  refine ⟨fun h ↦ h.elim
    (fun hp ↦ ⟨⟨segUnion s₁ s₂, (precedes_cont hp).1⟩, (precedes_cont hp).2⟩)
    (fun hp ↦ ⟨⟨segUnion s₂ s₁, fun p ↦ ((precedes_cont hp).1 p).trans or_comm⟩,
      (precedes_cont hp).2.2, (precedes_cont hp).2.1⟩), fun ⟨⟨u, hu⟩, hn12, hn21⟩ ↦ ?_⟩
  have hb1 := (mem_segSupport_iff u _).mp ((hu _).mpr (Or.inl ((mem_segSupport_iff s₁
    (s₁.cuspLine, s₁.cuspDeg, s₁.baseExp)).mpr ⟨rfl, rfl, le_rfl, (topExp_nat_sub s₁).2⟩)))
  have hb2 := (mem_segSupport_iff u _).mp ((hu _).mpr (Or.inr ((mem_segSupport_iff s₂
    (s₂.cuspLine, s₂.cuspDeg, s₂.baseExp)).mpr ⟨rfl, rfl, le_rfl, (topExp_nat_sub s₂).2⟩)))
  have hL : s₁.cuspLine = s₂.cuspLine := hb1.1.trans hb2.1.symm
  have hD : s₁.cuspDeg = s₂.cuspDeg := hb1.2.1.trans hb2.2.1.symm
  have hB1 : ¬ (s₂.baseExp ≤ s₁.baseExp ∧ topExp s₁ ≤ topExp s₂) := fun ⟨hlo, hhi⟩ ↦
    hn12 (nodup_sub_le (nodup_segSupport s₁) fun p hp ↦ (mem_segSupport_iff s₂ p).mpr (by
      rcases (mem_segSupport_iff s₁ p).mp hp with ⟨hl, hd, h1, h2⟩
      exact ⟨hl.trans hL, hd.trans hD, le_trans hlo h1, le_trans h2 hhi⟩))
  have hB2 : ¬ (s₁.baseExp ≤ s₂.baseExp ∧ topExp s₂ ≤ topExp s₁) := fun ⟨hlo, hhi⟩ ↦
    hn21 (nodup_sub_le (nodup_segSupport s₂) fun p hp ↦ (mem_segSupport_iff s₁ p).mpr (by
      rcases (mem_segSupport_iff s₂ p).mp hp with ⟨hl, hd, h1, h2⟩
      exact ⟨hl.trans hL.symm, hd.trans hD.symm, le_trans hlo h1, le_trans h2 hhi⟩))
  have hGapImp : ∀ a b : SteinbergSeg,
      (∀ p, p ∈ segSupport u ↔ p ∈ segSupport a ∨ p ∈ segSupport b) →
      a.baseExp < b.baseExp → b.baseExp ≤ topExp a + 1 := fun a b hab hlt ↦ by
    by_contra hgap
    push Not at hgap
    have hta := (mem_segSupport_iff u (a.cuspLine, a.cuspDeg, topExp a)).mp ((hab _).mpr
      (Or.inl ((mem_segSupport_iff a (a.cuspLine, a.cuspDeg, topExp a)).mpr
        ⟨rfl, rfl, (topExp_nat_sub a).2, le_rfl⟩)))
    have hbb := (mem_segSupport_iff u (b.cuspLine, b.cuspDeg, b.baseExp)).mp ((hab _).mpr
      (Or.inr ((mem_segSupport_iff b (b.cuspLine, b.cuspDeg, b.baseExp)).mpr
        ⟨rfl, rfl, le_rfl, (topExp_nat_sub b).2⟩)))
    have hmid : (u.cuspLine, u.cuspDeg, topExp a + 1) ∈ segSupport u :=
      (mem_segSupport_iff u _).mpr ⟨rfl, rfl, by linarith [hta.2.2.1], by linarith [hbb.2.2.2]⟩
    exact ((hab _).mp hmid).elim
      (fun hm1 ↦ by linarith [((mem_segSupport_iff a _).mp hm1).2.2.2])
      (fun hm2 ↦ by linarith [((mem_segSupport_iff b _).mp hm2).2.2.1])
  by_cases hlt : s₁.baseExp < s₂.baseExp
  · exact Or.inl ⟨⟨hL, hD⟩, hlt, hGapImp s₁ s₂ hu hlt, lt_of_not_ge fun hge ↦ hB2 ⟨hlt.le, hge⟩⟩
  · have hle21 : s₂.baseExp ≤ s₁.baseExp := le_of_not_gt hlt
    have hlt21 : s₂.baseExp < s₁.baseExp := (lt_or_eq_of_le hle21).resolve_right fun hEq ↦
      if ht : topExp s₁ ≤ topExp s₂ then hB1 ⟨hle21, ht⟩
      else hB2 ⟨hEq.symm.le, (lt_of_not_ge ht).le⟩
    exact Or.inr ⟨⟨hL.symm, hD.symm⟩, hlt21, hGapImp s₂ s₁ (fun p ↦ (hu p).trans or_comm) hlt21,
      lt_of_not_ge fun hge ↦ hB1 ⟨hle21, hge⟩⟩
private theorem count_segSupport_eq (s : SteinbergSeg) (p : ℕ × ℕ × ℤ) :
    Multiset.count p (segSupport s) =
      if p.1 = s.cuspLine ∧ p.2.1 = s.cuspDeg ∧ s.baseExp ≤ p.2.2 ∧ p.2.2 ≤ topExp s then 1
      else 0 := by
  by_cases hp : p ∈ segSupport s
  · rw [Multiset.count_eq_one_of_mem (nodup_segSupport s) hp]
    exact (ite_eq_left_iff.mpr fun hc ↦ absurd ((mem_segSupport_iff s p).mp hp) hc).symm
  · rw [Multiset.count_eq_zero.mpr hp]
    exact (ite_eq_right_iff.mpr fun hc ↦ absurd ((mem_segSupport_iff s p).mpr hc) hp).symm
private theorem support_linkPair_prec {s₁ s₂ : SteinbergSeg} (hp : SegPrecedes s₁ s₂) :
    ((linkPairList s₁ s₂).map segSupport).sum = segSupport s₁ + segSupport s₂ := by
  rcases hp with ⟨⟨hL, hD⟩, hB, hGap, hT⟩
  have hminB : min s₁.baseExp s₂.baseExp = s₁.baseExp := min_eq_left_of_lt hB
  have hmaxB : max s₁.baseExp s₂.baseExp = s₂.baseExp := max_eq_right_of_lt hB
  have hminT : min (topExp s₁) (topExp s₂) = topExp s₁ := min_eq_left_of_lt hT
  have hmaxT : max (topExp s₁) (topExp s₂) = topExp s₂ := max_eq_right_of_lt hT
  ext p
  by_cases hld : p.1 = s₂.cuspLine ∧ p.2.1 = s₂.cuspDeg
  · unfold linkPairList segInterOpt
    split_ifs with hov
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Multiset.count_add, count_segSupport_eq, topExp_segUnion]
      have hleOv := hov.2.2
      have htopI : topExp ⟨s₁.cuspLine, s₁.cuspDeg, s₁.hDeg, max s₁.baseExp s₂.baseExp,
          (min (topExp s₁) (topExp s₂) - max s₁.baseExp s₂.baseExp + 1).toNat,
          by omega⟩ = min (topExp s₁) (topExp s₂) := by
        change max s₁.baseExp s₂.baseExp +
            ↑(min (topExp s₁) (topExp s₂) - max s₁.baseExp s₂.baseExp + 1).toNat - 1 = _
        rw [Int.toNat_of_nonneg (by linarith)]
        linarith
      rw [htopI]
      change (if p.1 = s₁.cuspLine ∧ p.2.1 = s₁.cuspDeg ∧
            min s₁.baseExp s₂.baseExp ≤ p.2.2 ∧ p.2.2 ≤ max (topExp s₁) (topExp s₂) then 1 else 0) +
          (if p.1 = s₁.cuspLine ∧ p.2.1 = s₁.cuspDeg ∧ max s₁.baseExp s₂.baseExp ≤ p.2.2 ∧
            p.2.2 ≤ min (topExp s₁) (topExp s₂) then 1 else 0) = _
      simp only [hminB, hmaxB, hminT, hmaxT, hL, hD, hld.1, hld.2, true_and]
      split_ifs
      all_goals omega
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Multiset.count_add, count_segSupport_eq, topExp_segUnion]
      change (if p.1 = s₁.cuspLine ∧ p.2.1 = s₁.cuspDeg ∧
          min s₁.baseExp s₂.baseExp ≤ p.2.2 ∧ p.2.2 ≤ max (topExp s₁) (topExp s₂) then 1 else 0) = _
      have hno : ¬ s₂.baseExp ≤ topExp s₁ := fun hc ↦ hov ⟨hL, hD, by linarith⟩
      simp only [hminB, hmaxT, hL, hD, hld.1, hld.2, true_and]
      split_ifs
      all_goals omega
  · have hz : ∀ t : SteinbergSeg, t.cuspLine = s₂.cuspLine → t.cuspDeg = s₂.cuspDeg →
        Multiset.count p (segSupport t) = 0 := fun t htL htD ↦
      Multiset.count_eq_zero.mpr fun hm ↦ hld ⟨((mem_segSupport_iff t p).mp hm).1.trans htL,
        ((mem_segSupport_iff t p).mp hm).2.1.trans htD⟩
    have hz1 : Multiset.count p (segSupport s₁) = 0 := hz s₁ hL hD
    have hz2 : Multiset.count p (segSupport s₂) = 0 := hz s₂ rfl rfl
    have hzu : Multiset.count p (segSupport (segUnion s₁ s₂)) = 0 := hz _ hL hD
    unfold linkPairList segInterOpt
    split_ifs with hov
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Multiset.count_add, hzu, hz1, hz2]
      rw [zero_add]
      exact hz _ hL hD
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Multiset.count_add, hzu, hz1, hz2]
/-- Exact cuspidal support and ambient rank conservation under elementary segment linking. -/
theorem support_linkPair {s₁ s₂ : SteinbergSeg} (h : SegLinked s₁ s₂) :
    ((linkPairList s₁ s₂).map segSupport).sum = segSupport s₁ + segSupport s₂ ∧
      ((linkPairList s₁ s₂).map glRank).sum = glRank s₁ + glRank s₂ := by
  have hsup : ((linkPairList s₁ s₂).map segSupport).sum = segSupport s₁ + segSupport s₂ := by
    rcases h with hp | hp
    · exact support_linkPair_prec hp
    · have hcomm : linkPairList s₁ s₂ = linkPairList s₂ s₁ := by
        unfold linkPairList
        rw [(segUnion_inter_comm (Or.inr hp)).2, (segUnion_inter_comm (Or.inr hp)).1]
      rw [hcomm, support_linkPair_prec hp, add_comm]
  refine ⟨hsup, ?_⟩
  have hdeg := congrArg (fun m ↦ (m.map fun p ↦ p.2.1).sum) hsup
  simp only [Multiset.map_add, Multiset.sum_add, (segSupport_inj_deg _ s₁).2.1] at hdeg
  unfold linkPairList at hdeg ⊢
  cases hOpt : segInterOpt s₁ s₂ with
  | none => simpa only [hOpt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      (segSupport_inj_deg _ s₁).2.1] using hdeg
  | some _ => simpa only [hOpt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Multiset.map_add, Multiset.sum_add, (segSupport_inj_deg _ s₁).2.1] using hdeg
/-- When $t = \Delta_1 \cap \Delta_2$ is nonempty, $\Delta_1 \cup \Delta_2$ and $t$ are unlinked. -/
theorem unlinked_union_inter {s₁ s₂ t : SteinbergSeg} (ht : segInterOpt s₁ s₂ = some t) :
    ¬ SegLinked (segUnion s₁ s₂) t := by
  unfold segInterOpt at ht
  split_ifs at ht with hov
  injection ht with htEq
  rw [← htEq]
  have hlo : (segUnion s₁ s₂).baseExp ≤ max s₁.baseExp s₂.baseExp :=
    le_trans (min_le_left _ _) (le_max_left _ _)
  have hleOv := hov.2.2
  have hhi : topExp ⟨s₁.cuspLine, s₁.cuspDeg, s₁.hDeg, max s₁.baseExp s₂.baseExp,
      (min (topExp s₁) (topExp s₂) - max s₁.baseExp s₂.baseExp + 1).toNat,
      by omega⟩ ≤ topExp (segUnion s₁ s₂) := by
    rw [topExp_segUnion]
    change max s₁.baseExp s₂.baseExp +
        ↑(min (topExp s₁) (topExp s₂) - max s₁.baseExp s₂.baseExp + 1).toNat - 1 ≤ _
    rw [Int.toNat_of_nonneg (by linarith)]
    linarith [le_trans (min_le_left (topExp s₁) (topExp s₂)) (le_max_left (topExp s₁) (topExp s₂))]
  exact fun h ↦ h.elim (fun hp ↦ not_lt_of_ge hhi hp.2.2.2) (fun hp ↦ not_lt_of_ge hlo hp.2.1)
/-- Every elementary-linked replacement list `linkPairList s₁ s₂` is pairwise unlinked. -/
theorem unlinked_linkPair (s₁ s₂ : SteinbergSeg) :
    (linkPairList s₁ s₂).Pairwise fun a b ↦ ¬ SegLinked a b := by
  unfold linkPairList
  cases hOpt : segInterOpt s₁ s₂ with
  | none => exact List.pairwise_singleton _ _
  | some _ =>
    exact List.pairwise_cons.mpr
      ⟨fun _ hb ↦ List.mem_singleton.mp hb ▸ unlinked_union_inter hOpt, List.pairwise_singleton _ _⟩
/-- Ground verification on `segLine1BaseNeg2`, `segLine1BaseNeg1`, and `segLine4Base2`. -/
theorem ground_seg_linked :
    SegPrecedes segLine1BaseNeg2 segLine1BaseNeg1 ∧
      ¬ SegLinked segLine1BaseNeg2 segLine4Base2 ∧
      ¬ SegLinked segLine1BaseNeg1 segLine4Base2 := by decide
/-! ### Section 3: Quadratic Concentration Potential and Jacquet Hopf Comultiplication -/
/-- Overlap length $c = |\Delta_1 \cap \Delta_2| \ge 0$ of two Steinberg segments. -/
def overlapLen (s₁ s₂ : SteinbergSeg) : ℕ :=
  match segInterOpt s₁ s₂ with
  | none => 0
  | some t => t.segLen
/-- For linked segments, `overlapLen s₁ s₂` is strictly smaller than both segment lengths. -/
theorem overlapLen_lt_both {s₁ s₂ : SteinbergSeg} (h : SegLinked s₁ s₂) :
    overlapLen s₁ s₂ < s₁.segLen ∧ overlapLen s₁ s₂ < s₂.segLen := by
  have hltL : ∀ {a b : SteinbergSeg}, SegLinked a b → overlapLen a b < a.segLen := fun hab ↦ by
    unfold overlapLen
    cases hOpt : segInterOpt _ _ with
    | none => exact lt_of_lt_of_le Nat.zero_lt_one (SteinbergSeg.hLen _)
    | some _ =>
      unfold segInterOpt at hOpt
      split_ifs at hOpt with hov
      injection hOpt with htEq
      rw [← htEq]
      change (min (topExp _) (topExp _) - max _ _ + 1).toNat < _
      zify
      rw [Int.toNat_of_nonneg (by linarith [hov.2.2])]
      rcases hab with hp | hp
      · rw [max_eq_right_of_lt hp.2.1, min_eq_left_of_lt hp.2.2.2]
        unfold topExp
        linarith [hp.2.1]
      · rw [max_eq_left_of_lt hp.2.1, min_eq_right_of_lt hp.2.2.2]
        have ht := hp.2.2.2
        unfold topExp at ht ⊢
        linarith
  refine ⟨hltL h, ?_⟩
  have hcomm : overlapLen s₁ s₂ = overlapLen s₂ s₁ := by
    rw [overlapLen, overlapLen, (segUnion_inter_comm h).2]
  exact hcomm ▸ hltL (segLinked_symm h)
/-- Total ambient $\mathrm{GL}$-rank of an ordered list of Steinberg segments. -/
def msRank (ms : List SteinbergSeg) : ℕ := (ms.map glRank).sum
/-- Total cuspidal support multiset of an ordered list of Steinberg segments. -/
def msSupport (ms : List SteinbergSeg) : Multiset (ℕ × ℕ × ℤ) := (ms.map segSupport).sum
/-- Quadratic segment-length concentration potential $Q(\mathfrak{m}) = \sum_i k_i^2$. -/
def quadPot (ms : List SteinbergSeg) : ℕ := (ms.map fun s ↦ s.segLen ^ 2).sum
/-- Normalization `quadPot [] = 0` on the empty segment list. -/
@[scoped simp] theorem quadPot_nil : quadPot [] = 0 := rfl
/-- Permutation invariance of `msRank`, `msSupport`, and `quadPot`. -/
theorem ms_invar_perm {ms₁ ms₂ : List SteinbergSeg} (hp : ms₁.Perm ms₂) :
    msRank ms₁ = msRank ms₂ ∧ msSupport ms₁ = msSupport ms₂ ∧ quadPot ms₁ = quadPot ms₂ :=
  ⟨(hp.map glRank).sum_eq, (hp.map segSupport).sum_eq,
    (hp.map fun s : SteinbergSeg ↦ s.segLen ^ 2).sum_eq⟩
/-- Exact quadratic concentration jump $\Delta Q \ge 2$ under elementary segment linking. -/
theorem quadPot_linkPair_eq {s₁ s₂ : SteinbergSeg} (h : SegLinked s₁ s₂) :
    quadPot (linkPairList s₁ s₂) = s₁.segLen ^ 2 + s₂.segLen ^ 2 +
        2 * (s₁.segLen - overlapLen s₁ s₂) * (s₂.segLen - overlapLen s₁ s₂) ∧
      s₁.segLen ^ 2 + s₂.segLen ^ 2 + 2 ≤ quadPot (linkPairList s₁ s₂) := by
  have hsum : (segUnion s₁ s₂).segLen + overlapLen s₁ s₂ = s₁.segLen + s₂.segLen := by
    have hcard := congrArg Multiset.card (support_linkPair h).1
    rw [Multiset.card_add, card_segSupport, card_segSupport] at hcard
    unfold linkPairList at hcard
    unfold overlapLen
    cases hOpt : segInterOpt s₁ s₂ with
    | none => simpa only [hOpt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        card_segSupport] using hcard
    | some _ => simpa only [hOpt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, Multiset.card_add, card_segSupport] using hcard
  rcases overlapLen_lt_both h with ⟨hc1, hc2⟩
  have hpot : quadPot (linkPairList s₁ s₂) =
      (segUnion s₁ s₂).segLen ^ 2 + overlapLen s₁ s₂ ^ 2 := by
    unfold quadPot linkPairList overlapLen
    cases segInterOpt s₁ s₂ with
    | none => simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    | some _ => simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hEq : quadPot (linkPairList s₁ s₂) = s₁.segLen ^ 2 + s₂.segLen ^ 2 +
      2 * (s₁.segLen - overlapLen s₁ s₂) * (s₂.segLen - overlapLen s₁ s₂) := by
    rw [hpot]
    have hle1 : overlapLen s₁ s₂ ≤ s₁.segLen := hc1.le
    have hle2 : overlapLen s₁ s₂ ≤ s₂.segLen := hc2.le
    zify [hle1, hle2] at hsum ⊢
    nlinarith
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have hd : 1 ≤ (s₁.segLen - overlapLen s₁ s₂) * (s₂.segLen - overlapLen s₁ s₂) :=
    Nat.mul_le_mul (Nat.sub_pos_of_lt hc1) (Nat.sub_pos_of_lt hc2)
  linarith
/-- Global Cauchy-type upper bound `quadPot ms ≤ (msSupport ms).card ^ 2`. -/
theorem quadPot_le_card_sq (ms : List SteinbergSeg) :
    quadPot ms ≤ (msSupport ms).card ^ 2 := by
  unfold quadPot msSupport
  induction ms with
  | nil => simp only [List.map_nil, List.sum_nil, Multiset.card_zero, sq, mul_zero, le_refl]
  | cons s tl ih =>
    simp only [List.map_cons, List.sum_cons, Multiset.card_add, card_segSupport]
    refine le_trans (Nat.add_le_add_left ih _) ?_
    rw [show (s.segLen + (List.map segSupport tl).sum.card) ^ 2 =
      s.segLen ^ 2 + (List.map segSupport tl).sum.card ^ 2 +
        2 * s.segLen * (List.map segSupport tl).sum.card by ring]
    exact Nat.le_add_right _ _
/-- Upper Jacquet subsegment of length $j$ ($0 \le j \le k$) cut from the top of `s`. -/
def upperSubseg (s : SteinbergSeg) (j : ℕ) : Multiset SteinbergSeg :=
  if hj : 1 ≤ j ∧ j ≤ s.segLen then
    {⟨s.cuspLine, s.cuspDeg, s.hDeg, s.baseExp + ((s.segLen - j : ℕ) : ℤ), j, hj.1⟩}
  else 0
/-- Lower Jacquet subsegment of length $k - j$ ($0 \le j \le k$) cut from the bottom of `s`. -/
def lowerSubseg (s : SteinbergSeg) (j : ℕ) : Multiset SteinbergSeg :=
  if hj : j < s.segLen then {⟨s.cuspLine, s.cuspDeg, s.hDeg, s.baseExp, s.segLen - j, by omega⟩}
  else 0
/-- Boundary normalizations `upperSubseg s 0 = 0` and `lowerSubseg s s.segLen = 0`. -/
theorem subseg_endpoints (s : SteinbergSeg) :
    upperSubseg s 0 = 0 ∧ lowerSubseg s s.segLen = 0 :=
  ⟨dite_eq_right_of_eq_false (eq_false fun hc ↦ absurd hc.1 (by decide)),
    dite_eq_right_of_eq_false (eq_false (lt_irrefl _))⟩
/-- Bernstein-Zelevinsky Jacquet comultiplication $r(\Delta)$ on a Steinberg segment. -/
noncomputable def segCoprod (s : SteinbergSeg) :
    (Multiset SteinbergSeg × Multiset SteinbergSeg) →₀ ℕ :=
  ∑ j ∈ Finset.range (s.segLen + 1), Finsupp.single (upperSubseg s j, lowerSubseg s j) 1
/-- Curried bilinear extension of a binary operation to finitely supported combinations. -/
noncomputable def liftBilin {α β γ : Type*} (f : α → β → γ) :
    (α →₀ ℕ) →+ (β →₀ ℕ) →+ (γ →₀ ℕ) :=
  Finsupp.liftAddHom fun a ↦
    { toFun := fun c ↦ Finsupp.liftAddHom fun b ↦
        { toFun := fun d ↦ Finsupp.single (f a b) (c * d)
          map_zero' := by simp only [mul_zero, Finsupp.single_zero]
          map_add' := fun d₁ d₂ ↦ by rw [mul_add, Finsupp.single_add] }
      map_zero' := AddMonoidHom.ext fun y ↦ by
        induction y using Finsupp.induction_linear with
        | zero => simp only [map_zero]
        | add u v hu hv => simp only [map_add, hu, hv]
        | single b d => simp only [Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk,
            ZeroHom.coe_mk, zero_mul, Finsupp.single_zero, AddMonoidHom.zero_apply]
      map_add' := fun c₁ c₂ ↦ AddMonoidHom.ext fun y ↦ by
        induction y using Finsupp.induction_linear with
        | zero => simp only [map_zero]
        | add u v hu hv => simp only [map_add, AddMonoidHom.add_apply, hu, hv, add_add_add_comm]
        | single b d => simp only [Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk,
            ZeroHom.coe_mk, add_mul, Finsupp.single_add, AddMonoidHom.add_apply] }
/-- Basis evaluation formula for `liftBilin` on pairs of `Finsupp.single` elements. -/
@[scoped simp] theorem liftBilin_single {α β γ : Type*} (f : α → β → γ) (a : α) (c : ℕ)
    (b : β) (d : ℕ) :
    liftBilin f (Finsupp.single a c) (Finsupp.single b d) = Finsupp.single (f a b) (c * d) := by
  simp only [liftBilin, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
/-- Convolution product on the tensor-square multisegment module. -/
noncomputable def tensorMul (x y : (Multiset SteinbergSeg × Multiset SteinbergSeg) →₀ ℕ) :
    (Multiset SteinbergSeg × Multiset SteinbergSeg) →₀ ℕ :=
  liftBilin (fun p₁ p₂ ↦ (p₁.1 + p₂.1, p₁.2 + p₂.2)) x y
/-- Multiplicative Jacquet comultiplication on ordered segment lists via the Geometric Lemma. -/
noncomputable def msCoprod : List SteinbergSeg →
    (Multiset SteinbergSeg × Multiset SteinbergSeg) →₀ ℕ
  | [] => Finsupp.single (0, 0) 1
  | s :: tl => tensorMul (segCoprod s) (msCoprod tl)
/-- Counit normalization `msCoprod [] = single (0, 0) 1`. -/
@[scoped simp] theorem msCoprod_nil : msCoprod [] = Finsupp.single (0, 0) 1 := rfl
private theorem tensorMul_comm_assoc
    (x y z : (Multiset SteinbergSeg × Multiset SteinbergSeg) →₀ ℕ) :
    tensorMul (Finsupp.single (0, 0) 1) x = x ∧ tensorMul x (Finsupp.single (0, 0) 1) = x ∧
      tensorMul x y = tensorMul y x ∧
      tensorMul (tensorMul x y) z = tensorMul x (tensorMul y z) := by
  unfold tensorMul
  refine ⟨?_, ?_, ?_, ?_⟩
  · induction x using Finsupp.induction_linear with
    | zero => exact map_zero _
    | add u v hu hv => simp only [map_add, hu, hv]
    | single _ _ => simp only [liftBilin_single, zero_add, one_mul]
  · induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero, AddMonoidHom.zero_apply]
    | add u v hu hv => simp only [map_add, AddMonoidHom.add_apply, hu, hv]
    | single _ _ => simp only [liftBilin_single, add_zero, mul_one]
  · induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero, AddMonoidHom.zero_apply]
    | add u v hu hv => simp only [map_add, AddMonoidHom.add_apply, hu, hv]
    | single _ _ =>
      induction y using Finsupp.induction_linear with
      | zero => simp only [map_zero, AddMonoidHom.zero_apply]
      | add u v hu hv => simp only [map_add, AddMonoidHom.add_apply, hu, hv]
      | single _ _ => simp only [liftBilin_single, add_comm, mul_comm]
  · induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero, AddMonoidHom.zero_apply]
    | add u v hu hv => simp only [map_add, AddMonoidHom.add_apply, hu, hv]
    | single _ _ =>
      induction y using Finsupp.induction_linear with
      | zero => simp only [map_zero, AddMonoidHom.zero_apply]
      | add u v hu hv => simp only [map_add, AddMonoidHom.add_apply, hu, hv]
      | single _ _ =>
        induction z using Finsupp.induction_linear with
        | zero => simp only [map_zero]
        | add u v hu hv => simp only [map_add, hu, hv]
        | single _ _ => simp only [liftBilin_single, add_assoc, mul_assoc]
/-- Geometric-Lemma multiplicativity and permutation invariance of `msCoprod`. -/
theorem msCoprod_append (ms₁ ms₂ : List SteinbergSeg) :
    msCoprod (ms₁ ++ ms₂) = tensorMul (msCoprod ms₁) (msCoprod ms₂) ∧
      (ms₁.Perm ms₂ → msCoprod ms₁ = msCoprod ms₂) := by
  refine ⟨?_, fun hp ↦ ?_⟩
  · induction ms₁ with
    | nil => rw [List.nil_append, msCoprod_nil, (tensorMul_comm_assoc _ 0 0).1]
    | cons _ _ ih => simp only [List.cons_append, msCoprod, ih, (tensorMul_comm_assoc _ _ _).2.2.2]
  · induction hp with
    | nil => rfl
    | cons _ _ ih => simp only [msCoprod, ih]
    | swap x y _ =>
      simp only [msCoprod]
      rw [← (tensorMul_comm_assoc _ _ _).2.2.2,
        (tensorMul_comm_assoc (segCoprod y) (segCoprod x) 0).2.2.1,
        (tensorMul_comm_assoc _ _ _).2.2.2]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
/-- Well-defined Jacquet comultiplication on commutative multisegments via `Quot.liftOn`. -/
noncomputable def msCoprodMS (m : Multiset SteinbergSeg) :
    (Multiset SteinbergSeg × Multiset SteinbergSeg) →₀ ℕ :=
  Quot.liftOn m msCoprod fun l₁ l₂ hp ↦ (msCoprod_append l₁ l₂).2 hp
/-- Multiplicativity of `msCoprodMS` under multiset addition. -/
theorem msCoprodMS_add (m₁ m₂ : Multiset SteinbergSeg) :
    msCoprodMS (m₁ + m₂) = tensorMul (msCoprodMS m₁) (msCoprodMS m₂) := by
  rcases Quot.exists_rep m₁ with ⟨l₁, rfl⟩
  rcases Quot.exists_rep m₂ with ⟨l₂, rfl⟩
  exact (msCoprod_append l₁ l₂).1
/-- Left triple Jacquet iterate $(r \otimes \mathrm{id})$ on tensor-square elements. -/
noncomputable def assocLeft :
    ((Multiset SteinbergSeg × Multiset SteinbergSeg) →₀ ℕ) →+
      ((Multiset SteinbergSeg × Multiset SteinbergSeg × Multiset SteinbergSeg) →₀ ℕ) :=
  Finsupp.liftAddHom fun p ↦
    { toFun := fun c ↦ liftBilin (fun q m ↦ (q.1, q.2, m)) (msCoprodMS p.1) (Finsupp.single p.2 c)
      map_zero' := by simp only [Finsupp.single_zero, map_zero]
      map_add' := fun c₁ c₂ ↦ by rw [Finsupp.single_add, map_add] }
/-- Right triple Jacquet iterate $(\mathrm{id} \otimes r)$ on tensor-square elements. -/
noncomputable def assocRight :
    ((Multiset SteinbergSeg × Multiset SteinbergSeg) →₀ ℕ) →+
      ((Multiset SteinbergSeg × Multiset SteinbergSeg × Multiset SteinbergSeg) →₀ ℕ) :=
  Finsupp.liftAddHom fun p ↦
    { toFun := fun c ↦ liftBilin (fun m q ↦ (m, q.1, q.2)) (Finsupp.single p.1 c) (msCoprodMS p.2)
      map_zero' := by simp only [Finsupp.single_zero, map_zero, AddMonoidHom.zero_apply]
      map_add' := fun c₁ c₂ ↦ by rw [Finsupp.single_add, map_add, AddMonoidHom.add_apply] }
private def midSubseg (s : SteinbergSeg) (i j : ℕ) : Multiset SteinbergSeg :=
  if hm : i < j ∧ j ≤ s.segLen then
    {⟨s.cuspLine, s.cuspDeg, s.hDeg, s.baseExp + ((s.segLen - j : ℕ) : ℤ), j - i, by omega⟩}
  else 0
/-- Coassociativity $(r \otimes \mathrm{id}) r = (\mathrm{id} \otimes r) r$ on segments. -/
theorem segCoprod_coassoc (s : SteinbergSeg) :
    assocLeft (segCoprod s) = assocRight (segCoprod s) := by
  have hSng : ∀ u : SteinbergSeg, msCoprodMS {u} = segCoprod u :=
    fun u ↦ (tensorMul_comm_assoc (segCoprod u) 0 0).2.1
  have hmDiag : ∀ k : ℕ, midSubseg s k k = 0 :=
    fun _ ↦ dite_eq_right_of_eq_false (eq_false fun hc ↦ lt_irrefl _ hc.1)
  have hL : assocLeft (segCoprod s) =
      ∑ j ∈ Finset.range (s.segLen + 1), ∑ i ∈ Finset.range (j + 1),
        Finsupp.single (upperSubseg s i, midSubseg s i j, lowerSubseg s j) 1 := by
    unfold segCoprod assocLeft
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hjR ↦ ?_
    have hjLe : j ≤ s.segLen := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjR)
    simp only [Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases hjPos : 1 ≤ j
    · rw [show upperSubseg s j = {⟨s.cuspLine, s.cuspDeg, s.hDeg,
          s.baseExp + ((s.segLen - j : ℕ) : ℤ), j, hjPos⟩} from
        dite_eq_left_of_eq_true (eq_true ⟨hjPos, hjLe⟩), hSng]
      let φ := (liftBilin fun (q : Multiset SteinbergSeg × Multiset SteinbergSeg) m ↦
        (q.1, q.2, m)).flip (Finsupp.single (lowerSubseg s j) 1)
      change φ (segCoprod _) = _
      unfold segCoprod
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hiR ↦ ?_
      have hiLe : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hiR)
      dsimp only [φ, AddMonoidHom.flip_apply]
      rw [liftBilin_single, mul_one]
      congr 2
      · unfold upperSubseg
        by_cases hi1 : 1 ≤ i
        · rw [dite_eq_left_of_eq_true (eq_true ⟨hi1, hiLe⟩),
            dite_eq_left_of_eq_true (eq_true ⟨hi1, le_trans hiLe hjLe⟩)]
          have hb : s.baseExp + ↑(s.segLen - j) + ↑(j - i) = s.baseExp + ↑(s.segLen - i) := by omega
          exact congrArg singleton (steinbergSeg_ext rfl rfl hb rfl)
        · rw [dite_eq_right_of_eq_false (eq_false fun hc ↦ hi1 hc.1),
            dite_eq_right_of_eq_false (eq_false fun hc ↦ hi1 hc.1)]
      · congr 1
        unfold lowerSubseg midSubseg
        simp only
        by_cases hij : i < j
        · rw [dite_eq_left_of_eq_true (eq_true hij), dite_eq_left_of_eq_true (eq_true ⟨hij, hjLe⟩)]
        · rw [dite_eq_right_of_eq_false (eq_false hij),
            dite_eq_right_of_eq_false (eq_false fun hc ↦ hij hc.1)]
    · obtain rfl : j = 0 := by omega
      rw [(subseg_endpoints s).1]
      change liftBilin _ (Finsupp.single (0, 0) 1) (Finsupp.single (lowerSubseg s 0) 1) = _
      rw [liftBilin_single, mul_one, Finset.range_one, Finset.sum_singleton,
        (subseg_endpoints s).1, hmDiag 0]
  have hR : assocRight (segCoprod s) =
      ∑ i ∈ Finset.range (s.segLen + 1), ∑ m ∈ Finset.range (s.segLen - i + 1),
        Finsupp.single (upperSubseg s i, midSubseg s i (i + m), lowerSubseg s (i + m)) 1 := by
    unfold segCoprod assocRight
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hiR ↦ ?_
    have hiLe : i ≤ s.segLen := Nat.lt_succ_iff.mp (Finset.mem_range.mp hiR)
    simp only [Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases hiLt : i < s.segLen
    · rw [show lowerSubseg s i = {⟨s.cuspLine, s.cuspDeg, s.hDeg, s.baseExp,
          s.segLen - i, by omega⟩} from dite_eq_left_of_eq_true (eq_true hiLt), hSng]
      unfold segCoprod
      rw [map_sum]
      refine Finset.sum_congr rfl fun m hmR ↦ ?_
      have hmLe : m ≤ s.segLen - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmR)
      rw [liftBilin_single, mul_one]
      congr 3
      · unfold upperSubseg midSubseg
        simp only [Nat.add_sub_cancel_left]
        by_cases hm1 : 1 ≤ m
        · rw [dite_eq_left_of_eq_true (eq_true ⟨hm1, hmLe⟩),
            dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega⟩)]
          have hb : s.baseExp + ↑(s.segLen - i - m) = s.baseExp + ↑(s.segLen - (i + m)) := by omega
          exact congrArg singleton (steinbergSeg_ext rfl rfl hb rfl)
        · rw [dite_eq_right_of_eq_false (eq_false fun hc ↦ hm1 hc.1),
            dite_eq_right_of_eq_false (eq_false fun hc ↦ hm1 (by omega))]
      · unfold lowerSubseg
        simp only
        by_cases hmi : m < s.segLen - i
        · rw [dite_eq_left_of_eq_true (eq_true hmi),
            dite_eq_left_of_eq_true (eq_true (by omega : i + m < s.segLen))]
          exact congrArg singleton (steinbergSeg_ext rfl rfl rfl (Nat.sub_sub s.segLen i m))
        · rw [dite_eq_right_of_eq_false (eq_false hmi),
            dite_eq_right_of_eq_false (eq_false (by omega : ¬ i + m < s.segLen))]
    · obtain rfl : i = s.segLen := by omega
      rw [(subseg_endpoints s).2, Nat.sub_self, Finset.range_one, Finset.sum_singleton, add_zero,
        (subseg_endpoints s).2, hmDiag s.segLen]
      change liftBilin _ (Finsupp.single (upperSubseg s s.segLen) 1) (Finsupp.single (0, 0) 1) = _
      rw [liftBilin_single, mul_one]
  rw [hL, hR, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2⟩)
    (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega) ?_ ?_
    (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      rw [show p.2 + (p.1 - p.2) = p.1 by omega])
  · intro a₁ ha₁ a₂ ha₂ hEq
    simp only [Finset.mem_sigma, Finset.mem_range] at ha₁ ha₂
    simp only [Sigma.mk.injEq] at hEq
    have hdiff : a₁.1 - a₁.2 = a₂.1 - a₂.2 := eq_of_heq hEq.2
    exact Sigma.ext (by omega) (heq_of_eq hEq.1)
  · intro b hb
    simp only [Finset.mem_sigma, Finset.mem_range] at hb
    refine ⟨⟨b.1 + b.2, b.1⟩, ?_, Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left b.1 b.2))⟩
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
/-- Coassociativity $(r \otimes \mathrm{id}) r = (\mathrm{id} \otimes r) r$ of `msCoprod`. -/
theorem msCoprod_coassoc (ms : List SteinbergSeg) :
    assocLeft (msCoprod ms) = assocRight (msCoprod ms) := by
  let g3 := fun (t₁ t₂ : Multiset SteinbergSeg × Multiset SteinbergSeg × Multiset SteinbergSeg) ↦
    (t₁.1 + t₂.1, t₁.2.1 + t₂.2.1, t₁.2.2 + t₂.2.2)
  have hLmul (x y : (Multiset SteinbergSeg × Multiset SteinbergSeg) →₀ ℕ) :
      assocLeft (tensorMul x y) = liftBilin g3 (assocLeft x) (assocLeft y) := by
    unfold tensorMul
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero, AddMonoidHom.zero_apply]
    | add a b ha hb => simp only [map_add, AddMonoidHom.add_apply, ha, hb]
    | single p₁ c₁ =>
      induction y using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add, ha, hb]
      | single p₂ c₂ =>
        simp only [liftBilin_single, assocLeft, Finsupp.liftAddHom_apply_single,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk, msCoprodMS_add, tensorMul]
        induction msCoprodMS p₁.1 using Finsupp.induction_linear with
        | zero => simp only [map_zero, AddMonoidHom.zero_apply]
        | add a b ha hb => simp only [map_add, AddMonoidHom.add_apply, ha, hb]
        | single q₁ d₁ =>
          induction msCoprodMS p₂.1 using Finsupp.induction_linear with
          | zero => simp only [map_zero, AddMonoidHom.zero_apply]
          | add a b ha hb => simp only [map_add, AddMonoidHom.add_apply, ha, hb]
          | single q₂ d₂ =>
            simp only [liftBilin_single]
            exact congrArg _ (by ring)
  have hRmul (x y : (Multiset SteinbergSeg × Multiset SteinbergSeg) →₀ ℕ) :
      assocRight (tensorMul x y) = liftBilin g3 (assocRight x) (assocRight y) := by
    unfold tensorMul
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero, AddMonoidHom.zero_apply]
    | add a b ha hb => simp only [map_add, AddMonoidHom.add_apply, ha, hb]
    | single p₁ c₁ =>
      induction y using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add, ha, hb]
      | single p₂ c₂ =>
        simp only [liftBilin_single, assocRight, Finsupp.liftAddHom_apply_single,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk, msCoprodMS_add, tensorMul]
        induction msCoprodMS p₁.2 using Finsupp.induction_linear with
        | zero => simp only [map_zero, AddMonoidHom.zero_apply]
        | add a b ha hb => simp only [map_add, AddMonoidHom.add_apply, ha, hb]
        | single q₁ d₁ =>
          induction msCoprodMS p₂.2 using Finsupp.induction_linear with
          | zero => simp only [map_zero]
          | add a b ha hb => simp only [map_add, ha, hb]
          | single q₂ d₂ =>
            simp only [liftBilin_single]
            exact congrArg _ (by ring)
  induction ms with
  | nil =>
    simp only [msCoprod, assocLeft, assocRight, Finsupp.liftAddHom_apply_single,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    change liftBilin _ (Finsupp.single (0, 0) 1) _ = liftBilin _ _ (Finsupp.single (0, 0) 1)
    rw [liftBilin_single, liftBilin_single]
  | cons s tl ih => simp only [msCoprod, hLmul, hRmul, segCoprod_coassoc, ih]
/-! ### Section 4: Elementary Linking Closure, Standard Commutation, and Zelevinsky's Theorem -/
/-- Multiset-level cuspidal support of a multisegment. -/
def msSupportMS (m : Multiset SteinbergSeg) : Multiset (ℕ × ℕ × ℤ) := (m.map segSupport).sum
/-- Explicit multiset-sum formula for `msSupportMS`. -/
theorem msSupportMS_def (m : Multiset SteinbergSeg) :
    msSupportMS m = (m.map segSupport).sum := rfl
/-- Multiset-level quadratic concentration potential $Q(\mathfrak{m})$. -/
def quadPotMS (m : Multiset SteinbergSeg) : ℕ := (m.map fun s ↦ s.segLen ^ 2).sum
/-- Compatibility of `msSupportMS` and `quadPotMS` with `Multiset.ofList`. -/
theorem ms_ofList_bridge (ms : List SteinbergSeg) :
    msSupportMS (Multiset.ofList ms) = msSupport ms ∧
      quadPotMS (Multiset.ofList ms) = quadPot ms :=
  ⟨by simp only [msSupportMS, msSupport, Multiset.map_coe, Multiset.sum_coe],
    by simp only [quadPotMS, quadPot, Multiset.map_coe, Multiset.sum_coe]⟩
/-- Single Zelevinsky elementary-linking step replacing $\{s_1, s_2\}$ by `linkPairList s₁ s₂`. -/
def ElemLinkStep (m n : Multiset SteinbergSeg) : Prop :=
  ∃ s₁ s₂ rest, SegLinked s₁ s₂ ∧ m = rest + (s₁ ::ₘ {s₂}) ∧
    n = rest + Multiset.ofList (linkPairList s₁ s₂)
/-- Computable finite set of all multisegments reachable from `m` in one elementary linking step. -/
def oneStepSet (m : Multiset SteinbergSeg) : Finset (Multiset SteinbergSeg) :=
  m.toFinset.biUnion fun s₁ ↦
    ((m.erase s₁).toFinset.filter fun s₂ ↦ SegLinked s₁ s₂).image fun s₂ ↦
      (m.erase s₁).erase s₂ + Multiset.ofList (linkPairList s₁ s₂)
/-- Exact characterization `n ∈ oneStepSet m ↔ ElemLinkStep m n`. -/
theorem mem_oneStepSet_iff (m n : Multiset SteinbergSeg) :
    n ∈ oneStepSet m ↔ ElemLinkStep m n := by
  unfold oneStepSet ElemLinkStep
  simp only [Finset.mem_biUnion, Multiset.mem_toFinset, Finset.mem_image, Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rintro ⟨s₁, hs₁, s₂, ⟨hs₂, hLink⟩, rfl⟩
    refine ⟨s₁, s₂, (m.erase s₁).erase s₂, hLink, ?_, rfl⟩
    have he2 : (m.erase s₁).erase s₂ + {s₂} = m.erase s₁ := by
      rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hs₂]
    have he1 : m.erase s₁ + {s₁} = m := by
      rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hs₁]
    calc
      m = m.erase s₁ + {s₁} := he1.symm
      _ = ((m.erase s₁).erase s₂ + {s₂}) + {s₁} := by rw [he2]
      _ = (m.erase s₁).erase s₂ + (s₁ ::ₘ {s₂}) :=
        (add_assoc _ _ _).trans (congrArg _ (Multiset.pair_comm s₂ s₁))
  · rintro ⟨s₁, s₂, rest, hLink, rfl, rfl⟩
    have her1 : (rest + (s₁ ::ₘ {s₂})).erase s₁ = rest + {s₂} := by
      rw [show rest + (s₁ ::ₘ {s₂}) = s₁ ::ₘ (rest + {s₂}) by
        rw [← Multiset.singleton_add, add_comm rest ({s₁} + {s₂}), add_assoc, add_comm {s₂} rest,
          Multiset.singleton_add], Multiset.erase_cons_head]
    refine ⟨s₁, Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self s₁ {s₂})), s₂,
      ⟨her1 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self s₂)), hLink⟩, ?_⟩
    rw [her1, add_comm rest {s₂}, Multiset.singleton_add, Multiset.erase_cons_head]
/-- Ground elementary-linking step and ambient rank on the three canonical segments. -/
theorem elemLinkStep_ground : glRank segLine4Base2 = 15 ∧
    ElemLinkStep (segLine1BaseNeg2 ::ₘ {segLine1BaseNeg1})
      (Multiset.ofList (linkPairList segLine1BaseNeg2 segLine1BaseNeg1)) :=
  ⟨by decide, ⟨segLine1BaseNeg2, segLine1BaseNeg1, 0, Or.inl ground_seg_linked.1,
    (zero_add _).symm, (zero_add _).symm⟩⟩
/-- Support conservation, jump $\Delta Q \ge 2$, and Cauchy bound across `ElemLinkStep`. -/
theorem elemLinkStep_invar {m n : Multiset SteinbergSeg} (h : ElemLinkStep m n) :
    msSupportMS n = msSupportMS m ∧ quadPotMS m + 2 ≤ quadPotMS n ∧
      quadPotMS n ≤ (msSupportMS n).card ^ 2 := by
  rcases h with ⟨s₁, s₂, rest, hLink, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold msSupportMS
    rw [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe,
      (support_linkPair hLink).1, Multiset.map_add, Multiset.sum_add, Multiset.map_cons,
      Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  · unfold quadPotMS
    rw [Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, Multiset.map_add, Multiset.sum_add,
      Multiset.map_coe, Multiset.sum_coe]
    have hge := (quadPot_linkPair_eq hLink).2
    unfold quadPot at hge
    omega
  · rcases Quot.exists_rep (rest + Multiset.ofList (linkPairList s₁ s₂)) with ⟨l, hl⟩
    exact hl ▸ quadPot_le_card_sq l
/-- `oneStepSet` on `Multiset.ofList ms` is empty if and only if `ms` is pairwise unlinked. -/
theorem oneStepSet_empty_iff (ms : List SteinbergSeg) :
    oneStepSet (Multiset.ofList ms) = ∅ ↔ ms.Pairwise fun a b ↦ ¬ SegLinked a b := by
  have hall : (∀ s₁ ∈ ms, ∀ s₂ ∈ ms, ¬ SegLinked s₁ s₂) ↔
      ms.Pairwise fun a b ↦ ¬ SegLinked a b := by
    induction ms with
    | nil => simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil]
    | cons a tl ih =>
      rw [List.pairwise_cons]
      simp only [List.mem_cons]
      refine ⟨fun h ↦ ⟨fun b hb ↦ h a (Or.inl rfl) b (Or.inr hb),
          ih.mp fun u hu v hv ↦ h u (Or.inr hu) v (Or.inr hv)⟩,
        fun ⟨ha, htl⟩ u hu v hv ↦ ?_⟩
      rcases hu with rfl | hu
      · exact hv.elim (fun hEq ↦ hEq ▸ segLinked_irrefl u) (ha v)
      · exact hv.elim (fun hEq hL ↦ ha u hu (segLinked_symm (hEq ▸ hL))) ((ih.mpr htl) u hu v)
  rw [← hall, Finset.eq_empty_iff_forall_notMem]
  simp only [oneStepSet, Finset.mem_biUnion, Multiset.mem_toFinset, Finset.mem_image,
    Finset.mem_filter, Multiset.mem_coe]
  refine ⟨fun h s₁ hs₁ s₂ hs₂ hL ↦ ?_, fun h _ ⟨s₁, hs₁, s₂, ⟨hs₂, hL⟩, _⟩ ↦
    h s₁ hs₁ s₂ (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hs₂)) hL⟩
  by_cases hEq : s₂ = s₁
  · exact segLinked_irrefl s₁ (hEq ▸ hL)
  · exact h _ ⟨s₁, hs₁, s₂, ⟨(Multiset.mem_erase_of_ne hEq).mpr (Multiset.mem_coe.mpr hs₂), hL⟩,
      rfl⟩
/-- Finite elementary-linking closure $\mathrm{elemLinkSet}(\mathfrak{m})$. -/
def elemLinkSet (m : Multiset SteinbergSeg) : Finset (Multiset SteinbergSeg) :=
  insert m ((oneStepSet m).attach.biUnion fun x ↦ elemLinkSet x.1)
termination_by (msSupportMS m).card ^ 2 - quadPotMS m
decreasing_by
  rcases elemLinkStep_invar ((mem_oneStepSet_iff m x.1).mp x.2) with ⟨hsup, hpot, hbd⟩
  rw [hsup] at hbd ⊢
  omega
/-- Reflexive containment `m ∈ elemLinkSet m`. -/
theorem self_mem_elemLinkSet (m : Multiset SteinbergSeg) : m ∈ elemLinkSet m :=
  elemLinkSet.eq_1 m ▸ Finset.mem_insert_self m _
/-- Exact equivalence `n ∈ elemLinkSet m ↔ Relation.ReflTransGen ElemLinkStep m n`. -/
theorem mem_elemLinkSet_iff (m n : Multiset SteinbergSeg) :
    n ∈ elemLinkSet m ↔ Relation.ReflTransGen ElemLinkStep m n := by
  refine ⟨fun hmem ↦ ?_, fun hrt ↦ ?_⟩
  · induction m using WellFounded.induction
      (InvImage.wf (fun x : Multiset SteinbergSeg ↦ (msSupportMS x).card ^ 2 - quadPotMS x)
        wellFounded_lt) generalizing n with
    | h m ih =>
      rw [elemLinkSet, Finset.mem_insert, Finset.mem_biUnion] at hmem
      rcases hmem with rfl | ⟨⟨k, hk⟩, _, hnk⟩
      · exact Relation.ReflTransGen.refl
      · have hstep := (mem_oneStepSet_iff m k).mp hk
        rcases elemLinkStep_invar hstep with ⟨hsup, hpot, hbd⟩
        have hlt : (msSupportMS k).card ^ 2 - quadPotMS k <
            (msSupportMS m).card ^ 2 - quadPotMS m := by
          rw [hsup] at hbd ⊢
          omega
        exact Relation.ReflTransGen.head hstep (ih k hlt n hnk)
  · induction hrt using Relation.ReflTransGen.head_induction_on with
    | refl => exact self_mem_elemLinkSet n
    | head hstep _ ih =>
      rw [elemLinkSet]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨⟨_, (mem_oneStepSet_iff _ _).mpr hstep⟩, Finset.mem_attach _ _, ih⟩)
/-- `elemLinkSet` collapses to `{m}` if and only if `ms` is pairwise unlinked. -/
theorem elemLinkSet_eq_sng (ms : List SteinbergSeg) :
    elemLinkSet (Multiset.ofList ms) = {Multiset.ofList ms} ↔
      ms.Pairwise fun a b ↦ ¬ SegLinked a b := by
  rw [← oneStepSet_empty_iff]
  refine ⟨fun hEq ↦ Finset.eq_empty_iff_forall_notMem.mpr fun n hn ↦ ?_, fun hEmpty ↦ ?_⟩
  · have hstep := (mem_oneStepSet_iff _ _).mp hn
    have hmem : n ∈ elemLinkSet (Multiset.ofList ms) :=
      (mem_elemLinkSet_iff _ _).mpr (Relation.ReflTransGen.single hstep)
    rw [hEq, Finset.mem_singleton] at hmem
    have hpot := (elemLinkStep_invar hstep).2.1
    rw [hmem] at hpot
    omega
  · rw [elemLinkSet]
    ext n
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
      hEmpty, Finset.notMem_empty, IsEmpty.exists_iff, exists_false, or_false, Finset.mem_singleton]
/-- Langlands standard order (`∀ i < j, ¬ SegPrecedes ms[i] ms[j]`). -/
def IsStdOrder (ms : List SteinbergSeg) : Prop := ms.Pairwise fun a b ↦ ¬ SegPrecedes a b
/-- Explicit pairwise characterization of `IsStdOrder`. -/
theorem isStdOrder_def (ms : List SteinbergSeg) :
    IsStdOrder ms = (ms.Pairwise fun a b ↦ ¬ SegPrecedes a b) := rfl
/-- Decidability of Langlands standard order `IsStdOrder`. -/
scoped instance instDecIsStdOrder : DecidablePred IsStdOrder := fun ms ↦
  inferInstanceAs (Decidable (ms.Pairwise fun a b ↦ ¬ SegPrecedes a b))
/-- Single braid-commutation step swapping an adjacent unlinked pair `(a, b)`. -/
def AdjUnlinkedStep (ms₁ ms₂ : List SteinbergSeg) : Prop :=
  ∃ l₁ a b l₂, ¬ SegLinked a b ∧ ms₁ = l₁ ++ [a, b] ++ l₂ ∧ ms₂ = l₁ ++ [b, a] ++ l₂
/-- Equivalence relation generated by swaps of adjacent unlinked segments. -/
def AdjUnlinkedEqv (a b : List SteinbergSeg) : Prop := Relation.EqvGen AdjUnlinkedStep a b
private theorem isStdOrder_swap_imp {l₁ l₂ : List SteinbergSeg} {a b : SteinbergSeg}
    (hunl : ¬ SegLinked a b) (h : IsStdOrder (l₁ ++ [a, b] ++ l₂)) :
    IsStdOrder (l₁ ++ [b, a] ++ l₂) := by
  unfold IsStdOrder at h ⊢
  rw [List.append_assoc, List.pairwise_append] at h ⊢
  rcases h with ⟨hl₁, hab₂, hcross⟩
  simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons] at hab₂ hcross ⊢
  rcases hab₂ with ⟨ha, hb, hl₂⟩
  refine ⟨hl₁, ⟨fun z hz ↦ hz.elim (fun hEq hp ↦ hunl (Or.inr (hEq ▸ hp))) (hb z),
    fun z hz ↦ ha z (Or.inr hz), hl₂⟩, fun u hu v hv ↦ hcross u hu v ?_⟩
  rcases hv with rfl | rfl | hv
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr hv)
/-- Invariance of `IsStdOrder` under `AdjUnlinkedStep` and `AdjUnlinkedEqv`. -/
theorem adjUnlinked_stdOrder (ms₁ ms₂ : List SteinbergSeg) :
    (AdjUnlinkedStep ms₁ ms₂ → AdjUnlinkedEqv ms₁ ms₂) ∧
      (AdjUnlinkedEqv ms₁ ms₂ → (IsStdOrder ms₁ ↔ IsStdOrder ms₂)) := by
  refine ⟨fun h ↦ Relation.EqvGen.rel _ _ h, fun h ↦ ?_⟩
  induction h with
  | rel _ _ hs =>
    rcases hs with ⟨l₁, a, b, l₂, hunl, rfl, rfl⟩
    exact ⟨isStdOrder_swap_imp hunl, isStdOrder_swap_imp fun hba ↦ hunl (segLinked_symm hba)⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
private theorem adjUnlinked_cons (u : SteinbergSeg) {p q : List SteinbergSeg}
    (hpq : AdjUnlinkedEqv p q) : AdjUnlinkedEqv (u :: p) (u :: q) := by
  induction hpq with
  | rel _ _ hs =>
    rcases hs with ⟨m₁, c, d, m₂, hcd, rfl, rfl⟩
    exact Relation.EqvGen.rel _ _ ⟨u :: m₁, c, d, m₂, hcd, rfl, rfl⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
private theorem exists_adj_linked_aux (ms : List SteinbergSeg)
    (hLink : ¬ ms.Pairwise fun a b ↦ ¬ SegLinked a b) :
    ∃ l₁ a b l₂, AdjUnlinkedEqv ms (l₁ ++ [a, b] ++ l₂) ∧ SegLinked a b := by
  induction ms using WellFounded.induction (InvImage.wf List.length wellFounded_lt) with
  | h ms ih =>
    rcases ms with _ | ⟨x, tl⟩
    · exact absurd List.Pairwise.nil hLink
    · by_cases htl : tl.Pairwise fun a b ↦ ¬ SegLinked a b
      · have hex : ∃ y ∈ tl, SegLinked x y := by
          by_contra hAll
          push Not at hAll
          exact hLink (List.pairwise_cons.mpr ⟨hAll, htl⟩)
        rcases tl with _ | ⟨u, rest⟩
        · rcases hex with ⟨_, hmem, _⟩
          cases hmem
        · by_cases hxu : SegLinked x u
          · exact ⟨[], x, u, rest, Relation.EqvGen.refl _, hxu⟩
          · have hL' : ¬ (x :: rest).Pairwise fun a b ↦ ¬ SegLinked a b := fun hpw ↦ by
              rcases hex with ⟨y, hy, hxy⟩
              exact (List.mem_cons.mp hy).elim (fun hEq ↦ hxu (hEq ▸ hxy))
                (fun hyr ↦ (List.pairwise_cons.mp hpw).1 y hyr hxy)
            rcases ih (x :: rest) (Nat.lt_succ_self _) hL' with ⟨l₁, a, b, l₂, heqv, hab⟩
            exact ⟨u :: l₁, a, b, l₂, Relation.EqvGen.trans _ _ _
              (Relation.EqvGen.rel _ _ ⟨[], x, u, rest, hxu, rfl, rfl⟩)
              (adjUnlinked_cons u heqv), hab⟩
      · rcases ih tl (Nat.lt_succ_self _) htl with ⟨l₁, a, b, l₂, heqv, hab⟩
        exact ⟨x :: l₁, a, b, l₂, adjUnlinked_cons x heqv, hab⟩
/-- Every standard-ordered linked list commutes via unlinked swaps to an adjacent linked pair. -/
theorem std_adj_linked_comm {ms : List SteinbergSeg}
    (hStd : IsStdOrder ms) (hLink : ¬ ms.Pairwise fun a b ↦ ¬ SegLinked a b) :
    ∃ l₁ a b l₂, AdjUnlinkedEqv ms (l₁ ++ [a, b] ++ l₂) ∧
      IsStdOrder (l₁ ++ [a, b] ++ l₂) ∧ SegLinked a b := by
  rcases exists_adj_linked_aux ms hLink with ⟨l₁, a, b, l₂, heqv, hab⟩
  exact ⟨l₁, a, b, l₂, heqv, ((adjUnlinked_stdOrder _ _).2 heqv).mp hStd, hab⟩
/-- Ordered normalized parabolic induction chain $\Delta_1 \times \dots \times \Delta_t$. -/
structure IndChain where
  /-- Ambient non-Archimedean local valuation scale. -/
  valScale : PadicValScale
  /-- Ordered tuple of Steinberg segments specifying normalized parabolic induction. -/
  segs : List SteinbergSeg
/-- Ground Borel chain $[0] \times [1] \times [2]$ on $\mathrm{GL}_3$ over `padicScaleQ9Ram2`. -/
def indBorelGl3Q9 : IndChain := ⟨padicScaleQ9Ram2,
  [mkUnitSeg 2 1 (by decide) 0, mkUnitSeg 2 1 (by decide) 1, mkUnitSeg 2 1 (by decide) 2]⟩
/-- Ground pairwise-unlinked induction chain on $\mathrm{GL}_{21}$ over `padicScaleQ3`. -/
def indUnlinkedGl21Q3 : IndChain := ⟨padicScaleQ3, [segLine1BaseNeg2, segLine4Base2]⟩
/-- Default inhabited instance on `IndChain` witnessed by `indBorelGl3Q9`. -/
scoped instance instInhabIndChain : Inhabited IndChain := ⟨indBorelGl3Q9⟩
/-- Total ambient $\mathrm{GL}$-rank of an ordered parabolic induction chain. -/
def indRank (c : IndChain) : ℕ := msRank c.segs
/-- Unramified central-character norm scale of an ordered parabolic induction chain. -/
noncomputable def indCentralScale (c : IndChain) : ℝ :=
  scaleDetNorm c.valScale (((msSupport c.segs).map fun p ↦ (p.2.1 : ℤ) * p.2.2).sum)
/-- Elementary-linking Grothendieck constituent indicator in `Finsupp (Multiset SteinbergSeg) ℕ`. -/
noncomputable def indJhClass (c : IndChain) : Multiset SteinbergSeg →₀ ℕ :=
  ∑ n ∈ elemLinkSet (Multiset.ofList c.segs), Finsupp.single n 1
/-- Elementary-linking Jordan-Hölder constituent count of an ordered induction chain. -/
def indJhLen (c : IndChain) : ℕ := (elemLinkSet (Multiset.ofList c.segs)).card
/-- Irreducibility predicate (`indJhLen c = 1`) for an ordered parabolic induction chain. -/
def IsIndIrred (c : IndChain) : Prop := indJhLen c = 1
/-- Ordered unique irreducible cosocle multisegment of $\Delta_1 \times \Delta_2$. -/
def twoSegCosocle (s₁ s₂ : SteinbergSeg) : Multiset SteinbergSeg :=
  if SegPrecedes s₁ s₂ then Multiset.ofList (linkPairList s₁ s₂) else s₁ ::ₘ {s₂}
/-- Ordered unique irreducible socle multisegment of $\Delta_1 \times \Delta_2$. -/
def twoSegSocle (s₁ s₂ : SteinbergSeg) : Multiset SteinbergSeg :=
  if SegPrecedes s₂ s₁ then Multiset.ofList (linkPairList s₁ s₂) else s₁ ::ₘ {s₂}
/-- Canonical isomorphism of ordered parabolic induction chains via adjacent unlinked swaps. -/
def IndIso (c₁ c₂ : IndChain) : Prop := c₁.valScale = c₂.valScale ∧ AdjUnlinkedEqv c₁.segs c₂.segs
private theorem adjUnlinkedEqv_perm {ms₁ ms₂ : List SteinbergSeg} (h : AdjUnlinkedEqv ms₁ ms₂) :
    ms₁.Perm ms₂ := by
  induction h with
  | rel _ _ hs =>
    rcases hs with ⟨l₁, a, b, l₂, _, rfl, rfl⟩
    simp only [List.append_assoc]
    exact List.Perm.append_left l₁ (List.Perm.swap b a l₂)
  | refl _ => exact List.Perm.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
/-- Augmentation sum and invariance of rank, central scale, and `indJhClass` under `IndIso`. -/
theorem indIso_pres_invar (c₁ c₂ : IndChain) :
    (indJhClass c₁).sum (fun _ k ↦ k) = indJhLen c₁ ∧
      (IndIso c₁ c₂ → indRank c₁ = indRank c₂ ∧ indCentralScale c₁ = indCentralScale c₂ ∧
        indJhClass c₁ = indJhClass c₂) := by
  refine ⟨?_, fun ⟨hv, heqv⟩ ↦ ?_⟩
  · unfold indJhClass indJhLen
    let aug : (Multiset SteinbergSeg →₀ ℕ) →+ ℕ := Finsupp.liftAddHom fun _ ↦ AddMonoidHom.id ℕ
    change aug _ = _
    rw [map_sum]
    simp only [aug, Finsupp.liftAddHom_apply_single, AddMonoidHom.id_apply, Finset.sum_const,
      smul_eq_mul, mul_one]
  · have hp := adjUnlinkedEqv_perm heqv
    exact ⟨(ms_invar_perm hp).1, by simp only [indCentralScale, hv, (ms_invar_perm hp).2.1],
      by simp only [indJhClass, Multiset.coe_eq_coe.mpr hp]⟩
/-- Zelevinsky's irreducibility theorem: `c` is irreducible iff `c.segs` is pairwise unlinked. -/
theorem zelevinsky_irred_iff (c : IndChain) :
    IsIndIrred c ↔ c.segs.Pairwise fun a b ↦ ¬ SegLinked a b := by
  unfold IsIndIrred indJhLen
  have hmem := self_mem_elemLinkSet (Multiset.ofList c.segs)
  rw [Finset.card_eq_one]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hp ↦ ⟨Multiset.ofList c.segs, (elemLinkSet_eq_sng c.segs).mpr hp⟩⟩
  exact (elemLinkSet_eq_sng c.segs).mp ((Finset.mem_singleton.mp (ha ▸ hmem)) ▸ ha)
/-- Zelevinsky's two-segment irreducibility and commutativity criteria. -/
theorem two_seg_comm_iff (v : PadicValScale) (s₁ s₂ : SteinbergSeg) :
    (IsIndIrred ⟨v, [s₁, s₂]⟩ ↔ ¬ SegLinked s₁ s₂) ∧
      ((IndIso ⟨v, [s₁, s₂]⟩ ⟨v, [s₂, s₁]⟩ ∧
        twoSegCosocle s₁ s₂ = twoSegCosocle s₂ s₁ ∧
        twoSegSocle s₁ s₂ = twoSegSocle s₂ s₁) ↔ ¬ SegLinked s₁ s₂) := by
  refine ⟨by simp only [zelevinsky_irred_iff, List.pairwise_cons, List.mem_singleton, forall_eq,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true], ⟨?_, ?_⟩⟩
  · rintro ⟨_, hCos, _⟩ hLink
    unfold twoSegCosocle at hCos
    have hneq : ∀ a b : SteinbergSeg, SegLinked a b →
        Multiset.ofList (linkPairList a b) ≠ b ::ₘ {a} := fun a b hab hEq ↦ by
      have hpot := congrArg quadPotMS hEq
      unfold quadPotMS at hpot
      rw [Multiset.map_coe, Multiset.sum_coe, Multiset.map_cons, Multiset.map_singleton,
        Multiset.sum_cons, Multiset.sum_singleton] at hpot
      have hge := (quadPot_linkPair_eq hab).2
      unfold quadPot at hge
      omega
    rcases hLink with hp | hp
    · simp only [hp, segPrecedes_asymm hp, ite_true, ite_false] at hCos
      exact hneq s₁ s₂ (Or.inl hp) hCos
    · simp only [segPrecedes_asymm hp, hp, ite_true, ite_false] at hCos
      exact hneq s₂ s₁ (Or.inl hp) hCos.symm
  · intro hunl
    have hn12 : ¬ SegPrecedes s₁ s₂ := fun h ↦ hunl (Or.inl h)
    have hn21 : ¬ SegPrecedes s₂ s₁ := fun h ↦ hunl (Or.inr h)
    refine ⟨⟨rfl, Relation.EqvGen.rel _ _ ⟨[], s₁, s₂, [], hunl, rfl, rfl⟩⟩, ?_, ?_⟩
    · simp only [twoSegCosocle, hn12, hn21, ite_false]
      exact Multiset.pair_comm s₁ s₂
    · simp only [twoSegSocle, hn21, hn12, ite_false]
      exact Multiset.pair_comm s₁ s₂
private def pairOrderCount (s₁ s₂ : SteinbergSeg) : List SteinbergSeg → ℕ
  | [] => 0
  | x :: tl => (if x = s₁ then tl.count s₂ else 0) + pairOrderCount s₁ s₂ tl
private theorem pairOrderCount_append (s₁ s₂ : SteinbergSeg) (l₁ l₂ : List SteinbergSeg) :
    pairOrderCount s₁ s₂ (l₁ ++ l₂) =
      pairOrderCount s₁ s₂ l₁ + pairOrderCount s₁ s₂ l₂ + l₁.count s₁ * l₂.count s₂ := by
  induction l₁ with
  | nil => simp only [List.nil_append, pairOrderCount, List.count_nil, zero_mul, zero_add, add_zero]
  | cons x tl ih =>
    simp only [List.cons_append, pairOrderCount, ih, List.count_append, List.count_cons, beq_iff_eq]
    split_ifs
    all_goals ring
private theorem pairOrderCount_adj_invar {s₁ s₂ : SteinbergSeg} (hLink : SegLinked s₁ s₂)
    {ms₁ ms₂ : List SteinbergSeg} (h : AdjUnlinkedEqv ms₁ ms₂) :
    pairOrderCount s₁ s₂ ms₁ = pairOrderCount s₁ s₂ ms₂ := by
  induction h with
  | rel _ _ hs =>
    rcases hs with ⟨l₁, a, b, l₂, hunl, rfl, rfl⟩
    simp only [pairOrderCount_append, List.count_append, List.count_cons, List.count_nil,
      pairOrderCount, beq_iff_eq]
    by_cases ha1 : a = s₁
    · subst ha1
      have hb2 : ¬ (b = s₂) := fun hb ↦ hunl (hb ▸ hLink)
      by_cases hb1 : b = a
      · simp only [hb1, ite_true]
      · simp only [ite_true, hb1, hb2, ite_false]
        ring
    · by_cases hb1 : b = s₁
      · subst hb1
        have ha2 : ¬ (a = s₂) := fun ha ↦ hunl (segLinked_symm (ha ▸ hLink))
        simp only [ha1, ite_true, ha2, ite_false]
        ring
      · simp only [ha1, hb1, ite_false]
        ring
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
/-- Zelevinsky's multi-segment permutation-commutativity theorem. -/
theorem zelevinsky_perm_iff (c : IndChain) :
    (∀ ms' : List SteinbergSeg, c.segs.Perm ms' → IndIso c ⟨c.valScale, ms'⟩) ↔
      c.segs.Pairwise fun a b ↦ ¬ SegLinked a b := by
  refine ⟨fun hAll ↦ ?_, fun hUnl ms' hPerm ↦ ?_⟩
  · by_contra hNotUnl
    rcases exists_adj_linked_aux c.segs hNotUnl with ⟨l₁, a, b, l₂, heqv1, hab⟩
    have hab_ne : a ≠ b := fun hEq ↦ segLinked_irrefl b (hEq ▸ hab)
    have hba_ne : ¬ (b = a) := Ne.symm hab_ne
    have hp2 : c.segs.Perm (l₁ ++ [b, a] ++ l₂) := by
      have hsw : (l₁ ++ ([a, b] ++ l₂)).Perm (l₁ ++ ([b, a] ++ l₂)) :=
        List.Perm.append_left l₁ (List.Perm.swap b a l₂)
      simpa only [List.append_assoc] using
        (adjUnlinkedEqv_perm heqv1).trans (by simpa only [List.append_assoc] using hsw)
    have hcnt := pairOrderCount_adj_invar hab
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ heqv1) (hAll _ hp2).2)
    simp only [pairOrderCount_append, List.count_append, List.count_cons, List.count_nil,
      pairOrderCount, beq_iff_eq, ite_true, hab_ne, hba_ne, ite_false] at hcnt
    linarith
  · have hImp : ∀ {l₁ l₂ : List SteinbergSeg}, l₁.Perm l₂ →
        (l₁.Pairwise fun a b ↦ ¬ SegLinked a b) → AdjUnlinkedEqv l₁ l₂ := fun hp ↦ by
      induction hp with
      | nil => exact fun _ ↦ Relation.EqvGen.refl []
      | cons x _ ih => exact fun hu ↦ adjUnlinked_cons x (ih (List.pairwise_cons.mp hu).2)
      | swap x y l =>
        exact fun hu ↦ Relation.EqvGen.rel _ _
          ⟨[], y, x, l, (List.pairwise_cons.mp hu).1 x List.mem_cons_self, rfl, rfl⟩
      | trans hp₁ _ ih₁ ih₂ =>
        exact fun hu ↦ Relation.EqvGen.trans _ _ _ (ih₁ hu)
          (ih₂ (hu.perm hp₁ fun {_ _} h hba ↦ h (segLinked_symm hba)))
    exact ⟨rfl, hImp hPerm hUnl⟩
private theorem mem_oneStep_prec (m n : Multiset SteinbergSeg) :
    n ∈ oneStepSet m ↔
      ∃ x y rest, SegPrecedes x y ∧ m = rest + (x ::ₘ {y}) ∧
        n = rest + Multiset.ofList (linkPairList x y) := by
  rw [mem_oneStepSet_iff]
  refine ⟨fun ⟨x, y, rest, hL, hm, hn⟩ ↦ ?_, fun ⟨x, y, rest, hp, hm, hn⟩ ↦
    ⟨x, y, rest, Or.inl hp, hm, hn⟩⟩
  rcases hL with hp | hp
  · exact ⟨x, y, rest, hp, hm, hn⟩
  · refine ⟨y, x, rest, hp, hm.trans (congrArg _ (Multiset.pair_comm x y)), hn.trans ?_⟩
    unfold linkPairList
    rw [(segUnion_inter_comm (Or.inr hp)).2, (segUnion_inter_comm (Or.inr hp)).1]
private theorem elemLink_two_step {a b u : SteinbergSeg} (hab : SegPrecedes a b)
    (hlp : linkPairList a b = [u]) :
    elemLinkSet (Multiset.ofList [a, b]) = {Multiset.ofList [a, b], {u}} := by
  have hStep : oneStepSet (Multiset.ofList [a, b]) = {{u}} := by
    ext n
    rw [mem_oneStep_prec, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h ▸ ⟨a, b, 0, hab, (zero_add _).symm,
      by rw [zero_add, hlp, Multiset.coe_singleton]⟩⟩
    rintro ⟨x, y, rest, hp, hEq, rfl⟩
    have hc := congrArg Multiset.card hEq
    rw [show (Multiset.ofList [a, b]).card = 2 from rfl, Multiset.card_add, Multiset.card_cons,
      Multiset.card_singleton] at hc
    rw [Multiset.card_eq_zero.mp (by omega : rest.card = 0), zero_add] at hEq ⊢
    have hx : x ∈ [a, b] := Multiset.mem_coe.mp (hEq ▸ Multiset.mem_cons_self x {y})
    have hy : y ∈ [a, b] :=
      Multiset.mem_coe.mp (hEq ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self y))
    rcases List.mem_cons.mp hx with rfl | hx2
    · exact (List.mem_cons.mp hy).elim (fun h ↦ absurd (h ▸ hp) (segPrecedes_irrefl _))
        (fun hy2 ↦ List.mem_singleton.mp hy2 ▸ congrArg Multiset.ofList hlp)
    · obtain rfl := List.mem_singleton.mp hx2
      exact (List.mem_cons.mp hy).elim (fun h ↦ absurd (h ▸ hp) (segPrecedes_asymm hab))
        (fun hy2 ↦ absurd (List.mem_singleton.mp hy2 ▸ hp) (segPrecedes_irrefl _))
  have hEnd : elemLinkSet {u} = {{u}} := (elemLinkSet_eq_sng [u]).mpr (List.pairwise_singleton _ _)
  rw [elemLinkSet]
  ext n
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
    hStep, Finset.mem_singleton]
  refine ⟨fun h ↦ h.imp_right fun ⟨_, hk, hnk⟩ ↦ Finset.mem_singleton.mp (hEnd ▸ hk ▸ hnk),
    fun h ↦ h.imp_right fun hn ↦ ⟨{u}, rfl, by
      rw [hn, hEnd]
      exact Finset.mem_singleton_self _⟩⟩
/-- Ground Jordan-Hölder lengths ($4, 2, 1$) across the $S = \{0, 1, 2\}$ Borel tower. -/
theorem borel_s012_jh_lens : indJhLen indBorelGl3Q9 = 4 ∧
    indJhLen ⟨padicScaleQ9Ram2, [⟨2, 1, by decide, 0, 2, by decide⟩,
      mkUnitSeg 2 1 (by decide) 2]⟩ = 2 ∧
    indJhLen ⟨padicScaleQ9Ram2, [⟨2, 1, by decide, 0, 3, by decide⟩]⟩ = 1 := by
  let u0 : SteinbergSeg := mkUnitSeg 2 1 (by decide) 0
  let u1 : SteinbergSeg := mkUnitSeg 2 1 (by decide) 1
  let u2 : SteinbergSeg := mkUnitSeg 2 1 (by decide) 2
  let s01 : SteinbergSeg := ⟨2, 1, by decide, 0, 2, by decide⟩
  let s12 : SteinbergSeg := ⟨2, 1, by decide, 1, 2, by decide⟩
  let s012 : SteinbergSeg := ⟨2, 1, by decide, 0, 3, by decide⟩
  have hSetA := elemLink_two_step (a := s01) (b := u2) (u := s012) (by decide) rfl
  have hSetB := elemLink_two_step (a := u0) (b := s12) (u := s012) (by decide) rfl
  have hprec3 : ∀ x ∈ [u0, u1, u2], ∀ y ∈ [u0, u1, u2],
      SegPrecedes x y → (x = u0 ∧ y = u1) ∨ (x = u1 ∧ y = u2) := by decide
  have hStep0 : oneStepSet (Multiset.ofList [u0, u1, u2]) =
      {Multiset.ofList [s01, u2], Multiset.ofList [u0, s12]} := by
    ext n
    rw [mem_oneStep_prec, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, rest, hp, hEq, rfl⟩
      have hc := congrArg Multiset.card hEq
      rw [show (Multiset.ofList [u0, u1, u2]).card = 3 from rfl, Multiset.card_add,
        Multiset.card_cons, Multiset.card_singleton] at hc
      rcases Multiset.card_eq_one.mp (by omega : rest.card = 1) with ⟨r, rfl⟩
      have ha : a ∈ [u0, u1, u2] :=
        Multiset.mem_coe.mp (hEq ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self a {b})))
      have hb : b ∈ [u0, u1, u2] := Multiset.mem_coe.mp (hEq ▸ Multiset.mem_add.mpr
        (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self b))))
      have hrem : ∀ x ∈ [u0, u1, u2], x ≠ a → x ≠ b → r = x := fun x hx hxa hxb ↦
        (Multiset.mem_add.mp (hEq ▸ Multiset.mem_coe.mpr hx)).elim
          (fun hr ↦ (Multiset.mem_singleton.mp hr).symm)
          (fun hm ↦ (Multiset.mem_cons.mp hm).elim (fun h ↦ absurd h hxa)
            (fun h ↦ absurd (Multiset.mem_singleton.mp h) hxb))
      rcases hprec3 a ha b hb hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hrem u2 (by decide) (by decide) (by decide)]
        exact Or.inl (Multiset.pair_comm u2 s01)
      · rw [hrem u0 (by decide) (by decide) (by decide)]
        exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨u0, u1, {u2}, by decide, ?_, (Multiset.pair_comm u2 s01).symm⟩
        change u0 ::ₘ u1 ::ₘ {u2} = ({u2} : Multiset _) + (u0 ::ₘ {u1})
        simp only [← Multiset.singleton_add]
        ac_rfl
      · exact ⟨u1, u2, {u0}, by decide, rfl, rfl⟩
  refine ⟨?_, ?_, (zelevinsky_irred_iff _).mpr (List.pairwise_singleton _ _)⟩
  · unfold indJhLen indBorelGl3Q9
    change (elemLinkSet (Multiset.ofList [u0, u1, u2])).card = 4
    have hSet0 : elemLinkSet (Multiset.ofList [u0, u1, u2]) =
        {Multiset.ofList [u0, u1, u2], Multiset.ofList [s01, u2],
         Multiset.ofList [u0, s12], {s012}} := by
      rw [elemLinkSet]
      ext n
      simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
        hStep0, Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨k, rfl | rfl, hk⟩)
        · exact Or.inl rfl
        · rw [hSetA, Finset.mem_insert, Finset.mem_singleton] at hk
          exact hk.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr (Or.inr h)))
        · rw [hSetB, Finset.mem_insert, Finset.mem_singleton] at hk
          exact hk.elim (fun h ↦ Or.inr (Or.inr (Or.inl h))) (fun h ↦ Or.inr (Or.inr (Or.inr h)))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨_, Or.inl rfl, hSetA ▸ Finset.mem_insert_self _ _⟩
        · exact Or.inr ⟨_, Or.inr rfl, hSetB ▸ Finset.mem_insert_self _ _⟩
        · exact Or.inr ⟨_, Or.inl rfl,
            hSetA ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    rw [hSet0]
    let sig (m : Multiset SteinbergSeg) : ℕ × ℤ := (m.card, (m.map SteinbergSeg.baseExp).sum)
    have hsig {x y : Multiset SteinbergSeg} (hd : sig x ≠ sig y) (h : x = y) : False :=
      hd (congrArg sig h)
    have hne1 : Multiset.ofList [u0, u1, u2] ∉
        ({Multiset.ofList [s01, u2], Multiset.ofList [u0, s12], {s012}} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hsig (by decide), hsig (by decide), hsig (by decide)⟩
    have hne2 : Multiset.ofList [s01, u2] ∉ ({Multiset.ofList [u0, s12], {s012}} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hsig (by decide), hsig (by decide)⟩
    have hne3 : Multiset.ofList [u0, s12] ∉ ({{s012}} : Finset _) :=
      fun h ↦ hsig (by decide) (Finset.mem_singleton.mp h)
    rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
      Finset.card_insert_of_notMem hne3, Finset.card_singleton]
  · change (elemLinkSet (Multiset.ofList [s01, u2])).card = 2
    rw [hSetA, Finset.card_insert_of_notMem (fun h ↦ absurd (congrArg Multiset.card
      (Finset.mem_singleton.mp h)) (by decide)), Finset.card_singleton]
/-- Ground irreducibility and central-character norm comparison on `indUnlinkedGl21Q3`. -/
theorem unlinked_gl21_ground : indJhLen indUnlinkedGl21Q3 = 1 ∧ IsIndIrred indUnlinkedGl21Q3 ∧
    indCentralScale indUnlinkedGl21Q3 < indCentralScale indBorelGl3Q9 := by
  have hIrred : indJhLen indUnlinkedGl21Q3 = 1 := (zelevinsky_irred_iff _).mpr
    (List.pairwise_cons.mpr ⟨fun _ hb ↦ List.mem_singleton.mp hb ▸ ground_seg_linked.2.1,
      List.pairwise_singleton _ _⟩)
  refine ⟨hIrred, hIrred, ?_⟩
  unfold indCentralScale indUnlinkedGl21Q3 indBorelGl3Q9 msSupport segSupport
    segLine1BaseNeg2 segLine4Base2 mkUnitSeg scaleDetNorm padicScaleQ3 padicScaleQ9Ram2
  rw [detNorm_eq_zpow, detNorm_eq_zpow]
  norm_num
end RepresentationTheory.PadicGroups.UnlinkedSegmentCommute
