module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unramified Unitary Period Factors, Macdonald Summation, and Euler Positivity
This module formalizes local unramified spherical period evaluations and Euler-factor positivity
for unitary Gan-Gross-Prasad pairs following R. N. Harris (IMRN 2014, Theorems 1.2 and 2.12,
pp. 303-389) and A. Ichino and T. Ikeda (Geom. Funct. Anal. 19, 2010, Theorem 1.2, pp. 1378-1425),
grounded in the spherical and Whittaker formulas of Macdonald (1971), Casselman-Shalika (1980), and
Jacquet-Piatetskii-Shapiro-Shalika (1983). Over any unramified finite place of residue cardinality
at least 2 and quadratic sign in {-1, +1} and arbitrary positive rank, we prove positivity and
envelope bounds for the local unitary motive factor, diagonal unitary characterization of Ramanujan
Satake pairs, strict positivity and Cartan-root decomposition of single-place `GL_{n+1} × GL_n`
central Rankin-Selberg factors (at scale `q_v^{-1/2}` with `q_v = P.card`) and twisted adjoint
Euler factors, arbitrary-rank Cauchy-Casselman-Shalika Whittaker evaluation, direct rank-one
bilateral Macdonald summation at split places (carrying both conjugate factors), quartic norm
scaling, uniform Ramanujan bounds, cofinite Euler product stabilization, and sharpness
counterexamples at untempered and `q = 1` parameters.
-/

@[expose] public section
namespace RepresentationTheory.ClassicalGroups.UnramifiedPeriodFactor
/-! ### Section 1: Unramified Finite Places, Residue Scales, and Motive Factors -/
/-- Local arithmetic invariants of a finite place unramified in a quadratic field extension. -/
structure UnramifiedPlace where
  /-- Cardinality of the local residue field. -/
  card : ℕ
  /-- Quadratic Frobenius sign (+1 at split places, -1 at inert places). -/
  quadSign : ℤ
/-- Validity predicate: residue cardinality at least two and quadratic sign in {-1, +1}. -/
def ValidPlace (P : UnramifiedPlace) : Prop := 2 ≤ P.card ∧ (P.quadSign = 1 ∨ P.quadSign = -1)
/-- Predicate singling out valid split places where the quadratic sign equals +1. -/
def IsSplitPlace (P : UnramifiedPlace) : Prop := ValidPlace P ∧ P.quadSign = 1
/-- Predicate singling out valid inert places where the quadratic sign equals -1. -/
def IsInertPlace (P : UnramifiedPlace) : Prop := ValidPlace P ∧ P.quadSign = -1
/-- Canonical inert place of residue cardinality 3. -/
def inertPlace3 : UnramifiedPlace := { card := 3, quadSign := -1 }
/-- Canonical split place of residue cardinality 5. -/
def splitPlace5 : UnramifiedPlace := { card := 5, quadSign := 1 }
/-- Canonical inert place of residue cardinality 7. -/
def inertPlace7 : UnramifiedPlace := { card := 7, quadSign := -1 }
/-- Scoped inhabitedness of unramified places via the residue-3 inert place. -/
scoped instance instInhabitedPlace : Inhabited UnramifiedPlace := ⟨inertPlace3⟩
/-- Residue cardinality of the canonical inert place of size 3. -/
@[scoped simp] theorem inertPlace3_card : inertPlace3.card = 3 := rfl
/-- Quadratic sign of the canonical inert place of size 3. -/
@[scoped simp] theorem inertPlace3_quadSign : inertPlace3.quadSign = -1 := rfl
/-- Residue cardinality of the canonical split place of size 5. -/
@[scoped simp] theorem splitPlace5_card : splitPlace5.card = 5 := rfl
/-- Quadratic sign of the canonical split place of size 5. -/
@[scoped simp] theorem splitPlace5_quadSign : splitPlace5.quadSign = 1 := rfl
/-- Residue cardinality of the canonical inert place of size 7. -/
@[scoped simp] theorem inertPlace7_card : inertPlace7.card = 7 := rfl
/-- Quadratic sign of the canonical inert place of size 7. -/
@[scoped simp] theorem inertPlace7_quadSign : inertPlace7.quadSign = -1 := rfl
/-- The residue-3 inert place satisfies the unramified place validity predicate. -/
theorem validPlace_inertPlace3 : ValidPlace inertPlace3 := ⟨by decide, Or.inr rfl⟩
/-- The residue-3 inert place is a valid inert place. -/
theorem isInertPlace_inertPlace3 : IsInertPlace inertPlace3 := ⟨validPlace_inertPlace3, rfl⟩
/-- The residue-5 split place satisfies the unramified place validity predicate. -/
theorem validPlace_splitPlace5 : ValidPlace splitPlace5 := ⟨by decide, Or.inl rfl⟩
/-- The residue-5 split place is a valid split place. -/
theorem isSplitPlace_splitPlace5 : IsSplitPlace splitPlace5 := ⟨validPlace_splitPlace5, rfl⟩
/-- The residue-7 inert place satisfies the unramified place validity predicate. -/
theorem validPlace_inertPlace7 : ValidPlace inertPlace7 := ⟨by decide, Or.inr rfl⟩
/-- The residue-7 inert place is a valid inert place. -/
theorem isInertPlace_inertPlace7 : IsInertPlace inertPlace7 := ⟨validPlace_inertPlace7, rfl⟩
/-- Reciprocal residue cardinality q_v^{-1} at s = 1. -/
noncomputable def placeInv (P : UnramifiedPlace) : ℝ := (P.card : ℝ)⁻¹
/-- Inverse square-root residue cardinality q_v^{-1/2} at the central point s = 1/2. -/
noncomputable def placeHalfInv (P : UnramifiedPlace) : ℝ := (Real.sqrt (P.card : ℝ))⁻¹
/-- Every valid unramified place has strictly positive residue cardinality at least 2 in ℝ. -/
theorem card_real_ge_two {P : UnramifiedPlace} (hP : ValidPlace P) :
    (2 : ℝ) ≤ (P.card : ℝ) ∧ 0 < (P.card : ℝ) := by
  have h2 : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP.1
  exact ⟨h2, by linarith⟩
/-- At any valid place, q_v^{-1} lies strictly above 0 and at most 1/2. -/
theorem placeInv_bounds {P : UnramifiedPlace} (hP : ValidPlace P) :
    0 < placeInv P ∧ placeInv P ≤ 1 / 2 ∧ placeInv P < 1 := by
  obtain ⟨h2, hpos⟩ := card_real_ge_two hP
  have hle : placeInv P ≤ 1 / 2 := by
    rw [placeInv, one_div]
    exact inv_anti₀ (by norm_num) h2
  exact ⟨inv_pos.mpr hpos, hle, by linarith⟩
/-- At any valid place, q_v^{-1/2} lies in (0, 2^{-1/2}] and strictly below 1. -/
theorem placeHalfInv_bounds {P : UnramifiedPlace} (hP : ValidPlace P) :
    0 < placeHalfInv P ∧ placeHalfInv P ≤ (Real.sqrt 2)⁻¹ ∧ placeHalfInv P < 1 := by
  obtain ⟨h2, hpos⟩ := card_real_ge_two hP
  have hle : placeHalfInv P ≤ (Real.sqrt 2)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt h2)
  have hgt1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨inv_pos.mpr (Real.sqrt_pos.mpr hpos), hle,
    lt_of_le_of_lt hle (inv_lt_one_of_one_lt₀ hgt1)⟩
/-- Squaring q_v^{-1/2} recovers q_v^{-1} at every valid unramified place. -/
theorem sq_placeHalfInv {P : UnramifiedPlace} (hP : ValidPlace P) :
    placeHalfInv P ^ 2 = placeInv P := by
  obtain ⟨_, hpos⟩ := card_real_ge_two hP
  rw [placeHalfInv, placeInv, inv_pow, Real.sq_sqrt (le_of_lt hpos)]
/-- Real-power characterization q_v^{-1/2} = (q_v : ℝ)^{-(1/2)} with explicit positive base. -/
theorem placeHalfInv_eq_rpow {P : UnramifiedPlace} (hP : ValidPlace P) :
    0 < (P.card : ℝ) ∧ placeHalfInv P = (P.card : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨_, hpos⟩ := card_real_ge_two hP
  rw [placeHalfInv, Real.sqrt_eq_rpow, Real.rpow_neg (le_of_lt hpos)]
  exact ⟨hpos, rfl⟩
/-- Every integer power of the local quadratic sign equals +1 or -1 and has unit absolute value. -/
theorem quadSign_pow_unit {P : UnramifiedPlace} (hP : ValidPlace P) (k : ℕ) :
    ((P.quadSign : ℝ) ^ k = 1 ∨ (P.quadSign : ℝ) ^ k = -1) ∧ |(P.quadSign : ℝ) ^ k| = 1 := by
  rcases hP.2 with h1 | hm1
  · simp [h1]
  · rw [hm1, Int.cast_neg, Int.cast_one]
    refine ⟨neg_one_pow_eq_or ℝ k, ?_⟩
    rw [abs_pow, abs_neg, abs_one, one_pow]
/-- Complex norm of any power of the local quadratic sign equals 1 at a valid place. -/
theorem norm_quadSign_pow {P : UnramifiedPlace} (hP : ValidPlace P) (k : ℕ) :
    ‖(P.quadSign : ℂ) ^ k‖ = 1 := by
  rcases hP.2 with h1 | hm1
  · simp [h1]
  · simp [hm1]
/-- Polynomial denominator prod_{j=1}^m (1 - ε_v^j q_v^{-j}) of the local unitary motive factor. -/
noncomputable def motiveDenom (P : UnramifiedPlace) (m : ℕ) : ℝ :=
  ∏ k : Fin m, (1 - (P.quadSign : ℝ) ^ ((k : ℕ) + 1) * placeInv P ^ ((k : ℕ) + 1))
/-- Local unitary motive factor Δ_{U_m, v} = prod_{j=1}^m (1 - ε_v^j q_v^{-j})^{-1}. -/
noncomputable def motiveFactor (P : UnramifiedPlace) (m : ℕ) : ℝ := (motiveDenom P m)⁻¹
/-- Tamagawa-calibrated Serre-Oesterle gauge volume vol(U(V_n)(O_v)) = Δ_{U_n, v}^{-1}. -/
noncomputable def compactGaugeVol (P : UnramifiedPlace) (n : ℕ) : ℝ := motiveDenom P n
/-- Step recurrence for the local unitary motive denominator from rank m to m + 1. -/
@[scoped simp] theorem motiveDenom_succ (P : UnramifiedPlace) (m : ℕ) :
    motiveDenom P (m + 1) =
      motiveDenom P m * (1 - (P.quadSign : ℝ) ^ (m + 1) * placeInv P ^ (m + 1)) := by
  simp [motiveDenom, Fin.prod_univ_castSucc]
/-- Two-sided bounds and 1/2 lower bound on each degree-(j+1) motive denominator factor. -/
theorem motiveTerm_bounds {P : UnramifiedPlace} (hP : ValidPlace P) (j : ℕ) :
    1 - placeInv P ^ (j + 1) ≤ 1 - (P.quadSign : ℝ) ^ (j + 1) * placeInv P ^ (j + 1) ∧
      1 - (P.quadSign : ℝ) ^ (j + 1) * placeInv P ^ (j + 1) ≤ 1 + placeInv P ^ (j + 1) ∧
      1 / 2 ≤ 1 - placeInv P ^ (j + 1) := by
  obtain ⟨hpos, hhalf, hlt1⟩ := placeInv_bounds hP
  have hpow_pos : 0 < placeInv P ^ (j + 1) := pow_pos hpos (j + 1)
  have hpow_le : placeInv P ^ (j + 1) ≤ placeInv P ^ 1 :=
    pow_le_pow_of_le_one (le_of_lt hpos) (le_of_lt hlt1) (Nat.le_add_left 1 j)
  rw [pow_one] at hpow_le
  rcases (quadSign_pow_unit hP (j + 1)).1 with hs1 | hsm1
  · rw [hs1, one_mul]
    exact ⟨le_rfl, by linarith, by linarith⟩
  · rw [hsm1, neg_one_mul, sub_neg_eq_add]
    exact ⟨by linarith, le_rfl, by linarith⟩
/-- Strict positivity of the local unitary motive denominator for every rank m and valid place. -/
theorem motiveDenom_pos {P : UnramifiedPlace} (hP : ValidPlace P) (m : ℕ) :
    0 < motiveDenom P m :=
  Finset.prod_pos fun k _ => by
    linarith [(motiveTerm_bounds hP (k : ℕ)).1, (motiveTerm_bounds hP (k : ℕ)).2.2]
/-- Strict positivity of the local unitary motive factor Δ_{U_m, v} > 0 at every valid place. -/
theorem motiveFactor_pos {P : UnramifiedPlace} (hP : ValidPlace P) (m : ℕ) :
    0 < motiveFactor P m ∧ motiveFactor P m * motiveDenom P m = 1 := by
  have hd : 0 < motiveDenom P m := motiveDenom_pos hP m
  exact ⟨inv_pos.mpr hd, inv_mul_cancel₀ (ne_of_gt hd)⟩
/-- Calibration identity relating vol(K_v) = Δ_{U_n, v}^{-1} to the unitary motive factor. -/
theorem compactGaugeVol_calib {P : UnramifiedPlace} (hP : ValidPlace P) (n : ℕ) :
    0 < compactGaugeVol P n ∧ compactGaugeVol P n = (motiveFactor P n)⁻¹ ∧
      motiveFactor P n * compactGaugeVol P n = 1 := by
  have hd : 0 < motiveDenom P n := motiveDenom_pos hP n
  exact ⟨hd, (inv_inv (motiveDenom P n)).symm, inv_mul_cancel₀ (ne_of_gt hd)⟩
/-- Telescopic step ratio Δ_{U_{n+1}, v} * vol(U(V_n)(O_v)) = L_v(n + 1, ω_{E/F}^{n+1}). -/
theorem motiveFactor_telescope {P : UnramifiedPlace} (hP : ValidPlace P) (n : ℕ) :
    motiveFactor P (n + 1) * compactGaugeVol P n =
      (1 - (P.quadSign : ℝ) ^ (n + 1) * placeInv P ^ (n + 1))⁻¹ := by
  have hd : motiveDenom P n ≠ 0 := ne_of_gt (motiveDenom_pos hP n)
  rw [motiveFactor, compactGaugeVol, motiveDenom_succ, mul_inv, mul_comm (motiveDenom P n)⁻¹,
    mul_assoc, inv_mul_cancel₀ hd, mul_one]
private theorem prod_fin_mono {m : ℕ} {f g : Fin m → ℝ}
    (hf : ∀ k : Fin m, 0 ≤ f k) (hfg : ∀ k : Fin m, f k ≤ g k) :
    (∏ k : Fin m, f k) ≤ ∏ k : Fin m, g k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have h1 := ih (fun k => hf k.castSucc) (fun k => hfg k.castSucc)
    have h0 : 0 ≤ ∏ k : Fin m, f k.castSucc := Finset.prod_nonneg fun k _ => hf k.castSucc
    exact mul_le_mul h1 (hfg (Fin.last m)) (hf (Fin.last m)) (le_trans h0 h1)
/-- Explicit two-sided envelope bounds on Δ_{U_m, v} independent of the quadratic sign ε_v. -/
theorem motiveFactor_envelope {P : UnramifiedPlace} (hP : ValidPlace P) (m : ℕ) :
    (∏ k : Fin m, (1 + placeInv P ^ ((k : ℕ) + 1)))⁻¹ ≤ motiveFactor P m ∧
      motiveFactor P m ≤ (∏ k : Fin m, (1 - placeInv P ^ ((k : ℕ) + 1)))⁻¹ := by
  have hd_pos : 0 < motiveDenom P m := motiveDenom_pos hP m
  have hlow_pos : 0 < ∏ k : Fin m, (1 - placeInv P ^ ((k : ℕ) + 1)) :=
    Finset.prod_pos fun k _ => by linarith [(motiveTerm_bounds hP (k : ℕ)).2.2]
  have hd_ge : (∏ k : Fin m, (1 - placeInv P ^ ((k : ℕ) + 1))) ≤ motiveDenom P m :=
    prod_fin_mono (fun k => by linarith [(motiveTerm_bounds hP (k : ℕ)).2.2])
      (fun k => (motiveTerm_bounds hP (k : ℕ)).1)
  have hd_le : motiveDenom P m ≤ ∏ k : Fin m, (1 + placeInv P ^ ((k : ℕ) + 1)) := prod_fin_mono
      (fun k => by linarith [(motiveTerm_bounds hP (k : ℕ)).1, (motiveTerm_bounds hP (k : ℕ)).2.2])
      (fun k => (motiveTerm_bounds hP (k : ℕ)).2.1)
  exact ⟨inv_anti₀ hd_pos hd_le, inv_anti₀ hlow_pos hd_ge⟩
/-- Exact rational evaluations Δ_{U_2, 3} = 27/32 (inert) and Δ_{U_2, 5} = 125/96 (split). -/
theorem motiveFactor_rank_two_vals :
    motiveFactor inertPlace3 2 = 27 / 32 ∧ motiveFactor splitPlace5 2 = 125 / 96 := by
  refine ⟨?_, ?_⟩
  · simp [motiveFactor, motiveDenom, placeInv, Fin.prod_univ_two]
    norm_num
  · simp [motiveFactor, motiveDenom, placeInv, Fin.prod_univ_two]
    norm_num

/-! ### Section 2: Unramified Base-Change Satake Tuples and Self-Dual Symmetry -/
/-- Tempered Ramanujan unit-circle predicate: every Satake parameter has complex norm 1. -/
def IsUnitTuple {m : ℕ} (γ : Fin m → ℂ) : Prop := ∀ i : Fin m, ‖γ i‖ = 1
/-- Conjugate-self-dual order-reversing involution γ(rev i) = conj(γ i). -/
def ConjPaired {m : ℕ} (γ : Fin m → ℂ) : Prop := ∀ i : Fin m, γ (Fin.rev i) = starRingEnd ℂ (γ i)
/-- Torus eigenangle parametrization θ ↦ (exp(i θ_0), ..., exp(i θ_{m-1})) ∈ (S^1)^m. -/
noncomputable def torusSatake {m : ℕ} (θ : Fin m → ℝ) : Fin m → ℂ :=
  fun i => Complex.exp (Complex.I * (θ i : ℂ))
/-- Coordinate evaluation of the torus eigenangle Satake map. -/
@[scoped simp] theorem torusSatake_apply {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) :
    torusSatake θ i = Complex.exp (Complex.I * (θ i : ℂ)) := rfl
/-- Every real eigenangle tuple produces a tempered unit-circle Satake tuple. -/
theorem isUnitTuple_torusSatake {m : ℕ} (θ : Fin m → ℝ) : IsUnitTuple (torusSatake θ) :=
  fun i => Complex.norm_exp_I_mul_ofReal (θ i)
/-- Every parameter in a unit-circle Satake tuple is nonzero and satisfies conj(γ_i) = γ_i^{-1}. -/
theorem conj_eq_inv_of_unit {m : ℕ} {γ : Fin m → ℂ} (hγ : IsUnitTuple γ) (i : Fin m) :
    γ i ≠ 0 ∧ starRingEnd ℂ (γ i) = (γ i)⁻¹ := by
  have hn : ‖γ i‖ = 1 := hγ i
  have hne : γ i ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hn
    norm_num at hn
  refine ⟨hne, mul_left_cancel₀ hne ?_⟩
  rw [Complex.mul_conj', hn, mul_inv_cancel₀ hne]
  norm_num
/-- Characterization of tempered Satake tuples via membership of the diagonal matrix in U(m). -/
theorem isUnitTuple_iff_diag_unitary {m : ℕ} (γ : Fin m → ℂ) :
    IsUnitTuple γ ↔ Matrix.diagonal γ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_eq_diagonal_iff]
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · rw [Pi.star_apply, RCLike.star_def, Complex.mul_conj', h i]
    norm_num
  · have hi := h i
    rw [Pi.star_apply, RCLike.star_def, Complex.mul_conj'] at hi
    have hsq : ‖γ i‖ ^ 2 = 1 := by exact_mod_cast hi
    nlinarith [norm_nonneg (γ i)]
/-- On the unit circle, conjugate-pairing γ(rev i) = conj(γ i) is equivalent to γ(rev i) = γ_i⁻¹. -/
theorem conjPaired_iff_inv_of_unit {m : ℕ} {γ : Fin m → ℂ} (hγ : IsUnitTuple γ) :
    ConjPaired γ ↔ ∀ i : Fin m, γ (Fin.rev i) = (γ i)⁻¹ :=
  ⟨fun hc i => by rw [hc i, (conj_eq_inv_of_unit hγ i).2],
   fun hi i => by rw [hi i, ← (conj_eq_inv_of_unit hγ i).2]⟩
/-- Antisymmetric eigenangles θ(rev i) = -θ(i) generate conjugate-self-dual unit Satake tuples. -/
theorem conjPaired_torusSatake {m : ℕ} {θ : Fin m → ℝ}
    (hθ : ∀ i : Fin m, θ (Fin.rev i) = -θ i) : ConjPaired (torusSatake θ) := fun i => by
  simp only [torusSatake_apply, hθ i, Complex.ofReal_neg, mul_neg, ← Complex.exp_conj]
  congr 1
  simp
/-- Unramified base-change Satake parameter pair for U(n + 1) × U(n) of positive rank rk = n. -/
structure SatakePair where
  /-- Smaller unitary group rank n (so ambient ranks are n + 1 and n). -/
  rk : ℕ
  /-- Base-change Satake parameters of BC(π_{1,v}) on GL_{n+1}(E_v). -/
  alpha : Fin (rk + 1) → ℂ
  /-- Base-change Satake parameters of BC(π_{0,v}) on GL_n(E_v). -/
  beta : Fin rk → ℂ
/-- Tempered Ramanujan validity predicate for a positive-rank Satake parameter pair. -/
def ValidSatakePair (S : SatakePair) : Prop := 1 ≤ S.rk ∧ IsUnitTuple S.alpha ∧ IsUnitTuple S.beta
/-- Conjugate-self-dual tempered Satake parameter pair for unitary base change. -/
def ConjSelfDualPair (S : SatakePair) : Prop :=
  ValidSatakePair S ∧ ConjPaired S.alpha ∧ ConjPaired S.beta
/-- Canonical U(3) × U(2) tempered conjugate-self-dual Satake pair with distinct eigenvalues. -/
noncomputable def satakePairU3U2 : SatakePair where
  rk := 2
  alpha := ![Complex.I, -1, -Complex.I]
  beta := ![((3 : ℂ) + 4 * Complex.I) / 5, ((3 : ℂ) - 4 * Complex.I) / 5]
/-- Second distinct U(3) × U(2) tempered conjugate-self-dual Satake pair on Pythagorean loci. -/
noncomputable def satakePairU3U2Pyth : SatakePair where
  rk := 2
  alpha := ![((3 : ℂ) + 4 * Complex.I) / 5, 1, ((3 : ℂ) - 4 * Complex.I) / 5]
  beta := ![Complex.I, -Complex.I]
/-- Higher-rank U(4) × U(3) tempered conjugate-self-dual Satake pair with distinct eigenvalues. -/
noncomputable def satakePairU4U3 : SatakePair where
  rk := 3
  alpha := ![Complex.I, ((3 : ℂ) + 4 * Complex.I) / 5, ((3 : ℂ) - 4 * Complex.I) / 5, -Complex.I]
  beta := ![Complex.I, -1, -Complex.I]
/-- Scoped inhabitedness of Satake parameter pairs via the canonical U(3) × U(2) pair. -/
noncomputable scoped instance instInhabitedSatakePair : Inhabited SatakePair := ⟨satakePairU3U2⟩
/-- Rank projection of the canonical U(3) × U(2) Satake pair. -/
@[scoped simp] theorem satakePairU3U2_rk : satakePairU3U2.rk = 2 := rfl
/-- Rank projection of the Pythagorean U(3) × U(2) Satake pair. -/
@[scoped simp] theorem satakePairU3U2Pyth_rk : satakePairU3U2Pyth.rk = 2 := rfl
/-- Rank projection of the canonical U(4) × U(3) Satake pair. -/
@[scoped simp] theorem satakePairU4U3_rk : satakePairU4U3.rk = 3 := rfl
private theorem pyth_unit_and_conj :
    ‖((3 : ℂ) + 4 * Complex.I) / 5‖ = 1 ∧ ‖((3 : ℂ) - 4 * Complex.I) / 5‖ = 1 ∧
      starRingEnd ℂ (((3 : ℂ) + 4 * Complex.I) / 5) = ((3 : ℂ) - 4 * Complex.I) / 5 ∧
      starRingEnd ℂ (((3 : ℂ) - 4 * Complex.I) / 5) = ((3 : ℂ) + 4 * Complex.I) / 5 := by
  have hsq1 : Complex.normSq (((3 : ℂ) + 4 * Complex.I) / 5) = 1 := by
    simp [Complex.normSq_apply]
    norm_num
  have hsq2 : Complex.normSq (((3 : ℂ) - 4 * Complex.I) / 5) = 1 := by
    simp [Complex.normSq_apply]
    norm_num
  rw [Complex.normSq_eq_norm_sq] at hsq1 hsq2
  refine ⟨by nlinarith [norm_nonneg (((3 : ℂ) + 4 * Complex.I) / 5)],
    by nlinarith [norm_nonneg (((3 : ℂ) - 4 * Complex.I) / 5)], ?_, ?_⟩
  · simp only [map_div₀, map_add, map_mul, Complex.conj_I, map_ofNat]
    ring
  · simp only [map_div₀, map_sub, map_mul, Complex.conj_I, map_ofNat]
    ring
/-- The canonical U(3) × U(2) Satake pair is tempered and conjugate-self-dual. -/
theorem conjSelfDual_satakePairU3U2 : ConjSelfDualPair satakePairU3U2 := by
  obtain ⟨hp1, hp2, hc1, hc2⟩ := pyth_unit_and_conj
  refine ⟨⟨by decide, fun i => ?_, fun j => ?_⟩, fun i => ?_, fun j => ?_⟩
  · fin_cases i
    all_goals simp [satakePairU3U2]
  · fin_cases j
    · exact hp1
    · exact hp2
  · fin_cases i
    all_goals simp [satakePairU3U2, Fin.rev]
  · fin_cases j
    · exact hc1.symm
    · exact hc2.symm
/-- The canonical U(3) × U(2) Satake pair satisfies the tempered Ramanujan predicate. -/
theorem valid_satakePairU3U2 : ValidSatakePair satakePairU3U2 := conjSelfDual_satakePairU3U2.1
/-- The Pythagorean U(3) × U(2) Satake pair is tempered and conjugate-self-dual. -/
theorem conjSelfDual_satakePairPyth : ConjSelfDualPair satakePairU3U2Pyth := by
  obtain ⟨hp1, hp2, hc1, hc2⟩ := pyth_unit_and_conj
  refine ⟨⟨by decide, fun i => ?_, fun j => ?_⟩, fun i => ?_, fun j => ?_⟩
  · fin_cases i
    · exact hp1
    · simp [satakePairU3U2Pyth]
    · exact hp2
  · fin_cases j
    all_goals simp [satakePairU3U2Pyth]
  · fin_cases i
    · exact hc1.symm
    · simp [satakePairU3U2Pyth, Fin.rev]
    · exact hc2.symm
  · fin_cases j
    all_goals simp [satakePairU3U2Pyth, Fin.rev]
/-- The canonical U(4) × U(3) Satake pair is tempered and conjugate-self-dual. -/
theorem conjSelfDual_satakePairU4U3 : ConjSelfDualPair satakePairU4U3 := by
  obtain ⟨hp1, hp2, hc1, hc2⟩ := pyth_unit_and_conj
  refine ⟨⟨by decide, fun i => ?_, fun j => ?_⟩, fun i => ?_, fun j => ?_⟩
  · fin_cases i
    · simp [satakePairU4U3]
    · exact hp1
    · exact hp2
    · simp [satakePairU4U3]
  · fin_cases j
    all_goals simp [satakePairU4U3]
  · fin_cases i
    · simp [satakePairU4U3, Fin.rev]
    · exact hc1.symm
    · exact hc2.symm
    · simp [satakePairU4U3, Fin.rev]
  · fin_cases j
    all_goals simp [satakePairU4U3, Fin.rev]

/-! ### Section 3: Local Central Rankin-Selberg and Adjoint Euler Factors -/
private theorem prod_invol_pos_real {ι : Type*} [Fintype ι] (σ : ι → ι)
    (hσ : Function.Involutive σ) (key : ι → ℕ) (hkey : Function.Injective key) (f : ι → ℂ)
    (hconj : ∀ i : ι, key i < key (σ i) → f (σ i) = starRingEnd ℂ (f i))
    (hne : ∀ i : ι, f i ≠ 0)
    (hfix : ∀ i : ι, σ i = i → f i = ((f i).re : ℂ) ∧ 0 < (f i).re) :
    ∃ r : ℝ, 0 < r ∧ (∏ i : ι, f i) = (r : ℂ) := by
  classical
  let sEq := Finset.univ.filter (fun i : ι => key i = key (σ i))
  let sLt := Finset.univ.filter (fun i : ι => key i < key (σ i))
  let sGt := Finset.univ.filter (fun i : ι => key (σ i) < key i)
  have hdisj1 : Disjoint sEq sLt := Finset.disjoint_left.mpr fun i h1 h2 =>
    (ne_of_lt (Finset.mem_filter.mp h2).2) (Finset.mem_filter.mp h1).2
  have hdisj2 : Disjoint (sEq ∪ sLt) sGt := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    rcases Finset.mem_union.mp h1 with hEq | hLt
    · exact (ne_of_gt (Finset.mem_filter.mp h2).2) (Finset.mem_filter.mp hEq).2
    · exact lt_asymm (Finset.mem_filter.mp hLt).2 (Finset.mem_filter.mp h2).2
  have hunion : sEq ∪ sLt ∪ sGt = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      sEq, sLt, sGt]
    rcases lt_trichotomy (key i) (key (σ i)) with hlt | heq | hgt
    · exact Or.inl (Or.inr hlt)
    · exact Or.inl (Or.inl heq)
    · exact Or.inr hgt
  have hsplit : (∏ i : ι, f i) = (∏ i ∈ sEq, f i) * ((∏ i ∈ sLt, f i) * (∏ i ∈ sGt, f i)) := by
    rw [← hunion, Finset.prod_union hdisj2, Finset.prod_union hdisj1, mul_assoc]
  have hbij : (∏ i ∈ sGt, f i) = ∏ i ∈ sLt, f (σ i) := by
    refine Finset.prod_bij (fun i _ => σ i) ?_ (fun _ _ _ _ hij => hσ.injective hij) ?_ ?_
    · exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [hσ i] using (Finset.mem_filter.mp hi).2⟩
    · exact fun j hj => ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [hσ j] using (Finset.mem_filter.mp hj).2⟩, hσ j⟩
    · intro i _
      rw [hσ i]
  rw [hsplit, hbij, ← Finset.prod_mul_distrib]
  refine ⟨(∏ i ∈ sEq, (f i).re) * (∏ i ∈ sLt, Complex.normSq (f i)), ?_, ?_⟩
  · exact mul_pos (Finset.prod_pos fun i hi => (hfix i (hkey (Finset.mem_filter.mp hi).2.symm)).2)
      (Finset.prod_pos fun i _ => Complex.normSq_pos.mpr (hne i))
  · push_cast
    congr 1
    · exact Finset.prod_congr rfl fun i hi =>
        (hfix i (hkey (Finset.mem_filter.mp hi).2.symm)).1
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [hconj i (Finset.mem_filter.mp hi).2, Complex.mul_conj]
private theorem inv_prod_norm_sandwich {a b : ℕ} {r : ℝ} (hr_lt : r < 1)
    (F : Fin a → Fin b → ℂ)
    (hlow : ∀ i j, 1 - r ≤ ‖F i j‖) (hhigh : ∀ i j, ‖F i j‖ ≤ 1 + r) :
    (1 + r)⁻¹ ^ (a * b) ≤ (∏ i : Fin a, ∏ j : Fin b, ‖F i j‖)⁻¹ ∧
      (∏ i : Fin a, ∏ j : Fin b, ‖F i j‖)⁻¹ ≤ (1 - r)⁻¹ ^ (a * b) := by
  have hsub : 0 < 1 - r := by linarith
  have hlow_p : (1 - r) ^ (a * b) ≤ ∏ i : Fin a, ∏ j : Fin b, ‖F i j‖ := by
    have hc : (1 - r) ^ (a * b) = ∏ _ : Fin a, ∏ _ : Fin b, (1 - r) := by
      simp [mul_comm a b, pow_mul]
    rw [hc]
    exact prod_fin_mono (fun _ => by simpa using pow_nonneg (le_of_lt hsub) b) fun i =>
      prod_fin_mono (fun _ => le_of_lt hsub) fun j => hlow i j
  have hhigh_p : (∏ i : Fin a, ∏ j : Fin b, ‖F i j‖) ≤ (1 + r) ^ (a * b) := by
    have hc : (1 + r) ^ (a * b) = ∏ _ : Fin a, ∏ _ : Fin b, (1 + r) := by
      simp [mul_comm a b, pow_mul]
    rw [hc]
    exact prod_fin_mono (fun i => Finset.prod_nonneg fun j _ => norm_nonneg (F i j)) fun i =>
      prod_fin_mono (fun j => norm_nonneg (F i j)) fun j => hhigh i j
  have hp_pos := lt_of_lt_of_le (pow_pos hsub (a * b)) hlow_p
  rw [inv_pow, inv_pow]
  exact ⟨inv_anti₀ hp_pos hhigh_p, inv_anti₀ (pow_pos hsub (a * b)) hlow_p⟩
/-- Polynomial denominator `∏_{i, j} (1 - α_i β_j q_v^{-1/2})` of the single-place
`GL_{n+1} × GL_n` central Rankin-Selberg Euler factor over a local field of residue cardinality
`q_v = P.card` (uniform in `P.quadSign`; inert quadratic base change uses residue cardinality
`q_v^2`, while a split quadratic place carries two conjugate copies as in `macdonaldSplitSum`). -/
noncomputable def centralRankinDenom (P : UnramifiedPlace) {n : ℕ}
    (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) : ℂ :=
  ∏ i : Fin (n + 1), ∏ j : Fin n, (1 - α i * β j * (placeHalfInv P : ℂ))
/-- Single-place `GL_{n+1} × GL_n` central Rankin-Selberg Euler factor
`∏_{i, j} (1 - α_i β_j q_v^{-1/2})^{-1}` over a local field of residue cardinality `q_v = P.card`
(independent of `P.quadSign`; see `centralRankinDenom`). -/
noncomputable def centralRankinFactor (P : UnramifiedPlace) {n : ℕ}
    (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) : ℂ := (centralRankinDenom P α β)⁻¹
/-- Sub-unit bound and two-sided norm sandwich on each central factor 1 - a b q_v^{-1/2}. -/
theorem centralTerm_norm_bounds {P : UnramifiedPlace} (hP : ValidPlace P) {a b : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a * b * (placeHalfInv P : ℂ)‖ ≤ (Real.sqrt 2)⁻¹ ∧
      1 - placeHalfInv P ≤ ‖1 - a * b * (placeHalfInv P : ℂ)‖ ∧
      ‖1 - a * b * (placeHalfInv P : ℂ)‖ ≤ 1 + placeHalfInv P := by
  obtain ⟨hpos, hle, _⟩ := placeHalfInv_bounds hP
  have hab : ‖a * b‖ ≤ 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg a, norm_nonneg b]
  have hprod_le : ‖a * b * (placeHalfInv P : ℂ)‖ ≤ placeHalfInv P := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos)]
    nlinarith [norm_nonneg (a * b)]
  have htri_low := norm_sub_norm_le (1 : ℂ) (a * b * (placeHalfInv P : ℂ))
  have htri_high := norm_sub_le (1 : ℂ) (a * b * (placeHalfInv P : ℂ))
  rw [norm_one] at htri_low htri_high
  exact ⟨le_trans hprod_le hle, by linarith, by linarith⟩
/-- Nonvanishing of the central Rankin-Selberg denominator across the closed unit polydisk. -/
theorem centralRankinDenom_ne_zero {P : UnramifiedPlace} (hP : ValidPlace P) {n : ℕ}
    {α : Fin (n + 1) → ℂ} {β : Fin n → ℂ}
    (hα : ∀ i : Fin (n + 1), ‖α i‖ ≤ 1) (hβ : ∀ j : Fin n, ‖β j‖ ≤ 1) :
    centralRankinDenom P α β ≠ 0 ∧ centralRankinFactor P α β * centralRankinDenom P α β = 1 := by
  obtain ⟨_, _, hlt1⟩ := placeHalfInv_bounds hP
  have hne : centralRankinDenom P α β ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ hz => by
      have hlow := (centralTerm_norm_bounds hP (hα i) (hβ j)).2.1
      rw [hz, norm_zero] at hlow
      linarith
  exact ⟨hne, inv_mul_cancel₀ hne⟩
private theorem centralDenom_pos_aux {P : UnramifiedPlace} (hP : ValidPlace P) {n : ℕ}
    {α : Fin (n + 1) → ℂ} {β : Fin n → ℂ}
    (hα : IsUnitTuple α) (hβ : IsUnitTuple β) (hcα : ConjPaired α) (hcβ : ConjPaired β) :
    ∃ R : ℝ, 0 < R ∧ centralRankinDenom P α β = (R : ℂ) := by
  obtain ⟨hpos, _, hlt1⟩ := placeHalfInv_bounds hP
  let g : Fin (n + 1) → ℂ := fun i => ∏ j : Fin n, (1 - α i * β j * (placeHalfInv P : ℂ))
  have hg_ne : ∀ i : Fin (n + 1), g i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mpr fun j _ hz => by
      have hlow := (centralTerm_norm_bounds hP (le_of_eq (hα i)) (le_of_eq (hβ j))).2.1
      rw [hz, norm_zero] at hlow
      linarith
  have hg_conj : ∀ i : Fin (n + 1), g (Fin.rev i) = starRingEnd ℂ (g i) := by
    intro i
    simp only [g, map_prod, map_sub, map_one, map_mul, Complex.conj_ofReal, ← hcα i]
    refine Finset.prod_bij (fun j _ => Fin.rev j) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ hrev => Fin.rev_injective hrev)
      (fun j _ => ⟨Fin.rev j, Finset.mem_univ _, Fin.rev_rev j⟩) fun j _ => ?_
    rw [← hcβ (Fin.rev j), Fin.rev_rev]
  have hg_fix : ∀ i : Fin (n + 1), Fin.rev i = i → g i = ((g i).re : ℂ) ∧ 0 < (g i).re := by
    intro i hfix_i
    have hgi_conj : starRingEnd ℂ (g i) = g i := by rw [← hg_conj i, hfix_i]
    have hα_real : starRingEnd ℂ (α i) = α i := by rw [← hcα i, hfix_i]
    let f : Fin n → ℂ := fun j => 1 - α i * β j * (placeHalfInv P : ℂ)
    have hf_ne : ∀ j : Fin n, f j ≠ 0 := fun j hz => by
      have hlow := (centralTerm_norm_bounds hP (le_of_eq (hα i)) (le_of_eq (hβ j))).2.1
      dsimp only [f] at hz
      rw [hz, norm_zero] at hlow
      linarith
    have hf_fix : ∀ j : Fin n, Fin.rev j = j → f j = ((f j).re : ℂ) ∧ 0 < (f j).re := by
      intro j hj
      have hfj_c : starRingEnd ℂ (f j) = f j := by simp [f, hα_real, ← hcβ j, hj]
      have hab_norm : ‖α i * β j * (placeHalfInv P : ℂ)‖ ≤ placeHalfInv P := by
        rw [norm_mul, norm_mul, hα i, hβ j, one_mul, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hpos)]
      have hre_le := le_trans (Complex.re_le_norm _) hab_norm
      have hsub : (f j).re = 1 - (α i * β j * (placeHalfInv P : ℂ)).re := by simp [f]
      exact ⟨(Complex.conj_eq_iff_re.mp hfj_c).symm, by linarith⟩
    obtain ⟨r_i, hr_pos, hr_eq⟩ := prod_invol_pos_real Fin.rev Fin.rev_involutive Fin.val
      Fin.val_injective f (fun j _ => by simp [f, hα_real, hcβ j]) hf_ne hf_fix
    refine ⟨(Complex.conj_eq_iff_re.mp hgi_conj).symm, ?_⟩
    change 0 < (∏ j : Fin n, f j).re
    rw [hr_eq, Complex.ofReal_re]
    exact hr_pos
  exact prod_invol_pos_real Fin.rev Fin.rev_involutive Fin.val Fin.val_injective g
    (fun i _ => hg_conj i) hg_ne hg_fix
/-- Under tempered Ramanujan norms and conjugate-self-dual symmetry, L_v(1/2) is real and > 0. -/
theorem centralRankin_pos_real {P : UnramifiedPlace} (hP : ValidPlace P) {n : ℕ}
    {α : Fin (n + 1) → ℂ} {β : Fin n → ℂ}
    (hα : IsUnitTuple α) (hβ : IsUnitTuple β) (hcα : ConjPaired α) (hcβ : ConjPaired β) :
    (centralRankinFactor P α β).im = 0 ∧ 0 < (centralRankinFactor P α β).re ∧
      centralRankinFactor P α β = ((centralRankinFactor P α β).re : ℂ) := by
  obtain ⟨R, hR_pos, hR_eq⟩ := centralDenom_pos_aux hP hα hβ hcα hcβ
  have hinv_eq : centralRankinFactor P α β = ((R⁻¹ : ℝ) : ℂ) := by
    rw [centralRankinFactor, hR_eq, Complex.ofReal_inv]
  rw [hinv_eq]
  exact ⟨Complex.ofReal_im R⁻¹, by simpa using inv_pos.mpr hR_pos, by simp⟩
/-- Paired norm-squared presentation of L_v(1/2)^2 as prod_{i, j} |1 - α_i β_j q_v^{-1/2}|^{-2}. -/
theorem centralRankin_sq_normSq {P : UnramifiedPlace} (hP : ValidPlace P) {n : ℕ}
    {α : Fin (n + 1) → ℂ} {β : Fin n → ℂ}
    (hα : IsUnitTuple α) (hβ : IsUnitTuple β) (hcα : ConjPaired α) (hcβ : ConjPaired β) :
    (centralRankinFactor P α β).re ^ 2 = ∏ i : Fin (n + 1), ∏ j : Fin n,
        (Complex.normSq (1 - α i * β j * (placeHalfInv P : ℂ)))⁻¹ := by
  obtain ⟨_, _, hreal⟩ := centralRankin_pos_real hP hα hβ hcα hcβ
  have hnsq : (centralRankinFactor P α β).re ^ 2 =
      Complex.normSq (centralRankinFactor P α β) := by
    conv_rhs => rw [hreal]
    rw [Complex.normSq_ofReal, sq]
  rw [hnsq, centralRankinFactor, map_inv₀, centralRankinDenom, map_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_prod, ← Finset.prod_inv_distrib]
/-- Two-sided Satake-angle-independent Ramanujan bounds on the single-place central factor. -/
theorem centralRankin_bounds {P : UnramifiedPlace} (hP : ValidPlace P) {n : ℕ}
    {α : Fin (n + 1) → ℂ} {β : Fin n → ℂ}
    (hα : IsUnitTuple α) (hβ : IsUnitTuple β) (hcα : ConjPaired α) (hcβ : ConjPaired β) :
    (1 + placeHalfInv P)⁻¹ ^ ((n + 1) * n) ≤ (centralRankinFactor P α β).re ∧
      (centralRankinFactor P α β).re ≤ (1 - placeHalfInv P)⁻¹ ^ ((n + 1) * n) := by
  obtain ⟨_, _, hlt1⟩ := placeHalfInv_bounds hP
  obtain ⟨_, hre_pos, hreal⟩ := centralRankin_pos_real hP hα hβ hcα hcβ
  have hre_eq_norm : (centralRankinFactor P α β).re = ‖centralRankinFactor P α β‖ := by
    conv_rhs => rw [hreal]
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hre_pos)]
  rw [hre_eq_norm, centralRankinFactor, norm_inv, centralRankinDenom, norm_prod,
    Finset.prod_congr rfl fun _ _ => norm_prod _ _]
  exact inv_prod_norm_sandwich hlt1 (fun i j => 1 - α i * β j * (placeHalfInv P : ℂ))
    (fun i j => (centralTerm_norm_bounds hP (le_of_eq (hα i)) (le_of_eq (hβ j))).2.1)
    (fun i j => (centralTerm_norm_bounds hP (le_of_eq (hα i)) (le_of_eq (hβ j))).2.2)
/-- Twist exponent δ(i, j) for the unitary adjoint L-group action (i + 1 on i = j, else 0). -/
def adjointTwistExp {m : ℕ} (i j : Fin m) : ℕ := if i = j then (i : ℕ) + 1 else 0
/-- Symmetry of the adjoint twist exponent under transposition (i, j) ↦ (j, i). -/
theorem adjointTwistExp_symm {m : ℕ} (i j : Fin m) :
    adjointTwistExp j i = adjointTwistExp i j := by
  by_cases h : i = j
  · subst h
    rfl
  · simp [adjointTwistExp, h, Ne.symm h]
/-- Polynomial denominator of the local unitary adjoint Euler factor L_v(1, π_v, Ad). -/
noncomputable def adjointDenom (P : UnramifiedPlace) {m : ℕ} (γ : Fin m → ℂ) : ℂ :=
  ∏ i : Fin m, ∏ j : Fin m,
    (1 - γ i * (γ j)⁻¹ * ((P.quadSign : ℂ) ^ adjointTwistExp i j) * (placeInv P : ℂ))
/-- Local unitary adjoint Asai-Rankin Euler factor L_v(1, π_v, Ad) at s = 1. -/
noncomputable def adjointFactor (P : UnramifiedPlace) {m : ℕ} (γ : Fin m → ℂ) : ℂ :=
  (adjointDenom P γ)⁻¹
/-- On the tempered unit circle, (γ_j)^{-1} = conj(γ_j) throughout the adjoint denominator. -/
theorem adjointDenom_conj_unit (P : UnramifiedPlace) {m : ℕ} {γ : Fin m → ℂ}
    (hγ : IsUnitTuple γ) :
    adjointDenom P γ = ∏ i : Fin m, ∏ j : Fin m, (1 - γ i * starRingEnd ℂ (γ j) *
          ((P.quadSign : ℂ) ^ adjointTwistExp i j) * (placeInv P : ℂ)) := by
  rw [adjointDenom]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [(conj_eq_inv_of_unit hγ j).2]
/-- Lie-algebraic Cartan-times-root decomposition of the adjoint denominator when γ_i ≠ 0. -/
theorem adjointDenom_cartan_roots (P : UnramifiedPlace) {m : ℕ} {γ : Fin m → ℂ}
    (hγ : ∀ i : Fin m, γ i ≠ 0) :
    adjointDenom P γ =
      (∏ i : Fin m, (1 - ((P.quadSign : ℂ) ^ ((i : ℕ) + 1)) * (placeInv P : ℂ))) *
        (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (1 - γ i * (γ j)⁻¹ * (placeInv P : ℂ))) := by
  rw [adjointDenom, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp [adjointTwistExp, mul_inv_cancel₀ (hγ i)]
  · exact Finset.prod_congr rfl fun j hj => by
      simp [adjointTwistExp, (Finset.ne_of_mem_erase hj).symm]
/-- Exact modulus q_v^{-1} and two-sided norm sandwich for every tempered adjoint factor. -/
theorem adjointTerm_norm_bounds {P : UnramifiedPlace} (hP : ValidPlace P) {m : ℕ}
    {γ : Fin m → ℂ} (hγ : IsUnitTuple γ) (i j : Fin m) :
    ‖γ i * (γ j)⁻¹ * ((P.quadSign : ℂ) ^ adjointTwistExp i j) * (placeInv P : ℂ)‖ = placeInv P ∧
      1 - placeInv P ≤
        ‖1 - γ i * (γ j)⁻¹ * ((P.quadSign : ℂ) ^ adjointTwistExp i j) * (placeInv P : ℂ)‖ ∧
      ‖1 - γ i * (γ j)⁻¹ * ((P.quadSign : ℂ) ^ adjointTwistExp i j) * (placeInv P : ℂ)‖ ≤
        1 + placeInv P := by
  obtain ⟨hpos, _, _⟩ := placeInv_bounds hP
  have hmod : ‖γ i * (γ j)⁻¹ * ((P.quadSign : ℂ) ^ adjointTwistExp i j) * (placeInv P : ℂ)‖ =
      placeInv P := by
    rw [norm_mul, norm_mul, norm_mul, hγ i, norm_inv, hγ j, inv_one,
      norm_quadSign_pow hP (adjointTwistExp i j), Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hpos)]
    ring
  have htri_low := norm_sub_norm_le (1 : ℂ)
    (γ i * (γ j)⁻¹ * ((P.quadSign : ℂ) ^ adjointTwistExp i j) * (placeInv P : ℂ))
  have htri_high := norm_sub_le (1 : ℂ)
    (γ i * (γ j)⁻¹ * ((P.quadSign : ℂ) ^ adjointTwistExp i j) * (placeInv P : ℂ))
  rw [norm_one, hmod] at htri_low htri_high
  exact ⟨hmod, by linarith, by linarith⟩
/-- Nonvanishing of the local unitary adjoint denominator at s = 1 for every tempered tuple. -/
theorem adjointDenom_ne_zero {P : UnramifiedPlace} (hP : ValidPlace P) {m : ℕ}
    {γ : Fin m → ℂ} (hγ : IsUnitTuple γ) :
    adjointDenom P γ ≠ 0 ∧ adjointFactor P γ * adjointDenom P γ = 1 := by
  obtain ⟨_, _, hlt1⟩ := placeInv_bounds hP
  have hne : adjointDenom P γ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ hz => by
      have hlow := (adjointTerm_norm_bounds hP hγ i j).2.1
      rw [hz, norm_zero] at hlow
      linarith
  exact ⟨hne, inv_mul_cancel₀ hne⟩
private theorem adjointDenom_pos_aux {P : UnramifiedPlace} (hP : ValidPlace P) {m : ℕ}
    {γ : Fin m → ℂ} (hγ : IsUnitTuple γ) :
    ∃ R : ℝ, 0 < R ∧ adjointDenom P γ = (R : ℂ) := by
  obtain ⟨hp_pos, _, hlt1⟩ := placeInv_bounds hP
  let w : Fin m × Fin m → ℂ := fun p =>
    1 - γ p.1 * (γ p.2)⁻¹ * ((P.quadSign : ℂ) ^ adjointTwistExp p.1 p.2) * (placeInv P : ℂ)
  have hprod_eq : adjointDenom P γ = ∏ p : Fin m × Fin m, w p := by
    rw [adjointDenom, ← Finset.univ_product_univ, Finset.prod_product]
  let key : Fin m × Fin m → ℕ := fun p => (p.1 : ℕ) * m + (p.2 : ℕ)
  have hkey : Function.Injective key := fun p q hpq => by
    dsimp only [key] at hpq
    have h1 : (p.1 : ℕ) = (q.1 : ℕ) := by nlinarith [p.2.isLt, q.2.isLt]
    exact Prod.ext (Fin.ext h1) (Fin.ext (by nlinarith))
  have hw_ne : ∀ p : Fin m × Fin m, w p ≠ 0 := fun p hz => by
    have hlow := (adjointTerm_norm_bounds hP hγ p.1 p.2).2.1
    dsimp only [w] at hz
    rw [hz, norm_zero] at hlow
    linarith
  have hw_conj : ∀ p : Fin m × Fin m, key p < key p.swap → w p.swap = starRingEnd ℂ (w p) := by
    intro p hlt
    have hne : p.1 ≠ p.2 := fun heq => by
      have hsw : p.swap = p := Prod.ext heq.symm heq
      rw [hsw] at hlt
      exact lt_irrefl _ hlt
    simp only [w, Prod.fst_swap, Prod.snd_swap, adjointTwistExp, hne, Ne.symm hne, ite_false,
      pow_zero, mul_one, map_sub, map_one, map_mul, Complex.conj_ofReal]
    rw [← (conj_eq_inv_of_unit hγ p.1).2, ← (conj_eq_inv_of_unit hγ p.2).2, Complex.conj_conj]
    ring
  have hw_fix : ∀ p : Fin m × Fin m, p.swap = p → w p = ((w p).re : ℂ) ∧ 0 < (w p).re := by
    intro p hsw
    have heq : p.1 = p.2 := (Prod.ext_iff.mp hsw).2
    have hgi : γ p.1 * (γ p.2)⁻¹ = 1 := by
      rw [← heq]
      exact mul_inv_cancel₀ (conj_eq_inv_of_unit hγ p.1).1
    let r : ℝ := 1 - (P.quadSign : ℝ) ^ ((p.1 : ℕ) + 1) * placeInv P
    have hval : w p = (r : ℂ) := by
      dsimp only [w, r]
      rw [hgi, show adjointTwistExp p.1 p.2 = (p.1 : ℕ) + 1 by simp [adjointTwistExp, heq], one_mul]
      push_cast
      rfl
    have hr_pos : 0 < r := by
      dsimp only [r]
      rcases (quadSign_pow_unit hP ((p.1 : ℕ) + 1)).1 with hs1 | hsm1
      · rw [hs1, one_mul]
        linarith
      · rw [hsm1, neg_one_mul]
        linarith
    rw [hval, Complex.ofReal_re]
    exact ⟨rfl, hr_pos⟩
  rw [hprod_eq]
  exact prod_invol_pos_real Prod.swap (fun p => Prod.swap_swap p) key hkey w hw_conj hw_ne hw_fix
/-- For every tempered unit-circle tuple γ and valid place, L_v(1, π_v, Ad) is real and > 0. -/
theorem adjointFactor_pos_real {P : UnramifiedPlace} (hP : ValidPlace P) {m : ℕ}
    {γ : Fin m → ℂ} (hγ : IsUnitTuple γ) :
    (adjointFactor P γ).im = 0 ∧ 0 < (adjointFactor P γ).re ∧
      adjointFactor P γ = ((adjointFactor P γ).re : ℂ) := by
  obtain ⟨R, hR_pos, hR_eq⟩ := adjointDenom_pos_aux hP hγ
  have hinv_eq : adjointFactor P γ = ((R⁻¹ : ℝ) : ℂ) := by
    rw [adjointFactor, hR_eq, Complex.ofReal_inv]
  rw [hinv_eq]
  exact ⟨Complex.ofReal_im R⁻¹, by simpa using inv_pos.mpr hR_pos, by simp⟩
/-- Two-sided Satake-angle-independent Ramanujan bounds on L_v(1, π_v, Ad). -/
theorem adjointFactor_bounds {P : UnramifiedPlace} (hP : ValidPlace P) {m : ℕ}
    {γ : Fin m → ℂ} (hγ : IsUnitTuple γ) :
    (1 + placeInv P)⁻¹ ^ (m * m) ≤ (adjointFactor P γ).re ∧
      (adjointFactor P γ).re ≤ (1 - placeInv P)⁻¹ ^ (m * m) := by
  obtain ⟨_, _, hlt1⟩ := placeInv_bounds hP
  obtain ⟨_, hre_pos, hreal⟩ := adjointFactor_pos_real hP hγ
  have hre_eq_norm : (adjointFactor P γ).re = ‖adjointFactor P γ‖ := by
    conv_rhs => rw [hreal]
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hre_pos)]
  rw [hre_eq_norm, adjointFactor, norm_inv, adjointDenom, norm_prod,
    Finset.prod_congr rfl fun _ _ => norm_prod _ _]
  exact inv_prod_norm_sandwich hlt1
    (fun i j => 1 - γ i * (γ j)⁻¹ * ((P.quadSign : ℂ) ^ adjointTwistExp i j) * (placeInv P : ℂ))
    (fun i j => (adjointTerm_norm_bounds hP hγ i j).2.1)
    (fun i j => (adjointTerm_norm_bounds hP hγ i j).2.2)

/-! ### Section 4: Cauchy-Casselman-Shalika Series, Macdonald Sum, and Period Telescope -/
/-- Complete homogeneous symmetric polynomial `h_d(γ_0, ..., γ_{m-1})` via antidiagonal
convolution. -/
def completeHomog : {m : ℕ} → (Fin m → ℂ) → ℕ → ℂ
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | _ + 1, γ, d =>
      ∑ p ∈ Finset.antidiagonal d, completeHomog (Fin.init γ) p.1 * γ (Fin.last _) ^ p.2
/-- Degree-zero complete homogeneous symmetric polynomial equals 1 in every rank. -/
@[scoped simp]
theorem completeHomog_zero_deg {m : ℕ} (γ : Fin m → ℂ) : completeHomog γ 0 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [completeHomog, ih (Fin.init γ)]
/-- Degree-one complete homogeneous symmetric polynomial equals the Satake trace sum_i γ_i. -/
theorem completeHomog_one_deg {m : ℕ} (γ : Fin m → ℂ) :
    completeHomog γ 1 = ∑ i : Fin m, γ i := by
  induction m with
  | zero => simp [completeHomog]
  | succ m ih =>
    simp only [completeHomog, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_cons, Finset.map_singleton, Finset.sum_singleton, Fin.sum_univ_castSucc,
      completeHomog_zero_deg]
    dsimp
    rw [ih (Fin.init γ)]
    change 1 * γ (Fin.last m) ^ 1 + (∑ i : Fin m, γ i.castSucc) * γ (Fin.last m) ^ 0 =
      (∑ i : Fin m, γ i.castSucc) + γ (Fin.last m)
    ring
private theorem summable_completeHomog_aux {m : ℕ} (γ : Fin m → ℂ) (z : ℂ)
    (hz : ∀ i : Fin m, ‖γ i * z‖ < 1) :
    Summable (fun d : ℕ => ‖completeHomog γ d * z ^ d‖) ∧
      (∑' d : ℕ, completeHomog γ d * z ^ d) = (∏ i : Fin m, (1 - γ i * z))⁻¹ := by
  induction m with
  | zero =>
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun d hd => ?_, ?_⟩
    · rw [Finset.mem_singleton] at hd
      cases d with
      | zero => exact absurd rfl hd
      | succ k => simp [completeHomog]
    · rw [tsum_eq_single 0]
      · simp [completeHomog]
      · intro d hd
        cases d with
        | zero => exact absurd rfl hd
        | succ k => simp [completeHomog]
  | succ m ih =>
    have hinit : ∀ i : Fin m, ‖Fin.init γ i * z‖ < 1 := fun i => hz (Fin.castSucc i)
    have hlast : ‖γ (Fin.last m) * z‖ < 1 := hz (Fin.last m)
    obtain ⟨hf_norm, htsum1⟩ := ih (Fin.init γ) hinit
    let f : ℕ → ℂ := fun d => completeHomog (Fin.init γ) d * z ^ d
    let g : ℕ → ℂ := fun d => (γ (Fin.last m) * z) ^ d
    have hg_norm : Summable (fun d => ‖g d‖) := by
      simpa only [g, norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hlast
    have hconv_eq : ∀ d : ℕ, completeHomog γ d * z ^ d =
        ∑ p ∈ Finset.antidiagonal d, f p.1 * g p.2 := fun d => by
      simp only [completeHomog, Finset.sum_mul, f, g]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.mem_antidiagonal.mp hp, pow_add, mul_pow]
      ring
    have hsum_norm : Summable (fun d : ℕ => ‖completeHomog γ d * z ^ d‖) := by
      simpa only [hconv_eq] using
        summable_norm_sum_mul_antidiagonal_of_summable_norm hf_norm hg_norm
    refine ⟨hsum_norm, ?_⟩
    have htsum_conv := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm
    rw [tsum_congr hconv_eq, ← htsum_conv, htsum1,
      show (∑' d : ℕ, g d) = (1 - γ (Fin.last m) * z)⁻¹ from
        tsum_geometric_of_norm_lt_one hlast,
      Fin.prod_univ_castSucc, mul_inv]
    rfl
/-- Cauchy generating identity sum_{d >= 0} h_d(γ) z^d = prod_i (1 - γ_i z)^{-1} for ‖γ_i z‖ < 1. -/
theorem completeHomog_cauchy_tsum {m : ℕ} (γ : Fin m → ℂ) (z : ℂ)
    (hz : ∀ i : Fin m, ‖γ i * z‖ < 1) :
    Summable (fun d : ℕ => completeHomog γ d * z ^ d) ∧
      (∑' d : ℕ, completeHomog γ d * z ^ d) = (∏ i : Fin m, (1 - γ i * z))⁻¹ :=
  ⟨(summable_completeHomog_aux γ z hz).1.of_norm, (summable_completeHomog_aux γ z hz).2⟩
/-- Tamagawa-calibrated Casselman-Shalika Whittaker Rankin-Selberg zeta series at s = 1/2. -/
noncomputable def whittakerRankinZeta (P : UnramifiedPlace) {n : ℕ}
    (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) : ℂ :=
  (compactGaugeVol P n : ℂ) *
    ∏ j : Fin n, (∑' d : ℕ, completeHomog α d * (β j * (placeHalfInv P : ℂ)) ^ d)
/-- Unramified Whittaker zeta evaluation to `vol(U(V_n)(O_v)) * centralRankinFactor P α β`. -/
theorem whittakerRankinZeta_eval {P : UnramifiedPlace} (hP : ValidPlace P) {n : ℕ}
    {α : Fin (n + 1) → ℂ} {β : Fin n → ℂ}
    (hα : ∀ i : Fin (n + 1), ‖α i‖ ≤ 1) (hβ : ∀ j : Fin n, ‖β j‖ ≤ 1) :
    whittakerRankinZeta P α β = (compactGaugeVol P n : ℂ) * centralRankinFactor P α β := by
  have hsqrt2_lt : (Real.sqrt 2)⁻¹ < 1 := by
    refine inv_lt_one_of_one_lt₀ ?_
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [whittakerRankinZeta, centralRankinFactor, centralRankinDenom]
  congr 1
  have hcomm : (∏ i : Fin (n + 1), ∏ j : Fin n, (1 - α i * β j * (placeHalfInv P : ℂ))) =
      ∏ j : Fin n, ∏ i : Fin (n + 1), (1 - α i * (β j * (placeHalfInv P : ℂ))) := by
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => by ring
  rw [hcomm, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hz : ∀ i : Fin (n + 1), ‖α i * (β j * (placeHalfInv P : ℂ))‖ < 1 := fun i => by
    rw [← mul_assoc]
    exact lt_of_le_of_lt (centralTerm_norm_bounds hP (hα i) (hβ j)).1 hsqrt2_lt
  exact (completeHomog_cauchy_tsum α (β j * (placeHalfInv P : ℂ)) hz).2
/-- Tamagawa-calibrated Whittaker Plancherel norm squared Δ_{U_m, v}^{-1} L_v(1, π_v, Ad). -/
noncomputable def whittakerNormSq (P : UnramifiedPlace) {m : ℕ} (γ : Fin m → ℂ) : ℂ :=
  (compactGaugeVol P m : ℂ) * adjointFactor P γ
/-- For every tempered unit-circle tuple and valid place, whittakerNormSq is real and > 0. -/
theorem whittakerNormSq_pos_real {P : UnramifiedPlace} (hP : ValidPlace P) {m : ℕ}
    {γ : Fin m → ℂ} (hγ : IsUnitTuple γ) :
    (whittakerNormSq P γ).im = 0 ∧ 0 < (whittakerNormSq P γ).re ∧ whittakerNormSq P γ ≠ 0 := by
  obtain ⟨hv_pos, _, _⟩ := compactGaugeVol_calib hP m
  obtain ⟨_, ha_pos, ha_real⟩ := adjointFactor_pos_real hP hγ
  have heq : whittakerNormSq P γ = ((compactGaugeVol P m * (adjointFactor P γ).re : ℝ) : ℂ) := by
    conv_lhs => rw [whittakerNormSq, ha_real]
    rw [Complex.ofReal_mul]
  have hp : 0 < compactGaugeVol P m * (adjointFactor P γ).re := mul_pos hv_pos ha_pos
  rw [heq]
  exact ⟨Complex.ofReal_im _, by simpa using hp, Complex.ofReal_ne_zero.mpr (ne_of_gt hp)⟩
/-- Unnormalized spherical matrix-coefficient period on unit hyperspecial vectors. -/
noncomputable def unitSphericalPeriod (P : UnramifiedPlace) {n : ℕ}
    (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) : ℂ :=
  whittakerRankinZeta P α β / (whittakerNormSq P α * whittakerNormSq P β)
/-- Harris-Ichino-Ikeda local Euler-factor quotient combining `motiveFactor P (n + 1)`, the
single-place `GL_{n+1} × GL_n` central factor `centralRankinFactor`, and `adjointFactor`. -/
noncomputable def harrisEulerQuot (P : UnramifiedPlace) {n : ℕ}
    (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) : ℂ :=
  (motiveFactor P (n + 1) : ℂ) * centralRankinFactor P α β /
    (adjointFactor P α * adjointFactor P β)
/-- General-rank punctured telescopic evaluation (cf. Harris 2014, Theorem 2.12; Ichino-Ikeda 2010,
Theorem 1.2): `vol(U(V_n)(O_v)) = Δ_{U_n, v}^{-1}` cancels telescopically in the quotient. -/
theorem unitPeriod_punctured_eq {P : UnramifiedPlace} (hP : ValidPlace P) {n : ℕ}
    {α : Fin (n + 1) → ℂ} {β : Fin n → ℂ}
    (hα : ∀ i : Fin (n + 1), ‖α i‖ ≤ 1) (hβ : ∀ j : Fin n, ‖β j‖ ≤ 1)
    (hAd₁ : adjointDenom P α ≠ 0) (hAd₀ : adjointDenom P β ≠ 0) :
    unitSphericalPeriod P α β = harrisEulerQuot P α β := by
  obtain ⟨hv₀_pos, _, _⟩ := compactGaugeVol_calib hP n
  obtain ⟨hv₁_pos, _, hmv₁⟩ := compactGaugeVol_calib hP (n + 1)
  have hv₀_ne : (compactGaugeVol P n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hv₀_pos)
  have hv₁_ne : (compactGaugeVol P (n + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hv₁_pos)
  have hL₁_ne : adjointFactor P α ≠ 0 := inv_ne_zero hAd₁
  have hL₀_ne : adjointFactor P β ≠ 0 := inv_ne_zero hAd₀
  have hmv₁_c : (motiveFactor P (n + 1) : ℂ) * (compactGaugeVol P (n + 1) : ℂ) = 1 := by
    exact_mod_cast hmv₁
  rw [unitSphericalPeriod, whittakerRankinZeta_eval hP hα hβ, whittakerNormSq, whittakerNormSq,
    harrisEulerQuot]
  field_simp [hv₀_ne, hv₁_ne, hL₁_ne, hL₀_ne]
  linear_combination -centralRankinFactor P α β * hmv₁_c
/-- Unconditional tempered Harris-Ichino-Ikeda unramified evaluation on the Ramanujan locus. -/
theorem unitPeriod_eq_eulerQuot {P : UnramifiedPlace} (hP : ValidPlace P) {n : ℕ}
    {α : Fin (n + 1) → ℂ} {β : Fin n → ℂ} (hα : IsUnitTuple α) (hβ : IsUnitTuple β) :
    unitSphericalPeriod P α β = harrisEulerQuot P α β :=
  unitPeriod_punctured_eq hP (fun i => le_of_eq (hα i)) (fun j => le_of_eq (hβ j))
    (adjointDenom_ne_zero hP hα).1 (adjointDenom_ne_zero hP hβ).1
/-- Rank-one Macdonald spherical matrix coefficient Φ_{π_1}(diag(ϖ_v^m, 1)) β_0^m on m ≥ 0. -/
noncomputable def macdonaldRayTerm (P : UnramifiedPlace) (α : Fin 2 → ℂ) (β₀ : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => (1 + (placeInv P : ℂ))⁻¹ * completeHomog α 1 * (β₀ * (placeHalfInv P : ℂ))
  | k + 2 =>
      (1 + (placeInv P : ℂ))⁻¹ *
        (completeHomog α (k + 2) * (β₀ * (placeHalfInv P : ℂ)) ^ (k + 2) -
          (placeInv P : ℂ) * (α 0) * α 1 * completeHomog α k *
            (β₀ * (placeHalfInv P : ℂ)) ^ (k + 2))
/-- Bilateral Cartan matrix-coefficient sum over m ∈ ℤ on U(2)(F_v) × U(1)(F_v) at a split place. -/
noncomputable def macdonaldSplitSum (P : UnramifiedPlace) (α : Fin 2 → ℂ) (β₀ : ℂ) : ℂ :=
  (∑' m : ℕ, macdonaldRayTerm P α β₀ m) +
    (∑' r : ℕ, macdonaldRayTerm P (fun i => (α i)⁻¹) β₀⁻¹ (r + 1))
/-- Summability and closed rational evaluation of the dominant Macdonald ray series on m ≥ 0. -/
theorem summable_macdonaldRay {P : UnramifiedPlace} (hP : ValidPlace P)
    {α : Fin 2 → ℂ} {β₀ : ℂ} (hα : IsUnitTuple α) (hβ₀ : ‖β₀‖ = 1) :
    Summable (macdonaldRayTerm P α β₀) ∧ (∑' m : ℕ, macdonaldRayTerm P α β₀ m) =
        (1 + (placeInv P : ℂ))⁻¹ * ((placeInv P : ℂ) +
          (1 - (placeInv P : ℂ) * (α 0) * α 1 * (β₀ * (placeHalfInv P : ℂ)) ^ 2) *
            ((1 - (α 0) * (β₀ * (placeHalfInv P : ℂ))) *
              (1 - α 1 * (β₀ * (placeHalfInv P : ℂ))))⁻¹) := by
  obtain ⟨hp_pos, _, _⟩ := placeInv_bounds hP
  obtain ⟨hpos_h, _, hlt1_h⟩ := placeHalfInv_bounds hP
  let y : ℂ := (placeInv P : ℂ)
  let x : ℂ := β₀ * (placeHalfInv P : ℂ)
  have hy : 1 + y ≠ 0 := by
    dsimp only [y]
    exact_mod_cast ne_of_gt (by linarith : (0 : ℝ) < 1 + placeInv P)
  have hx : ∀ i : Fin 2, ‖α i * x‖ < 1 := fun i => by
    rw [norm_mul, norm_mul, hα i, hβ₀, one_mul, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hpos_h)]
    exact hlt1_h
  obtain ⟨hs, hts⟩ := completeHomog_cauchy_tsum α x hx
  rw [Fin.prod_univ_two] at hts
  have hs1 := (summable_nat_add_iff 1).mpr hs
  have hs2 := (summable_nat_add_iff 2).mpr hs
  have hshift1 : (∑' k : ℕ, completeHomog α (k + 1) * x ^ (k + 1)) =
      ((1 - (α 0) * x) * (1 - α 1 * x))⁻¹ - 1 := by
    have h0 := hs.tsum_eq_zero_add
    rw [completeHomog_zero_deg, pow_zero, mul_one] at h0
    linear_combination -h0 + hts
  have hshift2 : (∑' k : ℕ, completeHomog α (k + 2) * x ^ (k + 2)) =
      ((1 - (α 0) * x) * (1 - α 1 * x))⁻¹ - 1 - completeHomog α 1 * x := by
    have h1 := hs1.tsum_eq_zero_add
    simp only [zero_add, pow_one] at h1
    linear_combination -h1 + hshift1
  have htail_eq : ∀ k : ℕ, macdonaldRayTerm P α β₀ (k + 2) =
      (1 + y)⁻¹ * (completeHomog α (k + 2) * x ^ (k + 2)) -
        (1 + y)⁻¹ * y * (α 0) * α 1 * x ^ 2 * (completeHomog α k * x ^ k) := fun k => by
    simp only [macdonaldRayTerm, x, y]
    ring
  have htail_sum : Summable (fun k : ℕ => macdonaldRayTerm P α β₀ (k + 2)) := by
    rw [funext htail_eq]
    exact (hs2.mul_left _).sub (hs.mul_left _)
  have hfull_sum : Summable (macdonaldRayTerm P α β₀) := (summable_nat_add_iff 2).mp htail_sum
  refine ⟨hfull_sum, ?_⟩
  have ht2 : (∑' k : ℕ, macdonaldRayTerm P α β₀ (k + 2)) =
      (1 + y)⁻¹ * (((1 - (α 0) * x) * (1 - α 1 * x))⁻¹ - 1 - completeHomog α 1 * x) -
        (1 + y)⁻¹ * y * (α 0) * α 1 * x ^ 2 * ((1 - (α 0) * x) * (1 - α 1 * x))⁻¹ := by
    rw [tsum_congr htail_eq, (hs2.mul_left _).tsum_sub (hs.mul_left _),
      tsum_mul_left, tsum_mul_left, hshift2, hts]
  have step0 := hfull_sum.tsum_eq_zero_add
  have step1 := ((summable_nat_add_iff 1).mpr hfull_sum).tsum_eq_zero_add
  simp only [zero_add] at step1
  have hcomb : (∑' m : ℕ, macdonaldRayTerm P α β₀ m) =
      macdonaldRayTerm P α β₀ 0 + macdonaldRayTerm P α β₀ 1 +
        (∑' k : ℕ, macdonaldRayTerm P α β₀ (k + 2)) := by
    rw [step0, step1]
    ring
  change (∑' m : ℕ, macdonaldRayTerm P α β₀ m) =
    (1 + y)⁻¹ * (y + (1 - y * (α 0) * α 1 * x ^ 2) * ((1 - (α 0) * x) * (1 - α 1 * x))⁻¹)
  rw [hcomb, ht2]
  simp only [macdonaldRayTerm, x, y]
  linear_combination -(inv_mul_cancel₀ hy)
/-- Direct rank-one Macdonald bilateral series factorization on U(2) × U(1) at any split place. -/
theorem macdonaldSplitSum_eval {P : UnramifiedPlace} (hP : IsSplitPlace P)
    {α : Fin 2 → ℂ} {β₀ : ℂ} (hα : IsUnitTuple α) (hβ₀ : ‖β₀‖ = 1) :
    macdonaldSplitSum P α β₀ = (motiveFactor P 2 : ℂ) *
        (((1 - (α 0) * β₀ * (placeHalfInv P : ℂ)) * (1 - α 1 * β₀ * (placeHalfInv P : ℂ)) *
          (1 - (α 0)⁻¹ * β₀⁻¹ * (placeHalfInv P : ℂ)) *
          (1 - (α 1)⁻¹ * β₀⁻¹ * (placeHalfInv P : ℂ)))⁻¹) /
        (adjointFactor P α * (1 - (placeInv P : ℂ))⁻¹) := by
  have hPv : ValidPlace P := hP.1
  have hα_inv : IsUnitTuple (fun i : Fin 2 => (α i)⁻¹) := fun i => by
    rw [norm_inv, hα i, inv_one]
  have hβ_inv : ‖β₀⁻¹‖ = 1 := by rw [norm_inv, hβ₀, inv_one]
  obtain ⟨_, hpos_sum⟩ := summable_macdonaldRay hPv hα hβ₀
  obtain ⟨hneg_summable, hneg_full⟩ := summable_macdonaldRay hPv hα_inv hβ_inv
  have hneg_step := hneg_summable.tsum_eq_zero_add
  rw [show macdonaldRayTerm P (fun i => (α i)⁻¹) β₀⁻¹ 0 = 1 from rfl] at hneg_step
  rw [macdonaldSplitSum, hpos_sum,
    show (∑' r : ℕ, macdonaldRayTerm P (fun i => (α i)⁻¹) β₀⁻¹ (r + 1)) =
      (∑' m : ℕ, macdonaldRayTerm P (fun i => (α i)⁻¹) β₀⁻¹ m) - 1 by
      linear_combination -hneg_step,
    hneg_full]
  obtain ⟨hp_pos, _, hlt1⟩ := placeInv_bounds hPv
  have ha0 : α 0 ≠ 0 := (conj_eq_inv_of_unit hα 0).1
  have ha1 : α 1 ≠ 0 := (conj_eq_inv_of_unit hα 1).1
  have hb0 : β₀ ≠ 0 := fun hz => by
    rw [hz, norm_zero] at hβ₀
    norm_num at hβ₀
  let X : ℂ := β₀ * (placeHalfInv P : ℂ)
  let Y : ℂ := β₀⁻¹ * (placeHalfInv P : ℂ)
  have hXY : X * Y = (placeInv P : ℂ) := by
    dsimp only [X, Y]
    have hsq_c : ((placeHalfInv P : ℂ)) ^ 2 = (placeInv P : ℂ) := by
      exact_mod_cast sq_placeHalfInv hPv
    calc
      β₀ * (placeHalfInv P : ℂ) * (β₀⁻¹ * (placeHalfInv P : ℂ))
        = (β₀ * β₀⁻¹) * (placeHalfInv P : ℂ) ^ 2 := by ring
      _ = (placeInv P : ℂ) := by rw [mul_inv_cancel₀ hb0, one_mul, hsq_c]
  have hne_c : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → 1 - a * (b * (placeHalfInv P : ℂ)) ≠ 0 := by
    intro a b ha hb hz
    have hlow := (centralTerm_norm_bounds hPv (le_of_eq ha) (le_of_eq hb)).2.1
    rw [show 1 - a * b * (placeHalfInv P : ℂ) = 0 by linear_combination hz, norm_zero] at hlow
    linarith [placeHalfInv_bounds hPv]
  let PX : ℂ := (1 - (α 0) * X) * (1 - α 1 * X)
  let QY : ℂ := (1 - (α 0)⁻¹ * Y) * (1 - (α 1)⁻¹ * Y)
  let N1 : ℂ := 1 - X * Y * (α 0) * α 1 * X ^ 2
  let N2 : ℂ := 1 - X * Y * (α 0)⁻¹ * (α 1)⁻¹ * Y ^ 2
  let R : ℂ := (1 - X * Y) * (1 - (α 0) * (α 1)⁻¹ * (X * Y)) * (1 - α 1 * (α 0)⁻¹ * (X * Y))
  have hPX : PX ≠ 0 := mul_ne_zero (hne_c (α 0) β₀ (hα 0) hβ₀) (hne_c (α 1) β₀ (hα 1) hβ₀)
  have hQY : QY ≠ 0 :=
    mul_ne_zero (hne_c (α 0)⁻¹ β₀⁻¹ (hα_inv 0) hβ_inv) (hne_c (α 1)⁻¹ β₀⁻¹ (hα_inv 1) hβ_inv)
  have hp_ne : 1 + X * Y ≠ 0 := by
    rw [hXY]
    exact_mod_cast ne_of_gt (by linarith : (0 : ℝ) < 1 + placeInv P)
  have hm_ne : 1 - X * Y ≠ 0 := by
    rw [hXY]
    exact_mod_cast ne_of_gt (by linarith : (0 : ℝ) < 1 - placeInv P)
  have hmotive : (motiveFactor P 2 : ℂ) =
      ((1 - (placeInv P : ℂ)) * (1 - (placeInv P : ℂ) ^ 2))⁻¹ := by
    simp [motiveFactor, motiveDenom, Fin.prod_univ_two, hP.2]
  have hadj : adjointFactor P α =
      ((1 - (placeInv P : ℂ)) * (1 - (α 0) * (α 1)⁻¹ * (placeInv P : ℂ)) *
        ((1 - α 1 * (α 0)⁻¹ * (placeInv P : ℂ)) * (1 - (placeInv P : ℂ))))⁻¹ := by
    simp [adjointFactor, adjointDenom, Fin.prod_univ_two, adjointTwistExp, hP.2,
      mul_inv_cancel₀ ha0, mul_inv_cancel₀ ha1]
  rw [hmotive, hadj, mul_assoc (α 0) β₀, mul_assoc (α 1) β₀,
    mul_assoc (α 0)⁻¹ β₀⁻¹, mul_assoc (α 1)⁻¹ β₀⁻¹, ← hXY]
  change (1 + X * Y)⁻¹ * (X * Y + N1 * PX⁻¹) + ((1 + X * Y)⁻¹ * (X * Y + N2 * QY⁻¹) - 1) =
    ((1 - X * Y) * (1 - (X * Y) ^ 2))⁻¹ *
      ((1 - (α 0) * X) * (1 - α 1 * X) * (1 - (α 0)⁻¹ * Y) * (1 - (α 1)⁻¹ * Y))⁻¹ /
      (((1 - X * Y) * (1 - (α 0) * (α 1)⁻¹ * (X * Y)) *
        ((1 - α 1 * (α 0)⁻¹ * (X * Y)) * (1 - X * Y)))⁻¹ * (1 - X * Y)⁻¹)
  rw [show (1 - (α 0) * X) * (1 - α 1 * X) * (1 - (α 0)⁻¹ * Y) * (1 - (α 1)⁻¹ * Y) =
    PX * QY by ring]
  apply mul_right_cancel₀ (mul_ne_zero hp_ne (mul_ne_zero hPX hQY))
  have hLHS : ((1 + X * Y)⁻¹ * (X * Y + N1 * PX⁻¹) +
      ((1 + X * Y)⁻¹ * (X * Y + N2 * QY⁻¹) - 1)) * ((1 + X * Y) * (PX * QY)) =
      (X * Y - 1) * PX * QY + N1 * QY + N2 * PX := by
    calc
      ((1 + X * Y)⁻¹ * (X * Y + N1 * PX⁻¹) +
          ((1 + X * Y)⁻¹ * (X * Y + N2 * QY⁻¹) - 1)) * ((1 + X * Y) * (PX * QY))
        = ((1 + X * Y)⁻¹ * (1 + X * Y)) * ((X * Y * PX + N1 * (PX⁻¹ * PX)) * QY +
            (X * Y * QY + N2 * (QY⁻¹ * QY)) * PX) - (1 + X * Y) * (PX * QY) := by ring
      _ = (X * Y - 1) * PX * QY + N1 * QY + N2 * PX := by
        rw [inv_mul_cancel₀ hp_ne, inv_mul_cancel₀ hPX, inv_mul_cancel₀ hQY]
        ring
  have hRHS : (((1 - X * Y) * (1 - (X * Y) ^ 2))⁻¹ * (PX * QY)⁻¹ /
      (((1 - X * Y) * (1 - (α 0) * (α 1)⁻¹ * (X * Y)) *
        ((1 - α 1 * (α 0)⁻¹ * (X * Y)) * (1 - X * Y)))⁻¹ * (1 - X * Y)⁻¹)) *
      ((1 + X * Y) * (PX * QY)) = R := by
    rw [div_eq_mul_inv, mul_inv _ (1 - X * Y)⁻¹, inv_inv, inv_inv,
      show (1 - X * Y) * (1 - (X * Y) ^ 2) = (1 - X * Y) ^ 2 * (1 + X * Y) by ring,
      mul_inv ((1 - X * Y) ^ 2), mul_inv PX QY]
    calc
      (((1 - X * Y) ^ 2)⁻¹ * (1 + X * Y)⁻¹ * (PX⁻¹ * QY⁻¹) *
          ((1 - X * Y) * (1 - (α 0) * (α 1)⁻¹ * (X * Y)) *
            ((1 - α 1 * (α 0)⁻¹ * (X * Y)) * (1 - X * Y)) * (1 - X * Y))) *
          ((1 + X * Y) * (PX * QY))
        = (((1 - X * Y) ^ 2)⁻¹ * (1 - X * Y) ^ 2) * ((1 + X * Y)⁻¹ * (1 + X * Y)) *
            (PX⁻¹ * PX) * (QY⁻¹ * QY) * R := by ring
      _ = R := by
        rw [inv_mul_cancel₀ (pow_ne_zero 2 hm_ne), inv_mul_cancel₀ hp_ne,
          inv_mul_cancel₀ hPX, inv_mul_cancel₀ hQY]
        ring
  rw [hLHS, hRHS]
  apply mul_right_cancel₀ (mul_ne_zero ha0 ha1)
  have hQY_m : QY * ((α 0) * α 1) = (α 0 - Y) * (α 1 - Y) := by
    calc
      QY * ((α 0) * α 1) = (α 0 - ((α 0)⁻¹ * α 0) * Y) * (α 1 - ((α 1)⁻¹ * α 1) * Y) := by ring
      _ = (α 0 - Y) * (α 1 - Y) := by
        rw [inv_mul_cancel₀ ha0, inv_mul_cancel₀ ha1, one_mul]
  have hN2_m : N2 * ((α 0) * α 1) = (α 0) * α 1 - X * Y ^ 3 := by
    calc
      N2 * ((α 0) * α 1) = (α 0) * α 1 - X * Y ^ 3 * ((α 0)⁻¹ * α 0) * ((α 1)⁻¹ * α 1) := by ring
      _ = (α 0) * α 1 - X * Y ^ 3 := by
        rw [inv_mul_cancel₀ ha0, inv_mul_cancel₀ ha1, mul_one, mul_one]
  have hR_m :
      R * ((α 0) * α 1) = (1 - X * Y) * (α 1 - (α 0) * (X * Y)) * (α 0 - α 1 * (X * Y)) := by
    calc
      R * ((α 0) * α 1) = (1 - X * Y) * (α 1 - (α 0) * ((α 1)⁻¹ * α 1) * (X * Y)) *
          (α 0 - α 1 * ((α 0)⁻¹ * α 0) * (X * Y)) := by ring
      _ = (1 - X * Y) * (α 1 - (α 0) * (X * Y)) * (α 0 - α 1 * (X * Y)) := by
        rw [inv_mul_cancel₀ ha1, inv_mul_cancel₀ ha0, mul_one, mul_one]
  calc
    ((X * Y - 1) * PX * QY + N1 * QY + N2 * PX) * ((α 0) * α 1)
      = ((X * Y - 1) * PX + N1) * (QY * ((α 0) * α 1)) + (N2 * ((α 0) * α 1)) * PX := by ring
    _ = ((X * Y - 1) * PX + N1) * ((α 0 - Y) * (α 1 - Y)) + ((α 0) * α 1 - X * Y ^ 3) * PX := by
      rw [hQY_m, hN2_m]
    _ = (1 - X * Y) * (α 1 - (α 0) * (X * Y)) * (α 0 - α 1 * (X * Y)) := by ring
    _ = R * ((α 0) * α 1) := hR_m.symm

/-! ### Section 5: Spherical Hilbert Lines, Scaling, Ramanujan Bounds, and Euler Products -/
/-- Squared l^2 Hilbert norm sum_i |v_i|^2 of a finite-dimensional complex vector. -/
noncomputable def l2NormSq {m : ℕ} (v : Fin m → ℂ) : ℝ := ∑ i : Fin m, Complex.normSq (v i)
/-- Euclidean l^2 Hilbert norm sqrt(sum_i |v_i|^2) of a finite-dimensional complex vector. -/
noncomputable def l2Norm {m : ℕ} (v : Fin m → ℂ) : ℝ := Real.sqrt (l2NormSq v)
/-- Normalized rescaling v / ‖v‖_2 of a vector in C^m. -/
noncomputable def unitRescale {m : ℕ} (v : Fin m → ℂ) : Fin m → ℂ := fun i => (l2Norm v : ℂ)⁻¹ * v i
/-- Guarded complex scalar normalization z / ‖z‖. -/
noncomputable def scalarUnitNorm (z : ℂ) : ℂ := z / (‖z‖ : ℂ)
/-- Nonnegativity of l2NormSq and identity l2Norm(v)^2 = l2NormSq(v). -/
theorem l2Norm_sq_eq {m : ℕ} (v : Fin m → ℂ) :
    0 ≤ l2NormSq v ∧ l2Norm v ^ 2 = l2NormSq v := by
  have hnn : 0 ≤ l2NormSq v := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (v i)
  exact ⟨hnn, Real.sq_sqrt hnn⟩
/-- Guarded norm identity ‖scalarUnitNorm z‖ = 1 for every nonzero complex scalar z ≠ 0. -/
theorem norm_scalarUnitNorm {z : ℂ} (hz : z ≠ 0) : ‖scalarUnitNorm z‖ = 1 := by
  rw [scalarUnitNorm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz)]
/-- Homogeneous quadratic scaling l2NormSq(c • v) = |c|^2 l2NormSq(v). -/
@[scoped simp] theorem l2NormSq_smul {m : ℕ} (c : ℂ) (v : Fin m → ℂ) :
    l2NormSq (fun i => c * v i) = Complex.normSq c * l2NormSq v := by
  simp [l2NormSq, map_mul, Finset.mul_sum]
/-- Rescaling any vector of positive l^2 norm produces a vector of l^2 norm squared equal to 1. -/
theorem l2NormSq_unitRescale {m : ℕ} {v : Fin m → ℂ} (hv : 0 < l2Norm v) :
    l2NormSq (unitRescale v) = 1 := by
  have hsq : l2Norm v ^ 2 = l2NormSq v := (l2Norm_sq_eq v).2
  change l2NormSq (fun i => (l2Norm v : ℂ)⁻¹ * v i) = 1
  rw [l2NormSq_smul, map_inv₀, Complex.normSq_ofReal, ← sq, hsq, inv_mul_cancel₀ (by nlinarith)]
/-- Pair of spherical vectors in the hyperspecial K_v-fixed lines modeled inside C^{rk+1} × C^{rk}.
-/
structure SphericalLine where
  /-- Smaller unitary rank n. -/
  rk : ℕ
  /-- Spherical vector in the U(n + 1) representation space. -/
  vecOne : Fin (rk + 1) → ℂ
  /-- Spherical vector in the U(n) representation space. -/
  vecZero : Fin rk → ℂ
/-- Predicate asserting positive rank and normalized Hilbert norm on both spherical vectors. -/
def IsUnitSpherical (L : SphericalLine) : Prop :=
  1 ≤ L.rk ∧ l2NormSq L.vecOne = 1 ∧ l2NormSq L.vecZero = 1
/-- Canonical normalized spherical vector pair for U(3) × U(2). -/
noncomputable def sphericalLineU3U2 : SphericalLine where
  rk := 2
  vecOne := ![((3 : ℂ) + 4 * Complex.I) / 5, 0, 0]
  vecZero := ![0, Complex.I]
/-- Higher-rank normalized spherical vector pair for U(4) × U(3) with multi-coordinate support. -/
noncomputable def sphericalLineU4U3 : SphericalLine where
  rk := 3
  vecOne := ![(3 : ℂ) / 5, 0, 0, 4 * Complex.I / 5]
  vecZero := ![(4 : ℂ) / 5, 3 * Complex.I / 5, 0]
/-- Non-normalized scaled spherical vector pair for U(3) × U(2) with norm-squares 2 and 3. -/
noncomputable def scaledLineU3U2 : SphericalLine where
  rk := 2
  vecOne := ![Complex.I, 1, 0]
  vecZero := ![1 + Complex.I, 1]
/-- Scoped inhabitedness of spherical lines via the canonical U(3) × U(2) pair. -/
noncomputable scoped instance instInhabitedSphericalLine : Inhabited SphericalLine :=
  ⟨sphericalLineU3U2⟩
/-- The canonical U(3) × U(2) spherical vector pair has normalized Hilbert norm on both factors. -/
theorem isUnitSpherical_u3u2 : IsUnitSpherical sphericalLineU3U2 := by
  refine ⟨by decide, ?_, ?_⟩
  · change ∑ i : Fin 3, Complex.normSq (![((3 : ℂ) + 4 * Complex.I) / 5, 0, 0] i) = 1
    rw [Fin.sum_univ_three]
    simp [Complex.normSq_apply]
    norm_num
  · change ∑ i : Fin 2, Complex.normSq (![(0 : ℂ), Complex.I] i) = 1
    rw [Fin.sum_univ_two]
    simp
/-- The canonical U(4) × U(3) spherical vector pair has normalized Hilbert norm on both factors. -/
theorem isUnitSpherical_u4u3 : IsUnitSpherical sphericalLineU4U3 := by
  refine ⟨by decide, ?_, ?_⟩
  · change ∑ i : Fin 4, Complex.normSq (![(3 : ℂ) / 5, 0, 0, 4 * Complex.I / 5] i) = 1
    rw [Fin.sum_univ_four]
    simp [Complex.normSq_apply]
    norm_num
  · change ∑ i : Fin 3, Complex.normSq (![(4 : ℂ) / 5, 3 * Complex.I / 5, 0] i) = 1
    rw [Fin.sum_univ_three]
    simp [Complex.normSq_apply]
    norm_num
/-- Exact l^2 norm-squares 2 and 3 on the scaled U(3) × U(2) spherical line. -/
theorem norms_scaledLineU3U2 :
    scaledLineU3U2.rk = 2 ∧ l2NormSq scaledLineU3U2.vecOne = 2 ∧
      l2NormSq scaledLineU3U2.vecZero = 3 := by
  refine ⟨rfl, ?_, ?_⟩
  · change ∑ i : Fin 3, Complex.normSq (![Complex.I, (1 : ℂ), 0] i) = 2
    rw [Fin.sum_univ_three]
    norm_num
  · change ∑ i : Fin 2, Complex.normSq (![1 + Complex.I, (1 : ℂ)] i) = 3
    rw [Fin.sum_univ_two]
    simp [Complex.normSq_apply]
    norm_num
/-- Unnormalized local matrix-coefficient period J_v(v_1, v_1, w_0, w_0) on a spherical pair L. -/
noncomputable def sphericalPeriod (P : UnramifiedPlace) (S : SatakePair)
    (L : SphericalLine) : ℂ :=
  (l2NormSq L.vecOne : ℂ) * (l2NormSq L.vecZero : ℂ) * unitSphericalPeriod P S.alpha S.beta
/-- Harris-Ichino-Ikeda normalized local spherical period J_v^♮(v_1, v_1, w_0, w_0). -/
noncomputable def normalizedPeriod (P : UnramifiedPlace) (S : SatakePair)
    (L : SphericalLine) : ℂ :=
  sphericalPeriod P S L / harrisEulerQuot P S.alpha S.beta
/-- Real-valuedness, strict positivity, and nonvanishing of the unnormalized spherical period. -/
theorem unitPeriod_pos_real {P : UnramifiedPlace} (hP : ValidPlace P)
    {S : SatakePair} (hS : ConjSelfDualPair S) :
    (unitSphericalPeriod P S.alpha S.beta).im = 0 ∧
      0 < (unitSphericalPeriod P S.alpha S.beta).re ∧ harrisEulerQuot P S.alpha S.beta ≠ 0 := by
  obtain ⟨⟨_, hα, hβ⟩, hcα, hcβ⟩ := hS
  obtain ⟨hm_pos, _⟩ := motiveFactor_pos hP (S.rk + 1)
  obtain ⟨_, hc_pos, hc_real⟩ := centralRankin_pos_real hP hα hβ hcα hcβ
  obtain ⟨_, ha₁_pos, ha₁_real⟩ := adjointFactor_pos_real hP hα
  obtain ⟨_, ha₀_pos, ha₀_real⟩ := adjointFactor_pos_real hP hβ
  let r : ℝ := motiveFactor P (S.rk + 1) * (centralRankinFactor P S.alpha S.beta).re /
    ((adjointFactor P S.alpha).re * (adjointFactor P S.beta).re)
  have hr_pos : 0 < r := div_pos (mul_pos hm_pos hc_pos) (mul_pos ha₁_pos ha₀_pos)
  have hratio_eq : harrisEulerQuot P S.alpha S.beta = (r : ℂ) := by
    dsimp only [harrisEulerQuot, r]
    rw [hc_real, ha₁_real, ha₀_real]
    push_cast
    rfl
  rw [unitPeriod_eq_eulerQuot hP hα hβ, hratio_eq]
  exact ⟨Complex.ofReal_im r, by simpa using hr_pos, Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)⟩
/-- On any spherical vector pair L, the normalized local period J_v^♮ equals ‖v_1‖_2^2 ‖w_0‖_2^2. -/
theorem normalizedPeriod_eq_norms {P : UnramifiedPlace} (hP : ValidPlace P)
    {S : SatakePair} (hS : ConjSelfDualPair S) (L : SphericalLine) :
    normalizedPeriod P S L = (l2NormSq L.vecOne : ℂ) * (l2NormSq L.vecZero : ℂ) := by
  obtain ⟨_, _, hratio_ne⟩ := unitPeriod_pos_real hP hS
  rw [normalizedPeriod, sphericalPeriod, unitPeriod_eq_eulerQuot hP hS.1.2.1 hS.1.2.2,
    mul_div_assoc, div_self hratio_ne, mul_one]
/-- Harris Theorem 2.12 / Ichino-Ikeda Theorem 1.2 evaluation J_v^♮ = 1 on normalized vectors. -/
theorem normalizedPeriod_unit_one {P : UnramifiedPlace} (hP : ValidPlace P)
    {S : SatakePair} (hS : ConjSelfDualPair S) {L : SphericalLine} (hL : IsUnitSpherical L) :
    normalizedPeriod P S L = 1 := by
  rw [normalizedPeriod_eq_norms hP hS L, hL.2.1, hL.2.2]
  norm_num
/-- Quartic norm homogeneity under scalar multiplication and rescaling back to J_v^♮ = 1. -/
theorem sphericalPeriod_scaling {P : UnramifiedPlace} (hP : ValidPlace P)
    {S : SatakePair} (hS : ConjSelfDualPair S) (L : SphericalLine) (c₁ c₀ : ℂ)
    (hv₁ : 0 < l2Norm L.vecOne) (hv₀ : 0 < l2Norm L.vecZero) :
    sphericalPeriod P S
        { rk := L.rk, vecOne := fun i => c₁ * L.vecOne i, vecZero := fun j => c₀ * L.vecZero j } =
      (Complex.normSq c₁ : ℂ) * (Complex.normSq c₀ : ℂ) * sphericalPeriod P S L ∧
      normalizedPeriod P S
        { rk := L.rk, vecOne := unitRescale L.vecOne, vecZero := unitRescale L.vecZero } = 1 := by
  refine ⟨?_, ?_⟩
  · simp only [sphericalPeriod, l2NormSq_smul, Complex.ofReal_mul]
    ring
  · rw [normalizedPeriod_eq_norms hP hS, l2NormSq_unitRescale hv₁, l2NormSq_unitRescale hv₀]
    norm_num
/-- Satake-angle-independent lower Ramanujan envelope for J_v(v_1^0, v_1^0, w_0^0, w_0^0). -/
noncomputable def ramanujanLower (P : UnramifiedPlace) (n : ℕ) : ℝ :=
  motiveFactor P (n + 1) * (1 + placeHalfInv P)⁻¹ ^ ((n + 1) * n) *
    ((1 - placeInv P) ^ ((n + 1) * (n + 1)) * (1 - placeInv P) ^ (n * n))
/-- Satake-angle-independent upper Ramanujan envelope for J_v(v_1^0, v_1^0, w_0^0, w_0^0). -/
noncomputable def ramanujanUpper (P : UnramifiedPlace) (n : ℕ) : ℝ :=
  motiveFactor P (n + 1) * (1 - placeHalfInv P)⁻¹ ^ ((n + 1) * n) *
    ((1 + placeInv P) ^ ((n + 1) * (n + 1)) * (1 + placeInv P) ^ (n * n))
/-- Uniform two-sided Ramanujan bounds on J_v independent of the Satake eigenangles. -/
theorem unitPeriod_ramanujan {P : UnramifiedPlace} (hP : ValidPlace P)
    {S : SatakePair} (hS : ConjSelfDualPair S) :
    0 < ramanujanLower P S.rk ∧
      ramanujanLower P S.rk ≤ (unitSphericalPeriod P S.alpha S.beta).re ∧
      (unitSphericalPeriod P S.alpha S.beta).re ≤ ramanujanUpper P S.rk := by
  obtain ⟨⟨_, hα, hβ⟩, hcα, hcβ⟩ := hS
  obtain ⟨hp_pos, _, hlt1⟩ := placeInv_bounds hP
  obtain ⟨hh_pos, _, hlt1_h⟩ := placeHalfInv_bounds hP
  obtain ⟨hm_pos, _⟩ := motiveFactor_pos hP (S.rk + 1)
  obtain ⟨hc_low, hc_high⟩ := centralRankin_bounds hP hα hβ hcα hcβ
  obtain ⟨ha₁_low, ha₁_high⟩ := adjointFactor_bounds hP hα
  obtain ⟨ha₀_low, ha₀_high⟩ := adjointFactor_bounds hP hβ
  obtain ⟨_, ha₁_pos, ha₁_real⟩ := adjointFactor_pos_real hP hα
  obtain ⟨_, ha₀_pos, ha₀_real⟩ := adjointFactor_pos_real hP hβ
  obtain ⟨_, hc_pos, hc_real⟩ := centralRankin_pos_real hP hα hβ hcα hcβ
  have hsub_pos : 0 < 1 - placeInv P := by linarith
  have hsub_h_pos : 0 < 1 - placeHalfInv P := by linarith
  have hre_eq : (unitSphericalPeriod P S.alpha S.beta).re =
      motiveFactor P (S.rk + 1) * (centralRankinFactor P S.alpha S.beta).re *
        ((adjointFactor P S.alpha).re * (adjointFactor P S.beta).re)⁻¹ := by
    rw [unitPeriod_eq_eulerQuot hP hα hβ, harrisEulerQuot, hc_real, ha₁_real, ha₀_real,
      div_eq_mul_inv]
    norm_cast
  have hadj_prod_le := mul_le_mul ha₁_high ha₀_high (le_of_lt ha₀_pos)
    (le_trans (le_of_lt ha₁_pos) ha₁_high)
  have hadj_prod_ge := mul_le_mul ha₁_low ha₀_low (by positivity) (le_of_lt ha₁_pos)
  have hinv_ge : (1 - placeInv P) ^ ((S.rk + 1) * (S.rk + 1)) * (1 - placeInv P) ^ (S.rk * S.rk) ≤
      ((adjointFactor P S.alpha).re * (adjointFactor P S.beta).re)⁻¹ := by
    simpa only [mul_inv, inv_pow, inv_inv] using inv_anti₀ (mul_pos ha₁_pos ha₀_pos) hadj_prod_le
  have hinv_le : ((adjointFactor P S.alpha).re * (adjointFactor P S.beta).re)⁻¹ ≤
      (1 + placeInv P) ^ ((S.rk + 1) * (S.rk + 1)) * (1 + placeInv P) ^ (S.rk * S.rk) := by
    have hpos_lb : 0 < (1 + placeInv P)⁻¹ ^ ((S.rk + 1) * (S.rk + 1)) *
        (1 + placeInv P)⁻¹ ^ (S.rk * S.rk) := by positivity
    simpa only [mul_inv, inv_pow, inv_inv] using inv_anti₀ hpos_lb hadj_prod_ge
  rw [hre_eq]
  refine ⟨by dsimp only [ramanujanLower]
             positivity, ?_, ?_⟩
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hc_low (le_of_lt hm_pos)) hinv_ge (by positivity)
      (mul_nonneg (le_of_lt hm_pos) (le_of_lt hc_pos))
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hc_high (le_of_lt hm_pos)) hinv_le
      (inv_nonneg.mpr (le_of_lt (mul_pos ha₁_pos ha₀_pos))) (by positivity)
/-- Over any finite set F of unramified places, prod_{v ∈ F} J_v^♮ = 1 on normalized vectors. -/
theorem prod_normalized_eq_one {ι : Type*} (F : Finset ι)
    (P : ι → UnramifiedPlace) (S : ι → SatakePair) (L : ι → SphericalLine)
    (hP : ∀ v ∈ F, ValidPlace (P v)) (hS : ∀ v ∈ F, ConjSelfDualPair (S v))
    (hL : ∀ v ∈ F, IsUnitSpherical (L v)) :
    ∏ v ∈ F, normalizedPeriod (P v) (S v) (L v) = 1 :=
  Finset.prod_eq_one fun v hv => normalizedPeriod_unit_one (hP v hv) (hS v hv) (hL v hv)
/-- Cofinite global Euler product stabilization when adjoining disjoint unramified places U. -/
theorem prod_cofinite_stab {ι : Type*} [DecidableEq ι] (R U : Finset ι)
    (hdisj : Disjoint R U) (locJ : ι → ℂ)
    (P : ι → UnramifiedPlace) (S : ι → SatakePair) (L : ι → SphericalLine)
    (hunram : ∀ v ∈ U, locJ v = normalizedPeriod (P v) (S v) (L v))
    (hP : ∀ v ∈ U, ValidPlace (P v)) (hS : ∀ v ∈ U, ConjSelfDualPair (S v))
    (hL : ∀ v ∈ U, IsUnitSpherical (L v)) :
    ∏ v ∈ R ∪ U, locJ v = ∏ v ∈ R, locJ v := by
  rw [Finset.prod_union hdisj, Finset.prod_congr rfl hunram,
    prod_normalized_eq_one U P S L hP hS hL, mul_one]

/-! ### Section 6: Hypothesis Sharpness Counterexamples and Ground Verifications -/
/-- Untempered Arthur / complementary-series parameter α_0 = q_v^{1/2}, α_{last} = q_v^{-1/2}. -/
noncomputable def arthurAlpha (P : UnramifiedPlace) (n : ℕ) : Fin (n + 1) → ℂ := fun i =>
  if (i : ℕ) = 0 then (Real.sqrt (P.card : ℝ) : ℂ)
  else if i = Fin.last n then (placeHalfInv P : ℂ) else 1
/-- Trivial unramified Satake parameter tuple (1, ..., 1) on GL_n. -/
def trivialBeta (n : ℕ) : Fin n → ℂ := fun _ => 1
/-- Sharpness Counterexample 1: untempered Arthur parameter creates a central pole at s = 1/2. -/
theorem centralPole_arthurAlpha {P : UnramifiedPlace} (hP : ValidPlace P) {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsUnitTuple (arthurAlpha P n) ∧
      centralRankinDenom P (arthurAlpha P n) (trivialBeta n) = 0 := by
  obtain ⟨h2, hpos⟩ := card_real_ge_two hP
  have hsq_gt1 : 1 < Real.sqrt (P.card : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsq_ne : (Real.sqrt (P.card : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))
  refine ⟨fun hu => ?_, ?_⟩
  · have h0 := hu 0
    simp only [arthurAlpha, Fin.val_zero, ite_true, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h0
    linarith
  · rw [centralRankinDenom]
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1))) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) ?_
    simp only [arthurAlpha, Fin.val_zero, ite_true, trivialBeta, mul_one, placeHalfInv,
      Complex.ofReal_inv, mul_inv_cancel₀ hsq_ne, sub_self]
/-- Closed ground refutation of unpunctured central evaluation at q_v = 3 on U(3) × U(2). -/
theorem centralPole_inert3_u3u2 :
    centralRankinDenom inertPlace3 (arthurAlpha inertPlace3 2) (trivialBeta 2) = 0 :=
  (centralPole_arthurAlpha validPlace_inertPlace3 (by decide)).2
/-- Untempered Steinberg Satake tuple with α_0 = q_v^{1/2}, α_1 = q_v^{-1/2} (ratio q_v). -/
noncomputable def steinbergAlpha (P : UnramifiedPlace) (n : ℕ) : Fin (n + 1) → ℂ := fun i =>
  if (i : ℕ) = 0 then (Real.sqrt (P.card : ℝ) : ℂ)
  else if (i : ℕ) = 1 then (placeHalfInv P : ℂ) else 1
/-- Sharpness Counterexample 2: Steinberg ratio α_0 / α_1 = q_v creates an adjoint pole at s = 1. -/
theorem adjointPole_steinberg {P : UnramifiedPlace} (hP : ValidPlace P) {n : ℕ} (hn : 1 ≤ n) :
    (∀ i : Fin (n + 1), steinbergAlpha P n i ≠ 0) ∧ ¬ IsUnitTuple (steinbergAlpha P n) ∧
      adjointDenom P (steinbergAlpha P n) = 0 := by
  obtain ⟨h2, hpos⟩ := card_real_ge_two hP
  have hsq_pos : 0 < Real.sqrt (P.card : ℝ) := Real.sqrt_pos.mpr hpos
  have hsq_gt1 : 1 < Real.sqrt (P.card : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hcard_ne : (P.card : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  refine ⟨fun i => ?_, fun hu => ?_, ?_⟩
  · dsimp only [steinbergAlpha]
    split_ifs
    · exact Complex.ofReal_ne_zero.mpr (ne_of_gt hsq_pos)
    · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (placeHalfInv_bounds hP).1)
    · exact one_ne_zero
  · have h0 := hu 0
    simp only [steinbergAlpha, Fin.val_zero, ite_true, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hsq_pos)] at h0
    linarith
  · rw [adjointDenom]
    let i₀ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
    let i₁ : Fin (n + 1) := ⟨1, Nat.succ_lt_succ hn⟩
    have h01 : i₀ ≠ i₁ := fun heq => by
      have hv := congrArg Fin.val heq
      norm_num [i₀, i₁] at hv
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ i₁) ?_
    have hi₀ : steinbergAlpha P n i₀ = (Real.sqrt (P.card : ℝ) : ℂ) := by simp [steinbergAlpha, i₀]
    have hi₁ : steinbergAlpha P n i₁ = (placeHalfInv P : ℂ) := by simp [steinbergAlpha, i₁]
    have htw : adjointTwistExp i₀ i₁ = 0 := by simp [adjointTwistExp, h01]
    have hprod_q : (Real.sqrt (P.card : ℝ) : ℂ) * ((placeHalfInv P : ℂ))⁻¹ = (P.card : ℂ) := by
      rw [placeHalfInv, Complex.ofReal_inv, inv_inv, ← Complex.ofReal_mul, ← sq,
        Real.sq_sqrt (le_of_lt hpos)]
      norm_cast
    rw [hi₀, hi₁, htw, pow_zero, mul_one, hprod_q, placeInv, Complex.ofReal_inv,
      Complex.ofReal_natCast, mul_inv_cancel₀ hcard_ne, sub_self]
/-- Closed ground refutation of unpunctured adjoint evaluation for Steinberg data at q_v = 5. -/
theorem adjointPole_split5_u3 :
    adjointDenom splitPlace5 (steinbergAlpha splitPlace5 2) = 0 :=
  (adjointPole_steinberg validPlace_splitPlace5 (by decide)).2.2
/-- Degenerate boundary pseudo-place with residue cardinality q = 1 and split sign +1. -/
def degeneratePlace1 : UnramifiedPlace := { card := 1, quadSign := 1 }
theorem placeInv_degeneratePlace1 :
    placeInv degeneratePlace1 = 1 ∧ placeHalfInv degeneratePlace1 = 1 := by
  norm_num [placeInv, placeHalfInv, degeneratePlace1]
/-- Sharpness Counterexample 3: at q = 1, ValidPlace fails and motiveDenom vanishes identically. -/
theorem motiveCollapse_deg1 (n : ℕ) :
    ¬ ValidPlace degeneratePlace1 ∧ motiveDenom degeneratePlace1 (n + 1) = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have hc := h.1
    norm_num [degeneratePlace1] at hc
  · rw [motiveDenom]
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1))) ?_
    simp [degeneratePlace1, placeInv]
/-- Closed ground verification of distinct eigenvalues, strict period positivity, and J_v^♮ = 1. -/
theorem ground_period_checks :
    satakePairU3U2.alpha 0 ≠ satakePairU3U2.alpha 1 ∧
      0 < (unitSphericalPeriod inertPlace3 satakePairU3U2.alpha satakePairU3U2.beta).re ∧
      normalizedPeriod splitPlace5 satakePairU3U2Pyth sphericalLineU3U2 = 1 ∧
      normalizedPeriod inertPlace7 satakePairU4U3 sphericalLineU4U3 = 1 := by
  refine ⟨fun h => ?_,
    (unitPeriod_pos_real validPlace_inertPlace3 conjSelfDual_satakePairU3U2).2.1,
    normalizedPeriod_unit_one validPlace_splitPlace5 conjSelfDual_satakePairPyth
      isUnitSpherical_u3u2,
    normalizedPeriod_unit_one validPlace_inertPlace7 conjSelfDual_satakePairU4U3
      isUnitSpherical_u4u3⟩
  have him := congrArg Complex.im h
  simp [satakePairU3U2] at him
/-- Closed ground verification of quartic norm scaling J_v^♮ = 2 * 3 = 6 on scaledLineU3U2. -/
theorem ground_scaled_inert3 :
    normalizedPeriod inertPlace3 satakePairU3U2 scaledLineU3U2 = 6 := by
  rw [normalizedPeriod_eq_norms validPlace_inertPlace3 conjSelfDual_satakePairU3U2,
    norms_scaledLineU3U2.2.1, norms_scaledLineU3U2.2.2]
  norm_num

end RepresentationTheory.ClassicalGroups.UnramifiedPeriodFactor
