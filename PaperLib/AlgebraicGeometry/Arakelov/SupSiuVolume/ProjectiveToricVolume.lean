module

public import PaperLib.AlgebraicGeometry.Arakelov.ArithmeticChowRing
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Int.Interval

/-!
# Toric Small-Section Volume and Yuan's Arithmetic Siu Inequality on $\mathbb{P}^d_{\mathbb{Z}}$

For every projective dimension $d \ge 1$ (arithmetic dimension $d + 1 \ge 2$), this module develops
the unconditional small-section arithmetic volume $\widehat{\mathrm{vol}}$, the arithmetic
Hilbert–Samuel identity, and Yuan's arithmetic Siu inequality on $\mathbb{P}^d_{\mathbb{Z}}$ using
homogeneous integer polynomials `MvPolynomial (Fin (d + 1)) ℤ`, the archimedean Weil unit-torus
supremum norm on $(S^1)^{d+1} \subset \mathbb{C}^{d+1}$, and `ProjectiveArithChowRing (d + 1)`.

## Main declarations

- `evalComplex`, `unitPolytorus`, `torusSupNorm`: complex polynomial evaluation, unit polytorus
  $(S^1)^{d+1}$, and archimedean Weil torus supremum norm.
- `abs_coeff_le_torusSupNorm`, `homogExponents`, `card_homogExponents`, `maxHomogCoeffNorm`,
  `torusSupNorm_le_choose_mul_maxHomogCoeffNorm`: Cauchy–Parseval sandwich and stars-and-bars.
- `projSmallSections`, `finite_projSmallSections`, `le_card_projSmallSections`,
  `card_projSmallSections_le`: small-section set, finiteness, and box-counting bounds.
- `projSectionVolSeq`, `projArithSectionVol`, `tendsto_projSmallSections_log_card`,
  `projArithSectionVol_eq`: small-section arithmetic volume and exact limit evaluation.
- `projTwistedBundle`, `arithVol_projTwistedBundle`, `arithDeg_pow_mul_projTwistedBundle`,
  `IsProjNef`, `arithHilbertSamuel_projective`, `arithSiu_projective`,
  `arithHilbertSamuel_counterexample_non_nef`, `arithSiu_counterexample_non_nef`: intersection
  formulas, nefness, arithmetic Hilbert–Samuel, Yuan's arithmetic Siu inequality, and sharpness.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.ProjectiveToricVolume

private theorem projArithChowSMulCommInst (n : ℕ) :
    SMulCommClass ℝ (ProjectiveArithChowRing n) (ProjectiveArithChowRing n) :=
  let _ : Module ℝ (Polynomial ℝ) := inferInstance
  let _ : SMulCommClass ℝ (Polynomial ℝ) (Polynomial ℝ) := inferInstance
  let _ : IsScalarTower ℝ (Polynomial ℝ) (Polynomial ℝ) := inferInstance
  let _ : Module ℝ (TruncatedFormRing n) := inferInstance
  let _ : SMulCommClass ℝ (TruncatedFormRing n) (TruncatedFormRing n) := inferInstance
  let _ : IsScalarTower ℝ (TruncatedFormRing n) (TruncatedFormRing n) := inferInstance
  ⟨fun r x y ↦ TrivSqZeroExt.ext (mul_smul_comm r x.fst y.fst).symm (by
    change r • (x.fst * y.snd + x.snd * y.fst) = x.fst * (r • y.snd) + x.snd * (r • y.fst)
    rw [smul_add, mul_smul_comm, mul_smul_comm])⟩

private theorem projArithChowScalarTowerInst (n : ℕ) :
    IsScalarTower ℝ (ProjectiveArithChowRing n) (ProjectiveArithChowRing n) :=
  let _ : Module ℝ (Polynomial ℝ) := inferInstance
  let _ : SMulCommClass ℝ (Polynomial ℝ) (Polynomial ℝ) := inferInstance
  let _ : IsScalarTower ℝ (Polynomial ℝ) (Polynomial ℝ) := inferInstance
  let _ : Module ℝ (TruncatedFormRing n) := inferInstance
  let _ : SMulCommClass ℝ (TruncatedFormRing n) (TruncatedFormRing n) := inferInstance
  let _ : IsScalarTower ℝ (TruncatedFormRing n) (TruncatedFormRing n) := inferInstance
  ⟨fun r x y ↦ TrivSqZeroExt.ext (smul_mul_assoc r x.fst y.fst) (by
    change (r • x.fst) * y.snd + (r • x.snd) * y.fst = r • (x.fst * y.snd + x.snd * y.fst)
    rw [smul_add, smul_mul_assoc, smul_mul_assoc])⟩

attribute [local instance] projArithChowSMulCommInst projArithChowScalarTowerInst


open Filter Topology

/-! ### Part 1: Homogeneous Integer Polynomials and Unit-Torus Supremum Norm -/

section TorusSupNorm

/-- Complex evaluation `P(z)` of `P : MvPolynomial (Fin (d + 1)) ℤ` at `z : Fin (d + 1) → ℂ`. -/
noncomputable def evalComplex {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ)
    (z : Fin (d + 1) → ℂ) : ℂ :=
  MvPolynomial.eval₂ (Int.castRingHom ℂ) z P

/-- Unfolding of `evalComplex` as `MvPolynomial.eval₂ (Int.castRingHom ℂ)`. -/
@[simp]
theorem evalComplex_apply {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ) (z : Fin (d + 1) → ℂ) :
    evalComplex P z = MvPolynomial.eval₂ (Int.castRingHom ℂ) z P := rfl

/-- Evaluation of the zero polynomial vanishes identically. -/
theorem evalComplex_zero {d : ℕ} (z : Fin (d + 1) → ℂ) :
    evalComplex (0 : MvPolynomial (Fin (d + 1)) ℤ) z = 0 :=
  (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) z).map_zero

/-- Evaluation of the constant polynomial `1` equals `1`. -/
theorem evalComplex_one {d : ℕ} (z : Fin (d + 1) → ℂ) :
    evalComplex (1 : MvPolynomial (Fin (d + 1)) ℤ) z = 1 :=
  (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) z).map_one

/-- Additivity of `evalComplex`. -/
theorem evalComplex_add {d : ℕ} (P Q : MvPolynomial (Fin (d + 1)) ℤ) (z : Fin (d + 1) → ℂ) :
    evalComplex (P + Q) z = evalComplex P z + evalComplex Q z :=
  (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) z).map_add P Q

/-- Negation compatibility of `evalComplex`. -/
theorem evalComplex_neg {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ) (z : Fin (d + 1) → ℂ) :
    evalComplex (-P) z = -evalComplex P z :=
  (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) z).map_neg P

/-- Multiplicativity of `evalComplex`. -/
theorem evalComplex_mul {d : ℕ} (P Q : MvPolynomial (Fin (d + 1)) ℤ) (z : Fin (d + 1) → ℂ) :
    evalComplex (P * Q) z = evalComplex P z * evalComplex Q z :=
  (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) z).map_mul P Q

/-- Power compatibility of `evalComplex`. -/
theorem evalComplex_pow {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ) (m : ℕ)
    (z : Fin (d + 1) → ℂ) :
    evalComplex (P ^ m) z = evalComplex P z ^ m :=
  (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) z).map_pow P m

/-- The compact distinguished unit polytorus $(S^1)^{d+1} \subset \mathbb{C}^{d+1}$. -/
def unitPolytorus (d : ℕ) : Set (Fin (d + 1) → ℂ) := {z | ∀ i, ‖z i‖ = 1}

/-- Definitional unfolding of `unitPolytorus`. -/
@[simp]
theorem unitPolytorus_def (d : ℕ) : unitPolytorus d = {z | ∀ i, ‖z i‖ = 1} := rfl

/-- Membership characterization for `unitPolytorus`. -/
theorem mem_unitPolytorus {d : ℕ} {z : Fin (d + 1) → ℂ} :
    z ∈ unitPolytorus d ↔ ∀ i, ‖z i‖ = 1 := Iff.rfl

/-- The all-ones tuple `(1, …, 1)` belongs to `unitPolytorus d`. -/
theorem ones_mem_unitPolytorus (d : ℕ) :
    (fun _ : Fin (d + 1) ↦ (1 : ℂ)) ∈ unitPolytorus d := fun _ ↦ norm_one

/-- `unitPolytorus d` is nonempty in every dimension `d`. -/
theorem unitPolytorus_nonempty (d : ℕ) : (unitPolytorus d).Nonempty :=
  ⟨fun _ ↦ 1, ones_mem_unitPolytorus d⟩

/-- Archimedean Weil unit-torus supremum norm $\sup_{z \in (S^1)^{d+1}} \lVert P(z) \rVert$. -/
noncomputable def torusSupNorm {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ) : ℝ :=
  sSup ((fun z ↦ ‖evalComplex P z‖) '' unitPolytorus d)

/-- Definitional unfolding of `torusSupNorm`. -/
@[simp]
theorem torusSupNorm_def {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ) :
    torusSupNorm P = sSup ((fun z ↦ ‖evalComplex P z‖) '' unitPolytorus d) := rfl

private lemma norm_monomial_prod_eq_one {d : ℕ} {z : Fin (d + 1) → ℂ}
    (hz : z ∈ unitPolytorus d) (α : Fin (d + 1) →₀ ℕ) :
    ‖∏ i : Fin (d + 1), z i ^ α i‖ = 1 := by
  rw [norm_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [norm_pow, hz i, one_pow]

private lemma norm_evalComplex_le_sum_support {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ)
    {z : Fin (d + 1) → ℂ} (hz : z ∈ unitPolytorus d) :
    ‖evalComplex P z‖ ≤ ∑ α ∈ P.support, |(P.coeff α : ℝ)| := by
  rw [evalComplex_apply, MvPolynomial.eval₂_eq']
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  change ‖(P.coeff α : ℂ) * ∏ i : Fin (d + 1), z i ^ α i‖ ≤ |(P.coeff α : ℝ)|
  rw [norm_mul, norm_monomial_prod_eq_one hz, mul_one, Complex.norm_intCast]

private lemma bddAbove_image_norm_evalComplex {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ) :
    BddAbove ((fun z ↦ ‖evalComplex P z‖) '' unitPolytorus d) := by
  refine ⟨∑ α ∈ P.support, |(P.coeff α : ℝ)|, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact norm_evalComplex_le_sum_support P hz

/-- Pointwise evaluation bound on the unit polytorus: `‖evalComplex P z‖ ≤ torusSupNorm P`. -/
theorem norm_evalComplex_le_torusSupNorm {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ)
    {z : Fin (d + 1) → ℂ} (hz : z ∈ unitPolytorus d) :
    ‖evalComplex P z‖ ≤ torusSupNorm P := by
  rw [torusSupNorm_def]
  exact le_csSup (bddAbove_image_norm_evalComplex P) ⟨z, hz, rfl⟩

/-- Least-upper-bound characterization of `torusSupNorm`. -/
theorem torusSupNorm_le_iff {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ) (B : ℝ) :
    torusSupNorm P ≤ B ↔ ∀ z ∈ unitPolytorus d, ‖evalComplex P z‖ ≤ B := by
  refine ⟨fun hB z hz ↦ (norm_evalComplex_le_torusSupNorm P hz).trans hB, fun hB ↦ ?_⟩
  rw [torusSupNorm_def]
  refine csSup_le ((unitPolytorus_nonempty d).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hB z hz

/-- Nonnegativity of the unit-torus supremum norm. -/
theorem torusSupNorm_nonneg {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ) :
    0 ≤ torusSupNorm P :=
  (norm_nonneg _).trans (norm_evalComplex_le_torusSupNorm P (ones_mem_unitPolytorus d))

/-- The unit-torus supremum norm of `0` is `0`. -/
theorem torusSupNorm_zero {d : ℕ} : torusSupNorm (0 : MvPolynomial (Fin (d + 1)) ℤ) = 0 := by
  refine le_antisymm ((torusSupNorm_le_iff 0 0).mpr fun z _ ↦ ?_) (torusSupNorm_nonneg 0)
  rw [evalComplex_zero, norm_zero]

/-- The unit-torus supremum norm of `1` is `1`. -/
theorem torusSupNorm_one {d : ℕ} : torusSupNorm (1 : MvPolynomial (Fin (d + 1)) ℤ) = 1 := by
  refine le_antisymm ((torusSupNorm_le_iff 1 1).mpr fun z _ ↦ ?_) ?_
  · rw [evalComplex_one, norm_one]
  · have h := norm_evalComplex_le_torusSupNorm (1 : MvPolynomial (Fin (d + 1)) ℤ)
      (ones_mem_unitPolytorus d)
    rwa [evalComplex_one, norm_one] at h

/-- Symmetry of `torusSupNorm` under negation. -/
theorem torusSupNorm_neg {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ) :
    torusSupNorm (-P) = torusSupNorm P := by
  refine le_antisymm ((torusSupNorm_le_iff (-P) _).mpr fun z hz ↦ ?_)
    ((torusSupNorm_le_iff P _).mpr fun z hz ↦ ?_)
  · rw [evalComplex_neg, norm_neg]
    exact norm_evalComplex_le_torusSupNorm P hz
  · have h := norm_evalComplex_le_torusSupNorm (-P) hz
    rwa [evalComplex_neg, norm_neg] at h

/-- Triangle inequality for the unit-torus supremum norm. -/
theorem torusSupNorm_add_le {d : ℕ} (P Q : MvPolynomial (Fin (d + 1)) ℤ) :
    torusSupNorm (P + Q) ≤ torusSupNorm P + torusSupNorm Q := by
  rw [torusSupNorm_le_iff]
  intro z hz
  rw [evalComplex_add]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_evalComplex_le_torusSupNorm P hz) (norm_evalComplex_le_torusSupNorm Q hz))

/-- Submultiplicativity of the unit-torus supremum norm under polynomial multiplication. -/
theorem torusSupNorm_mul_le {d : ℕ} (P Q : MvPolynomial (Fin (d + 1)) ℤ) :
    torusSupNorm (P * Q) ≤ torusSupNorm P * torusSupNorm Q := by
  rw [torusSupNorm_le_iff]
  intro z hz
  rw [evalComplex_mul, norm_mul]
  exact mul_le_mul (norm_evalComplex_le_torusSupNorm P hz)
    (norm_evalComplex_le_torusSupNorm Q hz) (norm_nonneg _) (torusSupNorm_nonneg P)

/-- Power bound for `torusSupNorm`: `torusSupNorm (P ^ m) ≤ torusSupNorm P ^ m`. -/
theorem torusSupNorm_pow_le {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ) (m : ℕ) :
    torusSupNorm (P ^ m) ≤ torusSupNorm P ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, torusSupNorm_one]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (torusSupNorm_mul_le (P ^ m) P).trans
      (mul_le_mul_of_nonneg_right ih (torusSupNorm_nonneg P))

end TorusSupNorm

/-! ### Part 2: Discrete Cauchy–Parseval Sandwich and Stars-and-Bars Monomial Count -/

section CauchyParsevalAndHomogeneous

private noncomputable def primRoot (N : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I)

private lemma norm_primRoot (N : ℕ) : ‖primRoot N‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi / (N : ℝ))

private lemma primRoot_pow_self {N : ℕ} (hN : 0 < N) : primRoot N ^ N = 1 := by
  rw [primRoot, ← Complex.exp_nat_mul]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hreal : (N : ℝ) * (2 * Real.pi / (N : ℝ)) = 2 * Real.pi :=
    mul_div_cancel₀ (2 * Real.pi) hN_ne
  have harg : (N : ℂ) * (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I := by
    rw [← Complex.ofReal_natCast, ← mul_assoc, ← Complex.ofReal_mul, hreal]
    push_cast
    ring
  rw [harg]
  exact Complex.exp_two_pi_mul_I

private lemma primRoot_pow_ne_one {N m : ℕ} (hN : 0 < N) (hm0 : 0 < m) (hm2 : m < 2 * N)
    (hmN : m ≠ N) : primRoot N ^ m ≠ 1 := by
  intro h1
  rw [primRoot, ← Complex.exp_nat_mul] at h1
  have hexp :
      Complex.exp ((((m : ℝ) * (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I) = 1 := by
    convert h1 using 2
    push_cast
    ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have him := congrArg Complex.im hn
  have h_lhs : ((((m : ℝ) * (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I).im =
      (m : ℝ) * (2 * Real.pi / (N : ℝ)) := by simp
  have h_rhs : ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im =
      (n : ℝ) * (2 * Real.pi) := by
    have hcast : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hcast]
    simp
  rw [h_lhs, h_rhs] at him
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdiv : (m : ℝ) / (N : ℝ) = (n : ℝ) := by
    apply mul_right_cancel₀ hpi_ne
    linarith [show (m : ℝ) / (N : ℝ) * (2 * Real.pi) = (m : ℝ) * (2 * Real.pi / (N : ℝ)) by ring]
  have hmulZ : (m : ℤ) = n * (N : ℤ) := by exact_mod_cast (div_eq_iff hN_ne).mp hdiv
  have hm0Z : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm0
  have hm2Z : (m : ℤ) < 2 * (N : ℤ) := by exact_mod_cast hm2
  have hmNZ : (m : ℤ) ≠ (N : ℤ) := by exact_mod_cast hmN
  have hNZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  by_cases hn_le : n ≤ 0
  · nlinarith
  · by_cases hn_ge : 2 ≤ n
    · nlinarith
    · have hn1 : n = 1 := by omega
      rw [hn1, one_mul] at hmulZ
      exact hmNZ hmulZ

private lemma sum_primRoot_shift {N a b : ℕ} (hN : 0 < N) (ha : a < N) (hb : b < N) :
    ∑ k ∈ Finset.range N, (primRoot N ^ (b + (N - a))) ^ k =
      if b = a then (N : ℂ) else 0 := by
  by_cases hba : b = a
  · subst hba
    rw [ite_eq_left rfl, show b + (N - b) = N by omega, primRoot_pow_self hN]
    simp
  · rw [ite_eq_right hba]
    set m := b + (N - a)
    have hne : primRoot N ^ m ≠ 1 := primRoot_pow_ne_one hN (by omega) (by omega) (by omega)
    have hgeom := geom_sum_mul (primRoot N ^ m) N
    have hpowN : (primRoot N ^ m) ^ N - 1 = 0 := by
      rw [← pow_mul, mul_comm, pow_mul, primRoot_pow_self hN, one_pow, sub_self]
    rw [hpowN] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)

private lemma prod_ite_eq_pow {d N : ℕ} (α β : Fin (d + 1) →₀ ℕ) :
    (∏ j : Fin (d + 1), (if β j = α j then (N : ℂ) else 0)) =
      if β = α then (N : ℂ) ^ (d + 1) else 0 := by
  by_cases h : β = α
  · subst h
    simp
  · rw [ite_eq_right h]
    have hex : ∃ j : Fin (d + 1), β j ≠ α j := by
      by_contra hall
      push Not at hall
      exact h (Finsupp.ext hall)
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [ite_eq_right hj]

private lemma degree_eq_univ_sum {n : ℕ} (α : Fin n →₀ ℕ) : α.degree = ∑ i : Fin n, α i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) (fun _ _ hx ↦ Finsupp.notMem_support_iff.mp hx)

private lemma apply_le_degree {n : ℕ} (α : Fin n →₀ ℕ) (j : Fin n) : α j ≤ α.degree := by
  rw [degree_eq_univ_sum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

private lemma apply_le_totalDegree {d : ℕ} {P : MvPolynomial (Fin (d + 1)) ℤ}
    {β : Fin (d + 1) →₀ ℕ} (hβ : β ∈ P.support) (j : Fin (d + 1)) :
    β j ≤ P.totalDegree :=
  (apply_le_degree β j).trans (Finsupp.degree_apply β ▸ MvPolynomial.le_totalDegree hβ)

/-- **Cauchy–Parseval Coefficient Lower Bound**: for every `P : MvPolynomial (Fin (d + 1)) ℤ` and
every multi-index `α : Fin (d + 1) →₀ ℕ`, `|(P.coeff α : ℝ)| ≤ torusSupNorm P`. -/
theorem abs_coeff_le_torusSupNorm {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ)
    (α : Fin (d + 1) →₀ ℕ) :
    |(P.coeff α : ℝ)| ≤ torusSupNorm P := by
  let N : ℕ := P.totalDegree + α.degree + 1
  have hN : 0 < N := Nat.succ_pos _
  have hαN : ∀ j : Fin (d + 1), α j < N := fun j ↦ by
    have hj := apply_le_degree α j
    omega
  let zGrid : (Fin (d + 1) → Fin N) → Fin (d + 1) → ℂ := fun k j ↦ primRoot N ^ (k j : ℕ)
  let charConj : (Fin (d + 1) → Fin N) → ℂ :=
    fun k ↦ ∏ j : Fin (d + 1), primRoot N ^ ((N - α j) * (k j : ℕ))
  have hz_mem : ∀ k, zGrid k ∈ unitPolytorus d := fun k j ↦ by
    dsimp only [zGrid]
    rw [norm_pow, norm_primRoot, one_pow]
  have hchar_norm : ∀ k, ‖charConj k‖ = 1 := fun k ↦ by
    dsimp only [charConj]
    rw [norm_prod]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [norm_pow, norm_primRoot, one_pow]
  have horth : (∑ k : Fin (d + 1) → Fin N, evalComplex P (zGrid k) * charConj k) =
      (P.coeff α : ℂ) * (N : ℂ) ^ (d + 1) := by
    have hexpand : ∀ k : Fin (d + 1) → Fin N,
        evalComplex P (zGrid k) * charConj k =
          ∑ β ∈ P.support, (P.coeff β : ℂ) *
            ∏ j : Fin (d + 1), (primRoot N ^ (β j + (N - α j))) ^ (k j : ℕ) := by
      intro k
      rw [evalComplex_apply, MvPolynomial.eval₂_eq', Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      change (P.coeff β : ℂ) * (∏ i, zGrid k i ^ β i) * charConj k = _
      rw [mul_assoc]
      congr 1
      dsimp only [zGrid, charConj]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hinner : ∀ β ∈ P.support,
        (∑ k : Fin (d + 1) → Fin N, (P.coeff β : ℂ) *
          ∏ j : Fin (d + 1), (primRoot N ^ (β j + (N - α j))) ^ (k j : ℕ)) =
          (P.coeff β : ℂ) * (if β = α then (N : ℂ) ^ (d + 1) else 0) := by
      intro β hβ
      rw [← Finset.mul_sum]
      congr 1
      rw [← Fintype.prod_sum (fun j (m : Fin N) ↦ (primRoot N ^ (β j + (N - α j))) ^ (m : ℕ))]
      have hprod :
          (∏ j : Fin (d + 1), ∑ m : Fin N, (primRoot N ^ (β j + (N - α j))) ^ (m : ℕ)) =
            ∏ j : Fin (d + 1), (if β j = α j then (N : ℂ) else 0) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Fin.sum_univ_eq_sum_range]
        have hj := apply_le_totalDegree hβ j
        exact sum_primRoot_shift hN (hαN j) (by omega)
      rw [hprod, prod_ite_eq_pow]
    rw [Finset.sum_congr rfl hinner]
    by_cases hα_mem : α ∈ P.support
    · rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβα
        rw [ite_eq_right hβα, mul_zero]
      · exact fun hnot ↦ absurd hα_mem hnot
    · rw [MvPolynomial.notMem_support_iff.mp hα_mem, Int.cast_zero, zero_mul]
      refine Finset.sum_eq_zero fun β hβ ↦ ?_
      rw [ite_eq_right (fun heq : β = α ↦ hα_mem (heq ▸ hβ)), mul_zero]
  have hnorm_lhs :
      ‖(P.coeff α : ℂ) * (N : ℂ) ^ (d + 1)‖ = |(P.coeff α : ℝ)| * (N : ℝ) ^ (d + 1) := by
    rw [norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_natCast]
  have hnorm_rhs :
      ‖∑ k : Fin (d + 1) → Fin N, evalComplex P (zGrid k) * charConj k‖ ≤
        torusSupNorm P * (N : ℝ) ^ (d + 1) := by
    calc
      ‖∑ k : Fin (d + 1) → Fin N, evalComplex P (zGrid k) * charConj k‖ ≤
          ∑ k : Fin (d + 1) → Fin N, ‖evalComplex P (zGrid k) * charConj k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin (d + 1) → Fin N, torusSupNorm P := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, hchar_norm k, mul_one]
        exact norm_evalComplex_le_torusSupNorm P (hz_mem k)
      _ = torusSupNorm P * (N : ℝ) ^ (d + 1) := by simp [mul_comm]
  rw [← horth] at hnorm_lhs
  exact le_of_mul_le_mul_right (hnorm_lhs ▸ hnorm_rhs) (by positivity)

/-- The finite set of exponent multi-indices `α : Fin (d + 1) →₀ ℕ` of total degree `k`. -/
noncomputable def homogExponents (d k : ℕ) : Finset (Fin (d + 1) →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.range (k + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding).filter (fun α ↦ α.degree = k)

/-- Definitional unfolding of `homogExponents`. -/
@[simp]
theorem homogExponents_def (d k : ℕ) :
    homogExponents d k =
      ((Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.range (k + 1)).map
        Finsupp.equivFunOnFinite.symm.toEmbedding).filter (fun α ↦ α.degree = k) := rfl

/-- Membership characterization: `α ∈ homogExponents d k ↔ α.degree = k`. -/
theorem mem_homogExponents {d k : ℕ} {α : Fin (d + 1) →₀ ℕ} :
    α ∈ homogExponents d k ↔ α.degree = k := by
  rw [homogExponents_def, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun hk ↦ ⟨Finset.mem_map.mpr ⟨Finsupp.equivFunOnFinite α, ?_, by simp⟩, hk⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have hi : α i ≤ k := hk ▸ apply_le_degree α i
  change α i < k + 1
  omega

/-- `homogExponents d k` is nonempty for all `d, k : ℕ` (witnessed by `k • e_0`). -/
theorem homogExponents_nonempty (d k : ℕ) : (homogExponents d k).Nonempty :=
  ⟨Finsupp.single 0 k, mem_homogExponents.mpr (Finsupp.degree_single 0 k)⟩

private lemma sum_range_add_choose_eq (d k : ℕ) :
    (∑ m ∈ Finset.range (k + 1), Nat.choose (m + d) d) = Nat.choose (k + (d + 1)) (d + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show k + 1 + (d + 1) = (k + d + 1) + 1 by omega,
      Nat.choose_succ_succ' (k + d + 1) d, show k + (d + 1) = k + d + 1 by omega,
      show k + 1 + d = k + d + 1 by omega, Nat.add_comm]

private noncomputable def consHomogEmb (d j : ℕ) :
    (Fin (d + 1) →₀ ℕ) ↪ (Fin (d + 2) →₀ ℕ) where
  toFun β := Finsupp.cons j β
  inj' _ _ h := Finsupp.ext fun i ↦ by
    simpa only [Finsupp.cons_succ] using congrArg (fun γ : Fin (d + 2) →₀ ℕ ↦ γ i.succ) h

private lemma degree_cons_eq (d j : ℕ) (β : Fin (d + 1) →₀ ℕ) :
    (Finsupp.cons j β).degree = j + β.degree := by
  rw [degree_eq_univ_sum, degree_eq_univ_sum, Fin.sum_univ_succ, Finsupp.cons_zero]
  simp only [Finsupp.cons_succ]

/-- **Stars-and-Bars Monomial Count**: `#(homogExponents d k) = Nat.choose (k + d) d`. -/
theorem card_homogExponents (d k : ℕ) :
    (homogExponents d k).card = Nat.choose (k + d) d := by
  induction d generalizing k with
  | zero =>
    have heq : homogExponents 0 k = {Finsupp.single 0 k} := by
      ext α
      rw [mem_homogExponents, Finset.mem_singleton]
      refine ⟨fun hk ↦ Finsupp.ext fun i ↦ ?_, fun h ↦ h ▸ Finsupp.degree_single 0 k⟩
      rw [Fin.eq_zero i, Finsupp.single_eq_same]
      rwa [degree_eq_univ_sum, Fin.sum_univ_one] at hk
    rw [heq, Finset.card_singleton, add_zero, Nat.choose_zero_right]
  | succ d ih =>
    have hbij : homogExponents (d + 1) k =
        (Finset.range (k + 1)).biUnion
          (fun j ↦ (homogExponents d (k - j)).map (consHomogEmb d j)) := by
      ext α
      rw [mem_homogExponents, Finset.mem_biUnion]
      constructor
      · intro hk
        refine ⟨α 0, Finset.mem_range.mpr ?_, Finset.mem_map.mpr ?_⟩
        · have h0 : α 0 ≤ k := hk ▸ apply_le_degree α 0
          omega
        · let β : Fin (d + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ α i.succ)
          have hcons : consHomogEmb d (α 0) β = α := by
            ext m
            refine Fin.cases (Finsupp.cons_zero (α 0) β) (fun i ↦ ?_) m
            change (Finsupp.cons (α 0) β) i.succ = α i.succ
            rw [Finsupp.cons_succ]
            simp [β]
          refine ⟨β, mem_homogExponents.mpr ?_, hcons⟩
          have hdeg : α.degree = α 0 + β.degree := hcons ▸ degree_cons_eq d (α 0) β
          omega
      · rintro ⟨j, hj, hmem⟩
        rw [Finset.mem_range] at hj
        obtain ⟨β, hβ, rfl⟩ := Finset.mem_map.mp hmem
        change (Finsupp.cons j β).degree = k
        rw [degree_cons_eq, mem_homogExponents.mp hβ]
        omega
    have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ)
        (fun j ↦ (homogExponents d (k - j)).map (consHomogEmb d j)) := by
      intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro α h₁ h₂
      obtain ⟨β₁, _, hα₁⟩ := Finset.mem_map.mp h₁
      obtain ⟨β₂, _, hα₂⟩ := Finset.mem_map.mp h₂
      have hc1 : α 0 = j₁ := by
        rw [← hα₁]
        exact Finsupp.cons_zero j₁ β₁
      have hc2 : α 0 = j₂ := by
        rw [← hα₂]
        exact Finsupp.cons_zero j₂ β₂
      exact hne (hc1.symm.trans hc2)
    rw [hbij, Finset.card_biUnion hdisj]
    have hsum_ih :
        (∑ j ∈ Finset.range (k + 1),
          ((homogExponents d (k - j)).map (consHomogEmb d j)).card) =
          ∑ j ∈ Finset.range (k + 1), Nat.choose (k - j + d) d := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.card_map, ih (k - j)]
    rw [hsum_ih]
    have hrefl := Finset.sum_range_reflect (fun m ↦ Nat.choose (m + d) d) (k + 1)
    simp only [Nat.add_succ_sub_one, add_zero] at hrefl
    rw [hrefl, sum_range_add_choose_eq]

/-- Maximum coefficient absolute value $\max_{|\alpha| = k} |P_\alpha|$ on `homogExponents d k`. -/
noncomputable def maxHomogCoeffNorm {d : ℕ} (k : ℕ) (P : MvPolynomial (Fin (d + 1)) ℤ) : ℝ :=
  (homogExponents d k).sup' (homogExponents_nonempty d k) (fun α ↦ |(P.coeff α : ℝ)|)

/-- Definitional unfolding of `maxHomogCoeffNorm`. -/
@[simp]
theorem maxHomogCoeffNorm_def {d : ℕ} (k : ℕ) (P : MvPolynomial (Fin (d + 1)) ℤ) :
    maxHomogCoeffNorm k P =
      (homogExponents d k).sup' (homogExponents_nonempty d k) (fun α ↦ |(P.coeff α : ℝ)|) := rfl

/-- Nonnegativity of `maxHomogCoeffNorm`. -/
theorem maxHomogCoeffNorm_nonneg {d : ℕ} (k : ℕ) (P : MvPolynomial (Fin (d + 1)) ℤ) :
    0 ≤ maxHomogCoeffNorm k P := by
  rw [maxHomogCoeffNorm_def]
  obtain ⟨α, hα⟩ := homogExponents_nonempty d k
  exact (abs_nonneg _).trans (Finset.le_sup' (fun β ↦ |(P.coeff β : ℝ)|) hα)

/-- Lower half of the Cauchy–Parseval sandwich: `maxHomogCoeffNorm k P ≤ torusSupNorm P`. -/
theorem maxHomogCoeffNorm_le_torusSupNorm {d : ℕ} (k : ℕ) (P : MvPolynomial (Fin (d + 1)) ℤ) :
    maxHomogCoeffNorm k P ≤ torusSupNorm P := by
  rw [maxHomogCoeffNorm_def]
  exact Finset.sup'_le (homogExponents_nonempty d k) _ fun α _ ↦ abs_coeff_le_torusSupNorm P α

/-- **Homogeneous Triangle-Inequality Upper Bound**: if `P.IsHomogeneous k`, then
`torusSupNorm P ≤ (Nat.choose (k + d) d : ℝ) * maxHomogCoeffNorm k P`. -/
theorem torusSupNorm_le_choose_mul_maxHomogCoeffNorm {d k : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℤ} (hP : P.IsHomogeneous k) :
    torusSupNorm P ≤ (Nat.choose (k + d) d : ℝ) * maxHomogCoeffNorm k P := by
  have hsupp : P.support ⊆ homogExponents d k := fun α hα ↦
    mem_homogExponents.mpr (Finsupp.degree_apply α ▸ (hP.degree_eq_sum_deg_support hα).symm)
  rw [torusSupNorm_le_iff]
  intro z hz
  calc
    ‖evalComplex P z‖ ≤ ∑ α ∈ P.support, |(P.coeff α : ℝ)| := norm_evalComplex_le_sum_support P hz
    _ ≤ ∑ α ∈ homogExponents d k, |(P.coeff α : ℝ)| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsupp (fun _ _ _ ↦ abs_nonneg _)
    _ ≤ ∑ _α ∈ homogExponents d k, maxHomogCoeffNorm k P := by
      refine Finset.sum_le_sum fun α hα ↦ ?_
      rw [maxHomogCoeffNorm_def]
      exact Finset.le_sup' (fun β ↦ |(P.coeff β : ℝ)|) hα
    _ = (Nat.choose (k + d) d : ℝ) * maxHomogCoeffNorm k P := by
      rw [Finset.sum_const, nsmul_eq_mul, card_homogExponents]

end CauchyParsevalAndHomogeneous

/-! ### Part 3: Finite Small-Section Set and Two-Sided Box-Counting Cardinality Bounds -/

section SmallSections

/-- Small-section set $\widehat{H}^0_{\mathbb{P}^d_{\mathbb{Z}}}(m; a, c)$: `{0}` when `a < 0`, and
homogeneous integer polynomials of degree `m * a.natAbs` with `torusSupNorm P ≤ exp(m * c)` when
`0 ≤ a`. -/
noncomputable def projSmallSections (d : ℕ) (a : ℤ) (c : ℝ) (m : ℕ) :
    Set (MvPolynomial (Fin (d + 1)) ℤ) :=
  if a < 0 then {0}
  else {P | P.IsHomogeneous (m * a.natAbs) ∧ torusSupNorm P ≤ Real.exp ((m : ℝ) * c)}

/-- Definitional unfolding of `projSmallSections`. -/
@[simp]
theorem projSmallSections_def (d : ℕ) (a : ℤ) (c : ℝ) (m : ℕ) :
    projSmallSections d a c m =
      if a < 0 then {0}
      else {P | P.IsHomogeneous (m * a.natAbs) ∧ torusSupNorm P ≤ Real.exp ((m : ℝ) * c)} := rfl

/-- When `a < 0`, `projSmallSections d a c m = {0}`. -/
theorem projSmallSections_of_neg (d : ℕ) {a : ℤ} (ha : a < 0) (c : ℝ) (m : ℕ) :
    projSmallSections d a c m = {0} := by
  rw [projSmallSections_def, ite_eq_left ha]

/-- Explicit characterization of `projSmallSections` at nonnegative degree `a = (k : ℤ)`. -/
theorem projSmallSections_natCast (d k : ℕ) (c : ℝ) (m : ℕ) :
    projSmallSections d (k : ℤ) c m =
      {P | P.IsHomogeneous (m * k) ∧ torusSupNorm P ≤ Real.exp ((m : ℝ) * c)} := by
  rw [projSmallSections_def, ite_eq_right (not_lt.mpr (Int.natCast_nonneg k)), Int.natAbs_natCast]

/-- The zero polynomial always belongs to `projSmallSections d a c m`. -/
theorem zero_mem_projSmallSections (d : ℕ) (a : ℤ) (c : ℝ) (m : ℕ) :
    (0 : MvPolynomial (Fin (d + 1)) ℤ) ∈ projSmallSections d a c m := by
  rw [projSmallSections_def]
  split_ifs
  · exact Set.mem_singleton 0
  · exact ⟨MvPolynomial.isHomogeneous_zero _ _ _,
      torusSupNorm_zero.trans_le (Real.exp_pos _).le⟩

private lemma cast_natAbs_eq_abs (n : ℤ) : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
  have h : ((n.natAbs : ℕ) : ℤ) = |n| := by
    rcases le_total 0 n with hn | hn
    · rw [abs_of_nonneg hn]
      omega
    · rw [abs_of_nonpos hn]
      omega
  simpa only [Int.cast_natCast, Int.cast_abs] using congrArg (Int.cast (R := ℝ)) h

/-- Every section `P ∈ projSmallSections d (k : ℤ) c m` satisfies
`(P.coeff α).natAbs ≤ ⌊Real.exp ((m : ℝ) * c)⌋₊`. -/
theorem natAbs_coeff_le_floor_exp_of_mem_projSmallSections {d k : ℕ} {c : ℝ} {m : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℤ} (hP : P ∈ projSmallSections d (k : ℤ) c m)
    (α : Fin (d + 1) →₀ ℕ) :
    (P.coeff α).natAbs ≤ ⌊Real.exp ((m : ℝ) * c)⌋₊ := by
  rw [projSmallSections_natCast] at hP
  exact Nat.le_floor ((cast_natAbs_eq_abs (P.coeff α)).trans_le
    ((abs_coeff_le_torusSupNorm P α).trans hP.2))

private noncomputable def polyOfBoxMap (d D B : ℕ)
    (f : ↥(homogExponents d D) → ↥(Finset.Icc (-(B : ℤ)) (B : ℤ))) :
    MvPolynomial (Fin (d + 1)) ℤ :=
  ∑ α ∈ (homogExponents d D).attach, MvPolynomial.monomial α.1 (f α).1

private lemma coeff_polyOfBoxMap_of_mem {d D B : ℕ}
    (f : ↥(homogExponents d D) → ↥(Finset.Icc (-(B : ℤ)) (B : ℤ)))
    {α : Fin (d + 1) →₀ ℕ} (hα : α ∈ homogExponents d D) :
    (polyOfBoxMap d D B f).coeff α = (f ⟨α, hα⟩).1 := by
  rw [polyOfBoxMap, MvPolynomial.coeff_sum, Finset.sum_eq_single ⟨α, hα⟩]
  · simp
  · intro β _ hne
    rw [MvPolynomial.coeff_monomial, ite_eq_right (fun heq ↦ hne (Subtype.ext heq))]
  · exact fun hnot ↦ absurd (Finset.mem_attach _ ⟨α, hα⟩) hnot

private lemma coeff_polyOfBoxMap_of_notMem {d D B : ℕ}
    (f : ↥(homogExponents d D) → ↥(Finset.Icc (-(B : ℤ)) (B : ℤ)))
    {α : Fin (d + 1) →₀ ℕ} (hα : α ∉ homogExponents d D) :
    (polyOfBoxMap d D B f).coeff α = 0 := by
  rw [polyOfBoxMap, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  rw [MvPolynomial.coeff_monomial, ite_eq_right (fun heq : β.1 = α ↦ hα (heq ▸ β.2))]

private noncomputable def polyOfBoxFun (d D B : ℕ) :
    (↥(homogExponents d D) → ↥(Finset.Icc (-(B : ℤ)) (B : ℤ))) ↪
      MvPolynomial (Fin (d + 1)) ℤ where
  toFun := polyOfBoxMap d D B
  inj' f₁ f₂ h := by
    ext α
    have hc := congrArg (fun P : MvPolynomial (Fin (d + 1)) ℤ ↦ P.coeff α.1) h
    rwa [coeff_polyOfBoxMap_of_mem f₁ α.2, coeff_polyOfBoxMap_of_mem f₂ α.2] at hc

private noncomputable def homogIntBox (d D B : ℕ) : Finset (MvPolynomial (Fin (d + 1)) ℤ) :=
  Finset.univ.map (polyOfBoxFun d D B)

private lemma card_homogIntBox (d D B : ℕ) :
    (homogIntBox d D B).card = (2 * B + 1) ^ Nat.choose (D + d) d := by
  classical
  rw [homogIntBox, Finset.card_map, Finset.card_univ, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_coe, card_homogExponents, Int.card_Icc,
    show ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 by omega]

private lemma mem_homogIntBox_iff {d D B : ℕ} {P : MvPolynomial (Fin (d + 1)) ℤ} :
    P ∈ homogIntBox d D B ↔
      P.IsHomogeneous D ∧ ∀ α ∈ homogExponents d D, (P.coeff α).natAbs ≤ B := by
  rw [homogIntBox, Finset.mem_map]
  constructor
  · rintro ⟨f, _, rfl⟩
    refine ⟨MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ ↦
        MvPolynomial.isHomogeneous_monomial (f α).1 (mem_homogExponents.mp α.2),
      fun α hα ↦ ?_⟩
    change ((polyOfBoxMap d D B f).coeff α).natAbs ≤ B
    rw [coeff_polyOfBoxMap_of_mem f hα]
    have hmem := Finset.mem_Icc.mp (f ⟨α, hα⟩).2
    omega
  · rintro ⟨hP, hB⟩
    let f : ↥(homogExponents d D) → ↥(Finset.Icc (-(B : ℤ)) (B : ℤ)) := fun α ↦
      ⟨P.coeff α.1, Finset.mem_Icc.mpr (by
        have hle := hB α.1 α.2
        omega)⟩
    refine ⟨f, Finset.mem_univ f, MvPolynomial.ext _ _ fun α ↦ ?_⟩
    change (polyOfBoxMap d D B f).coeff α = P.coeff α
    by_cases hα : α ∈ homogExponents d D
    · exact coeff_polyOfBoxMap_of_mem f hα
    · rw [coeff_polyOfBoxMap_of_notMem f hα]
      exact (hP.coeff_eq_zero fun hd ↦ hα (mem_homogExponents.mpr hd)).symm

private lemma projSmallSections_subset_homogIntBox (d k : ℕ) (c : ℝ) (m : ℕ) :
    projSmallSections d (k : ℤ) c m ⊆
      (homogIntBox d (m * k) ⌊Real.exp ((m : ℝ) * c)⌋₊ : Set (MvPolynomial (Fin (d + 1)) ℤ)) := by
  intro P hP
  rw [Finset.mem_coe, mem_homogIntBox_iff]
  exact ⟨(projSmallSections_natCast d k c m ▸ hP).1,
    fun α _ ↦ natAbs_coeff_le_floor_exp_of_mem_projSmallSections hP α⟩

private lemma homogIntBox_subset_projSmallSections (d k : ℕ) (c : ℝ) (m : ℕ) :
    (homogIntBox d (m * k)
      ⌊Real.exp ((m : ℝ) * c) / (Nat.choose (m * k + d) d : ℝ)⌋₊ :
        Set (MvPolynomial (Fin (d + 1)) ℤ)) ⊆
      projSmallSections d (k : ℤ) c m := by
  intro P hP
  rw [Finset.mem_coe, mem_homogIntBox_iff] at hP
  rw [projSmallSections_natCast]
  let N := Nat.choose (m * k + d) d
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_left d (m * k))
  have hmax : maxHomogCoeffNorm (m * k) P ≤ (⌊Real.exp ((m : ℝ) * c) / (N : ℝ)⌋₊ : ℝ) := by
    rw [maxHomogCoeffNorm_def]
    refine Finset.sup'_le (homogExponents_nonempty d (m * k)) _ fun α hα ↦ ?_
    rw [← cast_natAbs_eq_abs]
    exact_mod_cast hP.2 α hα
  refine ⟨hP.1, ?_⟩
  calc
    torusSupNorm P ≤ (N : ℝ) * maxHomogCoeffNorm (m * k) P :=
      torusSupNorm_le_choose_mul_maxHomogCoeffNorm hP.1
    _ ≤ (N : ℝ) * (Real.exp ((m : ℝ) * c) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (hmax.trans (Nat.floor_le (div_nonneg (Real.exp_pos _).le hN_pos.le))) hN_pos.le
    _ = Real.exp ((m : ℝ) * c) := mul_div_cancel₀ _ hN_pos.ne'

private lemma natCard_homogIntBox (d D B : ℕ) :
    Nat.card (homogIntBox d D B : Set (MvPolynomial (Fin (d + 1)) ℤ)) =
      (2 * B + 1) ^ Nat.choose (D + d) d := by
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, card_homogIntBox]

/-- Unconditional finiteness of `projSmallSections d a c m`. -/
theorem finite_projSmallSections (d : ℕ) (a : ℤ) (c : ℝ) (m : ℕ) :
    (projSmallSections d a c m).Finite := by
  by_cases ha : a < 0
  · rw [projSmallSections_of_neg d ha c m]
    exact Set.finite_singleton 0
  · rw [← Int.natAbs_of_nonneg (not_lt.mp ha)]
    exact (Finset.finite_toSet _).subset (projSmallSections_subset_homogIntBox d a.natAbs c m)

/-- Positivity of `Nat.card (projSmallSections d a c m)`. -/
theorem one_le_card_projSmallSections (d : ℕ) (a : ℤ) (c : ℝ) (m : ℕ) :
    1 ≤ Nat.card (projSmallSections d a c m) :=
  Nat.succ_le_of_lt (Nat.card_pos_iff.mpr
    ⟨⟨0, zero_mem_projSmallSections d a c m⟩, (finite_projSmallSections d a c m).to_subtype⟩)

/-- **Box-Counting Lower Bound** on `Nat.card (projSmallSections d (k : ℤ) c m)`. -/
theorem le_card_projSmallSections (d k : ℕ) (c : ℝ) (m : ℕ) :
    (2 * ⌊Real.exp ((m : ℝ) * c) / (Nat.choose (m * k + d) d : ℝ)⌋₊ + 1) ^
        Nat.choose (m * k + d) d ≤
      Nat.card (projSmallSections d (k : ℤ) c m) := by
  rw [← natCard_homogIntBox]
  exact Nat.card_mono (finite_projSmallSections d (k : ℤ) c m)
    (homogIntBox_subset_projSmallSections d k c m)

/-- **Box-Counting Upper Bound** on `Nat.card (projSmallSections d (k : ℤ) c m)`. -/
theorem card_projSmallSections_le (d k : ℕ) (c : ℝ) (m : ℕ) :
    Nat.card (projSmallSections d (k : ℤ) c m) ≤
      (2 * ⌊Real.exp ((m : ℝ) * c)⌋₊ + 1) ^ Nat.choose (m * k + d) d := by
  rw [← natCard_homogIntBox]
  exact Nat.card_mono (Finset.finite_toSet _) (projSmallSections_subset_homogIntBox d k c m)

/-- For negative generic degree `a < 0`, `Nat.card (projSmallSections d a c m) = 1`. -/
theorem card_projSmallSections_of_neg_deg (d : ℕ) {a : ℤ} (ha : a < 0) (c : ℝ) (m : ℕ) :
    Nat.card (projSmallSections d a c m) = 1 := by
  rw [projSmallSections_of_neg d ha c m]
  simp

/-- For negative metric twist `c < 0` and `1 ≤ m`, `Nat.card (projSmallSections d a c m) = 1`. -/
theorem card_projSmallSections_of_neg_metric (d : ℕ) (a : ℤ) {c : ℝ} (hc : c < 0)
    {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (projSmallSections d a c m) = 1 := by
  by_cases ha : a < 0
  · exact card_projSmallSections_of_neg_deg d ha c m
  · refine le_antisymm ?_ (one_le_card_projSmallSections d a c m)
    rw [← Int.natAbs_of_nonneg (not_lt.mp ha)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
    have hfl : ⌊Real.exp ((m : ℝ) * c)⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hm_pos hc))
    have hle := card_projSmallSections_le d a.natAbs c m
    rw [hfl] at hle
    simpa using hle

/-- At the boundary metric `c = 0`, `Nat.card (projSmallSections d (k : ℤ) 0 m) ≤ 3 ^ choose`. -/
theorem card_projSmallSections_zero_metric_le (d k m : ℕ) :
    Nat.card (projSmallSections d (k : ℤ) 0 m) ≤ 3 ^ Nat.choose (m * k + d) d := by
  simpa using card_projSmallSections_le d k 0 m

end SmallSections

/-! ### Part 4: Exact Limit Theorem for Small-Section Arithmetic Volume -/

section AsymptoticVolume

private lemma factorial_mul_choose_add (N d : ℕ) :
    d.factorial * Nat.choose (N + d) d = ∏ j ∈ Finset.range d, (N + (j + 1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hrec : (d + 1) * Nat.choose (N + d + 1) (d + 1) = (N + d + 1) * Nat.choose (N + d) d := by
      linarith [Nat.add_one_mul_choose_eq (N + d) d]
    rw [show N + (d + 1) = N + d + 1 by omega, Nat.factorial_succ, Finset.prod_range_succ, ← ih]
    calc
      (d + 1) * d.factorial * Nat.choose (N + d + 1) (d + 1) =
          d.factorial * ((d + 1) * Nat.choose (N + d + 1) (d + 1)) := by ring
      _ = d.factorial * Nat.choose (N + d) d * (N + (d + 1)) := by
        rw [hrec]
        ring

private lemma tendsto_prod_linear_shift (d k : ℕ) :
    Filter.Tendsto
      (fun m : ℕ ↦ ∏ j ∈ Finset.range d, ((k : ℝ) + ((j + 1 : ℕ) : ℝ) / (m : ℝ)))
      Filter.atTop (nhds ((k : ℝ) ^ d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [Finset.prod_range_succ, pow_succ]
    have hstep : Filter.Tendsto (fun m : ℕ ↦ (k : ℝ) + ((d + 1 : ℕ) : ℝ) / (m : ℝ))
        Filter.atTop (nhds (k : ℝ)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (k : ℝ))).add
        ((tendsto_const_nhds (x := ((d + 1 : ℕ) : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    exact ih.mul hstep

/-- Polynomial Hilbert–Samuel growth of homogeneous monomial counts: as `m → ∞`,
`(Nat.choose (m * k + d) d : ℝ) / (m : ℝ) ^ d → (k : ℝ) ^ d / d!`. -/
theorem tendsto_choose_div_pow (d k : ℕ) :
    Filter.Tendsto
      (fun m : ℕ ↦ (Nat.choose (m * k + d) d : ℝ) / (m : ℝ) ^ d)
      Filter.atTop (nhds ((k : ℝ) ^ d / (d.factorial : ℝ))) := by
  refine ((tendsto_prod_linear_shift d k).div_const (d.factorial : ℝ)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hid_real :
      (d.factorial : ℝ) * (Nat.choose (m * k + d) d : ℝ) =
        ∏ j ∈ Finset.range d, ((m : ℝ) * (k : ℝ) + ((j + 1 : ℕ) : ℝ)) := by
    exact_mod_cast factorial_mul_choose_add (m * k) d
  have hscale :
      (∏ j ∈ Finset.range d, ((k : ℝ) + ((j + 1 : ℕ) : ℝ) / (m : ℝ))) * (m : ℝ) ^ d =
        (d.factorial : ℝ) * (Nat.choose (m * k + d) d : ℝ) := by
    rw [hid_real, show (m : ℝ) ^ d = ∏ _j ∈ Finset.range d, (m : ℝ) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    field_simp [hm_pos.ne']
  apply mul_right_cancel₀ (pow_ne_zero d hm_pos.ne')
  apply mul_left_cancel₀ hfac_ne
  rw [← mul_assoc, mul_div_cancel₀ _ hfac_ne, hscale,
    div_mul_cancel₀ _ (pow_ne_zero d hm_pos.ne')]

private lemma le_two_mul_floor_add_one (x : ℝ) : x ≤ 2 * (⌊x⌋₊ : ℝ) + 1 := by
  by_cases hx1 : x < 1
  · linarith [show (0 : ℝ) ≤ (⌊x⌋₊ : ℝ) from Nat.cast_nonneg _]
  · linarith [Nat.lt_floor_add_one x]

private lemma tendsto_log_natCast_div_atTop :
    Filter.Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto (fun m : ℕ ↦ 2 / Real.sqrt (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Nat.cast_nonneg m)
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hlog_sq : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
      rw [← Real.sq_sqrt hm_pos.le, Real.log_pow]
      norm_num
    have hlog_le : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) :=
      (Real.log_le_sub_one_of_pos hsq_pos).trans (by linarith)
    rw [hlog_sq]
    calc
      2 * Real.log (Real.sqrt (m : ℝ)) / (m : ℝ) ≤
          2 * Real.sqrt (m : ℝ) / (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by
        rw [Real.mul_self_sqrt hm_pos.le]
        exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
      _ = 2 / Real.sqrt (m : ℝ) := by field_simp [hsq_pos.ne']

private lemma choose_add_le_pow (N d : ℕ) : Nat.choose (N + d) d ≤ (N + d) ^ d := by
  calc
    Nat.choose (N + d) d ≤ d.factorial * Nat.choose (N + d) d :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)
    _ = ∏ j ∈ Finset.range d, (N + (j + 1)) := factorial_mul_choose_add N d
    _ ≤ ∏ _j ∈ Finset.range d, (N + d) :=
      Finset.prod_le_prod fun j hj ↦ by
        rw [Finset.mem_range] at hj
        omega
    _ = (N + d) ^ d := by simp

private lemma tendsto_log_choose_div_atTop {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    Filter.Tendsto
      (fun m : ℕ ↦ Real.log (Nat.choose (m * k + d) d : ℝ) / (m : ℝ))
      Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto
      (fun m : ℕ ↦ (d : ℝ) * (Real.log ((k + d : ℕ) : ℝ) / (m : ℝ) +
        Real.log (m : ℝ) / (m : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 := (tendsto_const_nhds (x := Real.log ((k + d : ℕ) : ℝ))).div_atTop
      tendsto_natCast_atTop_atTop
    simpa using (h1.add tendsto_log_natCast_div_atTop).const_mul (d : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m _
    have h1 : (1 : ℝ) ≤ (Nat.choose (m * k + d) d : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_left d (m * k))
    exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg m)
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
    have hch_pos : (0 : ℝ) < (Nat.choose (m * k + d) d : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_left d (m * k))
    have hkdR : (0 : ℝ) < ((k + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + d by omega)
    have hbound_real : (Nat.choose (m * k + d) d : ℝ) ≤ ((m : ℝ) * ((k + d : ℕ) : ℝ)) ^ d := by
      exact_mod_cast (choose_add_le_pow (m * k) d).trans (Nat.pow_le_pow_left (by nlinarith) d)
    have hlog_le : Real.log (Nat.choose (m * k + d) d : ℝ) ≤
        (d : ℝ) * (Real.log ((k + d : ℕ) : ℝ) + Real.log (m : ℝ)) := by
      calc
        Real.log (Nat.choose (m * k + d) d : ℝ) ≤
            Real.log (((m : ℝ) * ((k + d : ℕ) : ℝ)) ^ d) := Real.log_le_log hch_pos hbound_real
        _ = (d : ℝ) * (Real.log ((k + d : ℕ) : ℝ) + Real.log (m : ℝ)) := by
          rw [Real.log_pow, Real.log_mul hm_pos.ne' hkdR.ne', add_comm]
    calc
      Real.log (Nat.choose (m * k + d) d : ℝ) / (m : ℝ) ≤
          ((d : ℝ) * (Real.log ((k + d : ℕ) : ℝ) + Real.log (m : ℝ))) / (m : ℝ) :=
        div_le_div_of_nonneg_right hlog_le hm_pos.le
      _ = (d : ℝ) * (Real.log ((k + d : ℕ) : ℝ) / (m : ℝ) + Real.log (m : ℝ) / (m : ℝ)) := by
        ring

/-- Normalized small-section log-cardinality sequence
`((d + 1)! / m^(d + 1)) * log #(projSmallSections d a c m)`. -/
noncomputable def projSectionVolSeq (d : ℕ) (a : ℤ) (c : ℝ) (m : ℕ) : ℝ :=
  ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) *
    Real.log (Nat.card (projSmallSections d a c m) : ℝ)

/-- Unfolding of `projSectionVolSeq`. -/
@[simp]
theorem projSectionVolSeq_apply (d : ℕ) (a : ℤ) (c : ℝ) (m : ℕ) :
    projSectionVolSeq d a c m =
      ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) *
        Real.log (Nat.card (projSmallSections d a c m) : ℝ) := rfl

/-- Asymptotic small-section arithmetic volume on $\mathbb{P}^d_{\mathbb{Z}}$, defined as the
filter limit of `projSectionVolSeq d a c` along `Filter.atTop`. -/
noncomputable def projArithSectionVol (d : ℕ) (a : ℤ) (c : ℝ) : ℝ :=
  Filter.atTop.limUnder (projSectionVolSeq d a c)

/-- Definitional unfolding of `projArithSectionVol`. -/
@[simp]
theorem projArithSectionVol_def (d : ℕ) (a : ℤ) (c : ℝ) :
    projArithSectionVol d a c = Filter.atTop.limUnder (projSectionVolSeq d a c) := rfl

private lemma tendsto_projSmallSections_nonneg {d : ℕ} (hd : 1 ≤ d) (k : ℕ)
    {c : ℝ} (hc : 0 ≤ c) :
    Filter.Tendsto
      (fun m : ℕ ↦ ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) *
        Real.log (Nat.card (projSmallSections d (k : ℤ) c m) : ℝ))
      Filter.atTop (nhds ((d + 1 : ℝ) * (k : ℝ) ^ d * c)) := by
  let N : ℕ → ℕ := fun m ↦ Nat.choose (m * k + d) d
  have hfac_ratio : ((d + 1).factorial : ℝ) * ((k : ℝ) ^ d / (d.factorial : ℝ)) =
      (d + 1 : ℝ) * (k : ℝ) ^ d := by
    have hdf : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hdf]
  have hN_lim : Filter.Tendsto
      (fun m : ℕ ↦ ((d + 1).factorial : ℝ) * ((N m : ℝ) / (m : ℝ) ^ d))
      Filter.atTop (nhds ((d + 1 : ℝ) * (k : ℝ) ^ d)) :=
    hfac_ratio ▸ (tendsto_choose_div_pow d k).const_mul ((d + 1).factorial : ℝ)
  have hlow_lim : Filter.Tendsto
      (fun m : ℕ ↦ ((d + 1).factorial : ℝ) * ((N m : ℝ) / (m : ℝ) ^ d) *
        (c - Real.log (N m : ℝ) / (m : ℝ)))
      Filter.atTop (nhds ((d + 1 : ℝ) * (k : ℝ) ^ d * c)) := by
    have hsub := (tendsto_const_nhds (x := c)).sub (tendsto_log_choose_div_atTop hd k)
    rw [sub_zero] at hsub
    exact hN_lim.mul hsub
  have hup_lim : Filter.Tendsto
      (fun m : ℕ ↦ ((d + 1).factorial : ℝ) * ((N m : ℝ) / (m : ℝ) ^ d) *
        (c + Real.log 3 / (m : ℝ)))
      Filter.atTop (nhds ((d + 1 : ℝ) * (k : ℝ) ^ d * c)) := by
    have hadd := (tendsto_const_nhds (x := c)).add
      ((tendsto_const_nhds (x := Real.log 3)).div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hadd
    exact hN_lim.mul hadd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
    have hN_pos : (0 : ℝ) < (N m : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_left d (m * k))
    have hratio_pos : 0 < Real.exp ((m : ℝ) * c) / (N m : ℝ) := div_pos (Real.exp_pos _) hN_pos
    have hcard :
        (2 * (⌊Real.exp ((m : ℝ) * c) / (N m : ℝ)⌋₊ : ℝ) + 1) ^ N m ≤
          (Nat.card (projSmallSections d (k : ℤ) c m) : ℝ) := by
      exact_mod_cast le_card_projSmallSections d k c m
    have hpow_le : (Real.exp ((m : ℝ) * c) / (N m : ℝ)) ^ N m ≤
        (Nat.card (projSmallSections d (k : ℤ) c m) : ℝ) :=
      (pow_le_pow_left₀ hratio_pos.le (le_two_mul_floor_add_one _) (N m)).trans hcard
    have hlog_le : (N m : ℝ) * ((m : ℝ) * c - Real.log (N m : ℝ)) ≤
        Real.log (Nat.card (projSmallSections d (k : ℤ) c m) : ℝ) := by
      have hlog_lhs : Real.log ((Real.exp ((m : ℝ) * c) / (N m : ℝ)) ^ N m) =
          (N m : ℝ) * ((m : ℝ) * c - Real.log (N m : ℝ)) := by
        rw [Real.log_pow, Real.log_div (Real.exp_pos _).ne' hN_pos.ne', Real.log_exp]
      exact hlog_lhs ▸ Real.log_le_log (pow_pos hratio_pos _) hpow_le
    calc
      ((d + 1).factorial : ℝ) * ((N m : ℝ) / (m : ℝ) ^ d) *
          (c - Real.log (N m : ℝ) / (m : ℝ)) =
          ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) *
            ((N m : ℝ) * ((m : ℝ) * c - Real.log (N m : ℝ))) := by
        rw [pow_succ]
        field_simp [hm_pos.ne']
      _ ≤ ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) *
          Real.log (Nat.card (projSmallSections d (k : ℤ) c m) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
    have hcard_pos : (0 : ℝ) < (Nat.card (projSmallSections d (k : ℤ) c m) : ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.mp (one_le_card_projSmallSections d (k : ℤ) c m))
    have hexp_ge : 1 ≤ Real.exp ((m : ℝ) * c) := Real.one_le_exp (mul_nonneg hm_pos.le hc)
    have hfl_le : 2 * (⌊Real.exp ((m : ℝ) * c)⌋₊ : ℝ) + 1 ≤ 3 * Real.exp ((m : ℝ) * c) := by
      linarith [Nat.floor_le (Real.exp_pos ((m : ℝ) * c)).le]
    have hcard : (Nat.card (projSmallSections d (k : ℤ) c m) : ℝ) ≤
        (2 * (⌊Real.exp ((m : ℝ) * c)⌋₊ : ℝ) + 1) ^ N m := by
      exact_mod_cast card_projSmallSections_le d k c m
    have hpow_le : (Nat.card (projSmallSections d (k : ℤ) c m) : ℝ) ≤
        (3 * Real.exp ((m : ℝ) * c)) ^ N m :=
      hcard.trans (pow_le_pow_left₀ (by positivity) hfl_le (N m))
    have hlog_le : Real.log (Nat.card (projSmallSections d (k : ℤ) c m) : ℝ) ≤
        (N m : ℝ) * ((m : ℝ) * c + Real.log 3) := by
      have hlog_rhs : Real.log ((3 * Real.exp ((m : ℝ) * c)) ^ N m) =
          (N m : ℝ) * ((m : ℝ) * c + Real.log 3) := by
        rw [Real.log_pow, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, add_comm]
      exact hlog_rhs ▸ Real.log_le_log hcard_pos hpow_le
    calc
      ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) *
          Real.log (Nat.card (projSmallSections d (k : ℤ) c m) : ℝ) ≤
          ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) *
            ((N m : ℝ) * ((m : ℝ) * c + Real.log 3)) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = ((d + 1).factorial : ℝ) * ((N m : ℝ) / (m : ℝ) ^ d) *
          (c + Real.log 3 / (m : ℝ)) := by
        rw [pow_succ]
        field_simp [hm_pos.ne']

/-- **Exact Limit Theorem for Arithmetic Volume on $\mathbb{P}^d_{\mathbb{Z}}$**: for `1 ≤ d`,
`((d + 1)! / m^(d + 1)) * log #(projSmallSections d a c m)` converges as `m → ∞` to
`(d + 1) * a^d * c` if `0 < a ∧ 0 < c`, and to `0` otherwise. -/
theorem tendsto_projSmallSections_log_card {d : ℕ} (hd : 1 ≤ d) (a : ℤ) (c : ℝ) :
    Filter.Tendsto
      (fun m : ℕ ↦ ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) *
        Real.log (Nat.card (projSmallSections d a c m) : ℝ))
      Filter.atTop
      (nhds (if 0 < a ∧ 0 < c then (d + 1 : ℝ) * (a : ℝ) ^ d * c else 0)) := by
  by_cases ha_neg : a < 0
  · rw [ite_eq_right (fun h ↦ lt_asymm ha_neg h.1)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m _
    rw [card_projSmallSections_of_neg_deg d ha_neg c m, Nat.cast_one, Real.log_one, mul_zero]
  · by_cases hc_neg : c < 0
    · rw [ite_eq_right (fun h ↦ lt_asymm hc_neg h.2)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      rw [card_projSmallSections_of_neg_metric d a hc_neg hm, Nat.cast_one, Real.log_one, mul_zero]
    · have ha_nonneg : 0 ≤ a := not_lt.mp ha_neg
      have hc_nonneg : 0 ≤ c := not_lt.mp hc_neg
      have hk_eq : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha_nonneg
      have hlim := tendsto_projSmallSections_nonneg hd a.natAbs hc_nonneg
      rw [← hk_eq, Int.cast_natCast]
      have hval : (if 0 < (a.natAbs : ℤ) ∧ 0 < c then
          (d + 1 : ℝ) * (a.natAbs : ℝ) ^ d * c else 0) =
          (d + 1 : ℝ) * (a.natAbs : ℝ) ^ d * c := by
        split_ifs with hpos
        · rfl
        · by_cases hk0 : a.natAbs = 0
          · rw [hk0, Nat.cast_zero, zero_pow (by omega : d ≠ 0), mul_zero, zero_mul]
          · have hk_pos : 0 < (a.natAbs : ℤ) := by omega
            have hc0 : c = 0 := by
              by_contra hne
              exact hpos ⟨hk_pos, lt_of_le_of_ne hc_nonneg (Ne.symm hne)⟩
            rw [hc0, mul_zero]
      rwa [hval]

/-- Convergence of `projSectionVolSeq d a c` to `projArithSectionVol d a c` for `1 ≤ d`. -/
theorem tendsto_projSectionVolSeq {d : ℕ} (hd : 1 ≤ d) (a : ℤ) (c : ℝ) :
    Filter.Tendsto (projSectionVolSeq d a c) Filter.atTop (nhds (projArithSectionVol d a c)) := by
  have hlim := tendsto_projSmallSections_log_card hd a c
  have heq : projArithSectionVol d a c =
      if 0 < a ∧ 0 < c then (d + 1 : ℝ) * (a : ℝ) ^ d * c else 0 :=
    projArithSectionVol_def d a c ▸ hlim.limUnder_eq
  rwa [heq]

/-- Explicit closed-form evaluation of `projArithSectionVol d a c` for `1 ≤ d`. -/
theorem projArithSectionVol_eq {d : ℕ} (hd : 1 ≤ d) (a : ℤ) (c : ℝ) :
    projArithSectionVol d a c =
      if 0 < a ∧ 0 < c then (d + 1 : ℝ) * (a : ℝ) ^ d * c else 0 :=
  projArithSectionVol_def d a c ▸ (tendsto_projSmallSections_log_card hd a c).limUnder_eq

/-- Nonnegativity of `projArithSectionVol d a c` for `1 ≤ d`. -/
theorem projArithSectionVol_nonneg {d : ℕ} (hd : 1 ≤ d) (a : ℤ) (c : ℝ) :
    0 ≤ projArithSectionVol d a c := by
  rw [projArithSectionVol_eq hd]
  split_ifs with h
  · have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast h.1
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ha.le d)) h.2.le
  · exact le_rfl

end AsymptoticVolume

/-! ### Part 5: Bridge to `ProjectiveArithChowRing`, Arithmetic Hilbert–Samuel, and Siu Bound -/

section ChowBridgeAndSiu

/-- Metrized twisted line bundle class `a • H + (0, c) ∈ ProjectiveArithChowRing (d + 1)` on
$\mathbb{P}^d_{\mathbb{Z}}$ with canonical Weil torus slope `0`. -/
noncomputable def projTwistedBundle (d : ℕ) (a c : ℝ) : ProjectiveArithChowRing (d + 1) :=
  a • projectiveHyperplaneClass (d + 1) 0 + constMetric (projectivePureArchClosed (d + 1)) c

/-- Definitional unfolding of `projTwistedBundle`. -/
@[simp]
theorem projTwistedBundle_def (d : ℕ) (a c : ℝ) :
    projTwistedBundle d a c =
      a • projectiveHyperplaneClass (d + 1) 0 +
        constMetric (projectivePureArchClosed (d + 1)) c := rfl

/-- The Chern form of `projTwistedBundle d a c` is `a • truncatedHyperplane (d + 1)`. -/
theorem chern_projTwistedBundle (d : ℕ) (a c : ℝ) :
    projectiveChern (d + 1) (projTwistedBundle d a c) = a • truncatedHyperplane (d + 1) := by
  rw [projTwistedBundle_def,
    chern_add_constMetric (dim := d + 1) (arithDeg := projectiveArithDeg (d + 1) 0)
      (complexInt := truncatedComplexInt (d + 1))
      (hA := isArithmeticChowRing_projective (d + 1) 0),
    map_smul, projectiveChern_hyperplaneClass]

/-- Complex volume of `projTwistedBundle d a c` in arithmetic dimension `d + 1` equals `a ^ d`. -/
theorem complexVol_projTwistedBundle (d : ℕ) (a c : ℝ) :
    complexVol (projectiveChern (d + 1)) (truncatedComplexInt (d + 1)) (d + 1)
      (projTwistedBundle d a c) = a ^ d := by
  rw [projTwistedBundle_def,
    complexVol_add_constMetric (dim := d + 1) (arithDeg := projectiveArithDeg (d + 1) 0)
      (hA := isArithmeticChowRing_projective (d + 1) 0),
    complexVol_smul, complexVol_projectiveHyperplaneClass (Nat.le_add_left 1 d),
    Nat.add_sub_cancel, mul_one]

/-- **Self-Intersection Formula on $\mathbb{P}^d_{\mathbb{Z}}$**:
`arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (projTwistedBundle d a c) = (d + 1) * a^d * c`. -/
theorem arithVol_projTwistedBundle (d : ℕ) (a c : ℝ) :
    arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (projTwistedBundle d a c) =
      (d + 1 : ℝ) * a ^ d * c := by
  have hn : 1 ≤ d + 1 := Nat.le_add_left 1 d
  rw [projTwistedBundle_def,
    arithVol_add_constMetric (dim := d + 1) (chern := projectiveChern (d + 1))
      (complexInt := truncatedComplexInt (d + 1))
      (hA := isArithmeticChowRing_projective (d + 1) 0) hn,
    arithVol_smul, arithVol_projectiveHyperplaneClass hn 0 0,
    complexVol_smul, complexVol_projectiveHyperplaneClass hn, Nat.add_sub_cancel]
  push_cast
  ring

private lemma mul_pow_sub_one {R : Type*} [CommMonoid R] {d : ℕ} (hd : 1 ≤ d) (x : R) :
    x * x ^ (d - 1) = x ^ d := by
  conv_rhs => rw [← Nat.sub_add_cancel hd]
  rw [pow_succ, mul_comm]

/-- **Mixed Intersection Formula on $\mathbb{P}^d_{\mathbb{Z}}$**: for `1 ≤ d`,
`projectiveArithDeg (d + 1) 0 (L^d * M) = a₁^d * c₂ + d * a₁^(d - 1) * a₂ * c₁`. -/
theorem arithDeg_pow_mul_projTwistedBundle {d : ℕ} (hd : 1 ≤ d) (a₁ c₁ a₂ c₂ : ℝ) :
    projectiveArithDeg (d + 1) 0
        (projTwistedBundle d a₁ c₁ ^ d * projTwistedBundle d a₂ c₂) =
      a₁ ^ d * c₂ + (d : ℝ) * a₁ ^ (d - 1) * a₂ * c₁ := by
  have hn2 : 2 ≤ d + 1 := by omega
  have hn1 : 1 ≤ d + 1 := by omega
  set H₀ : ProjectiveArithChowRing (d + 1) := projectiveHyperplaneClass (d + 1) 0
  have hchern_H0 : projectiveChern (d + 1) H₀ = truncatedHyperplane (d + 1) :=
    projectiveChern_hyperplaneClass (d + 1) 0
  have htop : truncatedComplexInt (d + 1) (truncatedHyperplane (d + 1) ^ d) = 1 := by
    simpa only [Nat.add_sub_cancel] using truncatedComplexInt_hyperplane_pow hn1
  have hshift := arithDeg_mul_add_constMetric_pow
    (dim := d + 1) (arithDeg := projectiveArithDeg (d + 1) 0)
    (chern := projectiveChern (d + 1)) (complexInt := truncatedComplexInt (d + 1))
    (pureArchClosed := projectivePureArchClosed (d + 1))
    (hA := isArithmeticChowRing_projective (d + 1) 0) hn2
    (projTwistedBundle d a₂ c₂) (a₁ • H₀) c₁
  simp only [Nat.add_sub_cancel, show d + 1 - 2 = d - 1 by omega] at hshift
  have hfirst : projectiveArithDeg (d + 1) 0 (projTwistedBundle d a₂ c₂ * (a₁ • H₀) ^ d) =
      a₁ ^ d * c₂ := by
    have hexp : projTwistedBundle d a₂ c₂ * (a₁ • H₀) ^ d =
        (a₂ * a₁ ^ d) • H₀ ^ (d + 1) +
          (a₁ • H₀) ^ d * constMetric (projectivePureArchClosed (d + 1)) c₂ := by
      rw [projTwistedBundle_def]
      change (a₂ • H₀ + constMetric (projectivePureArchClosed (d + 1)) c₂) * (a₁ • H₀) ^ d = _
      rw [add_mul, mul_comm (constMetric _ c₂) ((a₁ • H₀) ^ d), smul_pow, smul_mul_smul_comm,
        mul_comm H₀ (H₀ ^ d), ← pow_succ]
    have hH0_vol : projectiveArithDeg (d + 1) 0 (H₀ ^ (d + 1)) = 0 := by
      rw [← arithVol_def, arithVol_projectiveHyperplaneClass hn1 0 0, mul_zero]
    have hpow_c2 : projectiveArithDeg (d + 1) 0
        ((a₁ • H₀) ^ d * constMetric (projectivePureArchClosed (d + 1)) c₂) = a₁ ^ d * c₂ := by
      rw [pow_mul_constMetric (dim := d + 1) (arithDeg := projectiveArithDeg (d + 1) 0)
          (chern := projectiveChern (d + 1)) (complexInt := truncatedComplexInt (d + 1))
          (hA := isArithmeticChowRing_projective (d + 1) 0),
        IsArithmeticChowRing.arithDeg_pureArchClosed_apply (dim := d + 1)
          (chern := projectiveChern (d + 1))
          (hA := isArithmeticChowRing_projective (d + 1) 0),
        map_smul, smul_eq_mul, map_smul, hchern_H0, smul_pow, map_smul, smul_eq_mul, htop]
      ring
    rw [hexp, map_add, map_smul, hH0_vol, smul_zero, zero_add, hpow_c2]
  have hsecond :
      truncatedComplexInt (d + 1)
          (projectiveChern (d + 1) (projTwistedBundle d a₂ c₂) *
            projectiveChern (d + 1) (a₁ • H₀) ^ (d - 1)) =
        a₁ ^ (d - 1) * a₂ := by
    rw [chern_projTwistedBundle, map_smul, hchern_H0, smul_pow, smul_mul_smul_comm,
      mul_pow_sub_one hd, map_smul, smul_eq_mul, htop]
    ring
  rw [projTwistedBundle_def (a := a₁) (c := c₁)]
  change projectiveArithDeg (d + 1) 0
      ((a₁ • H₀ + constMetric (projectivePureArchClosed (d + 1)) c₁) ^ d *
        projTwistedBundle d a₂ c₂) = _
  rw [mul_comm, hshift, hfirst, hsecond]
  ring

/-- Arithmetic nefness predicate on $\mathbb{P}^d_{\mathbb{Z}}$: `0 ≤ a ∧ 0 ≤ c`. -/
def IsProjNef (a : ℤ) (c : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ c

/-- Definitional characterization of `IsProjNef`. -/
@[simp]
theorem isProjNef_def (a : ℤ) (c : ℝ) : IsProjNef a c ↔ 0 ≤ a ∧ 0 ≤ c := Iff.rfl

/-- The trivial bundle `(0, 0)` is arithmetically nef. -/
theorem isProjNef_zero_zero : IsProjNef 0 0 := ⟨le_rfl, le_rfl⟩

/-- The canonical Weil hyperplane bundle `(1, 0)` is arithmetically nef. -/
theorem isProjNef_one_zero : IsProjNef 1 0 := ⟨by omega, le_rfl⟩

/-- The strictly positive twisted hyperplane bundle `(1, 1)` is arithmetically nef. -/
theorem isProjNef_one_one : IsProjNef 1 1 := ⟨by omega, zero_le_one⟩

/-- Any natural degree `(k : ℤ)` with nonnegative metric twist `0 ≤ c` is arithmetically nef. -/
theorem isProjNef_natCast_nonneg (k : ℕ) {c : ℝ} (hc : 0 ≤ c) : IsProjNef (k : ℤ) c :=
  ⟨Int.natCast_nonneg k, hc⟩

/-- Arithmetic nefness is closed under addition. -/
theorem IsProjNef.add {a₁ a₂ : ℤ} {c₁ c₂ : ℝ} (h₁ : IsProjNef a₁ c₁) (h₂ : IsProjNef a₂ c₂) :
    IsProjNef (a₁ + a₂) (c₁ + c₂) :=
  ⟨add_nonneg h₁.1 h₂.1, add_nonneg h₁.2 h₂.2⟩

/-- **Arithmetic Hilbert–Samuel Theorem on $\mathbb{P}^d_{\mathbb{Z}}$**: for `1 ≤ d` and nef
`IsProjNef a c`, `projArithSectionVol d a c` equals the top self-intersection degree. -/
theorem arithHilbertSamuel_projective {d : ℕ} (hd : 1 ≤ d) {a : ℤ} {c : ℝ}
    (hnef : IsProjNef a c) :
    projArithSectionVol d a c =
      arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (projTwistedBundle d (a : ℝ) c) := by
  have hk_eq : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg hnef.1
  rw [projArithSectionVol_def, ← hk_eq, Int.cast_natCast, arithVol_projTwistedBundle]
  exact (tendsto_projSmallSections_nonneg hd a.natAbs hnef.2).limUnder_eq

/-- Direct limit formulation of Arithmetic Hilbert–Samuel on $\mathbb{P}^d_{\mathbb{Z}}$
(`1 ≤ d`). -/
theorem tendsto_arithHilbertSamuel_projective {d : ℕ} (hd : 1 ≤ d) {a : ℤ} {c : ℝ}
    (hnef : IsProjNef a c) :
    Filter.Tendsto
      (fun m : ℕ ↦ ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) *
        Real.log (Nat.card (projSmallSections d a c m) : ℝ))
      Filter.atTop
      (nhds (arithVol (projectiveArithDeg (d + 1) 0) (d + 1)
        (projTwistedBundle d (a : ℝ) c))) := by
  rw [← arithHilbertSamuel_projective hd hnef]
  exact tendsto_projSectionVolSeq hd a c

/-- Concrete evaluation on $\mathbb{P}^1_{\mathbb{Z}}$: `projArithSectionVol 1 1 1 = 2`. -/
theorem projArithSectionVol_hyperplane_dimOne : projArithSectionVol 1 1 1 = 2 := by
  rw [projArithSectionVol_eq (by omega)]
  norm_num

/-- Concrete evaluation on $\mathbb{P}^2_{\mathbb{Z}}$: `projArithSectionVol 2 1 1 = 3`. -/
theorem projArithSectionVol_hyperplane_dimTwo : projArithSectionVol 2 1 1 = 3 := by
  rw [projArithSectionVol_eq (by omega)]
  norm_num

/-- Concrete evaluation on $\mathbb{P}^3_{\mathbb{Z}}$: `projArithSectionVol 3 1 1 = 4`. -/
theorem projArithSectionVol_hyperplane_dimThree : projArithSectionVol 3 1 1 = 4 := by
  rw [projArithSectionVol_eq (by omega)]
  norm_num

private lemma sub_pow_ge_linear {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    x ^ d - (d : ℝ) * x ^ (d - 1) * y ≤ (x - y) ^ d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    have hxy : 0 ≤ x - y := sub_nonneg.mpr hyx
    have hx0 : 0 ≤ x := hy.trans hyx
    have hmul := mul_le_mul_of_nonneg_right ih hxy
    have hnonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) * x ^ m * y ^ 2 := by positivity
    calc
      x ^ (m + 1 + 1) - ((m + 1 + 1 : ℕ) : ℝ) * x ^ (m + 1) * y =
          (x ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * x ^ m * y) * (x - y) -
            ((m + 1 : ℕ) : ℝ) * x ^ m * y ^ 2 := by
        push_cast
        ring
      _ ≤ (x ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * x ^ m * y) * (x - y) := by linarith
      _ ≤ (x - y) ^ (m + 1) * (x - y) := hmul
      _ = (x - y) ^ (m + 1 + 1) := (pow_succ (x - y) (m + 1)).symm

/-- **Yuan's Arithmetic Siu Inequality on $\mathbb{P}^d_{\mathbb{Z}}$**: for `1 ≤ d` and nef pairs
`IsProjNef a₁ c₁` and `IsProjNef a₂ c₂`,
`L^(d+1) - (d + 1) * (L^d · M) ≤ projArithSectionVol d (a₁ - a₂) (c₁ - c₂)`. -/
theorem arithSiu_projective {d : ℕ} (hd : 1 ≤ d) {a₁ a₂ : ℤ} {c₁ c₂ : ℝ}
    (h₁ : IsProjNef a₁ c₁) (h₂ : IsProjNef a₂ c₂) :
    arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (projTwistedBundle d (a₁ : ℝ) c₁) -
        (d + 1 : ℝ) * projectiveArithDeg (d + 1) 0
          (projTwistedBundle d (a₁ : ℝ) c₁ ^ d * projTwistedBundle d (a₂ : ℝ) c₂) ≤
      projArithSectionVol d (a₁ - a₂) (c₁ - c₂) := by
  rw [arithVol_projTwistedBundle, arithDeg_pow_mul_projTwistedBundle hd, projArithSectionVol_eq hd]
  have ha1 : (0 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast h₁.1
  have ha2 : (0 : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast h₂.1
  have hc1 : 0 ≤ c₁ := h₁.2
  have hc2 : 0 ≤ c₂ := h₂.2
  by_cases hc_le : c₁ ≤ c₂
  · rw [ite_eq_right (fun h : 0 < a₁ - a₂ ∧ 0 < c₁ - c₂ ↦ by linarith)]
    have hterm1 : (d + 1 : ℝ) * (a₁ : ℝ) ^ d * (c₁ - c₂) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hterm2 : 0 ≤ (d + 1 : ℝ) * ((d : ℝ) * (a₁ : ℝ) ^ (d - 1) * (a₂ : ℝ) * c₁) := by
      positivity
    linarith
  · have hc_gt : c₂ < c₁ := not_le.mp hc_le
    by_cases ha_le : a₁ ≤ a₂
    · rw [ite_eq_right (fun h : 0 < a₁ - a₂ ∧ 0 < c₁ - c₂ ↦ by omega)]
      have ha_leR : (a₁ : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast ha_le
      have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hpow_split : (a₁ : ℝ) ^ d = (a₁ : ℝ) ^ (d - 1) * (a₁ : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hd]
        rw [pow_succ]
      have hstep1 : (a₁ : ℝ) * (c₁ - c₂) ≤ (a₁ : ℝ) * c₁ := by nlinarith
      have hstep2 : (a₁ : ℝ) * c₁ ≤ (a₂ : ℝ) * c₁ := mul_le_mul_of_nonneg_right ha_leR hc1
      have hstep3 : (a₂ : ℝ) * c₁ ≤ (d : ℝ) * ((a₂ : ℝ) * c₁) :=
        le_mul_of_one_le_left (mul_nonneg ha2 hc1) hd1R
      have hcore : (a₁ : ℝ) * (c₁ - c₂) - (d : ℝ) * (a₂ : ℝ) * c₁ ≤ 0 := by linarith
      have hprod := mul_nonpos_of_nonneg_of_nonpos
        (by positivity : 0 ≤ (d + 1 : ℝ) * (a₁ : ℝ) ^ (d - 1)) hcore
      calc
        (d + 1 : ℝ) * (a₁ : ℝ) ^ d * c₁ -
            (d + 1 : ℝ) * ((a₁ : ℝ) ^ d * c₂ + (d : ℝ) * (a₁ : ℝ) ^ (d - 1) * (a₂ : ℝ) * c₁) =
            (d + 1 : ℝ) * (a₁ : ℝ) ^ (d - 1) *
              ((a₁ : ℝ) * (c₁ - c₂) - (d : ℝ) * (a₂ : ℝ) * c₁) := by
          rw [hpow_split]
          ring
        _ ≤ 0 := hprod
    · have ha_gt : a₂ < a₁ := not_le.mp ha_le
      rw [ite_eq_left ⟨by omega, by linarith⟩, Int.cast_sub]
      have ha_leR : (a₂ : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha_gt.le
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_pow_ge_linear ha2 ha_leR hd)
          (by positivity : (0 : ℝ) ≤ (d + 1 : ℝ)))
        (by linarith : 0 ≤ c₁ - c₂)
      have hextra : 0 ≤ (d + 1 : ℝ) * ((d : ℝ) * (a₁ : ℝ) ^ (d - 1) * (a₂ : ℝ) * c₂) := by
        positivity
      linarith

end ChowBridgeAndSiu

/-! ### Part 6: Sharpness Counterexamples Without Archimedean Nefness -/

section SharpnessCounterexamples

/-- `(1, -1)` is not arithmetically nef because its metric parameter `-1` is negative. -/
theorem not_isProjNef_one_neg_one : ¬ IsProjNef 1 (-1) := by
  rw [isProjNef_def]
  exact fun h ↦ by linarith [h.2]

/-- `(2, -1)` is not arithmetically nef because its metric parameter `-1` is negative. -/
theorem not_isProjNef_two_neg_one : ¬ IsProjNef 2 (-1) := by
  rw [isProjNef_def]
  exact fun h ↦ by linarith [h.2]

/-- **Sharpness of Nefness in Arithmetic Hilbert–Samuel**: on $\mathbb{P}^1_{\mathbb{Z}}$ (`d = 1`),
`(a, c) = (1, -1)` has `projArithSectionVol 1 1 (-1) = 0 ≠ -2 = arithVol`. -/
theorem arithHilbertSamuel_counterexample_non_nef :
    ¬ IsProjNef 1 (-1) ∧
      projArithSectionVol 1 1 (-1) = 0 ∧
      arithVol (projectiveArithDeg 2 0) 2 (projTwistedBundle 1 1 (-1)) = -2 ∧
      projArithSectionVol 1 1 (-1) ≠
        arithVol (projectiveArithDeg 2 0) 2 (projTwistedBundle 1 1 (-1)) := by
  have hvol : projArithSectionVol 1 1 (-1) = 0 := by
    rw [projArithSectionVol_eq (by omega)]
    norm_num
  have harith : arithVol (projectiveArithDeg 2 0) 2 (projTwistedBundle 1 1 (-1)) = -2 := by
    rw [arithVol_projTwistedBundle]
    norm_num
  refine ⟨not_isProjNef_one_neg_one, hvol, harith, ?_⟩
  rw [hvol, harith]
  norm_num

/-- **Sharpness of Nefness in Yuan's Arithmetic Siu Inequality**: on $\mathbb{P}^1_{\mathbb{Z}}$
(`d = 1`), taking `L = (1, 0)` nef and `M = (2, -1)` non-nef yields `0 < 2`, violating Siu's
inequality. -/
theorem arithSiu_counterexample_non_nef :
    IsProjNef 1 0 ∧
      ¬ IsProjNef 2 (-1) ∧
      projArithSectionVol 1 (1 - 2) (0 - (-1)) = 0 ∧
      arithVol (projectiveArithDeg 2 0) 2 (projTwistedBundle 1 1 0) -
          (1 + 1 : ℝ) * projectiveArithDeg 2 0
            (projTwistedBundle 1 1 0 ^ 1 * projTwistedBundle 1 2 (-1)) = 2 ∧
      projArithSectionVol 1 (1 - 2) (0 - (-1)) <
        arithVol (projectiveArithDeg 2 0) 2 (projTwistedBundle 1 1 0) -
          (1 + 1 : ℝ) * projectiveArithDeg 2 0
            (projTwistedBundle 1 1 0 ^ 1 * projTwistedBundle 1 2 (-1)) := by
  have hlhs : projArithSectionVol 1 (1 - 2) (0 - (-1)) = 0 := by
    rw [projArithSectionVol_eq (by omega)]
    norm_num
  have hrhs :
      arithVol (projectiveArithDeg 2 0) 2 (projTwistedBundle 1 1 0) -
          (1 + 1 : ℝ) * projectiveArithDeg 2 0
            (projTwistedBundle 1 1 0 ^ 1 * projTwistedBundle 1 2 (-1)) = 2 := by
    rw [arithVol_projTwistedBundle, arithDeg_pow_mul_projTwistedBundle (by omega)]
    norm_num
  refine ⟨isProjNef_one_zero, not_isProjNef_two_neg_one, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

end SharpnessCounterexamples

end AlgebraicGeometry.Arakelov.ProjectiveToricVolume
