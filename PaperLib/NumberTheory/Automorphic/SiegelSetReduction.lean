module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Borel-Harish-Chandra Siegel-Domain Reduction, Haar Volume, and Uniform Moderate Growth

Classical Siegel-domain reduction theory, Iwasawa modular-character integration, and uniform
moderate growth on reductive groups of arbitrary finite relative rank over a simple-root index
type `Δ`, with concrete specializations to split and quasi-split indefinite unitary groups $U(p,q)$
(Harish-Chandra, *Automorphic Forms on Semisimple Lie Groups*, Lecture Notes in Math. **62**,
Ch. I, §§2--4, and A. Borel and H. Jacquet, Proc. Sympos. Pure Math. **33**, Part 1, §§1.2--1.4).

## Main declarations

- `SplitRootChamber`, `IsAdmissibleChamber`, `unitaryTwoTwoChamber`, `unitaryThreeTwoChamber`,
  `indefiniteUnitaryChamber`, `sum_modularExponent_mul_simpleRoot_eq_positiveRootSum`,
  `unitaryUnipotentRealDim_eq`.
- `IwasawaTriple`, `AdelicSiegelDomain`, `unitaryTwoTwoSiegelDomain`,
  `unitaryThreeTwoSiegelDomain`, `siegelSet`, `cuspidalSiegelCover`,
  `harishChandra_siegel_reduction`, `weyl_inversion_im_gt_self`,
  `sl2z_siegel_cone_disjoint_orbit_I`.
- `modularCharacter`, `dominantTorusWeight`, `logModularJacobian`, `logWeightedHaarDensity`,
  `integral_logWeightedHaarDensity_eq_prod`, `truncated_cone_integral_ge_sub_log`,
  `integrableOn_logWeightedHaarDensity_iff`.
- `cartanEmbeddingHeight`, `siegel_iwasawa_height_commensurable`,
  `dominantTorusWeight_le_rpow_height_of_lattice_gap`,
  `hasModerateGrowth_iff_cuspidalSiegelTorusGrowth`,
  `UniformModerateGrowth`, `uniformModerateGrowth_apply`, `uniformModerateGrowthSubmodule`,
  `uniformModerateGrowth_iff_uniform_cuspidalSiegelTorusGrowth`.
-/

@[expose] public section

open MeasureTheory Filter

namespace NumberTheory.Automorphic.SiegelSetReduction

/-! ### 1. Split-Root Chambers, Positive-Root Multiplicities, and Indefinite Unitary $U(p, q)$ -/

/-- Unbundled split-root chamber over a simple-root index type `Δ`, storing modular-character
exponents `modularExponent` ($m_\alpha$), dominant-height exponents `heightExponent` ($d_\alpha$),
and acute Weyl-cone threshold `coneThreshold` ($t$). -/
structure SplitRootChamber (Δ : Type*) where
  /-- Simple-root coefficients $m_\alpha$ of $\delta_{P_0}(a)$. -/
  modularExponent : Δ → ℝ
  /-- Positive simple-root exponents $d_\alpha$ of the dominant torus height character. -/
  heightExponent : Δ → ℝ
  /-- Lower threshold $t$ defining the acute Weyl cone $\alpha(a) \ge t$. -/
  coneThreshold : ℝ
/-- Extensionality for `SplitRootChamber`. -/
@[scoped ext] theorem SplitRootChamber.ext {Δ : Type*} {C₁ C₂ : SplitRootChamber Δ}
    (hmod : C₁.modularExponent = C₂.modularExponent) (hht : C₁.heightExponent = C₂.heightExponent)
    (hcone : C₁.coneThreshold = C₂.coneThreshold) : C₁ = C₂ := by
  rcases C₁ with ⟨_, _, _⟩
  rcases C₂ with ⟨_, _, _⟩
  congr
/-- Admissibility of a split-root chamber: $t > 0$, $m_\alpha > 0$, and $d_\alpha > 0$. -/
def IsAdmissibleChamber {Δ : Type*} (C : SplitRootChamber Δ) : Prop :=
  0 < C.coneThreshold ∧ (∀ α : Δ, 0 < C.modularExponent α) ∧ ∀ α : Δ, 0 < C.heightExponent α
/-- Definitional unfolding of `IsAdmissibleChamber`. -/
@[scoped simp] theorem isAdmissibleChamber_iff {Δ : Type*} (C : SplitRootChamber Δ) :
    IsAdmissibleChamber C ↔ 0 < C.coneThreshold ∧ (∀ α : Δ, 0 < C.modularExponent α) ∧
      ∀ α : Δ, 0 < C.heightExponent α := Iff.rfl
/-- An admissible split-root chamber has strictly positive Weyl-cone threshold. -/
theorem IsAdmissibleChamber.coneThreshold_pos {Δ : Type*} {C : SplitRootChamber Δ}
    (hC : IsAdmissibleChamber C) : 0 < C.coneThreshold := hC.1
/-- An admissible split-root chamber has strictly positive modular exponents. -/
theorem IsAdmissibleChamber.modularExponent_pos {Δ : Type*} {C : SplitRootChamber Δ}
    (hC : IsAdmissibleChamber C) (α : Δ) : 0 < C.modularExponent α := hC.2.1 α
/-- An admissible split-root chamber has strictly positive dominant-height exponents. -/
theorem IsAdmissibleChamber.heightExponent_pos {Δ : Type*} {C : SplitRootChamber Δ}
    (hC : IsAdmissibleChamber C) (α : Δ) : 0 < C.heightExponent α := hC.2.2 α
/-- Closed rank-`2` split-root chamber for split $U(2, 2)$ ($C_2$ simple roots $\alpha_0 = e_0 -
e_1$, $\alpha_1 = 2 e_1$), with modular exponents $(6, 4)$ from $2\rho_0 = 6 e_0 + 2 e_1 =
6\alpha_0 + 4\alpha_1$, height exponents $(2, 2)$, and threshold $\sqrt{3}/2$. -/
noncomputable def unitaryTwoTwoChamber : SplitRootChamber (Fin 2) where
  modularExponent := ![6, 4]
  heightExponent := ![2, 2]
  coneThreshold := Real.sqrt 3 / 2
/-- Closed rank-`2` split-root chamber for quasi-split $U(3, 2)$ ($BC_2$ simple roots $\alpha_0 =
e_0 - e_1$, $\alpha_1 = e_1$), with modular exponents $(8, 12)$ from $2\rho_0 = 8 e_0 + 4 e_1 =
8\alpha_0 + 12\alpha_1$, height exponents $(2, 4)$, and threshold $\sqrt{3}/2$. -/
noncomputable def unitaryThreeTwoChamber : SplitRootChamber (Fin 2) where
  modularExponent := ![8, 12]
  heightExponent := ![2, 4]
  coneThreshold := Real.sqrt 3 / 2
/-- Weyl-cone threshold of `unitaryTwoTwoChamber`. -/
@[scoped simp] theorem unitaryTwoTwoChamber_coneThreshold :
    unitaryTwoTwoChamber.coneThreshold = Real.sqrt 3 / 2 := rfl
/-- First modular exponent of `unitaryTwoTwoChamber` ($m_0 = 6$). -/
@[scoped simp] theorem unitaryTwoTwoChamber_modularExponent_zero :
    unitaryTwoTwoChamber.modularExponent 0 = 6 := rfl
/-- Second modular exponent of `unitaryTwoTwoChamber` ($m_1 = 4$). -/
@[scoped simp] theorem unitaryTwoTwoChamber_modularExponent_one :
    unitaryTwoTwoChamber.modularExponent 1 = 4 := rfl
/-- Weyl-cone threshold of `unitaryThreeTwoChamber`. -/
@[scoped simp] theorem unitaryThreeTwoChamber_coneThreshold :
    unitaryThreeTwoChamber.coneThreshold = Real.sqrt 3 / 2 := rfl
/-- First modular exponent of `unitaryThreeTwoChamber` ($m_0 = 8$). -/
@[scoped simp] theorem unitaryThreeTwoChamber_modularExponent_zero :
    unitaryThreeTwoChamber.modularExponent 0 = 8 := rfl
/-- Second modular exponent of `unitaryThreeTwoChamber` ($m_1 = 12$). -/
@[scoped simp] theorem unitaryThreeTwoChamber_modularExponent_one :
    unitaryThreeTwoChamber.modularExponent 1 = 12 := rfl
/-- Positivity of the classical Hermite-Minkowski threshold $\sqrt{3}/2$. -/
private theorem half_sqrt_three_pos : 0 < Real.sqrt 3 / 2 := by positivity
/-- The split $U(2, 2)$ chamber is admissible. -/
theorem isAdmissibleChamber_unitaryTwoTwoChamber : IsAdmissibleChamber unitaryTwoTwoChamber := by
  refine ⟨half_sqrt_three_pos, fun α ↦ ?_, fun α ↦ ?_⟩
  · fin_cases α
    · norm_num [unitaryTwoTwoChamber]
    · norm_num [unitaryTwoTwoChamber]
  · fin_cases α
    · norm_num [unitaryTwoTwoChamber]
    · norm_num [unitaryTwoTwoChamber]
/-- The quasi-split $U(3, 2)$ chamber is admissible. -/
theorem isAdmissibleChamber_unitaryThreeTwoChamber :
    IsAdmissibleChamber unitaryThreeTwoChamber := by
  refine ⟨half_sqrt_three_pos, fun α ↦ ?_, fun α ↦ ?_⟩
  · fin_cases α
    · norm_num [unitaryThreeTwoChamber]
    · norm_num [unitaryThreeTwoChamber]
  · fin_cases α
    · norm_num [unitaryThreeTwoChamber]
    · norm_num [unitaryThreeTwoChamber]
/-- Evaluation of the $j$-th simple restricted root $\alpha_j$ of $U(p, q)$ on $h :
\mathrm{Fin}(\min(p, q)) \to \mathbb{R}$ ($C_r$ when $p = q$, $BC_r$ when $p \ne q$). -/
def unitarySimpleRootEval (p q : ℕ) (h : Fin (min p q) → ℝ) (j : Fin (min p q)) : ℝ :=
  if hj : j.1 + 1 < min p q then h j - h ⟨j.1 + 1, hj⟩
  else if p = q then 2 * h j else h j
/-- Sum of positive restricted roots of $\mathfrak{u}(p, q)$ on $h$ weighted by real root-space
multiplicities ($e_k \pm e_l$ of mult $2$, $e_k$ of mult $2|p - q|$, and $2 e_k$ of mult $1$). -/
def unitaryPositiveRootSum (p q : ℕ) (h : Fin (min p q) → ℝ) : ℝ :=
  ∑ k : Fin (min p q),
    ((4 * (min p q - 1 - k.1) + 2 * (max p q - min p q) + 2 : ℕ) : ℝ) * h k
/-- Real dimension of $\mathfrak{n}_0 \subset \mathfrak{u}(p, q)$ obtained by summing all positive
restricted-root multiplicities. -/
def unitaryUnipotentRealDim (p q : ℕ) : ℕ :=
  ∑ k : Fin (min p q), (4 * (min p q - 1 - k.1) + 2 * (max p q - min p q) + 1)
/-- General-rank split-root chamber for $U(p, q)$ of relative rank $\min(p, q)$. -/
noncomputable def indefiniteUnitaryChamber (p q : ℕ) : SplitRootChamber (Fin (min p q)) where
  modularExponent j :=
    if j.1 + 1 < min p q then (2 * (j.1 + 1) * (p + q - (j.1 + 1)) : ℕ)
    else if p = q then (p * q : ℕ) else (2 * p * q : ℕ)
  heightExponent j :=
    if j.1 + 1 < min p q then (2 * (j.1 + 1) : ℕ)
    else if p = q then (min p q : ℕ) else (2 * min p q : ℕ)
  coneThreshold := Real.sqrt 3 / 2
/-- For every $p, q \ge 1$, `indefiniteUnitaryChamber p q` is admissible. -/
theorem isAdmissibleChamber_indefiniteUnitaryChamber {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    IsAdmissibleChamber (indefiniteUnitaryChamber p q) := by
  refine ⟨half_sqrt_three_pos, fun j ↦ ?_, fun j ↦ ?_⟩
  · dsimp [indefiniteUnitaryChamber]
    split_ifs with hj hpq
    · have hm : min p q ≤ p := Nat.min_le_left p q
      exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    · exact Nat.cast_pos.mpr (Nat.mul_pos hp hq)
    · exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) hp) hq)
  · dsimp [indefiniteUnitaryChamber]
    split_ifs with hj hpq
    · exact Nat.cast_pos.mpr (by omega)
    · exact Nat.cast_pos.mpr (lt_min hp hq)
    · exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) (lt_min hp hq))
private lemma sum_fin_telescope {r : ℕ} (S : ℕ → ℝ) (h0 : S 0 = 0) (h : Fin r → ℝ) :
    (∑ j : Fin r,
        if hj : j.1 + 1 < r then S (j.1 + 1) * (h j - h ⟨j.1 + 1, hj⟩) else S r * h j) =
      ∑ k : Fin r, (S (k.1 + 1) - S k.1) * h k := by
  let H : ℕ → ℝ := fun i ↦ if hi : i < r then h ⟨i, hi⟩ else 0
  let fL : ℕ → ℝ := fun i ↦ S (i + 1) * (H i - H (i + 1))
  let fR : ℕ → ℝ := fun i ↦ (S (i + 1) - S i) * H i
  have hL : (∑ j : Fin r,
        if hj : j.1 + 1 < r then S (j.1 + 1) * (h j - h ⟨j.1 + 1, hj⟩) else S r * h j) =
      ∑ i ∈ Finset.range r, fL i := by
    have hcongr : (∑ j : Fin r,
        if hj : j.1 + 1 < r then S (j.1 + 1) * (h j - h ⟨j.1 + 1, hj⟩) else S r * h j) =
        ∑ j : Fin r, fL j.1 := Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj1 : j.1 + 1 < r
      · simp [fL, H, j.2, hj1]
      · have heq : j.1 + 1 = r := by omega
        simp [fL, H, j.2, heq]
    rw [hcongr, Fin.sum_univ_eq_sum_range]
  have hR : (∑ k : Fin r, (S (k.1 + 1) - S k.1) * h k) = ∑ i ∈ Finset.range r, fR i := by
    have hcongr : (∑ k : Fin r, (S (k.1 + 1) - S k.1) * h k) = ∑ k : Fin r, fR k.1 :=
      Finset.sum_congr rfl fun k _ ↦ by simp [fR, H, k.2]
    rw [hcongr, Fin.sum_univ_eq_sum_range]
  rw [hL, hR]
  have htele := Finset.sum_range_sub (fun i ↦ S i * H i) r
  have hzero : S r * H r - S 0 * H 0 = 0 := by simp [H, h0]
  have hlin : (∑ i ∈ Finset.range r, fL i) - (∑ i ∈ Finset.range r, fR i) =
      -(∑ i ∈ Finset.range r, (S (i + 1) * H (i + 1) - S i * H i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [fL, fR]
    ring
  linarith
private lemma min_mul_add_sub_min_real (p q : ℕ) :
    ((min p q : ℕ) : ℝ) * ((p : ℝ) + q - ((min p q : ℕ) : ℝ)) = (p : ℝ) * q := by
  have hnat : min p q * (p + q - min p q) = p * q := by
    rcases le_total p q with hpq | hqp
    · simp [min_eq_left hpq]
    · rw [min_eq_right hqp, Nat.add_sub_cancel_right, mul_comm]
  have hle : min p q ≤ p + q := le_trans (Nat.min_le_left p q) (Nat.le_add_right p q)
  have hcast : ((min p q * (p + q - min p q) : ℕ) : ℝ) = ((p * q : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul] at hcast
  exact hcast
private lemma unitary_root_mult_nat (p q k : ℕ) (hk : k < min p q) :
    4 * (min p q - 1 - k) + 2 * (max p q - min p q) + 2 = 2 * (p + q - (2 * k + 1)) ∧
      2 * k + 1 ≤ p + q := by
  have hm := min_add_max p q
  have hle : min p q ≤ p := Nat.min_le_left p q
  omega
/-- Lie-algebraic root-multiplicity identity for $U(p, q)$: $\sum_j m_j \alpha_j(h) = 2\rho_0(h)$
for all $p, q \in \mathbb{N}$ and $h : \mathrm{Fin}(\min(p, q)) \to \mathbb{R}$. -/
theorem sum_modularExponent_mul_simpleRoot_eq_positiveRootSum (p q : ℕ)
    (h : Fin (min p q) → ℝ) :
    (∑ j : Fin (min p q),
        (indefiniteUnitaryChamber p q).modularExponent j * unitarySimpleRootEval p q h j) =
      unitaryPositiveRootSum p q h := by
  let S : ℕ → ℝ := fun k ↦ (2 * k : ℝ) * ((p : ℝ) + q - k)
  have hterm : ∀ j : Fin (min p q),
      (indefiniteUnitaryChamber p q).modularExponent j * unitarySimpleRootEval p q h j =
        if hj : j.1 + 1 < min p q then S (j.1 + 1) * (h j - h ⟨j.1 + 1, hj⟩)
        else S (min p q) * h j := fun j ↦ by
    dsimp [indefiniteUnitaryChamber, unitarySimpleRootEval, S]
    split_ifs with hj hpq
    · have hle : j.1 + 1 ≤ p + q := by
        have hm : min p q ≤ p := Nat.min_le_left p q
        omega
      rw [Nat.cast_mul, Nat.cast_sub hle]
      push_cast
      ring
    · subst hpq
      simp only [min_self]
      push_cast
      ring
    · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      linarith [congrArg (· * h j) (min_mul_add_sub_min_real p q)]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, sum_fin_telescope S (by simp [S]) h]
  unfold unitaryPositiveRootSum
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨h1, h3⟩ := unitary_root_mult_nat p q k.1 k.2
  rw [h1, Nat.cast_mul, Nat.cast_sub h3]
  dsimp [S]
  push_cast
  ring
/-- The real dimension of $\mathfrak{n}_0 \subset \mathfrak{u}(p, q)$ equals
$2 p q - \min(p, q)$. -/
theorem unitaryUnipotentRealDim_eq (p q : ℕ) :
    unitaryUnipotentRealDim p q = 2 * p * q - min p q := by
  have hrhs : unitaryPositiveRootSum p q (fun _ ↦ 1) =
      ((unitaryUnipotentRealDim p q : ℕ) : ℝ) + ((min p q : ℕ) : ℝ) := by
    unfold unitaryPositiveRootSum unitaryUnipotentRealDim
    have hcard : ((min p q : ℕ) : ℝ) = ∑ _ : Fin (min p q), (1 : ℝ) := by simp
    rw [Nat.cast_sum, hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  have hlhs := sum_modularExponent_mul_simpleRoot_eq_positiveRootSum p q (fun _ ↦ 1)
  rw [hrhs] at hlhs
  rcases Nat.eq_zero_or_pos (min p q) with hr0 | hrpos
  · by_cases hp : p = 0
    · unfold unitaryUnipotentRealDim
      simp [hp]
    · have hq : q = 0 := by omega
      unfold unitaryUnipotentRealDim
      simp [hq]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hrpos)
    have heval : (∑ j : Fin (min p q),
        (indefiniteUnitaryChamber p q).modularExponent j *
          unitarySimpleRootEval p q (fun _ ↦ 1) j) = (2 * p * q : ℕ) := by
      let f : ℕ → ℝ := fun x ↦ if x + 1 < min p q then 0 else (2 * p * q : ℕ)
      have hcongr : (∑ j : Fin (min p q),
          (indefiniteUnitaryChamber p q).modularExponent j *
            unitarySimpleRootEval p q (fun _ ↦ 1) j) = ∑ j : Fin (min p q), f j.1 :=
        Finset.sum_congr rfl fun j _ ↦ by
          dsimp [indefiniteUnitaryChamber, unitarySimpleRootEval, f]
          split_ifs with hj hpq
          · ring
          · subst hpq
            push_cast
            ring
          · push_cast
            ring
      rw [hcongr, Fin.sum_univ_eq_sum_range, hm, Finset.sum_range_succ]
      have h0 : ∑ x ∈ Finset.range m, f x = 0 := Finset.sum_eq_zero fun x hx ↦ by
        rw [Finset.mem_range] at hx
        dsimp [f]
        split_ifs
        · rfl
        · omega
      rw [h0, zero_add]
      dsimp [f]
      split_ifs
      · omega
      · rfl
    rw [heval] at hlhs
    have hnat : unitaryUnipotentRealDim p q + min p q = 2 * p * q := by exact_mod_cast hlhs.symm
    omega
/-- Dominant Plücker height identity for $U(p, q)$: $\sum_j d_j \alpha_j(h) = \sum_k 2 h_k$. -/
theorem sum_heightExponent_mul_simpleRoot_eq_two_sum (p q : ℕ) (h : Fin (min p q) → ℝ) :
    (∑ j : Fin (min p q),
        (indefiniteUnitaryChamber p q).heightExponent j * unitarySimpleRootEval p q h j) =
      ∑ k : Fin (min p q), 2 * h k := by
  let S : ℕ → ℝ := fun k ↦ 2 * k
  have hterm : ∀ j : Fin (min p q),
      (indefiniteUnitaryChamber p q).heightExponent j * unitarySimpleRootEval p q h j =
        if hj : j.1 + 1 < min p q then S (j.1 + 1) * (h j - h ⟨j.1 + 1, hj⟩)
        else S (min p q) * h j := fun j ↦ by
    dsimp [indefiniteUnitaryChamber, unitarySimpleRootEval, S]
    split_ifs with hj hpq
    · rw [Nat.cast_mul]
      push_cast
      ring
    · ring
    · rw [Nat.cast_mul, Nat.cast_ofNat]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, sum_fin_telescope S (by simp [S]) h]
  exact Finset.sum_congr rfl fun k _ ↦ by
    dsimp [S]
    push_cast
    ring
/-- At $(p, q) = (2, 2)$, `indefiniteUnitaryChamber 2 2` coincides with `unitaryTwoTwoChamber`. -/
theorem indefiniteUnitaryChamber_two_two : indefiniteUnitaryChamber 2 2 = unitaryTwoTwoChamber := by
  refine SplitRootChamber.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) rfl
  · fin_cases j
    · norm_num [indefiniteUnitaryChamber, unitaryTwoTwoChamber]
    · norm_num [indefiniteUnitaryChamber, unitaryTwoTwoChamber]
  · fin_cases j
    · norm_num [indefiniteUnitaryChamber, unitaryTwoTwoChamber]
    · norm_num [indefiniteUnitaryChamber, unitaryTwoTwoChamber]
/-- At $(p, q) = (3, 2)$, `indefiniteUnitaryChamber 3 2` coincides with `unitaryThreeTwoChamber`. -/
theorem indefiniteUnitaryChamber_three_two :
    indefiniteUnitaryChamber 3 2 = unitaryThreeTwoChamber := by
  refine SplitRootChamber.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) rfl
  · fin_cases j
    · norm_num [indefiniteUnitaryChamber, unitaryThreeTwoChamber]
    · norm_num [indefiniteUnitaryChamber, unitaryThreeTwoChamber]
  · fin_cases j
    · norm_num [indefiniteUnitaryChamber, unitaryThreeTwoChamber]
    · norm_num [indefiniteUnitaryChamber, unitaryThreeTwoChamber]

/-! ### 2. Iwasawa Coordinates, Acute Weyl Cone, and Finite Siegel-Domain Covering -/

/-- Unbundled Iwasawa coordinate triple `(unipotent, torusRoot, compactPart)` consisting of $n \in
N$, simple-root torus coordinates $\alpha(a) \in \mathbb{R}$, and $k \in K$. -/
structure IwasawaTriple (N Δ K : Type*) where
  /-- Unipotent radical coordinate $n \in N$. -/
  unipotent : N
  /-- Multiplicative simple-root torus coordinates $\alpha(a)$ for $\alpha \in \Delta$. -/
  torusRoot : Δ → ℝ
  /-- Compact coordinate $k \in K$. -/
  compactPart : K
/-- Extensionality for `IwasawaTriple`. -/
@[scoped ext] theorem IwasawaTriple.ext {N Δ K : Type*} {x₁ x₂ : IwasawaTriple N Δ K}
    (hu : x₁.unipotent = x₂.unipotent) (ht : x₁.torusRoot = x₂.torusRoot)
    (hk : x₁.compactPart = x₂.compactPart) : x₁ = x₂ := by
  cases x₁
  cases x₂
  congr
/-- Closed rank-`2` ground Iwasawa triple for split $U(2, 2)$ at the origin and unit torus. -/
def unitaryTwoTwoOriginTriple : IwasawaTriple (ℝ × ℝ) (Fin 2) (Matrix (Fin 4) (Fin 4) ℝ) where
  unipotent := (0, 0)
  torusRoot := ![1, 1]
  compactPart := 1
/-- Closed rank-`2` ground Iwasawa triple for quasi-split $U(3, 2)$ at $(1/4, -1/4)$ and
$(2, 3)$. -/
noncomputable def unitaryThreeTwoApexTriple : IwasawaTriple
    (ℝ × ℝ) (Fin 2) (Matrix (Fin 5) (Fin 5) ℝ) where
  unipotent := (1 / 4, -1 / 4)
  torusRoot := ![2, 3]
  compactPart := 1
/-- Unipotent coordinate of `unitaryTwoTwoOriginTriple`. -/
@[scoped simp] theorem unitaryTwoTwoOriginTriple_unipotent :
    unitaryTwoTwoOriginTriple.unipotent = (0, 0) := rfl
/-- Compact coordinate of `unitaryThreeTwoApexTriple`. -/
@[scoped simp] theorem unitaryThreeTwoApexTriple_compactPart :
    unitaryThreeTwoApexTriple.compactPart = 1 := rfl
/-- Unbundled Siegel-domain specification on `G` storing a split-root chamber `chamber`, unipotent
bounding radius `unipotentRadius`, and Iwasawa synthesis map `iwasawaMap`. -/
structure AdelicSiegelDomain (G N Δ K : Type*) where
  /-- Split-root chamber specifying modular exponents, height exponents, and cone threshold $t$. -/
  chamber : SplitRootChamber Δ
  /-- Bounding radius $R_\omega$ for the compact unipotent slice $\|n\| \le R_\omega$. -/
  unipotentRadius : ℝ
  /-- Iwasawa coordinate synthesis $(n, a, k) \mapsto n a k \in G$. -/
  iwasawaMap : IwasawaTriple N Δ K → G
/-- Closed rank-`2` Siegel domain for split $U(2, 2)$ in $4 \times 4$ real matrices. -/
noncomputable def unitaryTwoTwoSiegelDomain : AdelicSiegelDomain
    (Matrix (Fin 4) (Fin 4) ℝ) (ℝ × ℝ) (Fin 2) (Matrix (Fin 4) (Fin 4) ℝ) where
  chamber := unitaryTwoTwoChamber
  unipotentRadius := 1 / 2
  iwasawaMap x :=
    let a1 := Real.sqrt (|x.torusRoot 1|)
    let a0 := x.torusRoot 0 * a1
    let nMat := Matrix.of fun (i j : Fin 4) ↦
      if i = j then 1 else if i = 0 ∧ j = 1 then x.unipotent.1
      else if i = 1 ∧ j = 2 then x.unipotent.2 else 0
    nMat * Matrix.diagonal ![a0, a1, a1⁻¹, a0⁻¹] * x.compactPart
/-- Closed rank-`2` Siegel domain for quasi-split $U(3, 2)$ in $5 \times 5$ real matrices. -/
noncomputable def unitaryThreeTwoSiegelDomain : AdelicSiegelDomain
    (Matrix (Fin 5) (Fin 5) ℝ) (ℝ × ℝ) (Fin 2) (Matrix (Fin 5) (Fin 5) ℝ) where
  chamber := unitaryThreeTwoChamber
  unipotentRadius := 1 / 2
  iwasawaMap x :=
    let a1 := x.torusRoot 1
    let a0 := x.torusRoot 0 * a1
    let nMat := Matrix.of fun (i j : Fin 5) ↦
      if i = j then 1 else if i = 0 ∧ j = 1 then x.unipotent.1
      else if i = 1 ∧ j = 2 then x.unipotent.2 else 0
    nMat * Matrix.diagonal ![a0, a1, 1, a1⁻¹, a0⁻¹] * x.compactPart
/-- Chamber of `unitaryTwoTwoSiegelDomain`. -/
@[scoped simp] theorem unitaryTwoTwoSiegelDomain_chamber :
    unitaryTwoTwoSiegelDomain.chamber = unitaryTwoTwoChamber := rfl
/-- Chamber of `unitaryThreeTwoSiegelDomain`. -/
@[scoped simp] theorem unitaryThreeTwoSiegelDomain_chamber :
    unitaryThreeTwoSiegelDomain.chamber = unitaryThreeTwoChamber := rfl
/-- Membership in the multiplicative acute Weyl cone $A_t = \{a : \forall \alpha,\, \alpha(a) \ge
t\}$. -/
def InAcuteWeylCone {Δ : Type*} (t : ℝ) (a : Δ → ℝ) : Prop := ∀ α : Δ, t ≤ a α
/-- Set of multiplicative simple-root torus coordinates in the acute Weyl cone $A_t$. -/
def AcuteWeylCone (Δ : Type*) (t : ℝ) : Set (Δ → ℝ) := {a | InAcuteWeylCone t a}
/-- Logarithmic acute Weyl cone $\mathfrak{a}_t^+ = \prod_{\alpha \in \Delta} [\log t, \infty)$. -/
noncomputable def LogAcuteWeylCone (Δ : Type*) (t : ℝ) : Set (Δ → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ici (Real.log t)
/-- Membership in `AcuteWeylCone`. -/
@[scoped simp] theorem mem_acuteWeylCone_iff {Δ : Type*} {t : ℝ} {a : Δ → ℝ} :
    a ∈ AcuteWeylCone Δ t ↔ ∀ α : Δ, t ≤ a α := Iff.rfl
/-- Membership in `LogAcuteWeylCone`. -/
@[scoped simp] theorem mem_logAcuteWeylCone_iff {Δ : Type*} {t : ℝ} {u : Δ → ℝ} :
    u ∈ LogAcuteWeylCone Δ t ↔ ∀ α : Δ, Real.log t ≤ u α :=
  ⟨fun h α ↦ h α (Set.mem_univ α), fun h α _ ↦ h α⟩
/-- Every simple-root coordinate in an acute Weyl cone with $t > 0$ is strictly positive. -/
theorem torusRoot_pos_of_inAcuteWeylCone {Δ : Type*} {t : ℝ} (ht : 0 < t) {a : Δ → ℝ}
    (ha : InAcuteWeylCone t a) (α : Δ) : 0 < a α := lt_of_lt_of_le ht (ha α)
/-- Lowering the Weyl-cone threshold $t' \le t$ enlarges `InAcuteWeylCone`. -/
theorem inAcuteWeylCone_mono {Δ : Type*} {t' t : ℝ} (htt' : t' ≤ t) {a : Δ → ℝ}
    (ha : InAcuteWeylCone t a) : InAcuteWeylCone t' a := fun α ↦ le_trans htt' (ha α)
/-- Lowering the threshold $t' \le t$ enlarges `AcuteWeylCone`. -/
theorem acuteWeylCone_subset_of_le (Δ : Type*) {t' t : ℝ} (htt' : t' ≤ t) :
    AcuteWeylCone Δ t ⊆ AcuteWeylCone Δ t' := fun _ ha ↦ inAcuteWeylCone_mono htt' ha
/-- Lowering a positive threshold $0 < t' \le t$ enlarges `LogAcuteWeylCone`. -/
theorem logAcuteWeylCone_subset_of_le (Δ : Type*) {t' t : ℝ} (ht' : 0 < t') (htt' : t' ≤ t) :
    LogAcuteWeylCone Δ t ⊆ LogAcuteWeylCone Δ t' := fun _ hu ↦
  mem_logAcuteWeylCone_iff.mpr fun α ↦
    le_trans (Real.log_le_log ht' htt') (mem_logAcuteWeylCone_iff.mp hu α)
/-- Coordinatewise `Real.exp` identifies `LogAcuteWeylCone Δ t` with `AcuteWeylCone Δ t`. -/
theorem exp_mem_acuteWeylCone_iff_mem_logAcuteWeylCone {Δ : Type*} {t : ℝ} (ht : 0 < t)
    (u : Δ → ℝ) :
    (fun α ↦ Real.exp (u α)) ∈ AcuteWeylCone Δ t ↔ u ∈ LogAcuteWeylCone Δ t := by
  rw [mem_acuteWeylCone_iff, mem_logAcuteWeylCone_iff]
  refine ⟨fun h α ↦ ?_, fun h α ↦ (Real.exp_log ht).symm.trans_le (Real.exp_le_exp.mpr (h α))⟩
  rw [← Real.log_exp (u α)]
  exact Real.log_le_log ht (h α)
/-- Membership of an Iwasawa triple `(n, a, k)` in the Siegel coordinate region of `(D, ωK)`. -/
def InSiegelTriple {G N Δ K : Type*} [Norm N] (D : AdelicSiegelDomain G N Δ K) (ωK : Set K)
    (x : IwasawaTriple N Δ K) : Prop :=
  ‖x.unipotent‖ ≤ D.unipotentRadius ∧
    InAcuteWeylCone D.chamber.coneThreshold x.torusRoot ∧ x.compactPart ∈ ωK
/-- The Siegel set $\mathfrak{S}_{t, \omega} \subseteq G$ as the image under `iwasawaMap`. -/
def siegelSet {G N Δ K : Type*} [Norm N] (D : AdelicSiegelDomain G N Δ K) (ωK : Set K) : Set G :=
  D.iwasawaMap '' {x | InSiegelTriple D ωK x}
/-- Finite cuspidal Siegel-domain union $\bigcup_{\gamma \in \Gamma} \bigcup_{c \in \mathcal{C}}
\gamma c \mathfrak{S}_{t, \omega} \subseteq G$. -/
def cuspidalSiegelCover {G N Δ K : Type*} [Group G] [Norm N] (Γ : Subgroup G) (cusps : Finset G)
    (D : AdelicSiegelDomain G N Δ K) (ωK : Set K) : Set G :=
  {g : G | ∃ γ ∈ Γ, ∃ c ∈ cusps, ∃ s ∈ siegelSet D ωK, g = γ * c * s}
/-- Replaces the Weyl-cone threshold of `D` with `t'`. -/
def AdelicSiegelDomain.withConeThreshold {G N Δ K : Type*} (D : AdelicSiegelDomain G N Δ K)
    (t' : ℝ) : AdelicSiegelDomain G N Δ K where
  chamber := { D.chamber with coneThreshold := t' }
  unipotentRadius := D.unipotentRadius
  iwasawaMap := D.iwasawaMap
/-- Replaces the unipotent bounding radius of `D` with `R'`. -/
def AdelicSiegelDomain.withUnipotentRadius {G N Δ K : Type*} (D : AdelicSiegelDomain G N Δ K)
    (R' : ℝ) : AdelicSiegelDomain G N Δ K where
  chamber := D.chamber
  unipotentRadius := R'
  iwasawaMap := D.iwasawaMap
private lemma half_sqrt_three_le_one : Real.sqrt 3 / 2 ≤ 1 := by
  have h3 : Real.sqrt 3 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith
/-- Witness that `unitaryTwoTwoOriginTriple.torusRoot` lies in `InAcuteWeylCone`. -/
theorem inAcuteWeylCone_unitaryTwoTwoOriginTriple :
    InAcuteWeylCone unitaryTwoTwoChamber.coneThreshold unitaryTwoTwoOriginTriple.torusRoot := by
  intro α
  fin_cases α
  · simpa [unitaryTwoTwoOriginTriple, unitaryTwoTwoChamber] using half_sqrt_three_le_one
  · simpa [unitaryTwoTwoOriginTriple, unitaryTwoTwoChamber] using half_sqrt_three_le_one
/-- Witness that `unitaryTwoTwoOriginTriple` satisfies `InSiegelTriple`. -/
theorem inSiegelTriple_unitaryTwoTwoOriginTriple :
    InSiegelTriple unitaryTwoTwoSiegelDomain Set.univ unitaryTwoTwoOriginTriple :=
  ⟨by simp [unitaryTwoTwoOriginTriple, unitaryTwoTwoSiegelDomain],
    inAcuteWeylCone_unitaryTwoTwoOriginTriple, trivial⟩
/-- Non-vacuity witness: `unitaryTwoTwoOriginTriple` maps into `siegelSet unitaryTwoTwoSiegelDomain
Set.univ`. -/
theorem unitaryTwoTwoOriginTriple_mem_siegelSet :
    unitaryTwoTwoSiegelDomain.iwasawaMap unitaryTwoTwoOriginTriple ∈
      siegelSet unitaryTwoTwoSiegelDomain Set.univ :=
  ⟨unitaryTwoTwoOriginTriple, inSiegelTriple_unitaryTwoTwoOriginTriple, rfl⟩
/-- Non-vacuity witness: `unitaryThreeTwoApexTriple` maps into `siegelSet
unitaryThreeTwoSiegelDomain Set.univ`. -/
theorem unitaryThreeTwoApexTriple_mem_siegelSet :
    unitaryThreeTwoSiegelDomain.iwasawaMap unitaryThreeTwoApexTriple ∈
      siegelSet unitaryThreeTwoSiegelDomain Set.univ := by
  refine ⟨unitaryThreeTwoApexTriple, ⟨?_, fun α ↦ ?_, trivial⟩, rfl⟩
  · simp only [unitaryThreeTwoApexTriple, unitaryThreeTwoSiegelDomain, Prod.norm_mk]
    norm_num
  · have h1 := half_sqrt_three_le_one
    fin_cases α
    · change Real.sqrt 3 / 2 ≤ 2
      linarith
    · change Real.sqrt 3 / 2 ≤ 3
      linarith
/-- Lowering the acute Weyl-cone threshold $t' \le t$ enlarges `siegelSet`. -/
theorem siegelSet_subset_of_threshold_le {G N Δ K : Type*} [Norm N]
    (D : AdelicSiegelDomain G N Δ K) (ωK : Set K) {t' : ℝ}
    (htt' : t' ≤ D.chamber.coneThreshold) :
    siegelSet D ωK ⊆ siegelSet (D.withConeThreshold t') ωK := by
  rintro _ ⟨x, ⟨hunip, hcone, hcomp⟩, rfl⟩
  exact ⟨x, ⟨hunip, inAcuteWeylCone_mono htt' hcone, hcomp⟩, rfl⟩
/-- Enlarging the unipotent radius and compact slice enlarges `siegelSet`. -/
theorem siegelSet_mono_radius_and_compact {G N Δ K : Type*} [Norm N]
    (D : AdelicSiegelDomain G N Δ K) {R' : ℝ} (hR : D.unipotentRadius ≤ R')
    {ωK₁ ωK₂ : Set K} (hω : ωK₁ ⊆ ωK₂) :
    siegelSet D ωK₁ ⊆ siegelSet (D.withUnipotentRadius R') ωK₂ := by
  rintro _ ⟨x, ⟨hunip, hcone, hcomp⟩, rfl⟩
  exact ⟨x, ⟨le_trans hunip hR, hcone, hω hcomp⟩, rfl⟩
/-- Lowering $t' \le t$ and enlarging $R_\omega$, $\omega_K$, and $\mathcal{C}$ preserve full
Siegel covering of $G$. -/
theorem cuspidalSiegelCover_eq_univ_of_enlarge {G N Δ K : Type*} [Group G] [Norm N]
    {Γ : Subgroup G} {cusps₁ cusps₂ : Finset G} (hc : cusps₁ ⊆ cusps₂)
    {D : AdelicSiegelDomain G N Δ K} {t' R' : ℝ}
    (htt' : t' ≤ D.chamber.coneThreshold) (hR : D.unipotentRadius ≤ R')
    {ωK₁ ωK₂ : Set K} (hω : ωK₁ ⊆ ωK₂)
    (hcov : cuspidalSiegelCover Γ cusps₁ D ωK₁ = Set.univ) :
    cuspidalSiegelCover Γ cusps₂ ((D.withConeThreshold t').withUnipotentRadius R') ωK₂ =
      Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
  rcases (hcov ▸ Set.mem_univ g : g ∈ cuspidalSiegelCover Γ cusps₁ D ωK₁) with
    ⟨γ, hγ, c, hc₁, s, hs, rfl⟩
  exact ⟨γ, hγ, c, hc hc₁, s,
    siegelSet_mono_radius_and_compact (D.withConeThreshold t') hR hω
      (siegelSet_subset_of_threshold_le D ωK₁ htt' hs), rfl⟩
/-- Left $\Gamma$-invariance of `cuspidalSiegelCover`. -/
theorem mul_mem_cuspidalSiegelCover {G N Δ K : Type*} [Group G] [Norm N]
    {Γ : Subgroup G} {cusps : Finset G} {D : AdelicSiegelDomain G N Δ K} {ωK : Set K}
    {γ₀ g : G} (hγ₀ : γ₀ ∈ Γ) (hg : g ∈ cuspidalSiegelCover Γ cusps D ωK) :
    γ₀ * g ∈ cuspidalSiegelCover Γ cusps D ωK := by
  rcases hg with ⟨γ, hγ, c, hc, s, hs, rfl⟩
  exact ⟨γ₀ * γ, Γ.mul_mem hγ₀ hγ, c, hc, s, hs, by simp [mul_assoc]⟩
/-- Existence of a global cuspidal height minimizer from discrete sublevel finiteness on
$\Gamma \times \mathcal{C}$. -/
theorem exists_cuspidal_height_minimizer {G : Type*} [Group G] (Γ : Subgroup G)
    (cusps : Finset G) (hcusps : cusps.Nonempty) (ht : G → ℝ)
    (hfin : ∀ (g : G) (B : ℝ),
      {p : ↥Γ × ↥cusps | ht ((p.2 : G)⁻¹ * (p.1 : G)⁻¹ * g) ≤ B}.Finite)
    (g : G) :
    ∃ γ₀ ∈ Γ, ∃ c₀ ∈ cusps, ∀ γ ∈ Γ, ∀ c ∈ cusps,
      ht (c₀⁻¹ * γ₀⁻¹ * g) ≤ ht (c⁻¹ * γ⁻¹ * g) := by
  classical
  rcases hcusps with ⟨c_init, hc_init⟩
  let B₀ : ℝ := ht (c_init⁻¹ * (1 : G)⁻¹ * g)
  have hSfin := hfin g B₀
  let p_init : ↥Γ × ↥cusps := (⟨1, Γ.one_mem⟩, ⟨c_init, hc_init⟩)
  have hp_mem : p_init ∈ hSfin.toFinset :=
    hSfin.mem_toFinset.mpr (le_rfl : ht (c_init⁻¹ * (1 : G)⁻¹ * g) ≤ B₀)
  let evalHt : ↥Γ × ↥cusps → ℝ := fun p ↦ ht ((p.2 : G)⁻¹ * (p.1 : G)⁻¹ * g)
  obtain ⟨p_min, _, hp_min_le⟩ :=
    Finset.exists_min_image hSfin.toFinset evalHt ⟨p_init, hp_mem⟩
  refine ⟨(p_min.1 : G), p_min.1.2, (p_min.2 : G), p_min.2.2, fun γ hγ c hc ↦ ?_⟩
  by_cases hqB : ht (c⁻¹ * γ⁻¹ * g) ≤ B₀
  · exact hp_min_le (⟨γ, hγ⟩, ⟨c, hc⟩) (hSfin.mem_toFinset.mpr hqB)
  · linarith [hp_min_le p_init hp_mem]
/-- **Borel-Harish-Chandra / Hermite-Minkowski Siegel-Domain Reduction Theorem** (Harish-Chandra,
LNM **62**, Ch. I, §2, Lemmas 2--3): finite discrete height sublevels, height-nonincreasing
unipotent reduction, and strict Weyl/cusp height descent whenever $\alpha(a) < t$ imply
$G = \bigcup_{\gamma \in \Gamma} \bigcup_{c \in \mathcal{C}} \gamma c \mathfrak{S}_{t, \omega}$. -/
theorem harishChandra_siegel_reduction {G N Δ K : Type*} [Group G] [Norm N]
    (Γ : Subgroup G) (cusps : Finset G) (hcusps : cusps.Nonempty)
    (D : AdelicSiegelDomain G N Δ K) (ωK : Set K) (ht : G → ℝ)
    (hfin : ∀ (g : G) (B : ℝ),
      {p : ↥Γ × ↥cusps | ht ((p.2 : G)⁻¹ * (p.1 : G)⁻¹ * g) ≤ B}.Finite)
    (hunip : ∀ c ∈ cusps, ∀ h : G, ∃ γ_u ∈ Γ, ∃ x : IwasawaTriple N Δ K,
      c * h = γ_u * c * D.iwasawaMap x ∧ ‖x.unipotent‖ ≤ D.unipotentRadius ∧
        x.compactPart ∈ ωK ∧ ht (D.iwasawaMap x) ≤ ht h)
    (hweyl : ∀ c ∈ cusps, ∀ x : IwasawaTriple N Δ K,
      ‖x.unipotent‖ ≤ D.unipotentRadius → x.compactPart ∈ ωK →
      (∃ α : Δ, x.torusRoot α < D.chamber.coneThreshold) →
      ∃ γ_w ∈ Γ, ∃ c' ∈ cusps,
        ht (c'⁻¹ * γ_w⁻¹ * c * D.iwasawaMap x) < ht (D.iwasawaMap x)) :
    cuspidalSiegelCover Γ cusps D ωK = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
  obtain ⟨γ₀, hγ₀, c₀, hc₀, hmin⟩ := exists_cuspidal_height_minimizer Γ cusps hcusps ht hfin g
  obtain ⟨γ_u, hγ_u, x, hx_eq, hx_unip, hx_comp, _⟩ := hunip c₀ hc₀ (c₀⁻¹ * γ₀⁻¹ * g)
  have hg_eq : g = (γ₀ * γ_u) * c₀ * D.iwasawaMap x := by
    have h1 : c₀ * (c₀⁻¹ * γ₀⁻¹ * g) = γ₀⁻¹ * g := by group
    rw [h1] at hx_eq
    calc
      g = γ₀ * (γ₀⁻¹ * g) := by group
      _ = γ₀ * (γ_u * c₀ * D.iwasawaMap x) := by rw [hx_eq]
      _ = (γ₀ * γ_u) * c₀ * D.iwasawaMap x := by group
  have hcone : InAcuteWeylCone D.chamber.coneThreshold x.torusRoot := fun α ↦ by
    by_contra hnot
    obtain ⟨γ_w, hγ_w, c', hc', hdrop⟩ := hweyl c₀ hc₀ x hx_unip hx_comp ⟨α, lt_of_not_ge hnot⟩
    have hge := hmin (γ₀ * γ_u * γ_w) (Γ.mul_mem (Γ.mul_mem hγ₀ hγ_u) hγ_w) c' hc'
    have hrewrite : c'⁻¹ * (γ₀ * γ_u * γ_w)⁻¹ * g = c'⁻¹ * γ_w⁻¹ * c₀ * D.iwasawaMap x := by
      rw [hg_eq]
      group
    rw [hrewrite] at hge
    linarith
  exact ⟨γ₀ * γ_u, Γ.mul_mem hγ₀ hγ_u, c₀, hc₀, D.iwasawaMap x,
    ⟨x, ⟨hx_unip, hcone, hx_comp⟩, rfl⟩, hg_eq⟩
/-- Concrete simple-root $\mathrm{SL}_2$ Weyl inversion height jump at $t = \sqrt{3}/2$: for
$|u| \le 1/2$ and $0 < y < \sqrt{3}/2$, $u^2 + y^2 < 1$ and $y < y / (u^2 + y^2)$. -/
theorem weyl_inversion_im_gt_self {u y : ℝ} (hu : |u| ≤ 1 / 2) (hy_pos : 0 < y)
    (hy_lt : y < Real.sqrt 3 / 2) :
    u ^ 2 + y ^ 2 < 1 ∧ y < y / (u ^ 2 + y ^ 2) := by
  have h1 : |u| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [sq_abs] at h1
  have h2 : y ^ 2 < (Real.sqrt 3 / 2) ^ 2 :=
    pow_lt_pow_left₀ hy_lt (le_of_lt hy_pos) two_ne_zero
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h2
  have hsum_lt : u ^ 2 + y ^ 2 < 1 := by linarith
  have hsum_pos : 0 < u ^ 2 + y ^ 2 := by positivity
  exact ⟨hsum_lt, (lt_div_iff₀ hsum_pos).mpr (by nlinarith)⟩
/-- Optimality of the Hermite-Minkowski threshold $\sqrt{3}/2$: for $y \ge 0$, every $|u| \le 1/2$
satisfies $u^2 + y^2 \le 1$ if and only if $y \le \sqrt{3}/2$. -/
theorem forall_abs_le_half_sq_add_sq_le_one_iff {y : ℝ} (hy : 0 ≤ y) :
    (∀ u : ℝ, |u| ≤ 1 / 2 → u ^ 2 + y ^ 2 ≤ 1) ↔ y ≤ Real.sqrt 3 / 2 := by
  have hsq3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  refine ⟨fun h ↦ ?_, fun h u hu ↦ ?_⟩
  · have hhalf := h (1 / 2) (by norm_num)
    have hy2 : y ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by linarith
    have hsqrt_nonneg : 0 ≤ Real.sqrt 3 / 2 := le_of_lt half_sqrt_three_pos
    nlinarith [sq_nonneg (y - Real.sqrt 3 / 2)]
  · have h1 : |u| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
    rw [sq_abs] at h1
    have hy2 : y ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := pow_le_pow_left₀ hy h 2
    linarith
/-- Integer bottom-row norm-square bound: $a d - b c = 1$ in $\mathbb{Z}$ implies $1 \le c^2 + d^2$
in $\mathbb{R}$. -/
theorem one_le_sq_add_sq_of_det_eq_one {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    1 ≤ (c : ℝ) ^ 2 + (d : ℝ) ^ 2 := by
  have hint : (1 : ℤ) ≤ c ^ 2 + d ^ 2 := by
    by_cases hc : c = 0
    · have hd : d ≠ 0 := by
        intro hd0
        rw [hc, hd0] at hdet
        omega
      have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
      have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
      omega
    · have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
      have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
      omega
  exact_mod_cast hint
/-- Every $\mathrm{SL}_2(\mathbb{Z})$-translate of $i \in \mathbb{H}$ satisfies
$\mathrm{Im}(\gamma \cdot i) = \frac{1}{c^2 + d^2} \le 1$. -/
theorem sl2z_orbit_im_I_le_one (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (g • UpperHalfPlane.I).im ≤ 1 := by
  rw [ModularGroup.im_smul_eq_div_normSq, UpperHalfPlane.I_im, ModularGroup.denom_apply,
    UpperHalfPlane.coe_I]
  have hdet_mat : Matrix.det g.1 = 1 := g.2
  rw [Matrix.det_fin_two] at hdet_mat
  have hden_ge := one_le_sq_add_sq_of_det_eq_one hdet_mat
  have hnormSq : Complex.normSq ((g.1 1 0 : ℂ) * Complex.I + (g.1 1 1 : ℂ)) =
      (g.1 1 0 : ℝ) ^ 2 + (g.1 1 1 : ℝ) ^ 2 := by
    rw [Complex.normSq_apply]
    simp [pow_two]
    ring
  change 1 / Complex.normSq ((g.1 1 0 : ℂ) * Complex.I + (g.1 1 1 : ℂ)) ≤ 1
  rw [hnormSq]
  exact div_le_one_of_le₀ hden_ge (by positivity)
/-- **Sharpness Counterexample 1 (Siegel Cone Breakdown for $t > 1$ on
$\mathrm{SL}_2(\mathbb{Z}) \backslash \mathbb{H}$)**: for every $t > 1$, $\{z \in \mathbb{H} :
\mathrm{Im}(z) \ge t\}$ is disjoint from the $\mathrm{SL}_2(\mathbb{Z})$-orbit of $i$. -/
theorem sl2z_siegel_cone_disjoint_orbit_I {t : ℝ} (ht : 1 < t) :
    Disjoint (MulAction.orbit (Matrix.SpecialLinearGroup (Fin 2) ℤ) UpperHalfPlane.I)
      {z : UpperHalfPlane | t ≤ z.im} := by
  rw [Set.disjoint_left]
  rintro z ⟨g, rfl⟩ hz
  change t ≤ (g • UpperHalfPlane.I).im at hz
  linarith [sl2z_orbit_im_I_le_one g]

/-! ### 3. Modular Jacobian and Polynomial Haar-Measure Bounds on Siegel Sets -/

/-- Multiplicative Iwasawa modular character $\delta_{P_0}(a) = \prod_{\alpha \in \Delta}
\alpha(a)^{m_\alpha}$. -/
noncomputable def modularCharacter {Δ : Type*} [Fintype Δ] (C : SplitRootChamber Δ)
    (a : Δ → ℝ) : ℝ := ∏ α : Δ, (a α) ^ (C.modularExponent α)
/-- Multiplicative dominant torus character $\prod_{\alpha \in \Delta} \alpha(a)^{d_\alpha}$. -/
noncomputable def dominantTorusWeight {Δ : Type*} [Fintype Δ] (C : SplitRootChamber Δ)
    (a : Δ → ℝ) : ℝ := ∏ α : Δ, (a α) ^ (C.heightExponent α)
/-- Product formula for `dominantTorusWeight`. -/
@[scoped simp] theorem dominantTorusWeight_apply {Δ : Type*} [Fintype Δ] (C : SplitRootChamber Δ)
    (a : Δ → ℝ) : dominantTorusWeight C a = ∏ α : Δ, (a α) ^ (C.heightExponent α) := rfl
/-- Logarithmic Iwasawa Haar Jacobian $\delta_{P_0}(\exp u)^{-1} = \prod_{\alpha \in \Delta}
\exp(-m_\alpha u_\alpha)$. -/
noncomputable def logModularJacobian {Δ : Type*} [Fintype Δ] (C : SplitRootChamber Δ)
    (u : Δ → ℝ) : ℝ := ∏ α : Δ, Real.exp (-C.modularExponent α * u α)
/-- Logarithmic polynomial torus weight $\prod_{\alpha \in \Delta} \exp(\nu_\alpha u_\alpha)$. -/
noncomputable def logPolynomialWeight {Δ : Type*} [Fintype Δ] (ν : Δ → ℝ) (u : Δ → ℝ) : ℝ :=
  ∏ α : Δ, Real.exp (ν α * u α)
/-- Combined polynomial-weighted Iwasawa Haar integrand in logarithmic torus coordinates. -/
noncomputable def logWeightedHaarDensity {Δ : Type*} [Fintype Δ] (C : SplitRootChamber Δ)
    (ν : Δ → ℝ) (u : Δ → ℝ) : ℝ := logPolynomialWeight ν u * logModularJacobian C u
/-- At $\nu = 0$, `logPolynomialWeight` evaluates to `1`. -/
@[scoped simp] theorem logPolynomialWeight_zero {Δ : Type*} [Fintype Δ] (u : Δ → ℝ) :
    logPolynomialWeight (0 : Δ → ℝ) u = 1 := by simp [logPolynomialWeight]
/-- At $\nu = 0$, `logWeightedHaarDensity` reduces to `logModularJacobian`. -/
@[scoped simp] theorem logWeightedHaarDensity_zero {Δ : Type*} [Fintype Δ]
    (C : SplitRootChamber Δ) (u : Δ → ℝ) :
    logWeightedHaarDensity C 0 u = logModularJacobian C u := by simp [logWeightedHaarDensity]
/-- Product-of-exponentials factorization of `logWeightedHaarDensity`. -/
theorem logWeightedHaarDensity_eq_prod_exp {Δ : Type*} [Fintype Δ] (C : SplitRootChamber Δ)
    (ν : Δ → ℝ) (u : Δ → ℝ) :
    logWeightedHaarDensity C ν u =
      ∏ α : Δ, Real.exp ((ν α - C.modularExponent α) * u α) := by
  unfold logWeightedHaarDensity logPolynomialWeight logModularJacobian
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  rw [← Real.exp_add]
  ring_nf
/-- For $a_\alpha = \exp(u_\alpha)$, `logModularJacobian C u` equals `(modularCharacter C a)⁻¹`. -/
theorem logModularJacobian_eq_inv_modularCharacter_exp {Δ : Type*} [Fintype Δ]
    (C : SplitRootChamber Δ) (u : Δ → ℝ) :
    logModularJacobian C u = (modularCharacter C fun α ↦ Real.exp (u α))⁻¹ := by
  unfold logModularJacobian modularCharacter
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos (u α)), Real.log_exp, ← Real.exp_neg]
  ring_nf
/-- Positivity of `dominantTorusWeight` on any acute Weyl cone with $t > 0$. -/
theorem dominantTorusWeight_pos {Δ : Type*} [Fintype Δ] (C : SplitRootChamber Δ) {t : ℝ}
    (ht : 0 < t) {a : Δ → ℝ} (ha : InAcuteWeylCone t a) :
    0 < dominantTorusWeight C a :=
  Finset.prod_pos fun α _ ↦ Real.rpow_pos_of_pos (torusRoot_pos_of_inAcuteWeylCone ht ha α) _
/-- One-dimensional improper exponential integrability on $[\log t, \infty)$ when $\nu_0 < m_0$. -/
theorem integrableOn_exp_sub_Ici {t ν₀ m₀ : ℝ} (hlt : ν₀ < m₀) :
    IntegrableOn (fun x : ℝ ↦ Real.exp ((ν₀ - m₀) * x)) (Set.Ici (Real.log t)) volume :=
  (integrableOn_exp_mul_Ioi (sub_neg.mpr hlt) (Real.log t)).congr_set_ae Ioi_ae_eq_Ici.symm
/-- One-dimensional improper exponential integral evaluation on $[\log t, \infty)$ for $t > 0$ and
$\nu_0 < m_0$: $\int_{\log t}^\infty e^{(\nu_0 - m_0) x}\,dx =
\frac{t^{\nu_0 - m_0}}{m_0 - \nu_0}$. -/
theorem integral_exp_sub_Ici {t ν₀ m₀ : ℝ} (ht : 0 < t) (hlt : ν₀ < m₀) :
    (∫ x : ℝ in Set.Ici (Real.log t), Real.exp ((ν₀ - m₀) * x)) =
      t ^ (ν₀ - m₀) / (m₀ - ν₀) := by
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (sub_neg.mpr hlt) (Real.log t)]
  have hexp : Real.exp ((ν₀ - m₀) * Real.log t) = t ^ (ν₀ - m₀) := by
    rw [Real.rpow_def_of_pos ht, mul_comm]
  rw [hexp]
  have hne : m₀ - ν₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
  have hne' : ν₀ - m₀ ≠ 0 := sub_ne_zero.mpr (ne_of_lt hlt)
  field_simp [hne, hne']
  ring
/-- **Harish-Chandra Polynomial-Weight Siegel-Set Integrability** (Harish-Chandra, LNM **62**,
Ch. I, §2, Lemma 4): `logWeightedHaarDensity C ν` is integrable over $\mathfrak{a}_t^+$ whenever
$\nu_\alpha < m_\alpha$ for every $\alpha \in \Delta$. -/
theorem integrableOn_logWeightedHaarDensity {Δ : Type*} [Fintype Δ] (C : SplitRootChamber Δ)
    (ν : Δ → ℝ) (hν : ∀ α : Δ, ν α < C.modularExponent α) :
    IntegrableOn (logWeightedHaarDensity C ν) (LogAcuteWeylCone Δ C.coneThreshold) volume := by
  unfold IntegrableOn LogAcuteWeylCone
  have hvol : (volume : Measure (Δ → ℝ)) = Measure.pi fun _ : Δ ↦ (volume : Measure ℝ) := rfl
  rw [hvol, Measure.restrict_pi_pi, funext (logWeightedHaarDensity_eq_prod_exp C ν)]
  exact MeasureTheory.Integrable.fintype_prod fun α ↦ integrableOn_exp_sub_Ici (hν α)
/-- **Harish-Chandra Exact Closed-Form Siegel-Cone Integral** (Harish-Chandra, LNM **62**, Ch. I,
§2, Lemma 4): for $t > 0$ and $\nu_\alpha < m_\alpha$,
$\int_{\mathfrak{a}_t^+} (\prod_\alpha e^{\nu_\alpha u_\alpha}) \delta_{P_0}(e^u)^{-1}\,du =
\prod_{\alpha \in \Delta} \frac{t^{\nu_\alpha - m_\alpha}}{m_\alpha - \nu_\alpha}$. -/
theorem integral_logWeightedHaarDensity_eq_prod {Δ : Type*} [Fintype Δ] (C : SplitRootChamber Δ)
    (ht : 0 < C.coneThreshold) (ν : Δ → ℝ) (hν : ∀ α : Δ, ν α < C.modularExponent α) :
    (∫ u in LogAcuteWeylCone Δ C.coneThreshold, logWeightedHaarDensity C ν u) =
      ∏ α : Δ, C.coneThreshold ^ (ν α - C.modularExponent α) / (C.modularExponent α - ν α) := by
  unfold LogAcuteWeylCone
  have hvol : (volume : Measure (Δ → ℝ)) = Measure.pi fun _ : Δ ↦ (volume : Measure ℝ) := rfl
  rw [hvol, Measure.restrict_pi_pi, funext (logWeightedHaarDensity_eq_prod_exp C ν),
    MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (α : Δ) (x : ℝ) ↦ Real.exp ((ν α - C.modularExponent α) * x))]
  exact Finset.prod_congr rfl fun α _ ↦ integral_exp_sub_Ici ht (hν α)
/-- Finite Iwasawa Haar volume of the logarithmic Siegel torus cone at $\nu = 0$ for any admissible
split-root chamber `C`. -/
theorem integral_logModularJacobian_eq_prod {Δ : Type*} [Fintype Δ] {C : SplitRootChamber Δ}
    (hC : IsAdmissibleChamber C) :
    IntegrableOn (logModularJacobian C) (LogAcuteWeylCone Δ C.coneThreshold) volume ∧
      (∫ u in LogAcuteWeylCone Δ C.coneThreshold, logModularJacobian C u) =
        (∏ α : Δ, C.coneThreshold ^ (-C.modularExponent α) / C.modularExponent α) ∧
      0 < ∫ u in LogAcuteWeylCone Δ C.coneThreshold, logModularJacobian C u := by
  have h0 : ∀ α : Δ, (0 : Δ → ℝ) α < C.modularExponent α := fun α ↦ hC.modularExponent_pos α
  have hfun : logWeightedHaarDensity C 0 = logModularJacobian C :=
    funext (logWeightedHaarDensity_zero C)
  have heval : (∫ u in LogAcuteWeylCone Δ C.coneThreshold, logModularJacobian C u) =
      ∏ α : Δ, C.coneThreshold ^ (-C.modularExponent α) / C.modularExponent α := by
    have hw := integral_logWeightedHaarDensity_eq_prod C hC.coneThreshold_pos 0 h0
    rw [hfun] at hw
    simpa only [Pi.zero_apply, zero_sub, sub_zero] using hw
  refine ⟨hfun ▸ integrableOn_logWeightedHaarDensity C 0 h0, heval, ?_⟩
  rw [heval]
  exact Finset.prod_pos fun α _ ↦
    div_pos (Real.rpow_pos_of_pos hC.coneThreshold_pos _) (hC.modularExponent_pos α)
/-- Full Fubini product integral over a finite-measure $(N \cap \omega) \times K$ slice `(Ω, μΩ)`
and $\mathfrak{a}_t^+$. -/
theorem integral_siegelSlice_prod_cone {Ω Δ : Type*} [MeasurableSpace Ω] [Fintype Δ]
    (μΩ : Measure Ω) [IsFiniteMeasure μΩ] {SΩ : Set Ω} (C : SplitRootChamber Δ)
    (ht : 0 < C.coneThreshold) (ν : Δ → ℝ) (hν : ∀ α : Δ, ν α < C.modularExponent α) :
    (∫ p : Ω × (Δ → ℝ) in SΩ ×ˢ LogAcuteWeylCone Δ C.coneThreshold,
        logWeightedHaarDensity C ν p.2 ∂(μΩ.prod volume)) =
      (μΩ.real SΩ) *
        ∏ α : Δ, C.coneThreshold ^ (ν α - C.modularExponent α) / (C.modularExponent α - ν α) := by
  rw [← Measure.prod_restrict]
  have hprod := integral_prod_mul (μ := μΩ.restrict SΩ)
    (ν := (volume : Measure (Δ → ℝ)).restrict (LogAcuteWeylCone Δ C.coneThreshold))
    (fun _ : Ω ↦ (1 : ℝ)) (logWeightedHaarDensity C ν)
  simp only [one_mul] at hprod
  have hconst : (∫ _ : Ω, (1 : ℝ) ∂(μΩ.restrict SΩ)) = μΩ.real SΩ := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real_def, Measure.restrict_apply_univ,
      ← Measure.real_def]
  rw [hprod, hconst, integral_logWeightedHaarDensity_eq_prod C ht ν hν]
/-- Explicit Siegel torus Haar integral for split $U(2, 2)$: $\frac{(\sqrt{3}/2)^{-10}}{24}$. -/
theorem integral_logModularJacobian_unitaryTwoTwoChamber :
    (∫ u in LogAcuteWeylCone (Fin 2) unitaryTwoTwoChamber.coneThreshold,
        logModularJacobian unitaryTwoTwoChamber u) =
      (Real.sqrt 3 / 2) ^ (-10 : ℝ) / 24 := by
  rw [(integral_logModularJacobian_eq_prod isAdmissibleChamber_unitaryTwoTwoChamber).2.1,
    Fin.prod_univ_two, unitaryTwoTwoChamber_coneThreshold,
    unitaryTwoTwoChamber_modularExponent_zero, unitaryTwoTwoChamber_modularExponent_one]
  have hrpow : (Real.sqrt 3 / 2) ^ (-6 : ℝ) * (Real.sqrt 3 / 2) ^ (-4 : ℝ) =
      (Real.sqrt 3 / 2) ^ (-10 : ℝ) := by
    rw [← Real.rpow_add half_sqrt_three_pos]
    norm_num
  linarith [hrpow]
/-- Explicit Siegel torus Haar integral for quasi-split $U(3, 2)$:
$\frac{(\sqrt{3}/2)^{-20}}{96}$. -/
theorem integral_logModularJacobian_unitaryThreeTwoChamber :
    (∫ u in LogAcuteWeylCone (Fin 2) unitaryThreeTwoChamber.coneThreshold,
        logModularJacobian unitaryThreeTwoChamber u) =
      (Real.sqrt 3 / 2) ^ (-20 : ℝ) / 96 := by
  rw [(integral_logModularJacobian_eq_prod isAdmissibleChamber_unitaryThreeTwoChamber).2.1,
    Fin.prod_univ_two, unitaryThreeTwoChamber_coneThreshold,
    unitaryThreeTwoChamber_modularExponent_zero, unitaryThreeTwoChamber_modularExponent_one]
  have hrpow : (Real.sqrt 3 / 2) ^ (-8 : ℝ) * (Real.sqrt 3 / 2) ^ (-12 : ℝ) =
      (Real.sqrt 3 / 2) ^ (-20 : ℝ) := by
    rw [← Real.rpow_add half_sqrt_three_pos]
    norm_num
  linarith [hrpow]
/-- Truncated cone integral lower bound at $\nu_0 \ge m_0$: for $t > 0$ and $R \ge \log t$,
$t^{\nu_0 - m_0} (R - \log t) \le \int_{\log t}^R \exp((\nu_0 - m_0) u)\,du$. -/
theorem truncated_cone_integral_ge_rpow_mul {t ν₀ m₀ R : ℝ} (ht : 0 < t) (hge : m₀ ≤ ν₀)
    (hR : Real.log t ≤ R) :
    t ^ (ν₀ - m₀) * (R - Real.log t) ≤
      ∫ u in (Real.log t)..R, Real.exp ((ν₀ - m₀) * u) := by
  have hmono : ∀ u ∈ Set.Icc (Real.log t) R,
      t ^ (ν₀ - m₀) ≤ Real.exp ((ν₀ - m₀) * u) := fun u hu ↦ by
    rw [Real.rpow_def_of_pos ht, mul_comm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.1 (sub_nonneg.mpr hge))
  have hint_exp : IntervalIntegrable (fun u : ℝ ↦ Real.exp ((ν₀ - m₀) * u)) volume
      (Real.log t) R := (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hle := intervalIntegral.integral_mono_on hR intervalIntegrable_const hint_exp hmono
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle
  exact hle
/-- **Sharpness Counterexample 2a (Linear Divergence Without Modular Character / Critical Exponent
$\nu_0 \ge m_0$)**: when $\nu_0 = m_0$ (e.g. omitting $\delta_{P_0}^{-1}$ at $\nu_0 = m_0 = 0$) or
when $t \ge 1$ and $\nu_0 \ge m_0$, $\int_{\log t}^R \exp((\nu_0 - m_0) u)\,du \ge R - \log t$. -/
theorem truncated_cone_integral_ge_sub_log {t ν₀ m₀ R : ℝ} (ht : 0 < t)
    (hcrit : ν₀ = m₀ ∨ (1 ≤ t ∧ m₀ ≤ ν₀)) (hR : Real.log t ≤ R) :
    R - Real.log t ≤ ∫ u in (Real.log t)..R, Real.exp ((ν₀ - m₀) * u) := by
  have hge : m₀ ≤ ν₀ := hcrit.elim (fun h ↦ h.ge) And.right
  have hone_le : 1 ≤ t ^ (ν₀ - m₀) := by
    rcases hcrit with rfl | ⟨ht1, hle⟩
    · simp
    · exact Real.one_le_rpow ht1 (sub_nonneg.mpr hle)
  calc
    R - Real.log t = 1 * (R - Real.log t) := (one_mul _).symm
    _ ≤ t ^ (ν₀ - m₀) * (R - Real.log t) :=
      mul_le_mul_of_nonneg_right hone_le (sub_nonneg.mpr hR)
    _ ≤ ∫ u in (Real.log t)..R, Real.exp ((ν₀ - m₀) * u) :=
      truncated_cone_integral_ge_rpow_mul ht hge hR
/-- Unbounded divergence as $R \to +\infty$ of truncated Siegel-cone integrals when $\nu_0 \ge
m_0$. -/
theorem tendsto_truncated_cone_integral_atTop {t ν₀ m₀ : ℝ} (ht : 0 < t) (hge : m₀ ≤ ν₀) :
    Tendsto (fun R : ℝ ↦ ∫ u in (Real.log t)..R, Real.exp ((ν₀ - m₀) * u)) atTop atTop := by
  have hlin : Tendsto (fun R : ℝ ↦ t ^ (ν₀ - m₀) * (R - Real.log t)) atTop atTop :=
    Tendsto.const_mul_atTop (Real.rpow_pos_of_pos ht _)
      (tendsto_id.atTop_add tendsto_const_nhds)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (Real.log t)] with R hR
  exact truncated_cone_integral_ge_rpow_mul ht hge hR
/-- **Sharpness Counterexample 2b (General-Rank Non-Integrability at $\nu_{\alpha_0} \ge
m_{\alpha_0}$)**: if even one simple root satisfies $m_{\alpha_0} \le \nu_{\alpha_0}$, then
`logWeightedHaarDensity C ν` is not integrable on `LogAcuteWeylCone Δ C.coneThreshold`. -/
theorem not_integrableOn_logWeightedHaarDensity_of_le {Δ : Type*} [Fintype Δ]
    (C : SplitRootChamber Δ) (ν : Δ → ℝ) {α₀ : Δ}
    (hge : C.modularExponent α₀ ≤ ν α₀) :
    ¬ IntegrableOn (logWeightedHaarDensity C ν) (LogAcuteWeylCone Δ C.coneThreshold) volume := by
  classical
  intro hint
  let L : ℝ := Real.log C.coneThreshold
  let cFactor : Δ → ℝ := fun α ↦
    if α = α₀ then Real.exp ((ν α₀ - C.modularExponent α₀) * L)
    else Real.exp (min ((ν α - C.modularExponent α) * L) ((ν α - C.modularExponent α) * (L + 1)))
  let K₀ : ℝ := ∏ α : Δ, cFactor α
  have hK₀_pos : 0 < K₀ := Finset.prod_pos fun α _ ↦ by
    dsimp [cFactor]
    split_ifs
    · exact Real.exp_pos _
    · exact Real.exp_pos _
  let M : ℝ := ∫ u in LogAcuteWeylCone Δ C.coneThreshold, logWeightedHaarDensity C ν u
  let R : ℝ := L + max 1 ((max 0 M + 1) / K₀)
  have hLR : L ≤ R := by linarith [le_max_left (1 : ℝ) ((max 0 M + 1) / K₀)]
  let B : Set (Δ → ℝ) :=
    Set.univ.pi fun α : Δ ↦ if α = α₀ then Set.Icc L R else Set.Icc L (L + 1)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun α ↦ by
    split_ifs
    · exact measurableSet_Icc
    · exact measurableSet_Icc
  have hB_sub : B ⊆ LogAcuteWeylCone Δ C.coneThreshold := fun u hu ↦
    mem_logAcuteWeylCone_iff.mpr fun α ↦ by
      have huα : u α ∈ if α = α₀ then Set.Icc L R else Set.Icc L (L + 1) := hu α (Set.mem_univ α)
      split_ifs at huα
      · exact huα.1
      · exact huα.1
  have hvolB : volume B = ENNReal.ofReal (R - L) := by
    have hpi : (volume : Measure (Δ → ℝ)) = Measure.pi fun _ : Δ ↦ (volume : Measure ℝ) := rfl
    rw [hpi, Measure.pi_pi]
    have hfactors : ∀ α : Δ,
        volume (if α = α₀ then Set.Icc L R else Set.Icc L (L + 1)) =
          if α = α₀ then ENNReal.ofReal (R - L) else 1 := fun α ↦ by
      split_ifs
      · exact Real.volume_Icc
      · rw [Real.volume_Icc]
        ring_nf
        exact ENNReal.ofReal_one
    simp_rw [hfactors]
    simp
  have hdens_ge : ∀ u ∈ B, K₀ ≤ logWeightedHaarDensity C ν u := fun u hu ↦ by
    rw [logWeightedHaarDensity_eq_prod_exp]
    refine Finset.prod_le_prod₀ (fun α _ ↦ ?_) (fun α _ ↦ ?_)
    · dsimp [cFactor]
      split_ifs
      · positivity
      · positivity
    · have huα : u α ∈ if α = α₀ then Set.Icc L R else Set.Icc L (L + 1) := hu α (Set.mem_univ α)
      dsimp only [cFactor]
      split_ifs at huα ⊢ with hα
      · subst hα
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huα.1 (sub_nonneg.mpr hge))
      · refine Real.exp_le_exp.mpr ?_
        rcases le_total 0 (ν α - C.modularExponent α) with hpos | hneg
        · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left huα.1 hpos)
        · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left huα.2 hneg)
  have hB_fin : volume B < ⊤ := hvolB ▸ ENNReal.ofReal_lt_top
  have hlow1 := setIntegral_mono_on (integrableOn_const (hs := hB_fin.ne))
    (hint.mono_set hB_sub) hB_meas hdens_ge
  rw [setIntegral_const, Measure.real, hvolB, ENNReal.toReal_ofReal (sub_nonneg.mpr hLR),
    smul_eq_mul] at hlow1
  have hup : (∫ u in B, logWeightedHaarDensity C ν u) ≤ M := by
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall hB_sub)
    refine Eventually.of_forall fun u ↦ ?_
    rw [Pi.zero_apply, logWeightedHaarDensity_eq_prod_exp]
    exact Finset.prod_nonneg fun α _ ↦ le_of_lt (Real.exp_pos _)
  have hRL_ge : (max 0 M + 1) / K₀ ≤ R - L := by
    dsimp [R]
    linarith [le_max_right (1 : ℝ) ((max 0 M + 1) / K₀)]
  have hprod_ge : max 0 M + 1 ≤ (R - L) * K₀ := by
    have hm := mul_le_mul_of_nonneg_right hRL_ge (le_of_lt hK₀_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hK₀_pos)] at hm
  linarith [le_max_right 0 M]
/-- Necessary and sufficient root-exponent condition for Siegel-cone integrability over arbitrary
`[Fintype Δ]`: `IntegrableOn` holds iff $\forall \alpha \in \Delta,\, \nu_\alpha < m_\alpha$. -/
theorem integrableOn_logWeightedHaarDensity_iff {Δ : Type*} [Fintype Δ] (C : SplitRootChamber Δ)
    (ν : Δ → ℝ) :
    IntegrableOn (logWeightedHaarDensity C ν) (LogAcuteWeylCone Δ C.coneThreshold) volume ↔
      ∀ α : Δ, ν α < C.modularExponent α := by
  refine ⟨fun hint α ↦ ?_, integrableOn_logWeightedHaarDensity C ν⟩
  by_contra hnot
  exact not_integrableOn_logWeightedHaarDensity_of_le C ν (le_of_not_gt hnot) hint

/-! ### 4. Submultiplicative Group Height and Uniform Moderate Growth Equivalence -/

/-- Canonical Borel-Jacquet group height $\|g\|_\rho = \max(\|\rho(g)\|, \|\rho(g^{-1})\|)$ induced
by $\rho : G \to^* A^\times$ into a normed ring $A$. -/
noncomputable def cartanEmbeddingHeight {G A : Type*} [Group G] [NormedRing A]
    (ρ : G →* Aˣ) (g : G) : ℝ :=
  max ‖((ρ g : Aˣ) : A)‖ ‖((ρ g⁻¹ : Aˣ) : A)‖
/-- Axiomatic characterization of a submultiplicative, inversion-symmetric group height $\ge 1$. -/
def IsSubmultiplicativeHeight {G : Type*} [Group G] (ht : G → ℝ) : Prop :=
  (∀ g : G, 1 ≤ ht g) ∧ (∀ g : G, ht g⁻¹ = ht g) ∧ ∀ g₁ g₂ : G, ht (g₁ * g₂) ≤ ht g₁ * ht g₂
/-- At `1 : G`, `cartanEmbeddingHeight` equals `1`. -/
@[scoped simp] theorem cartanEmbeddingHeight_one {G A : Type*} [Group G] [NormedRing A]
    [NormOneClass A] (ρ : G →* Aˣ) : cartanEmbeddingHeight ρ 1 = 1 := by
  simp [cartanEmbeddingHeight]
/-- Inversion symmetry $\|g^{-1}\|_\rho = \|g\|_\rho$ of `cartanEmbeddingHeight`. -/
@[scoped simp] theorem cartanEmbeddingHeight_inv {G A : Type*} [Group G] [NormedRing A]
    (ρ : G →* Aˣ) (g : G) : cartanEmbeddingHeight ρ g⁻¹ = cartanEmbeddingHeight ρ g := by
  simp [cartanEmbeddingHeight, max_comm]
/-- Lower bound $1 \le \|g\|_\rho$ for `cartanEmbeddingHeight`. -/
theorem one_le_cartanEmbeddingHeight {G A : Type*} [Group G] [NormedRing A] [NormOneClass A]
    (ρ : G →* Aˣ) (g : G) : 1 ≤ cartanEmbeddingHeight ρ g := by
  let M := cartanEmbeddingHeight ρ g
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  have hmul_one : ((ρ g : Aˣ) : A) * ((ρ g⁻¹ : Aˣ) : A) = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have hprod : (1 : ℝ) ≤ M * M := by
    calc
      (1 : ℝ) = ‖((ρ g : Aˣ) : A) * ((ρ g⁻¹ : Aˣ) : A)‖ :=
        norm_one.symm.trans (congrArg norm hmul_one.symm)
      _ ≤ ‖((ρ g : Aˣ) : A)‖ * ‖((ρ g⁻¹ : Aˣ) : A)‖ := norm_mul_le _ _
      _ ≤ M * M := mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) hM_nonneg
  nlinarith
/-- Submultiplicativity $\|g_1 g_2\|_\rho \le \|g_1\|_\rho \|g_2\|_\rho$ of
`cartanEmbeddingHeight`. -/
theorem cartanEmbeddingHeight_mul_le {G A : Type*} [Group G] [NormedRing A]
    (ρ : G →* Aˣ) (g₁ g₂ : G) :
    cartanEmbeddingHeight ρ (g₁ * g₂) ≤
      cartanEmbeddingHeight ρ g₁ * cartanEmbeddingHeight ρ g₂ := by
  unfold cartanEmbeddingHeight
  refine max_le ?_ ?_
  · have hm : ((ρ (g₁ * g₂) : Aˣ) : A) = ((ρ g₁ : Aˣ) : A) * ((ρ g₂ : Aˣ) : A) := by
      rw [map_mul, Units.val_mul]
    exact (hm ▸ norm_mul_le _ _).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
      (norm_nonneg _) (le_trans (norm_nonneg _) (le_max_left _ _)))
  · have hm : ((ρ (g₁ * g₂)⁻¹ : Aˣ) : A) = ((ρ g₂⁻¹ : Aˣ) : A) * ((ρ g₁⁻¹ : Aˣ) : A) := by
      rw [mul_inv_rev, map_mul, Units.val_mul]
    exact ((hm ▸ norm_mul_le _ _).trans_eq (mul_comm _ _)).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _)
        (le_trans (norm_nonneg _) (le_max_left _ _)))
/-- Every `cartanEmbeddingHeight` into a `NormOneClass` normed ring is submultiplicative. -/
theorem isSubmultiplicativeHeight_cartanEmbeddingHeight {G A : Type*} [Group G] [NormedRing A]
    [NormOneClass A] (ρ : G →* Aˣ) : IsSubmultiplicativeHeight (cartanEmbeddingHeight ρ) :=
  ⟨one_le_cartanEmbeddingHeight ρ, cartanEmbeddingHeight_inv ρ, cartanEmbeddingHeight_mul_le ρ⟩
/-- Positivity of any submultiplicative height. -/
theorem IsSubmultiplicativeHeight.pos {G : Type*} [Group G] {ht : G → ℝ}
    (hht : IsSubmultiplicativeHeight ht) (g : G) : 0 < ht g :=
  lt_of_lt_of_le zero_lt_one (hht.1 g)
/-- Two-sided sandwich bound for $\mathrm{ht}(n a k)$ under left and right translation. -/
theorem IsSubmultiplicativeHeight.mul_three_bounds {G : Type*} [Group G] {ht : G → ℝ}
    (hht : IsSubmultiplicativeHeight ht) (n a k : G) :
    ht a / (ht n * ht k) ≤ ht (n * a * k) ∧ ht (n * a * k) ≤ ht n * ht a * ht k := by
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (mul_pos (hht.pos n) (hht.pos k))]
    have ha_eq : a = n⁻¹ * (n * a * k) * k⁻¹ := by group
    calc
      ht a = ht (n⁻¹ * (n * a * k) * k⁻¹) := congrArg ht ha_eq
      _ ≤ (ht n⁻¹ * ht (n * a * k)) * ht k⁻¹ :=
        (hht.2.2 _ _).trans (mul_le_mul_of_nonneg_right (hht.2.2 _ _) (le_of_lt (hht.pos k⁻¹)))
      _ = ht (n * a * k) * (ht n * ht k) := by
        rw [hht.2.1 n, hht.2.1 k]
        ring
  · calc
      ht (n * a * k) ≤ (ht n * ht a) * ht k :=
        (hht.2.2 _ _).trans (mul_le_mul_of_nonneg_right (hht.2.2 _ _) (le_of_lt (hht.pos k)))
      _ = ht n * ht a * ht k := by ring
/-- Dominant-weight comparison on the acute Weyl cone: every torus character with $w_\alpha \le
d_\alpha$ is bounded by a threshold multiple of `dominantTorusWeight C a`. -/
theorem torusCharacter_le_mul_dominantTorusWeight {Δ : Type*} [Fintype Δ] (C : SplitRootChamber Δ)
    {t : ℝ} (ht : 0 < t) {a : Δ → ℝ} (ha : InAcuteWeylCone t a) {w : Δ → ℝ}
    (hw : ∀ α : Δ, w α ≤ C.heightExponent α) :
    (∏ α : Δ, (a α) ^ (w α)) ≤
      (∏ α : Δ, max 1 (t ^ (w α - C.heightExponent α))) * dominantTorusWeight C a := by
  unfold dominantTorusWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun α _ ↦ ?_) (fun α _ ↦ ?_)
  · exact Real.rpow_nonneg (le_of_lt (torusRoot_pos_of_inAcuteWeylCone ht ha α)) _
  · have ha_pos : 0 < a α := torusRoot_pos_of_inAcuteWeylCone ht ha α
    have hsplit : (a α) ^ (w α) =
        (a α) ^ (w α - C.heightExponent α) * (a α) ^ (C.heightExponent α) := by
      rw [← Real.rpow_add ha_pos]
      ring_nf
    rw [hsplit]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt ha_pos) _)
    have hexp_nonpos : w α - C.heightExponent α ≤ 0 := sub_nonpos.mpr (hw α)
    rcases le_or_gt 1 (a α) with ha1 | ha1
    · exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos ha1 hexp_nonpos) (le_max_left _ _)
    · exact le_trans (Real.rpow_le_rpow_of_nonpos ht (ha α) hexp_nonpos) (le_max_right _ _)
/-- **Two-Sided Siegel-Domain Height Commensurability** (Harish-Chandra, LNM **62**, Ch. I, §2,
Lemma 5): on any Siegel domain, $\mathrm{ht}(n a k)$ is two-sidedly commensurable with
`dominantTorusWeight D.chamber x.torusRoot`. -/
theorem siegel_iwasawa_height_commensurable {G N Δ K : Type*} [Group G] [Norm N] [Fintype Δ]
    (D : AdelicSiegelDomain G N Δ K) (ωK : Set K) {ht : G → ℝ}
    (hht : IsSubmultiplicativeHeight ht) (ιN : N → G) (ιA : (Δ → ℝ) → G) (ιK : K → G)
    (hiwasawa : ∀ x : IwasawaTriple N Δ K,
      D.iwasawaMap x = ιN x.unipotent * ιA x.torusRoot * ιK x.compactPart)
    {B_N B_K c_A C_A : ℝ}
    (hBN : ∀ n : N, ‖n‖ ≤ D.unipotentRadius → ht (ιN n) ≤ B_N)
    (hBK : ∀ k ∈ ωK, ht (ιK k) ≤ B_K)
    (hA : ∀ a : Δ → ℝ, InAcuteWeylCone D.chamber.coneThreshold a →
      c_A * dominantTorusWeight D.chamber a ≤ ht (ιA a) ∧
        ht (ιA a) ≤ C_A * dominantTorusWeight D.chamber a)
    {x : IwasawaTriple N Δ K} (hx : InSiegelTriple D ωK x) :
    (c_A / (B_N * B_K)) * dominantTorusWeight D.chamber x.torusRoot ≤ ht (D.iwasawaMap x) ∧
      ht (D.iwasawaMap x) ≤ (B_N * B_K * C_A) * dominantTorusWeight D.chamber x.torusRoot := by
  rcases hx with ⟨hunip, hcone, hcomp⟩
  have hN_le := hBN x.unipotent hunip
  have hK_le := hBK x.compactPart hcomp
  have hBN_pos : 0 < B_N := lt_of_lt_of_le (hht.pos _) hN_le
  have hBK_pos : 0 < B_K := lt_of_lt_of_le (hht.pos _) hK_le
  have h3 := hht.mul_three_bounds (ιN x.unipotent) (ιA x.torusRoot) (ιK x.compactPart)
  have hA_bds := hA x.torusRoot hcone
  rw [hiwasawa x]
  refine ⟨?_, ?_⟩
  · have hden_le := mul_le_mul hN_le hK_le (le_of_lt (hht.pos _)) (le_of_lt hBN_pos)
    calc
      (c_A / (B_N * B_K)) * dominantTorusWeight D.chamber x.torusRoot
        = (c_A * dominantTorusWeight D.chamber x.torusRoot) / (B_N * B_K) := by ring
      _ ≤ ht (ιA x.torusRoot) / (B_N * B_K) :=
        div_le_div_of_nonneg_right hA_bds.1 (le_of_lt (mul_pos hBN_pos hBK_pos))
      _ ≤ ht (ιA x.torusRoot) / (ht (ιN x.unipotent) * ht (ιK x.compactPart)) :=
        div_le_div_of_nonneg_left (le_of_lt (hht.pos _))
          (mul_pos (hht.pos _) (hht.pos _)) hden_le
      _ ≤ ht (ιN x.unipotent * ιA x.torusRoot * ιK x.compactPart) := h3.1
  · have h12 := mul_le_mul hN_le hA_bds.2 (le_of_lt (hht.pos _)) (le_of_lt hBN_pos)
    have h12_nonneg := le_trans (mul_nonneg (le_of_lt (hht.pos _)) (le_of_lt (hht.pos _))) h12
    calc
      ht (ιN x.unipotent * ιA x.torusRoot * ιK x.compactPart)
        ≤ B_N * (C_A * dominantTorusWeight D.chamber x.torusRoot) * B_K :=
          h3.2.trans (mul_le_mul h12 hK_le (le_of_lt (hht.pos _)) h12_nonneg)
      _ = (B_N * B_K * C_A) * dominantTorusWeight D.chamber x.torusRoot := by ring
/-- Plücker discrete-lattice height retraction (Borel-Jacquet, §1.4, and Harish-Chandra, LNM
**62**, §2, Lemma 5): `dominantTorusWeight ≤ (C_K / δ₀) * ht g ^ κ₀` whenever $g = \gamma c s$ and
$\|\gamma c \cdot v_0\| \ge \delta_0 > 0$. -/
theorem dominantTorusWeight_le_rpow_height_of_lattice_gap {G N Δ K V : Type*}
    [Group G] [Norm N] [Fintype Δ] [SeminormedAddCommGroup V] [MulAction G V]
    (D : AdelicSiegelDomain G N Δ K) (ωK : Set K) {ht : G → ℝ}
    (hht : IsSubmultiplicativeHeight ht) (v₀ : V) {δ₀ κ₀ C_K : ℝ} (hδ₀ : 0 < δ₀)
    (hact : ∀ (h : G) (v : V), ‖h • v‖ ≤ (ht h) ^ κ₀ * ‖v‖)
    {Γ : Subgroup G} {cusps : Finset G}
    (hgap : ∀ γ ∈ Γ, ∀ c ∈ cusps, δ₀ ≤ ‖(γ * c) • v₀‖)
    (hs_inv : ∀ x : IwasawaTriple N Δ K, InSiegelTriple D ωK x →
      ‖(D.iwasawaMap x)⁻¹ • v₀‖ ≤ C_K * (dominantTorusWeight D.chamber x.torusRoot)⁻¹)
    (ht_pos : 0 < D.chamber.coneThreshold)
    {g γ c : G} (hγ : γ ∈ Γ) (hc : c ∈ cusps) {x : IwasawaTriple N Δ K}
    (hx : InSiegelTriple D ωK x) (hg : g = γ * c * D.iwasawaMap x) :
    dominantTorusWeight D.chamber x.torusRoot ≤ (C_K / δ₀) * (ht g) ^ κ₀ := by
  have hw_pos : 0 < dominantTorusWeight D.chamber x.torusRoot :=
    dominantTorusWeight_pos D.chamber ht_pos hx.2.1
  have hrel : (γ * c) • v₀ = g • ((D.iwasawaMap x)⁻¹ • v₀) := by
    rw [hg, smul_smul]
    congr 1
    group
  have hchain : δ₀ ≤ (ht g) ^ κ₀ * (C_K * (dominantTorusWeight D.chamber x.torusRoot)⁻¹) :=
    (hgap γ hγ c hc).trans ((congrArg norm hrel).le.trans ((hact g _).trans
      (mul_le_mul_of_nonneg_left (hs_inv x hx) (Real.rpow_nonneg (le_of_lt (hht.pos g)) _))))
  have hm := mul_le_mul_of_nonneg_right hchain (le_of_lt hw_pos)
  have hrhs : (ht g) ^ κ₀ * (C_K * (dominantTorusWeight D.chamber x.torusRoot)⁻¹) *
      dominantTorusWeight D.chamber x.torusRoot = C_K * (ht g) ^ κ₀ := by
    field_simp [ne_of_gt hw_pos]
  rw [hrhs] at hm
  rw [div_mul_eq_mul_div, le_div_iff₀' hδ₀]
  exact hm
/-- Global moderate growth of $\varphi : G \to \mathbb{C}$ at a fixed exponent $M$. -/
def ModerateGrowthAtExponent {G : Type*} (ht : G → ℝ) (M : ℝ) (φ : G → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G, ‖φ g‖ ≤ C * (ht g) ^ M
/-- Global moderate growth of $\varphi : G \to \mathbb{C}$ (for some exponent $M \ge 0$). -/
def HasModerateGrowth {G : Type*} (ht : G → ℝ) (φ : G → ℂ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ModerateGrowthAtExponent ht M φ
/-- Polynomial dominant-torus growth of $\varphi$ at exponent $N$ across cuspidal Siegel sets. -/
def CuspidalSiegelTorusGrowthAt {G N_u Δ K : Type*} [Mul G] [Norm N_u] [Fintype Δ]
    (cusps : Finset G) (D : AdelicSiegelDomain G N_u Δ K) (ωK : Set K) (N_exp : ℝ)
    (φ : G → ℂ) : Prop :=
  ∃ C' : ℝ, 0 ≤ C' ∧ ∀ c ∈ cusps, ∀ x : IwasawaTriple N_u Δ K, InSiegelTriple D ωK x →
    ‖φ (c * D.iwasawaMap x)‖ ≤ C' * (dominantTorusWeight D.chamber x.torusRoot) ^ N_exp
/-- Polynomial dominant-torus growth on a finite cuspidal Siegel family. -/
def HasCuspidalSiegelTorusGrowth {G N_u Δ K : Type*} [Mul G] [Norm N_u] [Fintype Δ]
    (cusps : Finset G) (D : AdelicSiegelDomain G N_u Δ K) (ωK : Set K) (φ : G → ℂ) : Prop :=
  ∃ N_exp : ℝ, 0 ≤ N_exp ∧ CuspidalSiegelTorusGrowthAt cusps D ωK N_exp φ
/-- Left $\Gamma$-invariance of $\varphi : G \to \mathbb{C}$. -/
def IsGammaLeftInvariant {G : Type*} [Group G] (Γ : Subgroup G) (φ : G → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ g : G, φ (γ * g) = φ g
/-- Every constant function $g \mapsto c$ satisfies `IsGammaLeftInvariant Γ`. -/
theorem isGammaLeftInvariant_const {G : Type*} [Group G] (Γ : Subgroup G) (c : ℂ) :
    IsGammaLeftInvariant Γ (fun _ ↦ c) := fun _ _ _ ↦ rfl
/-- The zero function has moderate growth at every exponent $M$. -/
theorem moderateGrowthAtExponent_zero {G : Type*} (ht : G → ℝ) (M : ℝ) :
    ModerateGrowthAtExponent ht M 0 := ⟨0, le_rfl, fun _ ↦ by simp⟩
/-- Monotonicity of `ModerateGrowthAtExponent` in $M_1 \le M_2$ when $\mathrm{ht} \ge 1$. -/
theorem moderateGrowthAtExponent_mono {G : Type*} {ht : G → ℝ} (h1 : ∀ g : G, 1 ≤ ht g)
    {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) {φ : G → ℂ} (hφ : ModerateGrowthAtExponent ht M₁ φ) :
    ModerateGrowthAtExponent ht M₂ φ := by
  rcases hφ with ⟨C, hC, hbd⟩
  exact ⟨C, hC, fun g ↦ (hbd g).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (h1 g) hM) hC)⟩
/-- Closure of `ModerateGrowthAtExponent` under pointwise addition. -/
theorem moderateGrowthAtExponent_add {G : Type*} {ht : G → ℝ} {M : ℝ} {φ₁ φ₂ : G → ℂ}
    (h₁ : ModerateGrowthAtExponent ht M φ₁) (h₂ : ModerateGrowthAtExponent ht M φ₂) :
    ModerateGrowthAtExponent ht M (φ₁ + φ₂) := by
  rcases h₁ with ⟨C₁, hC₁, hbd₁⟩
  rcases h₂ with ⟨C₂, hC₂, hbd₂⟩
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun g ↦ ?_⟩
  calc
    ‖(φ₁ + φ₂) g‖ ≤ C₁ * (ht g) ^ M + C₂ * (ht g) ^ M :=
      (norm_add_le _ _).trans (add_le_add (hbd₁ g) (hbd₂ g))
    _ = (C₁ + C₂) * (ht g) ^ M := by ring
/-- Closure of `ModerateGrowthAtExponent` under complex scalar multiplication. -/
theorem moderateGrowthAtExponent_smul {G : Type*} {ht : G → ℝ}
    {M : ℝ} (c : ℂ) {φ : G → ℂ} (hφ : ModerateGrowthAtExponent ht M φ) :
    ModerateGrowthAtExponent ht M (c • φ) := by
  rcases hφ with ⟨C, hC, hbd⟩
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun g ↦ ?_⟩
  calc
    ‖(c • φ) g‖ = ‖c‖ * ‖φ g‖ := by simp [Pi.smul_apply]
    _ ≤ ‖c‖ * (C * (ht g) ^ M) := mul_le_mul_of_nonneg_left (hbd g) (norm_nonneg c)
    _ = (‖c‖ * C) * (ht g) ^ M := by ring
/-- Pointwise multiplication adds moderate-growth exponents ($M_1 + M_2$). -/
theorem moderateGrowthAtExponent_mul {G : Type*} {ht : G → ℝ} (hpos : ∀ g : G, 0 < ht g)
    {M₁ M₂ : ℝ} {φ₁ φ₂ : G → ℂ}
    (h₁ : ModerateGrowthAtExponent ht M₁ φ₁) (h₂ : ModerateGrowthAtExponent ht M₂ φ₂) :
    ModerateGrowthAtExponent ht (M₁ + M₂) (φ₁ * φ₂) := by
  rcases h₁ with ⟨C₁, hC₁, hbd₁⟩
  rcases h₂ with ⟨C₂, hC₂, hbd₂⟩
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun g ↦ ?_⟩
  have hrpow1 : 0 ≤ C₁ * (ht g) ^ M₁ := mul_nonneg hC₁ (Real.rpow_nonneg (le_of_lt (hpos g)) _)
  calc
    ‖(φ₁ * φ₂) g‖ = ‖φ₁ g‖ * ‖φ₂ g‖ := by simp [Pi.mul_apply]
    _ ≤ (C₁ * (ht g) ^ M₁) * (C₂ * (ht g) ^ M₂) :=
      mul_le_mul (hbd₁ g) (hbd₂ g) (norm_nonneg _) hrpow1
    _ = (C₁ * C₂) * (ht g) ^ (M₁ + M₂) := by
      rw [Real.rpow_add (hpos g)]
      ring
/-- Algebra closure of `HasModerateGrowth` under addition and pointwise multiplication. -/
theorem hasModerateGrowth_add_and_mul {G : Type*} {ht : G → ℝ} (h1 : ∀ g : G, 1 ≤ ht g)
    {φ₁ φ₂ : G → ℂ} (h₁ : HasModerateGrowth ht φ₁) (h₂ : HasModerateGrowth ht φ₂) :
    HasModerateGrowth ht (φ₁ + φ₂) ∧ HasModerateGrowth ht (φ₁ * φ₂) := by
  rcases h₁ with ⟨M₁, hM₁, hbd₁⟩
  rcases h₂ with ⟨M₂, hM₂, hbd₂⟩
  exact ⟨⟨max M₁ M₂, le_trans hM₁ (le_max_left _ _),
      moderateGrowthAtExponent_add (moderateGrowthAtExponent_mono h1 (le_max_left _ _) hbd₁)
        (moderateGrowthAtExponent_mono h1 (le_max_right _ _) hbd₂)⟩,
    ⟨M₁ + M₂, add_nonneg hM₁ hM₂,
      moderateGrowthAtExponent_mul (fun g ↦ lt_of_lt_of_le zero_lt_one (h1 g)) hbd₁ hbd₂⟩⟩
private lemma moderateGrowthAt_to_cuspidalAt {G N_u Δ K : Type*}
    [Group G] [Norm N_u] [Fintype Δ] {cusps : Finset G}
    {D : AdelicSiegelDomain G N_u Δ K} {ωK : Set K} {ht : G → ℝ}
    (hht : IsSubmultiplicativeHeight ht) (ht_pos : 0 < D.chamber.coneThreshold)
    {C_upper : ℝ} (hCu : 0 < C_upper)
    (hup_siegel : ∀ x : IwasawaTriple N_u Δ K, InSiegelTriple D ωK x →
      ht (D.iwasawaMap x) ≤ C_upper * dominantTorusWeight D.chamber x.torusRoot)
    {M : ℝ} (hM : 0 ≤ M) {ψ : G → ℂ} (hmod : ModerateGrowthAtExponent ht M ψ) :
    CuspidalSiegelTorusGrowthAt cusps D ωK M ψ := by
  rcases hmod with ⟨C, hC, hbd⟩
  let Bc : ℝ := 1 + ∑ c ∈ cusps, ht c
  have hBc_pos : 0 < Bc := by
    have hsum : 0 ≤ ∑ c ∈ cusps, ht c := Finset.sum_nonneg fun c _ ↦ le_of_lt (hht.pos c)
    linarith
  refine ⟨C * (Bc * C_upper) ^ M, mul_nonneg hC (Real.rpow_nonneg (by positivity) _), ?_⟩
  intro c hc x hx
  have hhc_le : ht c ≤ Bc := by
    linarith [Finset.single_le_sum (fun c' _ ↦ le_of_lt (hht.pos c')) hc]
  have hw_pos := dominantTorusWeight_pos D.chamber ht_pos hx.2.1
  have hcs_le : ht (c * D.iwasawaMap x) ≤
      (Bc * C_upper) * dominantTorusWeight D.chamber x.torusRoot := by
    calc
      ht (c * D.iwasawaMap x) ≤ Bc * (C_upper * dominantTorusWeight D.chamber x.torusRoot) :=
        (hht.2.2 _ _).trans (mul_le_mul hhc_le (hup_siegel x hx) (le_of_lt (hht.pos _))
          (le_of_lt hBc_pos))
      _ = (Bc * C_upper) * dominantTorusWeight D.chamber x.torusRoot := by ring
  calc
    ‖ψ (c * D.iwasawaMap x)‖ ≤
        C * ((Bc * C_upper) * dominantTorusWeight D.chamber x.torusRoot) ^ M :=
      (hbd _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_of_lt (hht.pos _)) hcs_le hM) hC)
    _ = (C * (Bc * C_upper) ^ M) * (dominantTorusWeight D.chamber x.torusRoot) ^ M := by
      rw [Real.mul_rpow (le_of_lt (mul_pos hBc_pos hCu)) (le_of_lt hw_pos)]
      ring
private lemma cuspidalAt_to_moderateGrowthAt {G N_u Δ K : Type*}
    [Group G] [Norm N_u] [Fintype Δ] {Γ : Subgroup G} {cusps : Finset G}
    {D : AdelicSiegelDomain G N_u Δ K} {ωK : Set K} {ht : G → ℝ}
    (hht : IsSubmultiplicativeHeight ht) (ht_pos : 0 < D.chamber.coneThreshold)
    (hcov : cuspidalSiegelCover Γ cusps D ωK = Set.univ)
    {K_ret κ₀ : ℝ} (hKr : 0 < K_ret)
    (hretract : ∀ {g γ c : G}, γ ∈ Γ → c ∈ cusps → ∀ x : IwasawaTriple N_u Δ K,
      InSiegelTriple D ωK x → g = γ * c * D.iwasawaMap x →
      dominantTorusWeight D.chamber x.torusRoot ≤ K_ret * (ht g) ^ κ₀)
    {N_exp : ℝ} (hN : 0 ≤ N_exp) {ψ : G → ℂ} (hinv : IsGammaLeftInvariant Γ ψ)
    (hsieg : CuspidalSiegelTorusGrowthAt cusps D ωK N_exp ψ) :
    ModerateGrowthAtExponent ht (κ₀ * N_exp) ψ := by
  rcases hsieg with ⟨C', hC', hbd⟩
  refine ⟨C' * K_ret ^ N_exp, mul_nonneg hC' (Real.rpow_nonneg (le_of_lt hKr) _), fun g ↦ ?_⟩
  rcases (hcov ▸ Set.mem_univ g : g ∈ cuspidalSiegelCover Γ cusps D ωK) with
    ⟨γ, hγ, c, hc, _, ⟨x, hx, rfl⟩, hg_eq⟩
  have hψ_eq : ψ g = ψ (c * D.iwasawaMap x) := by
    rw [hg_eq, mul_assoc, hinv γ hγ (c * D.iwasawaMap x)]
  have hw_pos := dominantTorusWeight_pos D.chamber ht_pos hx.2.1
  rw [hψ_eq]
  calc
    ‖ψ (c * D.iwasawaMap x)‖ ≤ C' * (K_ret * (ht g) ^ κ₀) ^ N_exp :=
      (hbd c hc x hx).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_of_lt hw_pos) (hretract hγ hc x hx hg_eq) hN) hC')
    _ = (C' * K_ret ^ N_exp) * (ht g) ^ (κ₀ * N_exp) := by
      rw [Real.mul_rpow (le_of_lt hKr) (Real.rpow_nonneg (le_of_lt (hht.pos g)) _),
        ← Real.rpow_mul (le_of_lt (hht.pos g))]
      ring
/-- **Equivalence of Global Moderate Growth and Cuspidal Siegel-Set Torus Growth**
(Borel-Jacquet, §1.4, and Harish-Chandra, LNM **62**, §2, Lemma 5) for $\Gamma$-left-invariant
functions on a finite cuspidal Siegel cover. -/
theorem hasModerateGrowth_iff_cuspidalSiegelTorusGrowth {G N_u Δ K : Type*}
    [Group G] [Norm N_u] [Fintype Δ] {Γ : Subgroup G} {cusps : Finset G}
    {D : AdelicSiegelDomain G N_u Δ K} {ωK : Set K} {ht : G → ℝ}
    (hht : IsSubmultiplicativeHeight ht) (ht_pos : 0 < D.chamber.coneThreshold)
    (hcov : cuspidalSiegelCover Γ cusps D ωK = Set.univ)
    {C_upper K_ret κ₀ : ℝ} (hCu : 0 < C_upper) (hKr : 0 < K_ret) (hκ₀ : 0 ≤ κ₀)
    (hup_siegel : ∀ x : IwasawaTriple N_u Δ K, InSiegelTriple D ωK x →
      ht (D.iwasawaMap x) ≤ C_upper * dominantTorusWeight D.chamber x.torusRoot)
    (hretract : ∀ {g γ c : G}, γ ∈ Γ → c ∈ cusps → ∀ x : IwasawaTriple N_u Δ K,
      InSiegelTriple D ωK x → g = γ * c * D.iwasawaMap x →
      dominantTorusWeight D.chamber x.torusRoot ≤ K_ret * (ht g) ^ κ₀)
    {φ : G → ℂ} (hinv : IsGammaLeftInvariant Γ φ) :
    HasModerateGrowth ht φ ↔ HasCuspidalSiegelTorusGrowth cusps D ωK φ :=
  ⟨fun ⟨M, hM, hmod⟩ ↦ ⟨M, hM, moderateGrowthAt_to_cuspidalAt hht ht_pos hCu hup_siegel hM hmod⟩,
   fun ⟨N_exp, hN, hsieg⟩ ↦ ⟨κ₀ * N_exp, mul_nonneg hκ₀ hN,
    cuspidalAt_to_moderateGrowthAt hht ht_pos hcov hKr hretract hN hinv hsieg⟩⟩
/-- **Uniform Moderate Growth at Exponent $M$** over a $\mathbb{C}$-subalgebra $\mathcal{D}
\subseteq \mathrm{End}_{\mathbb{C}}(G \to \mathbb{C})$ of right-invariant differential operators. -/
def UniformModerateGrowthAt {G : Type*} (ht : G → ℝ)
    (𝒟 : Subalgebra ℂ (Module.End ℂ (G → ℂ))) (M : ℝ) (φ : G → ℂ) : Prop :=
  ∀ D ∈ 𝒟, ModerateGrowthAtExponent ht M (D φ)
/-- **Uniform Moderate Growth** (Borel-Jacquet, §1.4): existence of a single exponent $M \ge 0$
uniformly bounding $D \varphi$ for all $D \in \mathcal{D}$. -/
def UniformModerateGrowth {G : Type*} (ht : G → ℝ)
    (𝒟 : Subalgebra ℂ (Module.End ℂ (G → ℂ))) (φ : G → ℂ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ UniformModerateGrowthAt ht 𝒟 M φ
/-- Evaluating at $1 \in \mathcal{D}$ yields `ModerateGrowthAtExponent`. -/
theorem UniformModerateGrowthAt.toModerateGrowthAtExponent {G : Type*} {ht : G → ℝ}
    {𝒟 : Subalgebra ℂ (Module.End ℂ (G → ℂ))} {M : ℝ} {φ : G → ℂ}
    (h : UniformModerateGrowthAt ht 𝒟 M φ) : ModerateGrowthAtExponent ht M φ :=
  h 1 𝒟.one_mem
/-- `UniformModerateGrowth` implies `HasModerateGrowth`. -/
theorem UniformModerateGrowth.toHasModerateGrowth {G : Type*} {ht : G → ℝ}
    {𝒟 : Subalgebra ℂ (Module.End ℂ (G → ℂ))} {φ : G → ℂ}
    (h : UniformModerateGrowth ht 𝒟 φ) : HasModerateGrowth ht φ :=
  let ⟨M, hM, hU⟩ := h
  ⟨M, hM, hU.toModerateGrowthAtExponent⟩
/-- **Stability of Uniform Moderate Growth Under Right-Invariant Differential Operators**: every
$D_0 \in \mathcal{D}$ preserves `UniformModerateGrowthAt` at the *same* exponent $M$ and preserves
`UniformModerateGrowth`. -/
theorem uniformModerateGrowth_apply {G : Type*} {ht : G → ℝ}
    {𝒟 : Subalgebra ℂ (Module.End ℂ (G → ℂ))} {D₀ : Module.End ℂ (G → ℂ)} (hD₀ : D₀ ∈ 𝒟)
    {M : ℝ} {φ : G → ℂ} :
    (UniformModerateGrowthAt ht 𝒟 M φ → UniformModerateGrowthAt ht 𝒟 M (D₀ φ)) ∧
      (UniformModerateGrowth ht 𝒟 φ → UniformModerateGrowth ht 𝒟 (D₀ φ)) := by
  have hAt : ∀ {M' : ℝ}, UniformModerateGrowthAt ht 𝒟 M' φ →
      UniformModerateGrowthAt ht 𝒟 M' (D₀ φ) := fun hU D hD ↦
    hU (D * D₀) (𝒟.mul_mem hD hD₀)
  exact ⟨hAt, fun ⟨M', hM', hU'⟩ ↦ ⟨M', hM', hAt hU'⟩⟩
/-- Submodule of functions on $G$ of uniform moderate growth with respect to `(ht, 𝒟)`. -/
def uniformModerateGrowthSubmodule {G : Type*} {ht : G → ℝ} (h1 : ∀ g : G, 1 ≤ ht g)
    (𝒟 : Subalgebra ℂ (Module.End ℂ (G → ℂ))) : Submodule ℂ (G → ℂ) :=
  ⟨⟨⟨{φ | UniformModerateGrowth ht 𝒟 φ}, by
      rintro φ₁ φ₂ ⟨M₁, hM₁, hU₁⟩ ⟨M₂, hM₂, hU₂⟩
      refine ⟨max M₁ M₂, le_trans hM₁ (le_max_left _ _), fun D hD ↦ ?_⟩
      rw [map_add]
      exact moderateGrowthAtExponent_add
        (moderateGrowthAtExponent_mono h1 (le_max_left M₁ M₂) (hU₁ D hD))
        (moderateGrowthAtExponent_mono h1 (le_max_right M₁ M₂) (hU₂ D hD))⟩,
    ⟨0, le_rfl, fun D _ ↦ by
      rw [map_zero]
      exact moderateGrowthAtExponent_zero ht 0⟩⟩,
   by
    rintro c φ ⟨M, hM, hU⟩
    refine ⟨M, hM, fun D hD ↦ ?_⟩
    rw [map_smul]
    exact moderateGrowthAtExponent_smul c (hU D hD)⟩
/-- Membership in `uniformModerateGrowthSubmodule`. -/
@[scoped simp] theorem mem_uniformModerateGrowthSubmodule_iff {G : Type*} {ht : G → ℝ}
    (h1 : ∀ g : G, 1 ≤ ht g) (𝒟 : Subalgebra ℂ (Module.End ℂ (G → ℂ))) (φ : G → ℂ) :
    φ ∈ uniformModerateGrowthSubmodule h1 𝒟 ↔ UniformModerateGrowth ht 𝒟 φ := Iff.rfl
/-- Leibniz derivation product rule for uniform moderate growth at exponent $M_1 + M_2$. -/
theorem moderateGrowthAtExponent_derivation_mul {G : Type*} {ht : G → ℝ}
    (hpos : ∀ g : G, 0 < ht g) {𝒟 : Subalgebra ℂ (Module.End ℂ (G → ℂ))}
    {D : Module.End ℂ (G → ℂ)} (hD : D ∈ 𝒟)
    (hleib : ∀ f₁ f₂ : G → ℂ, D (f₁ * f₂) = D f₁ * f₂ + f₁ * D f₂)
    {M₁ M₂ : ℝ} {φ₁ φ₂ : G → ℂ}
    (h₁ : UniformModerateGrowthAt ht 𝒟 M₁ φ₁) (h₂ : UniformModerateGrowthAt ht 𝒟 M₂ φ₂) :
    ModerateGrowthAtExponent ht (M₁ + M₂) (D (φ₁ * φ₂)) := by
  rw [hleib]
  exact moderateGrowthAtExponent_add
    (moderateGrowthAtExponent_mul hpos (h₁ D hD) h₂.toModerateGrowthAtExponent)
    (moderateGrowthAtExponent_mul hpos h₁.toModerateGrowthAtExponent (h₂ D hD))
/-- **Equivalence of Global `UniformModerateGrowth` and Uniform Cuspidal Siegel-Set Torus Growth**
for $\Gamma$-left-invariant functions when every $D \in \mathcal{D}$ preserves left
$\Gamma$-invariance. -/
theorem uniformModerateGrowth_iff_uniform_cuspidalSiegelTorusGrowth {G N_u Δ K : Type*}
    [Group G] [Norm N_u] [Fintype Δ] {Γ : Subgroup G} {cusps : Finset G}
    {D_sieg : AdelicSiegelDomain G N_u Δ K} {ωK : Set K} {ht : G → ℝ}
    (hht : IsSubmultiplicativeHeight ht) (ht_pos : 0 < D_sieg.chamber.coneThreshold)
    (hcov : cuspidalSiegelCover Γ cusps D_sieg ωK = Set.univ)
    {C_upper K_ret κ₀ : ℝ} (hCu : 0 < C_upper) (hKr : 0 < K_ret) (hκ₀ : 0 ≤ κ₀)
    (hup_siegel : ∀ x : IwasawaTriple N_u Δ K, InSiegelTriple D_sieg ωK x →
      ht (D_sieg.iwasawaMap x) ≤ C_upper * dominantTorusWeight D_sieg.chamber x.torusRoot)
    (hretract : ∀ {g γ c : G}, γ ∈ Γ → c ∈ cusps → ∀ x : IwasawaTriple N_u Δ K,
      InSiegelTriple D_sieg ωK x → g = γ * c * D_sieg.iwasawaMap x →
      dominantTorusWeight D_sieg.chamber x.torusRoot ≤ K_ret * (ht g) ^ κ₀)
    {𝒟 : Subalgebra ℂ (Module.End ℂ (G → ℂ))}
    (hcomm : ∀ D ∈ 𝒟, ∀ ψ : G → ℂ, IsGammaLeftInvariant Γ ψ → IsGammaLeftInvariant Γ (D ψ))
    {φ : G → ℂ} (hinv : IsGammaLeftInvariant Γ φ) :
    UniformModerateGrowth ht 𝒟 φ ↔
      ∃ N_exp : ℝ, 0 ≤ N_exp ∧
        ∀ D ∈ 𝒟, CuspidalSiegelTorusGrowthAt cusps D_sieg ωK N_exp (D φ) :=
  ⟨fun ⟨M, hM, hU⟩ ↦ ⟨M, hM, fun D hD ↦
    moderateGrowthAt_to_cuspidalAt hht ht_pos hCu hup_siegel hM (hU D hD)⟩,
   fun ⟨N_exp, hN, hS⟩ ↦ ⟨κ₀ * N_exp, mul_nonneg hκ₀ hN, fun D hD ↦
    cuspidalAt_to_moderateGrowthAt hht ht_pos hcov hKr hretract hN (hcomm D hD φ hinv)
      (hS D hD)⟩⟩

end NumberTheory.Automorphic.SiegelSetReduction
