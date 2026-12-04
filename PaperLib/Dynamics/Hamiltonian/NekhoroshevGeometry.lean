/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hamiltonian.ActionAngle
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Geometric trapping for Nekhoroshev exponential stability

This module establishes the finite-dimensional geometry used in the proof of
`Dynamics.nekhoroshev_exponential_stability`:

1. **Integer Gram / Cramer projection bound**: for any linearly independent tuple of integer
   wavevectors $v_1, \dots, v_r \in \mathbb{Z}^\iota$ with $\|v_j\|_1 \le K$, the orthogonal
   projection of a vector onto $M = \mathrm{span}\{v_1, \dots, v_r\}$ is controlled by
   $(|\iota| + 2)!\, K^{2r + 1} \max_j |\langle v_j, \omega \rangle|$.
2. **Continuous-curve steepness escape**: under `Dynamics.IsSteepOn`, any continuous action curve
   starting near a proper nontrivial resonant subspace $M$ with small transverse drift that moves
   distance $2\eta$ along $M$ must first cross a point where $\|\mathrm{proj}_M(\nabla h)\|$ is
   bounded below by $\frac{C}{4}\eta^\alpha$, forcing a strict drop in resonant multiplicity.
3. **Pure-power-law scale ladder and strong induction**: assembling the greedy resonant
   decomposition into `Dynamics.nekhoroshev_geometric_trapping`, which turns an abstract
   transverse-drift oracle on nonresonant zones into forward-time action confinement.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix NNReal Real

namespace Dynamics

/-! ### Part 0: First-crossing helper for continuous real functions -/

/-- If a continuous function $\varphi$ on $[t_0, T]$ starts strictly below $R$ and reaches $\ge R$,
there is a first crossing time $t_1 \in [t_0, T]$ with $\varphi(t_1) = R$ and $\varphi(s) \le R$
for all $s \in [t_0, t_1]$. -/
theorem exists_first_ge_time {φ : ℝ → ℝ} {t₀ T R : ℝ}
    (hcont : ContinuousOn φ (Set.Icc t₀ T)) (h0 : φ t₀ < R)
    (hreach : ∃ s ∈ Set.Icc t₀ T, R ≤ φ s) :
    ∃ t₁ ∈ Set.Icc t₀ T, φ t₁ = R ∧ ∀ s ∈ Set.Icc t₀ t₁, φ s ≤ R := by
  let Aset : Set ℝ := {s ∈ Set.Icc t₀ T | R ≤ φ s}
  have hA_ne : Aset.Nonempty := hreach
  have hA_bdd : BddBelow Aset := ⟨t₀, fun s hs ↦ hs.1.1⟩
  have hA_closed : IsClosed Aset := by
    have heq : Aset = Set.Icc t₀ T ∩ φ ⁻¹' Set.Ici R := by ext s; simp [Aset]
    rw [heq]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let t₁ : ℝ := sInf Aset
  have ht₁_mem : t₁ ∈ Aset := hA_closed.csInf_mem hA_ne hA_bdd
  have ht0_lt : t₀ < t₁ := by
    refine lt_of_le_of_ne ht₁_mem.1.1 ?_
    intro heq
    have hge : R ≤ φ t₀ := heq ▸ ht₁_mem.2
    linarith
  have hlt_left : ∀ s ∈ Set.Ico t₀ t₁, φ s < R := by
    intro s hs
    by_contra hge
    push Not at hge
    have hmem : s ∈ Aset := ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hge⟩
    exact (not_lt.mpr (csInf_le hA_bdd hmem)) hs.2
  have hle_t₁ : φ t₁ ≤ R := by
    have hnhds : Filter.Eventually (fun u ↦ φ u ≤ R) (𝓝[Set.Iio t₁] t₁) := by
      filter_upwards [Ioo_mem_nhdsLT ht0_lt] with u hu
      exact (hlt_left u ⟨hu.1.le, hu.2⟩).le
    have hcont_lt : ContinuousWithinAt φ (Set.Iio t₁) t₁ :=
      (hcont t₁ ht₁_mem.1).mono_of_mem_nhdsWithin (by
        filter_upwards [Ioo_mem_nhdsLT ht0_lt] with u hu
        exact ⟨hu.1.le, hu.2.le.trans ht₁_mem.1.2⟩)
    exact le_of_tendsto hcont_lt hnhds
  have heq_t₁ : φ t₁ = R := le_antisymm hle_t₁ ht₁_mem.2
  refine ⟨t₁, ht₁_mem.1, heq_t₁, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · exact heq_t₁.le
  · exact (hlt_left s ⟨hs.1, hlt⟩).le

/-! ### Part 1: Integer lattice vectors and Gram / Cramer projection bound -/

section LatticeGeometry

/-- Real embedding of an integer wavevector $k \in \mathbb{Z}^\iota$ into
$\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$. -/
def intVec {ι : Type*} (k : ι → ℤ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ (k i : ℝ))

/-- Definitional equation for `Dynamics.intVec`. -/
lemma intVec_def {ι : Type*} (k : ι → ℤ) :
    intVec k = WithLp.toLp 2 (fun i ↦ (k i : ℝ)) := rfl

/-- Coordinate evaluation of `Dynamics.intVec`. -/
@[simp]
lemma intVec_apply {ι : Type*} (k : ι → ℤ) (i : ι) : (intVec k).ofLp i = (k i : ℝ) := rfl

/-- The zero integer wavevector embeds as $0$. -/
@[simp]
lemma intVec_zero {ι : Type*} : intVec (0 : ι → ℤ) = 0 := by
  ext i
  simp [intVec]

/-- Injectivity of `Dynamics.intVec`. -/
theorem intVec_injective {ι : Type*} : Function.Injective (intVec (ι := ι)) := by
  intro k₁ k₂ h
  ext i
  have hi := congrArg (fun x : EuclideanSpace ℝ ι ↦ x.ofLp i) h
  simpa [intVec] using hi

/-- The $\ell^1$-norm $\sum_{i \in \iota} |k_i|$ of an integer wavevector
$k \in \mathbb{Z}^\iota$. -/
def intL1NormN {ι : Type*} [Fintype ι] (k : ι → ℤ) : ℝ :=
  ∑ i : ι, |(k i : ℝ)|

/-- Definitional equation for `Dynamics.intL1NormN`. -/
lemma intL1NormN_def {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    intL1NormN k = ∑ i : ι, |(k i : ℝ)| := rfl

/-- The $\ell^1$-norm of the zero integer wavevector is $0$. -/
@[simp]
lemma intL1NormN_zero {ι : Type*} [Fintype ι] : intL1NormN (0 : ι → ℤ) = 0 := by
  simp [intL1NormN]

/-- The $\ell^1$-norm of an integer wavevector is nonnegative. -/
lemma intL1Norm_nonneg {ι : Type*} [Fintype ι] (k : ι → ℤ) : 0 ≤ intL1NormN k :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The $\ell^1$-norm is invariant under negation. -/
@[simp]
lemma intL1NormN_neg {ι : Type*} [Fintype ι] (k : ι → ℤ) : intL1NormN (-k) = intL1NormN k := by
  simp [intL1NormN]

/-- The Euclidean norm of `Dynamics.intVec` is at most its $\ell^1$-norm. -/
theorem norm_intVec_le_intL1Norm {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    ‖intVec k‖ ≤ intL1NormN k := by
  have hsq : ‖intVec k‖ ^ 2 ≤ (intL1NormN k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, intL1NormN_def]
    calc
      ∑ i : ι, ‖(intVec k).ofLp i‖ ^ 2 = ∑ i : ι, |(k i : ℝ)| ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [intVec]
      _ ≤ (∑ i : ι, |(k i : ℝ)|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
  nlinarith [norm_nonneg (intVec k), intL1Norm_nonneg k]

private lemma abs_det_le_factorial_mul_pow {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    {B : ℝ} (hM : ∀ i j, |M i j| ≤ B) :
    |M.det| ≤ (r.factorial : ℝ) * B ^ r := by
  rw [Matrix.det_apply']
  calc
    |∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℝ) * ∏ i, M (σ i) i|
        ≤ ∑ σ : Equiv.Perm (Fin r), |(Equiv.Perm.sign σ : ℝ) * ∏ i, M (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), B ^ r := by
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      rw [abs_mul, Finset.abs_prod]
      have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul]
      calc
        ∏ i : Fin r, |M (σ i) i| ≤ ∏ _i : Fin r, B := by
          gcongr with i _
          exact hM (σ i) i
        _ = B ^ r := by simp
    _ = (r.factorial : ℝ) * B ^ r := by
      simp [Fintype.card_perm, Fintype.card_fin]

private lemma gram_det_ge_one {ι : Type*} [Fintype ι] {r : ℕ} (v : Fin r → (ι → ℤ))
    (hli : LinearIndependent ℝ (fun j ↦ intVec (v j))) :
    (1 : ℝ) ≤ |(Matrix.of fun i j : Fin r ↦ ⟪intVec (v i), intVec (v j)⟫_ℝ).det| := by
  let A : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j ↦ ∑ l : ι, v i l * v j l
  let B : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ ⟪intVec (v i), intVec (v j)⟫_ℝ
  have hBA : A.map (Int.castRingHom ℝ) = B := by
    ext i j
    simp only [A, B, Matrix.map_apply, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, intVec_apply, Int.coe_castRingHom, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun l _ ↦ mul_comm ((v i l : ℝ)) ((v j l : ℝ))
  have hdet_ne : B.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc_ne, hBc⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := B)).mpr h0
    have hnorm_sq : ‖∑ j : Fin r, c j • intVec (v j)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      have hrewrite :
          ∑ i : Fin r, ⟪c i • intVec (v i), ∑ j : Fin r, c j • intVec (v j)⟫_ℝ =
            ∑ i : Fin r, c i * (B *ᵥ c) i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_left, RCLike.conj_to_real, inner_sum, Matrix.mulVec, dotProduct]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_right, mul_comm (c j)]
        rfl
      rw [hrewrite]
      simp [hBc]
    have hsum_zero : ∑ j : Fin r, c j • intVec (v j) = 0 := by
      rw [sq_eq_zero_iff, norm_eq_zero] at hnorm_sq
      exact hnorm_sq
    exact hc_ne (funext fun j ↦ (Fintype.linearIndependent_iff.mp hli) c hsum_zero j)
  have hdet_eq : (A.det : ℝ) = B.det := by
    have hmap : ((Int.castRingHom ℝ).mapMatrix A).det = (Int.castRingHom ℝ) A.det :=
      (RingHom.map_det (Int.castRingHom ℝ) A).symm
    have hmat : (Int.castRingHom ℝ).mapMatrix A = B := by
      rw [← hBA]
      rfl
    rw [hmat] at hmap
    simpa [Int.coe_castRingHom] using hmap.symm
  have hAdet_ne : A.det ≠ 0 := by
    intro h0
    apply hdet_ne
    rw [← hdet_eq, h0, Int.cast_zero]
  have h1 : (1 : ℤ) ≤ |A.det| := Int.one_le_abs hAdet_ne
  have h1' : (1 : ℝ) ≤ (|A.det| : ℝ) := by exact_mod_cast h1
  simpa [hdet_eq] using h1'

/-- Gram / Cramer projection bound: if $v_1, \dots, v_r \in \mathbb{Z}^\iota$ are linearly
independent with $\|v_j\|_1 \le K$ ($K \ge 1$) and span
$M \le \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$, then every vector $x$ with
$|\langle v_j, x\rangle| \le \beta$ satisfies
$\|\mathrm{proj}_M(x)\| \le (|\iota| + 2)!\, K^{2r + 1} \beta$. -/
theorem norm_starProjection_le_of_intBasis {ι : Type*} [Fintype ι] {r : ℕ}
    (v : Fin r → (ι → ℤ))
    (hli : LinearIndependent ℝ (fun j ↦ intVec (v j)))
    {K β : ℝ} (hK : 1 ≤ K) (hβ : 0 ≤ β)
    (hvK : ∀ j, intL1NormN (v j) ≤ K)
    {x : EuclideanSpace ℝ ι} (hx : ∀ j, |⟪intVec (v j), x⟫_ℝ| ≤ β) :
    ‖(Submodule.span ℝ (Set.range fun j ↦ intVec (v j))).starProjection x‖ ≤
      ((Fintype.card ι + 2).factorial : ℝ) * K ^ (2 * r + 1) * β := by
  let M : Submodule ℝ (EuclideanSpace ℝ ι) :=
    Submodule.span ℝ (Set.range fun j ↦ intVec (v j))
  have hr_le : r ≤ Fintype.card ι := by
    have hcard := hli.fintype_card_le_finrank
    simpa [Fintype.card_fin, finrank_euclideanSpace] using hcard
  have hproj_mem : M.starProjection x ∈ M := M.starProjection_apply_mem x
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hproj_mem
  let B : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ ⟪intVec (v i), intVec (v j)⟫_ℝ
  let b : Fin r → ℝ := fun i ↦ ⟪intVec (v i), x⟫_ℝ
  have hBc : B *ᵥ c = b := by
    ext i
    simp only [B, b, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hinner :
        ∑ j : Fin r, ⟪intVec (v i), intVec (v j)⟫_ℝ * c j =
          ⟪intVec (v i), ∑ j : Fin r, c j • intVec (v j)⟫_ℝ := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, mul_comm]
    rw [hinner, hc]
    have hvi : intVec (v i) ∈ M := Submodule.subset_span (Set.mem_range_self i)
    rw [real_inner_comm, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hvi, real_inner_comm]
  have hdet_ge : (1 : ℝ) ≤ |B.det| := gram_det_ge_one v hli
  have hB_le : ∀ i j : Fin r, |B i j| ≤ K ^ 2 := by
    intro i j
    simp only [B, Matrix.of_apply]
    calc
      |⟪intVec (v i), intVec (v j)⟫_ℝ| ≤ ‖intVec (v i)‖ * ‖intVec (v j)‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ intL1NormN (v i) * intL1NormN (v j) :=
        mul_le_mul (norm_intVec_le_intL1Norm _) (norm_intVec_le_intL1Norm _)
          (norm_nonneg _) (intL1Norm_nonneg _)
      _ ≤ K * K := mul_le_mul (hvK i) (hvK j) (intL1Norm_nonneg _) (by linarith)
      _ = K ^ 2 := (sq K).symm
  have hadj_le : ∀ i j : Fin r,
      |Matrix.adjugate B i j| ≤ (r.factorial : ℝ) * K ^ (2 * r) := by
    intro i j
    rw [Matrix.adjugate_apply]
    have hupd : ∀ p q : Fin r, |(B.updateRow j (Pi.single i 1)) p q| ≤ K ^ 2 := by
      intro p q
      by_cases hp : p = j
      · subst hp
        rw [Matrix.updateRow_self]
        by_cases hq : q = i
        · subst hq
          rw [Pi.single_eq_same, abs_one]
          nlinarith
        · rw [Pi.single_eq_of_ne hq, abs_zero]
          positivity
      · rw [Matrix.updateRow_ne hp]
        exact hB_le p q
    calc
      |(B.updateRow j (Pi.single i 1)).det| ≤ (r.factorial : ℝ) * (K ^ 2) ^ r :=
        abs_det_le_factorial_mul_pow _ hupd
      _ = (r.factorial : ℝ) * K ^ (2 * r) := by rw [← pow_mul]
  have hc_le : ∀ i : Fin r, |c i| ≤ (r : ℝ) * (r.factorial : ℝ) * K ^ (2 * r) * β := by
    intro i
    have hmul : (B.det • c) i = (Matrix.adjugate B *ᵥ b) i := by
      have h1 := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦ (M *ᵥ c) i)
        (Matrix.adjugate_mul B)
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      rw [← Matrix.mulVec_mulVec, hBc] at h1
      exact h1.symm
    have hci : |B.det| * |c i| = |(Matrix.adjugate B *ᵥ b) i| := by
      rw [← abs_mul]
      exact congrArg abs hmul
    have hrhs : |(Matrix.adjugate B *ᵥ b) i| ≤
        (r : ℝ) * (r.factorial : ℝ) * K ^ (2 * r) * β := by
      simp only [Matrix.mulVec, dotProduct]
      calc
        |∑ j : Fin r, Matrix.adjugate B i j * b j|
            ≤ ∑ j : Fin r, |Matrix.adjugate B i j * b j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin r, ((r.factorial : ℝ) * K ^ (2 * r) * β) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hadj_le i j) (hx j) (abs_nonneg _) (by positivity)
        _ = (r : ℝ) * (r.factorial : ℝ) * K ^ (2 * r) * β := by
          simp [Fintype.card_fin, mul_assoc]
    have hstep : |c i| ≤ |B.det| * |c i| := le_mul_of_one_le_left (abs_nonneg _) hdet_ge
    linarith
  have hfac_le :
      ((r : ℝ) * (r : ℝ) * (r.factorial : ℝ)) ≤ ((Fintype.card ι + 2).factorial : ℝ) := by
    have hnat : r * r * r.factorial ≤ (Fintype.card ι + 2).factorial := by
      have h1 : r * r ≤ (r + 1) * (r + 2) := Nat.mul_le_mul (Nat.le_succ r) (by omega)
      have h2 : r * r * r.factorial ≤ (r + 2).factorial := by
        calc
          r * r * r.factorial ≤ (r + 1) * (r + 2) * r.factorial :=
            Nat.mul_le_mul_right _ h1
          _ = (r + 2) * ((r + 1) * r.factorial) := by ring
          _ = (r + 2).factorial := by simp [Nat.factorial_succ]
      exact h2.trans (Nat.factorial_le (by omega))
    exact_mod_cast hnat
  calc
    ‖M.starProjection x‖ = ‖∑ i : Fin r, c i • intVec (v i)‖ := by rw [← hc]
    _ ≤ ∑ i : Fin r, ‖c i • intVec (v i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin r, ((r : ℝ) * (r.factorial : ℝ) * K ^ (2 * r) * β * K) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hc_le i) ((norm_intVec_le_intL1Norm _).trans (hvK i))
        (norm_nonneg _) (by positivity)
    _ = ((r : ℝ) * (r : ℝ) * (r.factorial : ℝ)) * K ^ (2 * r + 1) * β := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
      ring
    _ ≤ ((Fintype.card ι + 2).factorial : ℝ) * K ^ (2 * r + 1) * β := by
      gcongr

/-- The resonant subspace at frequency $\omega \in \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$
with wavevector cutoff $K$ and frequency threshold $\rho$. -/
def resonantSubspace {ι : Type*} [Fintype ι] (ω : EuclideanSpace ℝ ι) (K ρ : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.span ℝ {x : EuclideanSpace ℝ ι |
    ∃ k : ι → ℤ, intL1NormN k ≤ K ∧ |⟪intVec k, ω⟫_ℝ| < ρ ∧ x = intVec k}

/-- Definitional equation for `Dynamics.resonantSubspace`. -/
lemma resonantSubspace_def {ι : Type*} [Fintype ι] (ω : EuclideanSpace ℝ ι) (K ρ : ℝ) :
    resonantSubspace ω K ρ =
      Submodule.span ℝ {x : EuclideanSpace ℝ ι |
        ∃ k : ι → ℤ, intL1NormN k ≤ K ∧ |⟪intVec k, ω⟫_ℝ| < ρ ∧ x = intVec k} := rfl

/-- Monotonicity of `Dynamics.resonantSubspace` in the threshold $\rho$. -/
theorem resonantSubspace_mono {ι : Type*} [Fintype ι]
    {ω : EuclideanSpace ℝ ι} {K ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    resonantSubspace ω K ρ₁ ≤ resonantSubspace ω K ρ₂ := by
  refine Submodule.span_mono ?_
  rintro x ⟨k, hkK, hkρ, rfl⟩
  exact ⟨k, hkK, hkρ.trans_le hρ, rfl⟩

/-- Any integer vector $k$ with $\|k\|_1 \le K$ and $|\langle k, \omega\rangle| < \rho$ belongs to
`Dynamics.resonantSubspace`. -/
lemma intVec_mem_resonantSubspace {ι : Type*} [Fintype ι]
    {ω : EuclideanSpace ℝ ι} {K ρ : ℝ} {k : ι → ℤ}
    (hkK : intL1NormN k ≤ K) (hkρ : |⟪intVec k, ω⟫_ℝ| < ρ) :
    intVec k ∈ resonantSubspace ω K ρ :=
  Submodule.subset_span ⟨k, hkK, hkρ, rfl⟩

/-- Every `Dynamics.resonantSubspace` admits a basis of integer vectors $v_1, \dots, v_r$ with
$\|v_j\|_1 \le K$ and $|\langle v_j, \omega\rangle| < \rho$. -/
theorem exists_intBasis_resonantSubspace {ι : Type*} [Fintype ι]
    (ω : EuclideanSpace ℝ ι) (K ρ : ℝ) :
    ∃ v : Fin (Module.finrank ℝ (resonantSubspace ω K ρ)) → (ι → ℤ),
      LinearIndependent ℝ (fun j ↦ intVec (v j)) ∧
      Submodule.span ℝ (Set.range fun j ↦ intVec (v j)) = resonantSubspace ω K ρ ∧
      (∀ j, intL1NormN (v j) ≤ K ∧ |⟪intVec (v j), ω⟫_ℝ| < ρ) := by
  classical
  let S : Set (EuclideanSpace ℝ ι) :=
    {x | ∃ k : ι → ℤ, intL1NormN k ≤ K ∧ |⟪intVec k, ω⟫_ℝ| < ρ ∧ x = intVec k}
  obtain ⟨t, htS, hspan, hli⟩ := exists_linearIndependent ℝ S
  have hfin : t.Finite := by
    have hli' : LinearIndependent ℝ ((↑) : t → EuclideanSpace ℝ ι) := hli
    exact hli'.finite
  let b : Module.Basis t ℝ (resonantSubspace ω K ρ) :=
    Module.Basis.span hli |>.map
      (LinearEquiv.ofEq _ _ (by simpa [resonantSubspace_def] using hspan))
  let _inst : Fintype t := hfin.fintype
  have hcard : @Fintype.card t _inst = Module.finrank ℝ (resonantSubspace ω K ρ) :=
    (Module.finrank_eq_card_basis b).symm
  let e : Fin (Module.finrank ℝ (resonantSubspace ω K ρ)) ≃ t :=
    (@Fintype.equivFinOfCardEq t _inst _ hcard).symm
  have hpick : ∀ j : Fin (Module.finrank ℝ (resonantSubspace ω K ρ)),
      ∃ k : ι → ℤ, intL1NormN k ≤ K ∧ |⟪intVec k, ω⟫_ℝ| < ρ ∧
        (e j : EuclideanSpace ℝ ι) = intVec k :=
    fun j ↦ htS (e j).2
  choose v hvK hvρ hveq using hpick
  refine ⟨v, ?_, ?_, fun j ↦ ⟨hvK j, hvρ j⟩⟩
  · have hcomp : (fun j ↦ intVec (v j)) = (fun x : t ↦ (x : EuclideanSpace ℝ ι)) ∘ e :=
      funext fun j ↦ (hveq j).symm
    rw [hcomp]
    exact hli.comp e e.injective
  · have hrange : Set.range (fun j ↦ intVec (v j)) = (t : Set (EuclideanSpace ℝ ι)) := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        dsimp only
        rw [← hveq j]
        exact (e j).2
      · intro hx
        refine ⟨e.symm ⟨x, hx⟩, ?_⟩
        dsimp only
        rw [← hveq, e.apply_symm_apply]
    rw [hrange]
    simpa [resonantSubspace_def] using hspan

/-- Projection bound on `Dynamics.resonantSubspace` via its integer basis. -/
theorem norm_starProjection_resonantSubspace_le {ι : Type*} [Fintype ι]
    (ω : EuclideanSpace ℝ ι) {K ρ : ℝ}
    (hK : 1 ≤ K) (hρ : 0 ≤ ρ) :
    ‖(resonantSubspace ω K ρ).starProjection ω‖ ≤
      ((Fintype.card ι + 2).factorial : ℝ) *
        K ^ (2 * Module.finrank ℝ (resonantSubspace ω K ρ) + 1) * ρ := by
  obtain ⟨v, hli, hspan, hv⟩ := exists_intBasis_resonantSubspace ω K ρ
  have h := norm_starProjection_le_of_intBasis v hli hK hρ
    (fun j ↦ (hv j).1) (fun j ↦ (hv j).2.le)
  rwa [hspan] at h

/-- When $\|\omega\| \ge g_0 > 0$ and $(|\iota| + 2)!\, K^{2|\iota| + 1} \rho < g_0$, the resonant
subspace `Dynamics.resonantSubspace` has dimension strictly smaller than $|\iota|$. -/
theorem finrank_resonantSubspace_lt_card {ι : Type*} [Fintype ι]
    {ω : EuclideanSpace ℝ ι} {g₀ K ρ : ℝ}
    (hK : 1 ≤ K) (hρ : 0 ≤ ρ) (hω : g₀ ≤ ‖ω‖)
    (hsmall : ((Fintype.card ι + 2).factorial : ℝ) * K ^ (2 * Fintype.card ι + 1) * ρ < g₀) :
    Module.finrank ℝ (resonantSubspace ω K ρ) < Fintype.card ι := by
  by_contra hge
  push Not at hge
  have hle : Module.finrank ℝ (resonantSubspace ω K ρ) ≤ Fintype.card ι := by
    have h1 := Submodule.finrank_le (resonantSubspace ω K ρ)
    simpa [finrank_euclideanSpace] using h1
  have heq : Module.finrank ℝ (resonantSubspace ω K ρ) = Fintype.card ι := le_antisymm hle hge
  have htop : resonantSubspace ω K ρ = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa [finrank_euclideanSpace] using heq)
  have hbd := norm_starProjection_resonantSubspace_le ω hK hρ
  rw [heq] at hbd
  have hproj : (resonantSubspace ω K ρ).starProjection ω = ω := by
    rw [htop, Submodule.starProjection_eq_self_iff]
    trivial
  rw [hproj] at hbd
  linarith

end LatticeGeometry

/-! ### Part 2: Steepness projection and continuous-curve escape lemma -/

section SteepnessEscape

variable {ι : Type*} [Fintype ι]

private lemma norm_sub_starProjection_orth_le
    {ω₀ : EuclideanSpace ℝ ι} (hω₀ : ω₀ ≠ 0)
    (M : Submodule ℝ (EuclideanSpace ℝ ι)) {v : EuclideanSpace ℝ ι} (hv : v ∈ M) :
    ‖v - ((Submodule.span ℝ {ω₀})ᗮ).starProjection v‖ ≤
      (‖M.starProjection ω₀‖ / ‖ω₀‖) * ‖v‖ := by
  let L : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ {ω₀}
  have hsub : v - Lᗮ.starProjection v = L.starProjection v := by
    rw [Submodule.starProjection_orthogonal_val]
    abel
  rw [hsub]
  have hmem : L.starProjection v ∈ L := L.starProjection_apply_mem v
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
  have ht_inner : ⟪ω₀, t • ω₀⟫_ℝ = ⟪ω₀, v⟫_ℝ := by
    rw [ht, real_inner_comm, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton ω₀)),
      real_inner_comm]
  rw [inner_smul_right, real_inner_self_eq_norm_sq] at ht_inner
  have hnorm_pos : 0 < ‖ω₀‖ := norm_pos_iff.mpr hω₀
  have hinner_M : ⟪ω₀, v⟫_ℝ = ⟪M.starProjection ω₀, v⟫_ℝ := by
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hv]
  have ht_abs : |t| * ‖ω₀‖ ^ 2 = |⟪M.starProjection ω₀, v⟫_ℝ| := by
    rw [← hinner_M, ← ht_inner, abs_mul, abs_of_nonneg (sq_nonneg ‖ω₀‖)]
  have hproj_norm : ‖L.starProjection v‖ = |t| * ‖ω₀‖ := by
    rw [← ht, norm_smul, Real.norm_eq_abs]
  rw [hproj_norm, div_mul_eq_mul_div, le_div_iff₀ hnorm_pos]
  calc
    |t| * ‖ω₀‖ * ‖ω₀‖ = |t| * ‖ω₀‖ ^ 2 := by ring
    _ = |⟪M.starProjection ω₀, v⟫_ℝ| := ht_abs
    _ ≤ ‖M.starProjection ω₀‖ * ‖v‖ := abs_real_inner_le_norm _ _

/-- Continuous-curve steepness escape lemma: under `Dynamics.IsSteepOn`, if a continuous curve
starts at $I \in U$, stays within $2\eta$ along $M$ and $\rho_{\mathrm{tr}}$ along $M^\perp$, and
reaches distance $\ge 2\eta$ along $M$, then it first crosses a point $t_*$ where
$\|\mathrm{proj}_M(\nabla h(\gamma_I(t_*)))\| \ge \frac{C}{4}\eta^\alpha$ while remaining inside
$\overline{B}(I, 3\eta)$. -/
theorem exists_steep_escape_time
    {D U : Set (EuclideanSpace ℝ ι)} {h : EuclideanSpace ℝ ι → ℝ}
    {g₀ C δ α M₁ L_ω : ℝ} (hsteep : IsSteepOn h D U g₀ C δ α)
    (hM₁ : 0 ≤ M₁) (hL_ω : 0 < L_ω)
    {I : EuclideanSpace ℝ ι} (hI : I ∈ U)
    (M : Submodule ℝ (EuclideanSpace ℝ ι)) (hM_bot : M ≠ ⊥)
    {η ρ_tr : ℝ} (hη_pos : 0 < η) (hη_le_one : η ≤ 1) (hη_le_δ : η ≤ δ)
    (hρ_le_η : ρ_tr ≤ η) (hρ_steep : L_ω * ρ_tr ≤ (C / 4) * η ^ α)
    (hgrad_bd : ∀ y ∈ Metric.closedBall I (3 * η), ‖gradient h y‖ ≤ M₁)
    (hgrad_lip : ∀ y ∈ Metric.closedBall I (3 * η), ∀ z ∈ Metric.closedBall I (3 * η),
      ‖gradient h y - gradient h z‖ ≤ L_ω * ‖y - z‖)
    (halign : ‖M.starProjection (gradient h I)‖ ≤
      min (g₀ / 2) (g₀ * C / (8 * (M₁ + L_ω * δ + 1))) * η ^ α)
    {γ_I : ℝ → EuclideanSpace ℝ ι} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hcont : ContinuousOn γ_I (Set.Icc t₀ t₁)) (hstart : γ_I t₀ = I)
    (hpar_le : ∀ s ∈ Set.Icc t₀ t₁, ‖M.starProjection (γ_I s - I)‖ ≤ 2 * η)
    (hperp_le : ∀ s ∈ Set.Icc t₀ t₁, ‖Mᗮ.starProjection (γ_I s - I)‖ ≤ ρ_tr)
    (hreach : 2 * η ≤ ‖M.starProjection (γ_I t₁ - I)‖) :
    ∃ t_star ∈ Set.Icc t₀ t₁,
      (∀ s ∈ Set.Icc t₀ t_star, ‖γ_I s - I‖ ≤ 3 * η) ∧
      (C / 4) * η ^ α ≤ ‖M.starProjection (gradient h (γ_I t_star))‖ := by
  rcases hsteep with ⟨hg₀, hC, hδ, hα, hU_prop, hU_steep⟩
  let ω₀ : EuclideanSpace ℝ ι := gradient h I
  have hω₀_ge : g₀ ≤ ‖ω₀‖ := (hU_prop I hI).1
  have hω₀_pos : 0 < ‖ω₀‖ := lt_of_lt_of_le hg₀ hω₀_ge
  have hω₀_ne : ω₀ ≠ 0 := norm_pos_iff.mp hω₀_pos
  let θ_M : ℝ := ‖M.starProjection ω₀‖ / ‖ω₀‖
  have hη_pow_le_one : η ^ α ≤ 1 := Real.rpow_le_one hη_pos.le hη_le_one (by linarith)
  have hθ_nn : 0 ≤ θ_M := div_nonneg (norm_nonneg _) hω₀_pos.le
  have hθ_le_half : θ_M ≤ 1 / 2 := by
    dsimp only [θ_M]
    rw [div_le_iff₀ hω₀_pos]
    have h1 : ‖M.starProjection ω₀‖ ≤ (g₀ / 2) * η ^ α :=
      halign.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_pos_of_pos hη_pos _).le)
    nlinarith
  have hθ_steep : 2 * θ_M * (M₁ + L_ω * η) ≤ (C / 4) * η ^ α := by
    have h1 : ‖M.starProjection ω₀‖ ≤ (g₀ * C / (8 * (M₁ + L_ω * δ + 1))) * η ^ α :=
      halign.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.rpow_pos_of_pos hη_pos _).le)
    have hden_pos : 0 < M₁ + L_ω * δ + 1 := by positivity
    have hθ_le : θ_M ≤ (C / (8 * (M₁ + L_ω * δ + 1))) * η ^ α := by
      dsimp only [θ_M]
      rw [div_le_iff₀ hω₀_pos]
      calc
        ‖M.starProjection ω₀‖ ≤ (g₀ * C / (8 * (M₁ + L_ω * δ + 1))) * η ^ α := h1
        _ = (C / (8 * (M₁ + L_ω * δ + 1))) * η ^ α * g₀ := by ring
        _ ≤ (C / (8 * (M₁ + L_ω * δ + 1))) * η ^ α * ‖ω₀‖ :=
          mul_le_mul_of_nonneg_left hω₀_ge (by positivity)
    have hfac_le : M₁ + L_ω * η ≤ M₁ + L_ω * δ + 1 := by nlinarith
    calc
      2 * θ_M * (M₁ + L_ω * η)
          ≤ 2 * ((C / (8 * (M₁ + L_ω * δ + 1))) * η ^ α) * (M₁ + L_ω * δ + 1) :=
        mul_le_mul (by linarith) hfac_le (by positivity) (by positivity)
      _ = (C / 4) * η ^ α := by
        field_simp [hden_pos.ne']
        ring
  let H : Submodule ℝ (EuclideanSpace ℝ ι) := (Submodule.span ℝ {ω₀})ᗮ
  let Λ : Submodule ℝ (EuclideanSpace ℝ ι) := M.map H.starProjection.toLinearMap
  have hH_bounds : ∀ v ∈ M, (1 / 2) * ‖v‖ ≤ ‖H.starProjection v‖ ∧
      ‖v - H.starProjection v‖ ≤ 2 * θ_M * ‖H.starProjection v‖ := by
    intro v hv
    have hdiff : ‖v - H.starProjection v‖ ≤ θ_M * ‖v‖ :=
      norm_sub_starProjection_orth_le hω₀_ne M hv
    have hlow : (1 / 2) * ‖v‖ ≤ ‖H.starProjection v‖ := by
      have htri : ‖v‖ - ‖H.starProjection v‖ ≤ ‖v - H.starProjection v‖ :=
        norm_sub_norm_le _ _
      nlinarith [norm_nonneg v]
    refine ⟨hlow, ?_⟩
    calc
      ‖v - H.starProjection v‖ ≤ θ_M * ‖v‖ := hdiff
      _ ≤ θ_M * (2 * ‖H.starProjection v‖) := mul_le_mul_of_nonneg_left (by linarith) hθ_nn
      _ = 2 * θ_M * ‖H.starProjection v‖ := by ring
  have hΛ_orth : ∀ w ∈ Λ, ⟪ω₀, w⟫_ℝ = 0 := by
    rintro w ⟨v, _, rfl⟩
    have hmemH : H.starProjection v ∈ H := H.starProjection_apply_mem v
    rw [Submodule.mem_orthogonal] at hmemH
    exact hmemH ω₀ (Submodule.subset_span (Set.mem_singleton ω₀))
  have hΛ_bot : Λ ≠ ⊥ := by
    intro hbot
    apply hM_bot
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hw0 : H.starProjection v = 0 := by
      have hmem : H.starProjection v ∈ Λ := ⟨v, hv, rfl⟩
      rwa [hbot, Submodule.mem_bot] at hmem
    have hlow := (hH_bounds v hv).1
    rw [hw0, norm_zero] at hlow
    exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg v))
  have hΛ_top : Λ ≠ ⊤ := by
    intro htop
    have hmem : ω₀ ∈ Λ := by rw [htop]; trivial
    have h0 := hΛ_orth ω₀ hmem
    rw [real_inner_self_eq_norm_sq] at h0
    exact hω₀_pos.ne' (sq_eq_zero_iff.mp h0)
  obtain ⟨ξ, hξ_mem, hsteep_bd⟩ :=
    hU_steep I hI Λ hΛ_bot hΛ_top hΛ_orth η ⟨hη_pos, hη_le_δ⟩
  let φ : ℝ → ℝ := fun s ↦ ‖H.starProjection (M.starProjection (γ_I s - I))‖
  have hφ_cont : ContinuousOn φ (Set.Icc t₀ t₁) :=
    ((H.starProjection.continuous.comp M.starProjection.continuous).comp_continuousOn
      (hcont.sub continuousOn_const)).norm
  have hφ_t₀ : φ t₀ = 0 := by simp [φ, hstart]
  have hφ_t₁ : η ≤ φ t₁ := by
    have hlow := (hH_bounds (M.starProjection (γ_I t₁ - I)) (M.starProjection_apply_mem _)).1
    linarith
  have hξ_range : ξ ∈ Set.Icc (φ t₀) (φ t₁) := by
    rw [hφ_t₀]
    exact ⟨hξ_mem.1, hξ_mem.2.trans hφ_t₁⟩
  obtain ⟨t_star, ht_star_mem, hφ_eq⟩ := intermediate_value_Icc ht₀₁ hφ_cont hξ_range
  have htraj_3η : ∀ s ∈ Set.Icc t₀ t₁, ‖γ_I s - I‖ ≤ 3 * η := by
    intro s hs
    have hdecomp : γ_I s - I =
        M.starProjection (γ_I s - I) + Mᗮ.starProjection (γ_I s - I) := by
      rw [Submodule.starProjection_orthogonal_val]
      abel
    calc
      ‖γ_I s - I‖ ≤ ‖M.starProjection (γ_I s - I)‖ + ‖Mᗮ.starProjection (γ_I s - I)‖ := by
        conv_lhs => rw [hdecomp]
        exact norm_add_le _ _
      _ ≤ 2 * η + ρ_tr := add_le_add (hpar_le s hs) (hperp_le s hs)
      _ ≤ 3 * η := by linarith
  refine ⟨t_star, ht_star_mem, fun s hs ↦ htraj_3η s ⟨hs.1, hs.2.trans ht_star_mem.2⟩, ?_⟩
  let v_star : EuclideanSpace ℝ ι := M.starProjection (γ_I t_star - I)
  let w_star : EuclideanSpace ℝ ι := H.starProjection v_star
  have hv_star_mem : v_star ∈ M := M.starProjection_apply_mem _
  have hw_star_mem : w_star ∈ Λ := ⟨v_star, hv_star_mem, rfl⟩
  have hw_star_norm : ‖w_star‖ = ξ := hφ_eq
  have hsteep_at : C * η ^ α ≤ ‖Λ.starProjection (gradient h (I + w_star))‖ :=
    hsteep_bd w_star hw_star_mem hw_star_norm
  have hIw_ball : I + w_star ∈ Metric.closedBall I (3 * η) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hw_star_norm]
    linarith [hξ_mem.2]
  have hγ_ball : γ_I t_star ∈ Metric.closedBall I (3 * η) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact htraj_3η t_star ht_star_mem
  have hdist_w : ‖γ_I t_star - (I + w_star)‖ ≤ 2 * θ_M * η + ρ_tr := by
    have hdecomp : γ_I t_star - (I + w_star) =
        (v_star - w_star) + Mᗮ.starProjection (γ_I t_star - I) := by
      rw [Submodule.starProjection_orthogonal_val]
      dsimp only [v_star]
      abel
    rw [hdecomp]
    have h1 : ‖v_star - w_star‖ ≤ 2 * θ_M * ξ := by
      simpa only [w_star, hw_star_norm] using (hH_bounds v_star hv_star_mem).2
    calc
      ‖(v_star - w_star) + Mᗮ.starProjection (γ_I t_star - I)‖
          ≤ ‖v_star - w_star‖ + ‖Mᗮ.starProjection (γ_I t_star - I)‖ := norm_add_le _ _
      _ ≤ 2 * θ_M * ξ + ρ_tr := add_le_add h1 (hperp_le t_star ht_star_mem)
      _ ≤ 2 * θ_M * η + ρ_tr := by nlinarith [hξ_mem.2]
  have hΛ_proj_bound : ∀ y : EuclideanSpace ℝ ι,
      ‖Λ.starProjection y‖ ≤ 2 * ‖M.starProjection y‖ + 2 * θ_M * ‖y‖ := by
    intro y
    let u : EuclideanSpace ℝ ι := Λ.starProjection y
    by_cases hu : u = 0
    · simp only [u] at hu
      rw [hu, norm_zero]
      positivity
    · have hu_mem : u ∈ Λ := Λ.starProjection_apply_mem y
      rcases hu_mem with ⟨v, hvM, hvu⟩
      change H.starProjection v = u at hvu
      have hvb := hH_bounds v hvM
      rw [hvu] at hvb
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hsq : ‖u‖ ^ 2 ≤ (2 * ‖M.starProjection y‖ + 2 * θ_M * ‖y‖) * ‖u‖ := by
        rw [← real_inner_self_eq_norm_sq]
        have hu_inner : ⟪u, u⟫_ℝ = ⟪y, u⟫_ℝ := by
          dsimp only [u]
          rw [Submodule.inner_starProjection_left_eq_right,
            Submodule.starProjection_eq_self_iff.mpr (Λ.starProjection_apply_mem y)]
        rw [hu_inner]
        have hsplit : ⟪y, u⟫_ℝ = ⟪y, v⟫_ℝ - ⟪y, v - u⟫_ℝ := by
          rw [← inner_sub_right]
          congr 1
          abel
        rw [hsplit]
        have hterm1 : ⟪y, v⟫_ℝ ≤ 2 * ‖M.starProjection y‖ * ‖u‖ := by
          have heq : ⟪y, v⟫_ℝ = ⟪M.starProjection y, v⟫_ℝ := by
            rw [Submodule.inner_starProjection_left_eq_right,
              Submodule.starProjection_eq_self_iff.mpr hvM]
          rw [heq]
          calc
            ⟪M.starProjection y, v⟫_ℝ ≤ ‖M.starProjection y‖ * ‖v‖ := real_inner_le_norm _ _
            _ ≤ ‖M.starProjection y‖ * (2 * ‖u‖) :=
              mul_le_mul_of_nonneg_left (by linarith [hvb.1]) (norm_nonneg _)
            _ = 2 * ‖M.starProjection y‖ * ‖u‖ := by ring
        have hterm2 : -⟪y, v - u⟫_ℝ ≤ 2 * θ_M * ‖y‖ * ‖u‖ := by
          calc
            -⟪y, v - u⟫_ℝ ≤ |⟪y, v - u⟫_ℝ| := neg_le_abs _
            _ ≤ ‖y‖ * ‖v - u‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖y‖ * (2 * θ_M * ‖u‖) := mul_le_mul_of_nonneg_left hvb.2 (norm_nonneg _)
            _ = 2 * θ_M * ‖y‖ * ‖u‖ := by ring
        linarith
      nlinarith
  have hproj_lip :
      ‖Λ.starProjection (gradient h (I + w_star))‖ ≤
        ‖Λ.starProjection (gradient h (γ_I t_star))‖ +
          ‖gradient h (I + w_star) - gradient h (γ_I t_star)‖ := by
    have h1 : ‖Λ.starProjection (gradient h (I + w_star)) -
        Λ.starProjection (gradient h (γ_I t_star))‖ ≤
          ‖gradient h (I + w_star) - gradient h (γ_I t_star)‖ := by
      rw [← map_sub]
      exact Submodule.norm_starProjection_apply_le _ _
    linarith [norm_sub_norm_le (Λ.starProjection (gradient h (I + w_star)))
      (Λ.starProjection (gradient h (γ_I t_star)))]
  have hgrad_diff : ‖gradient h (I + w_star) - gradient h (γ_I t_star)‖ ≤
      L_ω * (2 * θ_M * η + ρ_tr) := by
    calc
      ‖gradient h (I + w_star) - gradient h (γ_I t_star)‖
          ≤ L_ω * ‖(I + w_star) - γ_I t_star‖ := hgrad_lip _ hIw_ball _ hγ_ball
      _ = L_ω * ‖γ_I t_star - (I + w_star)‖ := by rw [norm_sub_rev]
      _ ≤ L_ω * (2 * θ_M * η + ρ_tr) := mul_le_mul_of_nonneg_left hdist_w hL_ω.le
  have hproj_est := hΛ_proj_bound (gradient h (γ_I t_star))
  have hgrad_star_le : ‖gradient h (γ_I t_star)‖ ≤ M₁ := hgrad_bd _ hγ_ball
  have hcomb : C * η ^ α ≤
      2 * ‖M.starProjection (gradient h (γ_I t_star))‖ +
        2 * θ_M * (M₁ + L_ω * η) + L_ω * ρ_tr := by
    nlinarith
  linarith

end SteepnessEscape

/-! ### Part 3: Pure-power-law scale ladder and geometric trapping -/

section GeometricTrapping

variable {ι : Type*} [Fintype ι]

/-- Nonresonant zone around a subspace $M \le \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$:
points $I \in S$ where every integer wavevector $k \notin M$ with $\|k\|_1 \le K$ satisfies
$|\langle k, \nabla h(I)\rangle| \ge \beta$. -/
def nonresonantZone (h : EuclideanSpace ℝ ι → ℝ) (S : Set (EuclideanSpace ℝ ι))
    (M : Submodule ℝ (EuclideanSpace ℝ ι)) (K β : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {I ∈ S | ∀ k : ι → ℤ, intL1NormN k ≤ K → intVec k ∉ M → β ≤ |⟪intVec k, gradient h I⟫_ℝ|}

/-- Definitional equation for `Dynamics.nonresonantZone`. -/
lemma nonresonantZone_def (h : EuclideanSpace ℝ ι → ℝ) (S : Set (EuclideanSpace ℝ ι))
    (M : Submodule ℝ (EuclideanSpace ℝ ι)) (K β : ℝ) :
    nonresonantZone h S M K β =
      {I ∈ S | ∀ k : ι → ℤ, intL1NormN k ≤ K → intVec k ∉ M →
        β ≤ |⟪intVec k, gradient h I⟫_ℝ|} := rfl

/-- Membership characterization for `Dynamics.nonresonantZone`. -/
@[simp]
lemma mem_nonresonantZone {h : EuclideanSpace ℝ ι → ℝ} {S : Set (EuclideanSpace ℝ ι)}
    {M : Submodule ℝ (EuclideanSpace ℝ ι)} {K β : ℝ} {I : EuclideanSpace ℝ ι} :
    I ∈ nonresonantZone h S M K β ↔
      I ∈ S ∧ ∀ k : ι → ℤ, intL1NormN k ≤ K → intVec k ∉ M →
        β ≤ |⟪intVec k, gradient h I⟫_ℝ| :=
  Iff.rfl

private noncomputable def scaleStep (n : ℕ) (g₀ C c₁ L_ω α : ℝ) : ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => (2 * (n : ℝ) + 1, 0, g₀ / (2 * ((n + 2).factorial : ℝ)), 1)
  | d + 1 =>
      let prev := scaleStep n g₀ C c₁ L_ω α d
      let p_next := prev.1
      let A_next := prev.2.2.1
      let r : ℕ := n - (d + 1)
      let q_r := p_next + 1
      let B_r := A_next / (8 * L_ω)
      let p_r := 2 * (r : ℝ) + 1 + α * q_r
      let A_r := (min c₁ (C / 4) / (2 * ((n + 2).factorial : ℝ))) * B_r ^ α
      (p_r, q_r, A_r, B_r)

private lemma scaleStep_pos {n : ℕ} {g₀ C c₁ L_ω α : ℝ}
    (hg₀ : 0 < g₀) (hC : 0 < C) (hc₁ : 0 < c₁) (hL_ω : 0 < L_ω) (d : ℕ) :
    0 < (scaleStep n g₀ C c₁ L_ω α d).2.2.1 ∧ 0 < (scaleStep n g₀ C c₁ L_ω α d).2.2.2 := by
  induction d with
  | zero =>
    simp only [scaleStep]
    exact ⟨by positivity, zero_lt_one⟩
  | succ d ih =>
    simp only [scaleStep]
    have hB : 0 < (scaleStep n g₀ C c₁ L_ω α d).2.2.1 / (8 * L_ω) :=
      div_pos ih.1 (by positivity)
    have hmin : 0 < min c₁ (C / 4) := lt_min hc₁ (by positivity)
    exact ⟨mul_pos (div_pos hmin (by positivity)) (Real.rpow_pos_of_pos hB α), hB⟩

private lemma scaleStep_p_mono {n : ℕ} {g₀ C c₁ L_ω α : ℝ} (hα : 1 ≤ α) (d : ℕ) :
    (scaleStep n g₀ C c₁ L_ω α d).1 + 2 ≤ (scaleStep n g₀ C c₁ L_ω α (d + 1)).1 := by
  simp only [scaleStep]
  have hp_nn : 0 ≤ (scaleStep n g₀ C c₁ L_ω α d).1 := by
    induction d with
    | zero => simp only [scaleStep]; positivity
    | succ d' ih => simp only [scaleStep]; nlinarith
  have hmul : (scaleStep n g₀ C c₁ L_ω α d).1 + 1 ≤
      α * ((scaleStep n g₀ C c₁ L_ω α d).1 + 1) := by nlinarith
  have hr_nn : (0 : ℝ) ≤ (n - (d + 1) : ℕ) := Nat.cast_nonneg _
  linarith

private lemma scaleStep_p_le_of_le {n : ℕ} {g₀ C c₁ L_ω α : ℝ} (hα : 1 ≤ α)
    {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    (scaleStep n g₀ C c₁ L_ω α d₁).1 ≤ (scaleStep n g₀ C c₁ L_ω α d₂).1 := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hst := scaleStep_p_mono (n := n) (g₀ := g₀) (C := C) (c₁ := c₁) (L_ω := L_ω) hα m
    linarith

private lemma scaleStep_p_pos {n : ℕ} {g₀ C c₁ L_ω α : ℝ} (hα : 1 ≤ α) (d : ℕ) :
    2 * (n : ℝ) + 1 ≤ (scaleStep n g₀ C c₁ L_ω α d).1 := by
  simpa only [scaleStep] using scaleStep_p_le_of_le (n := n) (g₀ := g₀) (C := C) (c₁ := c₁)
    (L_ω := L_ω) hα (Nat.zero_le d)

private structure TrappingScales (n : ℕ) (g₀ C δ α c₁ L_ω r₂ K ρ_tr : ℝ) where
  p₁ : ℝ
  q_top : ℝ
  A₁ : ℝ
  R_geom : ℝ
  δ_fn : ℕ → ℝ
  η_fn : ℕ → ℝ
  budget : ℕ → ℝ
  hδ_pos : ∀ r, 0 < δ_fn r
  hη_pos : ∀ r, 0 < η_fn r
  hδ1_eq : (A₁ / 2) * K ^ (-p₁) = δ_fn 1 / 2
  hδ_step : ∀ r, 1 ≤ r → r ≤ n - 1 → δ_fn r ≤ (1 / 2) * δ_fn (r + 1)
  hδ_mono : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ n → δ_fn r₁ ≤ δ_fn r₂
  hη_le_one : ∀ r, 1 ≤ r → r ≤ n - 1 → η_fn r ≤ 1
  hη_le_δ : ∀ r, 1 ≤ r → r ≤ n - 1 → η_fn r ≤ δ
  h3η_δ : ∀ r, 1 ≤ r → r ≤ n - 1 → 3 * K * L_ω * η_fn r = (3 / 8) * δ_fn (r + 1)
  hGram_δ : ∀ r, 1 ≤ r → r ≤ n - 1 →
    ((n + 2).factorial : ℝ) * K ^ (2 * r + 1) * δ_fn r =
      (1 / 2) * min c₁ (C / 4) * (η_fn r) ^ α
  hGram_top : ((n + 2).factorial : ℝ) * K ^ (2 * n + 1) * δ_fn n = g₀ / 2
  hρ_δ1 : 2 * ρ_tr ≤ δ_fn 1 / (2 * K * L_ω)
  hρ_le_η : ∀ r, 1 ≤ r → r ≤ n - 1 → 2 * ρ_tr ≤ η_fn r
  hρ_steep : ∀ r, 1 ≤ r → r ≤ n - 1 → L_ω * ρ_tr ≤ (C / 4) * (η_fn r) ^ α
  hbudget_zero : budget 0 = ρ_tr
  hbudget_nonneg : ∀ r, 0 ≤ budget r
  hbudget_succ : ∀ r, budget (r + 1) = budget r + 3 * η_fn (r + 1)
  hbudget_mono : ∀ r₁ r₂, r₁ ≤ r₂ → budget r₁ ≤ budget r₂
  hbudget_top_le : budget (n - 1) ≤ R_geom * K ^ (-q_top)
  hbudget_top_r2 : budget (n - 1) ≤ r₂ / 2
  h2ρ_r2 : 2 * ρ_tr ≤ r₂ / 2

private lemma trapping_ind_proof
    {D U K₀ : Set (EuclideanSpace ℝ ι)} {h : EuclideanSpace ℝ ι → ℝ}
    {g₀ C δ α M₁ L_ω r₂ K ρ_tr T : ℝ}
    (hn : 2 ≤ Fintype.card ι) (hsteep : IsSteepOn h D U g₀ C δ α)
    (hM₁ : 0 ≤ M₁) (hL_ω : 0 < L_ω) (hr₂ : 0 < r₂)
    (hK_one : 1 ≤ K) (hρ_pos : 0 < ρ_tr) (hT : 0 ≤ T)
    (hU_thick : Metric.cthickening r₂ K₀ ⊆ U)
    (hgrad_bd : ∀ y ∈ Metric.cthickening r₂ K₀, ‖gradient h y‖ ≤ M₁)
    (hgrad_lip : ∀ y ∈ Metric.cthickening r₂ K₀, ∀ z ∈ Metric.cthickening r₂ K₀,
      ‖gradient h y - gradient h z‖ ≤ L_ω * ‖y - z‖)
    (S : TrappingScales (Fintype.card ι) g₀ C δ α
      (min (g₀ / 2) (g₀ * C / (8 * (M₁ + L_ω * δ + 1)))) L_ω r₂ K ρ_tr)
    {γ_I : ℝ → EuclideanSpace ℝ ι} (hcont : ContinuousOn γ_I (Set.Icc 0 T))
    (hinit : γ_I 0 ∈ K₀)
    (horacle : ∀ (M : Submodule ℝ (EuclideanSpace ℝ ι)) (t₀ t₁ : ℝ),
      0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ T →
      (∀ s ∈ Set.Icc t₀ t₁,
        γ_I s ∈ nonresonantZone h (Metric.cthickening r₂ K₀) M K ((S.A₁ / 2) * K ^ (-S.p₁))) →
      ∀ s ∈ Set.Icc t₀ t₁, ‖Mᗮ.starProjection (γ_I s - γ_I t₀)‖ ≤ ρ_tr) :
    ∀ t ∈ Set.Icc 0 T, ‖γ_I t - γ_I 0‖ ≤ S.R_geom * K ^ (-S.q_top) := by
  classical
  have hg₀ : 0 < g₀ := hsteep.1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_one
  let n : ℕ := Fintype.card ι
  let c₁ : ℝ := min (g₀ / 2) (g₀ * C / (8 * (M₁ + L_ω * δ + 1)))
  have hnorm_split : ∀ (M : Submodule ℝ (EuclideanSpace ℝ ι)) (v : EuclideanSpace ℝ ι),
      ‖v‖ ≤ ‖M.starProjection v‖ + ‖Mᗮ.starProjection v‖ := by
    intro M v
    have hdec : v = M.starProjection v + Mᗮ.starProjection v := by
      rw [Submodule.starProjection_orthogonal_val]; abel
    conv_lhs => rw [hdec]
    exact norm_add_le _ _
  have hinner_lip : ∀ {y z : EuclideanSpace ℝ ι} {k : ι → ℤ},
      y ∈ Metric.cthickening r₂ K₀ → z ∈ Metric.cthickening r₂ K₀ → intL1NormN k ≤ K →
      |⟪intVec k, gradient h y⟫_ℝ - ⟪intVec k, gradient h z⟫_ℝ| ≤ K * L_ω * ‖y - z‖ := by
    intro y z k hy hz hkK
    rw [← inner_sub_right]
    calc
      |⟪intVec k, gradient h y - gradient h z⟫_ℝ|
          ≤ ‖intVec k‖ * ‖gradient h y - gradient h z‖ := abs_real_inner_le_norm _ _
      _ ≤ K * (L_ω * ‖y - z‖) :=
        mul_le_mul ((norm_intVec_le_intL1Norm k).trans hkK) (hgrad_lip _ hy _ hz)
          (norm_nonneg _) hK_pos.le
      _ = K * L_ω * ‖y - z‖ := by ring
  have hfin_top : ∀ I ∈ Metric.cthickening r₂ K₀,
      Module.finrank ℝ (resonantSubspace (gradient h I) K (S.δ_fn (n - 1 + 1))) ≤ n - 1 := by
    intro I hI
    have hadd : n - 1 + 1 = n := by omega
    rw [hadd]
    have hω_ge : g₀ ≤ ‖gradient h I‖ := (hsteep.2.2.2.2.1 I (hU_thick hI)).1
    have hlt := finrank_resonantSubspace_lt_card hK_one (S.hδ_pos n).le hω_ge
      (by rw [S.hGram_top]; linarith)
    omega
  have hex_mult : ∀ I ∈ Metric.cthickening r₂ K₀,
      ∃ j : ℕ, Module.finrank ℝ (resonantSubspace (gradient h I) K (S.δ_fn (j + 1))) ≤ j :=
    fun I hI ↦ ⟨n - 1, hfin_top I hI⟩
  let mult : EuclideanSpace ℝ ι → ℕ := fun I ↦
    if hI : I ∈ Metric.cthickening r₂ K₀ then Nat.find (hex_mult I hI) else n
  have hmult_top : ∀ I ∈ Metric.cthickening r₂ K₀, mult I ≤ n - 1 := fun I hI ↦ by
    simp only [mult, hI, ↓reduceDIte]
    exact Nat.find_min' (hex_mult I hI) (hfin_top I hI)
  have hind : ∀ r, r ≤ n - 1 → ∀ t₀ ∈ Set.Icc 0 T,
      γ_I t₀ ∈ Metric.cthickening r₂ K₀ → mult (γ_I t₀) ≤ r →
      ‖γ_I t₀ - γ_I 0‖ + S.budget r ≤ r₂ / 2 →
      ∀ t ∈ Set.Icc t₀ T, ‖γ_I t - γ_I t₀‖ ≤ S.budget r := by
    intro r
    induction r with
    | zero =>
      intro _ t₀ ht₀ hI₀ hmult0 hbud0 t ht
      rw [S.hbudget_zero] at hbud0 ⊢
      by_contra hgt
      push Not at hgt
      let R : ℝ := min ((‖γ_I t - γ_I t₀‖ + ρ_tr) / 2) (2 * ρ_tr)
      have hρ_lt_R : ρ_tr < R := lt_min (by linarith) (by linarith)
      have hR_le_2ρ : R ≤ 2 * ρ_tr := min_le_right _ _
      have hcont_n : ContinuousOn (fun s ↦ ‖γ_I s - γ_I t₀‖) (Set.Icc t₀ T) :=
        ((hcont.mono (Set.Icc_subset_Icc_left ht₀.1)).sub continuousOn_const).norm
      have h0_lt : ‖γ_I t₀ - γ_I t₀‖ < R := by
        rw [sub_self, norm_zero]; exact lt_trans hρ_pos hρ_lt_R
      obtain ⟨t₁, ht₁_mem, ht₁_eq, hle_R⟩ := exists_first_ge_time hcont_n h0_lt
        ⟨t, ht, (min_le_left _ _).trans (by linarith)⟩
      have hbot0 : resonantSubspace (gradient h (γ_I t₀)) K (S.δ_fn 1) = ⊥ := by
        refine Submodule.finrank_eq_zero.mp ?_
        have hm : mult (γ_I t₀) = 0 := Nat.le_zero.mp hmult0
        simp only [mult, hI₀, ↓reduceDIte] at hm
        have hspec := Nat.find_spec (hex_mult (γ_I t₀) hI₀)
        rw [hm] at hspec; exact Nat.le_zero.mp hspec
      have hnr : ∀ s ∈ Set.Icc t₀ t₁,
          γ_I s ∈ nonresonantZone h (Metric.cthickening r₂ K₀) ⊥ K
            ((S.A₁ / 2) * K ^ (-S.p₁)) := by
        intro s hs
        have hs_thick : γ_I s ∈ Metric.cthickening r₂ K₀ := by
          refine Metric.mem_cthickening_of_dist_le (γ_I s) (γ_I 0) r₂ K₀ hinit ?_
          rw [dist_eq_norm]
          linarith [norm_sub_le_norm_sub_add_norm_sub (γ_I s) (γ_I t₀) (γ_I 0),
            hle_R s hs, S.h2ρ_r2]
        refine ⟨hs_thick, fun k hkK hk_not ↦ ?_⟩
        have hk_ge_δ1 : S.δ_fn 1 ≤ |⟪intVec k, gradient h (γ_I t₀)⟫_ℝ| := by
          by_contra hlt; push Not at hlt
          have hmem := intVec_mem_resonantSubspace hkK hlt
          rw [hbot0] at hmem; exact hk_not hmem
        have hdiff : |⟪intVec k, gradient h (γ_I s)⟫_ℝ - ⟪intVec k, gradient h (γ_I t₀)⟫_ℝ| ≤
            S.δ_fn 1 / 2 := by
          calc
            |⟪intVec k, gradient h (γ_I s)⟫_ℝ - ⟪intVec k, gradient h (γ_I t₀)⟫_ℝ|
                ≤ K * L_ω * ‖γ_I s - γ_I t₀‖ := hinner_lip hs_thick hI₀ hkK
            _ ≤ K * L_ω * (2 * ρ_tr) :=
              mul_le_mul_of_nonneg_left ((hle_R s hs).trans hR_le_2ρ) (by positivity)
            _ ≤ K * L_ω * (S.δ_fn 1 / (2 * K * L_ω)) :=
              mul_le_mul_of_nonneg_left S.hρ_δ1 (by positivity)
            _ = S.δ_fn 1 / 2 := by field_simp [hK_pos.ne', hL_ω.ne']
        have htri := abs_sub_abs_le_abs_sub ⟪intVec k, gradient h (γ_I t₀)⟫_ℝ
          ⟪intVec k, gradient h (γ_I s)⟫_ℝ
        rw [abs_sub_comm] at htri
        linarith [S.hδ1_eq]
      have hor := horacle ⊥ t₀ t₁ ht₀.1 ht₁_mem.1 ht₁_mem.2 hnr t₁ ⟨ht₁_mem.1, le_rfl⟩
      have htop_proj : ((⊥ : Submodule ℝ (EuclideanSpace ℝ ι))ᗮ).starProjection
          (γ_I t₁ - γ_I t₀) = γ_I t₁ - γ_I t₀ := by
        rw [Submodule.starProjection_eq_self_iff, Submodule.bot_orthogonal_eq_top]; trivial
      rw [htop_proj] at hor; linarith
    | succ r' ih =>
      intro hr_le t₀ ht₀ hI₀ hmult_le hbud t ht
      let r : ℕ := r' + 1
      by_cases hlt : mult (γ_I t₀) ≤ r'
      · have hbud' : ‖γ_I t₀ - γ_I 0‖ + S.budget r' ≤ r₂ / 2 := by
          linarith [S.hbudget_mono r' r (Nat.le_succ r')]
        exact (ih (by omega) t₀ ht₀ hI₀ hlt hbud' t ht).trans
          (S.hbudget_mono r' r (Nat.le_succ r'))
      · have hmult_eq : mult (γ_I t₀) = r := by omega
        have hfind_eq : Nat.find (hex_mult (γ_I t₀) hI₀) = r := by
          simp only [mult, hI₀, ↓reduceDIte] at hmult_eq; exact hmult_eq
        let M : Submodule ℝ (EuclideanSpace ℝ ι) :=
          resonantSubspace (gradient h (γ_I t₀)) K (S.δ_fn r)
        have hfin_ge : r ≤ Module.finrank ℝ M := by
          have hmin := Nat.find_min (hex_mult (γ_I t₀) hI₀) (m := r') (by omega)
          push Not at hmin; exact hmin
        have hfin_next_le :
            Module.finrank ℝ (resonantSubspace (gradient h (γ_I t₀)) K (S.δ_fn (r + 1))) ≤ r := by
          have hspec := Nat.find_spec (hex_mult (γ_I t₀) hI₀)
          rwa [hfind_eq] at hspec
        have hM_le_next : M ≤ resonantSubspace (gradient h (γ_I t₀)) K (S.δ_fn (r + 1)) :=
          resonantSubspace_mono (S.hδ_mono r (r + 1) (by omega) (Nat.le_succ r) (by omega))
        have hfin_M : Module.finrank ℝ M = r :=
          le_antisymm ((Submodule.finrank_mono hM_le_next).trans hfin_next_le) hfin_ge
        have hM_eq_next : M = resonantSubspace (gradient h (γ_I t₀)) K (S.δ_fn (r + 1)) :=
          Submodule.eq_of_le_of_finrank_eq hM_le_next
            (le_antisymm (Submodule.finrank_mono hM_le_next) (hfin_next_le.trans hfin_ge))
        have hball_thick : Metric.closedBall (γ_I t₀) (3 * S.η_fn r) ⊆
            Metric.cthickening r₂ K₀ := by
          intro y hy
          rw [Metric.mem_closedBall, dist_eq_norm] at hy
          refine Metric.mem_cthickening_of_dist_le y (γ_I 0) r₂ K₀ hinit ?_
          rw [dist_eq_norm]
          have h3η_bud : 3 * S.η_fn r ≤ S.budget r := by
            rw [S.hbudget_succ r']; linarith [S.hbudget_nonneg r']
          linarith [norm_sub_le_norm_sub_add_norm_sub y (γ_I t₀) (γ_I 0)]
        have hnot_M_ge : ∀ {k : ι → ℤ}, intL1NormN k ≤ K → intVec k ∉ M →
            S.δ_fn (r + 1) ≤ |⟪intVec k, gradient h (γ_I t₀)⟫_ℝ| := by
          intro k hkK hk_not
          by_contra hlt'; push Not at hlt'
          have hmem := intVec_mem_resonantSubspace hkK hlt'
          rw [← hM_eq_next] at hmem; exact hk_not hmem
        have hsubclaim : ∀ t₁ ∈ Set.Icc t₀ T,
            (∀ s ∈ Set.Icc t₀ t₁, ‖M.starProjection (γ_I s - γ_I t₀)‖ ≤ 2 * S.η_fn r) →
            ∀ s ∈ Set.Icc t₀ t₁, ‖Mᗮ.starProjection (γ_I s - γ_I t₀)‖ ≤ ρ_tr := by
          intro t₁ ht₁ hpar s_bad hs_bad
          by_contra hgt; push Not at hgt
          let R : ℝ := min ((‖Mᗮ.starProjection (γ_I s_bad - γ_I t₀)‖ + ρ_tr) / 2) (2 * ρ_tr)
          have hρ_lt_R : ρ_tr < R := lt_min (by linarith) (by linarith)
          have hR_le_η : R ≤ S.η_fn r :=
            (min_le_right _ _).trans (S.hρ_le_η r (by omega) (by omega))
          have hcont_perp : ContinuousOn (fun s ↦ ‖Mᗮ.starProjection (γ_I s - γ_I t₀)‖)
              (Set.Icc t₀ t₁) :=
            (Mᗮ.starProjection.continuous.comp_continuousOn
              ((hcont.mono (Set.Icc_subset_Icc ht₀.1 ht₁.2)).sub continuousOn_const)).norm
          have h0_lt : ‖Mᗮ.starProjection (γ_I t₀ - γ_I t₀)‖ < R := by
            rw [sub_self, map_zero, norm_zero]; exact lt_trans hρ_pos hρ_lt_R
          obtain ⟨t₂, ht₂_mem, ht₂_eq, hperp_R⟩ := exists_first_ge_time hcont_perp h0_lt
            ⟨s_bad, hs_bad, (min_le_left _ _).trans (by linarith)⟩
          have hnr : ∀ s ∈ Set.Icc t₀ t₂,
              γ_I s ∈ nonresonantZone h (Metric.cthickening r₂ K₀) M K
                ((S.A₁ / 2) * K ^ (-S.p₁)) := by
            intro s hs
            have hdist_3η : ‖γ_I s - γ_I t₀‖ ≤ 3 * S.η_fn r := by
              linarith [hnorm_split M (γ_I s - γ_I t₀), hpar s ⟨hs.1, hs.2.trans ht₂_mem.2⟩,
                hperp_R s hs]
            have hs_thick : γ_I s ∈ Metric.cthickening r₂ K₀ :=
              hball_thick (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hdist_3η)
            refine ⟨hs_thick, fun k hkK hk_not ↦ ?_⟩
            have hk_ge_next := hnot_M_ge hkK hk_not
            have hdiff : |⟪intVec k, gradient h (γ_I s)⟫_ℝ - ⟪intVec k, gradient h (γ_I t₀)⟫_ℝ| ≤
                (3 / 8) * S.δ_fn (r + 1) := by
              calc
                |⟪intVec k, gradient h (γ_I s)⟫_ℝ - ⟪intVec k, gradient h (γ_I t₀)⟫_ℝ|
                    ≤ K * L_ω * ‖γ_I s - γ_I t₀‖ := hinner_lip hs_thick hI₀ hkK
                _ ≤ K * L_ω * (3 * S.η_fn r) :=
                  mul_le_mul_of_nonneg_left hdist_3η (by positivity)
                _ = 3 * K * L_ω * S.η_fn r := by ring
                _ = (3 / 8) * S.δ_fn (r + 1) := S.h3η_δ r (by omega) (by omega)
            have htri := abs_sub_abs_le_abs_sub ⟪intVec k, gradient h (γ_I t₀)⟫_ℝ
              ⟪intVec k, gradient h (γ_I s)⟫_ℝ
            rw [abs_sub_comm] at htri
            have hδ1_le := S.hδ_mono 1 (r + 1) le_rfl (by omega) (by omega)
            linarith [S.hδ1_eq, S.hδ_pos (r + 1)]
          have hor := horacle M t₀ t₂ ht₀.1 ht₂_mem.1 (ht₂_mem.2.trans ht₁.2) hnr
            t₂ ⟨ht₂_mem.1, le_rfl⟩
          linarith
        by_cases hreach_any :
            ∃ s ∈ Set.Icc t₀ T, 2 * S.η_fn r ≤ ‖M.starProjection (γ_I s - γ_I t₀)‖
        · have hcont_par : ContinuousOn (fun s ↦ ‖M.starProjection (γ_I s - γ_I t₀)‖)
              (Set.Icc t₀ T) :=
            (M.starProjection.continuous.comp_continuousOn
              ((hcont.mono (Set.Icc_subset_Icc_left ht₀.1)).sub continuousOn_const)).norm
          have h0_par : ‖M.starProjection (γ_I t₀ - γ_I t₀)‖ < 2 * S.η_fn r := by
            rw [sub_self, map_zero, norm_zero]; exact mul_pos two_pos (S.hη_pos r)
          obtain ⟨t₁, ht₁_mem, ht₁_eq, hpar_le⟩ :=
            exists_first_ge_time hcont_par h0_par hreach_any
          have hperp_le := hsubclaim t₁ ht₁_mem hpar_le
          have hM_bot : M ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfin_M; omega
          have halign_r : ‖M.starProjection (gradient h (γ_I t₀))‖ ≤ c₁ * (S.η_fn r) ^ α := by
            have hbd := norm_starProjection_resonantSubspace_le (gradient h (γ_I t₀))
              hK_one (S.hδ_pos r).le
            change ‖M.starProjection (gradient h (γ_I t₀))‖ ≤ _ at hbd
            rw [hfin_M, S.hGram_δ r (by omega) (by omega)] at hbd
            have hc₁_pos : 0 < c₁ := by
              have hC := hsteep.2.1; have hδ := hsteep.2.2.1
              exact lt_min (by positivity) (by positivity)
            exact hbd.trans (mul_le_mul_of_nonneg_right
              (by linarith [min_le_left c₁ (C / 4)]) (Real.rpow_pos_of_pos (S.hη_pos r) α).le)
          obtain ⟨t_star, ht_star_mem, h3η_star, hgrad_star⟩ := exists_steep_escape_time
            hsteep hM₁ hL_ω (hU_thick hI₀) M hM_bot (S.hη_pos r)
            (S.hη_le_one r (by omega) (by omega)) (S.hη_le_δ r (by omega) (by omega))
            (by linarith [S.hρ_le_η r (by omega) (by omega)])
            (S.hρ_steep r (by omega) (by omega))
            (fun y hy ↦ hgrad_bd y (hball_thick hy))
            (fun y hy z hz ↦ hgrad_lip y (hball_thick hy) z (hball_thick hz))
            halign_r ht₁_mem.1 (hcont.mono (Set.Icc_subset_Icc ht₀.1 ht₁_mem.2))
            rfl hpar_le hperp_le ht₁_eq.ge
          have hI_star_thick : γ_I t_star ∈ Metric.cthickening r₂ K₀ :=
            hball_thick (by
              rw [Metric.mem_closedBall, dist_eq_norm]
              exact h3η_star t_star ⟨ht_star_mem.1, le_rfl⟩)
          let M_star : Submodule ℝ (EuclideanSpace ℝ ι) :=
            resonantSubspace (gradient h (γ_I t_star)) K (S.δ_fn r)
          have hM_star_le : M_star ≤ M := by
            refine Submodule.span_le.mpr ?_
            rintro x ⟨k, hkK, hk_lt, rfl⟩
            by_contra hk_not
            have hk_ge_next := hnot_M_ge hkK hk_not
            have hdiff :
                |⟪intVec k, gradient h (γ_I t_star)⟫_ℝ - ⟪intVec k, gradient h (γ_I t₀)⟫_ℝ| ≤
                  (3 / 8) * S.δ_fn (r + 1) := by
              calc
                |⟪intVec k, gradient h (γ_I t_star)⟫_ℝ - ⟪intVec k, gradient h (γ_I t₀)⟫_ℝ|
                    ≤ K * L_ω * ‖γ_I t_star - γ_I t₀‖ := hinner_lip hI_star_thick hI₀ hkK
                _ ≤ K * L_ω * (3 * S.η_fn r) :=
                  mul_le_mul_of_nonneg_left (h3η_star t_star ⟨ht_star_mem.1, le_rfl⟩)
                    (by positivity)
                _ = 3 * K * L_ω * S.η_fn r := by ring
                _ = (3 / 8) * S.δ_fn (r + 1) := S.h3η_δ r (by omega) (by omega)
            have htri := abs_sub_abs_le_abs_sub ⟪intVec k, gradient h (γ_I t₀)⟫_ℝ
              ⟪intVec k, gradient h (γ_I t_star)⟫_ℝ
            rw [abs_sub_comm] at htri
            linarith [S.hδ_step r (by omega) (by omega), S.hδ_pos (r + 1)]
          have hfin_star_lt : Module.finrank ℝ M_star < r := by
            have hle_r : Module.finrank ℝ M_star ≤ r := by
              rw [← hfin_M]; exact Submodule.finrank_mono hM_star_le
            by_contra hnot_lt
            have heq_r : Module.finrank ℝ M_star = r := le_antisymm hle_r (by omega)
            have hM_star_eq : M_star = M :=
              Submodule.eq_of_le_of_finrank_eq hM_star_le (heq_r.trans hfin_M.symm)
            have hbd_star := norm_starProjection_resonantSubspace_le (gradient h (γ_I t_star))
              hK_one (S.hδ_pos r).le
            change ‖M_star.starProjection (gradient h (γ_I t_star))‖ ≤ _ at hbd_star
            rw [heq_r, hM_star_eq, S.hGram_δ r (by omega) (by omega)] at hbd_star
            have hpow_pos : 0 < (S.η_fn r) ^ α := Real.rpow_pos_of_pos (S.hη_pos r) α
            have hC_pos : 0 < C := hsteep.2.1
            nlinarith [min_le_right c₁ (C / 4)]
          have hmult_star : mult (γ_I t_star) ≤ r' := by
            simp only [mult, hI_star_thick, ↓reduceDIte]
            exact Nat.find_min' (hex_mult (γ_I t_star) hI_star_thick) (by
              change Module.finrank ℝ M_star ≤ r'; omega)
          have hbud_star : ‖γ_I t_star - γ_I 0‖ + S.budget r' ≤ r₂ / 2 := by
            linarith [norm_sub_le_norm_sub_add_norm_sub (γ_I t_star) (γ_I t₀) (γ_I 0),
              h3η_star t_star ⟨ht_star_mem.1, le_rfl⟩, S.hbudget_succ r']
          rcases le_or_gt t t_star with hle_star | hgt_star
          · rw [S.hbudget_succ r']
            linarith [h3η_star t ⟨ht.1, hle_star⟩, S.hbudget_nonneg r']
          · have hih := ih (by omega) t_star
              ⟨ht₀.1.trans ht_star_mem.1, ht_star_mem.2.trans ht₁_mem.2⟩
              hI_star_thick hmult_star hbud_star t ⟨hgt_star.le, ht.2⟩
            rw [S.hbudget_succ r']
            linarith [norm_sub_le_norm_sub_add_norm_sub (γ_I t) (γ_I t_star) (γ_I t₀),
              h3η_star t_star ⟨ht_star_mem.1, le_rfl⟩]
        · push Not at hreach_any
          have hpar_all : ∀ s ∈ Set.Icc t₀ T,
              ‖M.starProjection (γ_I s - γ_I t₀)‖ ≤ 2 * S.η_fn r :=
            fun s hs ↦ (hreach_any s hs).le
          have hperp_all := hsubclaim T ⟨ht₀.2, le_rfl⟩ hpar_all t ht
          have h3η_le : ‖γ_I t - γ_I t₀‖ ≤ 3 * S.η_fn r := by
            linarith [hnorm_split M (γ_I t - γ_I t₀), hpar_all t ht,
              S.hρ_le_η r (by omega) (by omega)]
          rw [S.hbudget_succ r']
          linarith [S.hbudget_nonneg r']
  intro t ht
  have h0_thick : γ_I 0 ∈ Metric.cthickening r₂ K₀ :=
    Metric.self_subset_cthickening (E := K₀) hinit
  have hres := hind (n - 1) le_rfl 0 ⟨le_rfl, hT⟩ h0_thick (hmult_top _ h0_thick)
    (by simpa [sub_self, norm_zero] using S.hbudget_top_r2) t ht
  exact hres.trans S.hbudget_top_le

/-- Existence of a pure-power-law scale ladder for steep Nekhoroshev trapping in dimension
$|\iota| \ge 2$. Turns an abstract $M$-nonresonant transverse-drift oracle into forward-time
action confinement `‖γ_I t - γ_I 0‖ ≤ R_geom * K ^ (-q_top)` for all $K \ge K_{\min}$. -/
theorem nekhoroshev_geometric_trapping
    {D U K₀ : Set (EuclideanSpace ℝ ι)} {h : EuclideanSpace ℝ ι → ℝ}
    {g₀ C δ α M₁ L_ω r₂ : ℝ}
    (hn : 2 ≤ Fintype.card ι)
    (hsteep : IsSteepOn h D U g₀ C δ α)
    (hM₁ : 0 ≤ M₁) (hL_ω : 0 < L_ω) (hr₂ : 0 < r₂)
    (hU_thick : Metric.cthickening r₂ K₀ ⊆ U)
    (hgrad_bd : ∀ y ∈ Metric.cthickening r₂ K₀, ‖gradient h y‖ ≤ M₁)
    (hgrad_lip : ∀ y ∈ Metric.cthickening r₂ K₀, ∀ z ∈ Metric.cthickening r₂ K₀,
      ‖gradient h y - gradient h z‖ ≤ L_ω * ‖y - z‖) :
    ∃ (p₁ q_top A₁ R_geom K_min : ℝ),
      0 < p₁ ∧ 0 < q_top ∧ 0 < A₁ ∧ 0 < R_geom ∧ 1 ≤ K_min ∧
      ∀ K : ℝ, K_min ≤ K →
        ∀ ρ_tr : ℝ, 0 < ρ_tr → ρ_tr ≤ (A₁ / (4 * L_ω)) * K ^ (-(p₁ + 1)) →
          ∀ (T : ℝ), 0 ≤ T → ∀ (γ_I : ℝ → EuclideanSpace ℝ ι),
            ContinuousOn γ_I (Set.Icc 0 T) →
            γ_I 0 ∈ K₀ →
            (∀ (M : Submodule ℝ (EuclideanSpace ℝ ι)) (t₀ t₁ : ℝ),
              0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ T →
              (∀ s ∈ Set.Icc t₀ t₁,
                γ_I s ∈ nonresonantZone h (Metric.cthickening r₂ K₀) M K
                  ((A₁ / 2) * K ^ (-p₁))) →
              ∀ s ∈ Set.Icc t₀ t₁, ‖Mᗮ.starProjection (γ_I s - γ_I t₀)‖ ≤ ρ_tr) →
            ∀ t ∈ Set.Icc 0 T, ‖γ_I t - γ_I 0‖ ≤ R_geom * K ^ (-q_top) := by
  have ⟨hg₀, hC, hδ, hα, _, _⟩ := hsteep
  let n : ℕ := Fintype.card ι
  let c₁ : ℝ := min (g₀ / 2) (g₀ * C / (8 * (M₁ + L_ω * δ + 1)))
  have hc₁ : 0 < c₁ := lt_min (by positivity) (by positivity)
  let step := scaleStep n g₀ C c₁ L_ω α
  let p : ℕ → ℝ := fun r ↦ (step (n - r)).1
  let q : ℕ → ℝ := fun r ↦ (step (n - r)).2.1
  let A : ℕ → ℝ := fun r ↦ (step (n - r)).2.2.1
  let B : ℕ → ℝ := fun r ↦ (step (n - r)).2.2.2
  have hA_pos : ∀ r, 0 < A r := fun r ↦ (scaleStep_pos hg₀ hC hc₁ hL_ω (n - r)).1
  have hB_pos : ∀ r, 0 < B r := fun r ↦ (scaleStep_pos hg₀ hC hc₁ hL_ω (n - r)).2
  have hp_pos : ∀ r, 2 * (n : ℝ) + 1 ≤ p r := fun r ↦ scaleStep_p_pos hα (n - r)
  have hq_eq : ∀ r, r < n → q r = p (r + 1) + 1 := by
    intro r hr
    have hsub : n - r = (n - (r + 1)) + 1 := by omega
    simp only [q, p, step, hsub, scaleStep]
  have hB_eq : ∀ r, r < n → B r = A (r + 1) / (8 * L_ω) := by
    intro r hr
    have hsub : n - r = (n - (r + 1)) + 1 := by omega
    simp only [B, A, step, hsub, scaleStep]
  have hp_eq : ∀ r, r < n → p r = 2 * (r : ℝ) + 1 + α * q r := by
    intro r hr
    have hsub : n - r = (n - (r + 1)) + 1 := by omega
    have hsub2 : n - ((n - (r + 1)) + 1) = r := by omega
    simp only [p, q, step, hsub, scaleStep, hsub2]
  have hA_eq : ∀ r, r < n →
      A r = (min c₁ (C / 4) / (2 * ((n + 2).factorial : ℝ))) * B r ^ α := by
    intro r hr
    have hsub : n - r = (n - (r + 1)) + 1 := by omega
    simp only [A, B, step, hsub, scaleStep]
  have hp_step : ∀ r, r < n → p (r + 1) + 2 ≤ p r := by
    intro r hr
    have hsub : n - r = (n - (r + 1)) + 1 := by omega
    simpa only [p, step, hsub] using
      scaleStep_p_mono (n := n) (g₀ := g₀) (C := C) (c₁ := c₁) (L_ω := L_ω) hα (n - (r + 1))
  have hp_anti : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ ≤ n → p r₂ ≤ p r₁ := fun r₁ r₂ h12 h2n ↦
    scaleStep_p_le_of_le hα (by omega)
  let p₁ : ℝ := p 1
  let q_top : ℝ := q (n - 1)
  let A₁ : ℝ := A 1
  let R_geom : ℝ := 1 + 3 * ∑ r ∈ Finset.Icc 1 (n - 1), B r
  have hp₁_pos : 0 < p₁ := by linarith [hp_pos 1]
  have hq_top_eq : q_top = p n + 1 := by
    have hadd : n - 1 + 1 = n := by omega
    simpa [q_top, hadd] using hq_eq (n - 1) (by omega)
  have hq_top_pos : 0 < q_top := by rw [hq_top_eq]; linarith [hp_pos n]
  have hA₁_pos : 0 < A₁ := hA_pos 1
  have hR_geom_pos : 0 < R_geom := by
    have hsum : 0 ≤ ∑ r ∈ Finset.Icc 1 (n - 1), B r :=
      Finset.sum_nonneg fun r _ ↦ (hB_pos r).le
    dsimp only [R_geom]; linarith
  let η_cap : ℝ := min 1 (min δ (r₂ / 8))
  have hη_cap_pos : 0 < η_cap := lt_min zero_lt_one (lt_min hδ (by positivity))
  let M_ratio : ℝ :=
    max 1
      (max ((2 * R_geom) / r₂)
        (max (A₁ / (2 * L_ω))
          (Finset.sup' (Finset.Icc 1 (n - 1)) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
            fun r ↦ max (2 * A r / A (r + 1))
              (max (B r / η_cap)
                (max (A₁ / (2 * L_ω * B r))
                  (A₁ / (C * B r ^ α)))))))
  let K_min : ℝ := M_ratio + 1
  have hK_min_ge_one : 1 ≤ K_min := by
    have h1 : 1 ≤ M_ratio := le_max_left _ _
    dsimp only [K_min]; linarith
  refine ⟨p₁, q_top, A₁, R_geom, K_min, hp₁_pos, hq_top_pos, hA₁_pos, hR_geom_pos,
    hK_min_ge_one, ?_⟩
  intro K hK_ge ρ_tr hρ_pos hρ_le T hT γ_I hcont hinit horacle
  have hK_one : 1 ≤ K := hK_min_ge_one.trans hK_ge
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_one
  have hM_le_K : M_ratio ≤ K := by dsimp only [K_min] at hK_ge; linarith
  let δ_fn : ℕ → ℝ := fun r ↦ A r * K ^ (-p r)
  let η_fn : ℕ → ℝ := fun r ↦ B r * K ^ (-q r)
  have hδ_pos : ∀ r, 0 < δ_fn r := fun r ↦ mul_pos (hA_pos r) (Real.rpow_pos_of_pos hK_pos _)
  have hη_pos : ∀ r, 0 < η_fn r := fun r ↦ mul_pos (hB_pos r) (Real.rpow_pos_of_pos hK_pos _)
  have hsup_le : ∀ r, 1 ≤ r → r ≤ n - 1 →
      max (2 * A r / A (r + 1))
        (max (B r / η_cap)
          (max (A₁ / (2 * L_ω * B r))
            (A₁ / (C * B r ^ α)))) ≤ K := by
    intro r hr1 hrn
    have hmem : r ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hr1, hrn⟩
    have h1 := Finset.le_sup' (f := fun r ↦ max (2 * A r / A (r + 1))
      (max (B r / η_cap) (max (A₁ / (2 * L_ω * B r)) (A₁ / (C * B r ^ α))))) hmem
    exact h1.trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hM_le_K)))
  have hδ_step : ∀ r, 1 ≤ r → r ≤ n - 1 → δ_fn r ≤ (1 / 2) * δ_fn (r + 1) := by
    intro r hr1 hrn
    have hrat : 2 * A r / A (r + 1) ≤ K := (le_max_left _ _).trans (hsup_le r hr1 hrn)
    have hA_le : 2 * A r ≤ A (r + 1) * K := by
      rw [div_le_iff₀ (hA_pos (r + 1))] at hrat; linarith
    have hp_diff : 1 ≤ p r - p (r + 1) := by linarith [hp_step r (by omega)]
    have hpow : K ^ (-p r) ≤ K ^ (-1 : ℝ) * K ^ (-p (r + 1)) := by
      rw [← Real.rpow_add hK_pos]
      exact Real.rpow_le_rpow_of_exponent_le hK_one (by linarith)
    dsimp only [δ_fn]
    calc
      A r * K ^ (-p r) ≤ A r * (K ^ (-1 : ℝ) * K ^ (-p (r + 1))) :=
        mul_le_mul_of_nonneg_left hpow (hA_pos r).le
      _ = (A r / K) * K ^ (-p (r + 1)) := by rw [Real.rpow_neg_one]; ring
      _ ≤ ((1 / 2) * A (r + 1)) * K ^ (-p (r + 1)) := by
        have hdiv : A r / K ≤ (1 / 2) * A (r + 1) := by rw [div_le_iff₀ hK_pos]; linarith
        exact mul_le_mul_of_nonneg_right hdiv (Real.rpow_pos_of_pos hK_pos _).le
      _ = (1 / 2) * (A (r + 1) * K ^ (-p (r + 1))) := by ring
  have hδ_mono : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ n → δ_fn r₁ ≤ δ_fn r₂ := by
    intro r₁ r₂ hr1 h12
    induction h12 with
    | refl => intro _; exact le_rfl
    | @step m hm ih =>
      intro hm1
      have hst := hδ_step m (le_trans hr1 hm) (by omega)
      linarith [ih (by omega), hδ_pos (m + 1)]
  have hη_le_cap : ∀ r, 1 ≤ r → r ≤ n - 1 → η_fn r ≤ η_cap := by
    intro r hr1 hrn
    have hrat : B r / η_cap ≤ K :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (hsup_le r hr1 hrn)
    have hB_le : B r ≤ η_cap * K := by rw [div_le_iff₀ hη_cap_pos] at hrat; linarith
    have hq_ge1 : 1 ≤ q r := by rw [hq_eq r (by omega)]; linarith [hp_pos (r + 1)]
    have hpow : K ^ (-q r) ≤ K ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK_one (by linarith)
    dsimp only [η_fn]
    calc
      B r * K ^ (-q r) ≤ (η_cap * K) * K ^ (-1 : ℝ) :=
        mul_le_mul hB_le hpow (Real.rpow_pos_of_pos hK_pos _).le (by positivity)
      _ = η_cap := by rw [Real.rpow_neg_one]; field_simp [hK_pos.ne']
  have h3η_δ : ∀ r, 1 ≤ r → r ≤ n - 1 → 3 * K * L_ω * η_fn r = (3 / 8) * δ_fn (r + 1) := by
    intro r hr1 hrn
    dsimp only [η_fn, δ_fn]
    rw [hB_eq r (by omega), hq_eq r (by omega), neg_add, Real.rpow_add hK_pos, Real.rpow_neg_one]
    field_simp [hK_pos.ne', hL_ω.ne']
  have hGram_δ : ∀ r, 1 ≤ r → r ≤ n - 1 →
      ((n + 2).factorial : ℝ) * K ^ (2 * r + 1) * δ_fn r =
        (1 / 2) * min c₁ (C / 4) * (η_fn r) ^ α := by
    intro r hr1 hrn
    dsimp only [δ_fn, η_fn]
    rw [hA_eq r (by omega), hp_eq r (by omega), Real.mul_rpow (hB_pos r).le
      (Real.rpow_pos_of_pos hK_pos _).le, ← Real.rpow_mul hK_pos.le]
    have hpow_nat : K ^ (2 * r + 1) = K ^ (2 * (r : ℝ) + 1) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [hpow_nat]
    have hcomb : K ^ (2 * (r : ℝ) + 1) * K ^ (-(2 * (r : ℝ) + 1 + α * q r)) =
        K ^ (-q r * α) := by
      rw [← Real.rpow_add hK_pos]; congr 1; ring
    have hfac_ne : (((n + 2).factorial : ℝ)) ≠ 0 := by positivity
    calc
      ((n + 2).factorial : ℝ) * K ^ (2 * (r : ℝ) + 1) *
          (min c₁ (C / 4) / (2 * ((n + 2).factorial : ℝ)) * B r ^ α *
            K ^ (-(2 * (r : ℝ) + 1 + α * q r)))
          = (1 / 2) * min c₁ (C / 4) * B r ^ α *
              (K ^ (2 * (r : ℝ) + 1) * K ^ (-(2 * (r : ℝ) + 1 + α * q r))) := by
        field_simp [hfac_ne]
      _ = (1 / 2) * min c₁ (C / 4) * (B r ^ α * K ^ (-q r * α)) := by
        rw [hcomb]; ring
  have hGram_top : ((n + 2).factorial : ℝ) * K ^ (2 * n + 1) * δ_fn n = g₀ / 2 := by
    dsimp only [δ_fn, A, p, step]
    rw [Nat.sub_self n]
    simp only [scaleStep]
    have hpow_nat : K ^ (2 * n + 1) = K ^ (2 * (n : ℝ) + 1) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [hpow_nat]
    have hcancel : K ^ (2 * (n : ℝ) + 1) * K ^ (-(2 * (n : ℝ) + 1)) = 1 := by
      rw [← Real.rpow_add hK_pos, add_neg_cancel, Real.rpow_zero]
    have hfac_ne : (((n + 2).factorial : ℝ)) ≠ 0 := by positivity
    calc
      ((n + 2).factorial : ℝ) * K ^ (2 * (n : ℝ) + 1) *
          (g₀ / (2 * ((n + 2).factorial : ℝ)) * K ^ (-(2 * (n : ℝ) + 1)))
          = (g₀ / 2) * (K ^ (2 * (n : ℝ) + 1) * K ^ (-(2 * (n : ℝ) + 1))) := by
        field_simp [hfac_ne]
      _ = g₀ / 2 := by rw [hcancel, mul_one]
  have hρ_δ1 : 2 * ρ_tr ≤ δ_fn 1 / (2 * K * L_ω) := by
    dsimp only [δ_fn]
    have hpow : K ^ (-(p₁ + 1)) = K ^ (-p 1) / K := by
      dsimp only [p₁]
      rw [neg_add, Real.rpow_add hK_pos, Real.rpow_neg_one, div_eq_mul_inv]
    calc
      2 * ρ_tr ≤ 2 * ((A₁ / (4 * L_ω)) * K ^ (-(p₁ + 1))) := by linarith
      _ = A 1 * K ^ (-p 1) / (2 * K * L_ω) := by
        rw [hpow]; dsimp only [A₁]; field_simp [hK_pos.ne', hL_ω.ne']; ring
  have hρ_le_qtop : ρ_tr ≤ K ^ (-q_top) := by
    have hrat : A₁ / (2 * L_ω) ≤ K :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans hM_le_K)
    have hA_le : A₁ / (4 * L_ω) ≤ K := by
      have hpos : 0 < A₁ / (4 * L_ω) := div_pos hA₁_pos (by positivity)
      have hhalf : A₁ / (4 * L_ω) = (1 / 2) * (A₁ / (2 * L_ω)) := by ring
      linarith
    have hexp : -(p₁ + 1) + 1 ≤ -q_top := by
      rw [hq_top_eq]
      have hstep := hp_step (n - 1) (by omega)
      have hadd : n - 1 + 1 = n := by omega
      rw [hadd] at hstep
      have hanti := hp_anti 1 (n - 1) (by omega) (by omega)
      dsimp only [p₁]; linarith
    calc
      ρ_tr ≤ (A₁ / (4 * L_ω)) * K ^ (-(p₁ + 1)) := hρ_le
      _ ≤ K * K ^ (-(p₁ + 1)) :=
        mul_le_mul_of_nonneg_right hA_le (Real.rpow_pos_of_pos hK_pos _).le
      _ = K ^ (-(p₁ + 1) + 1) := by rw [Real.rpow_add hK_pos, Real.rpow_one, mul_comm]
      _ ≤ K ^ (-q_top) := Real.rpow_le_rpow_of_exponent_le hK_one hexp
  have hρ_le_η : ∀ r, 1 ≤ r → r ≤ n - 1 → 2 * ρ_tr ≤ η_fn r := by
    intro r hr1 hrn
    have hrat : A₁ / (2 * L_ω * B r) ≤ K :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
        (hsup_le r hr1 hrn)
    have hA_le : A₁ / (2 * L_ω) ≤ B r * K := by
      have h1 := (div_le_iff₀ (mul_pos (by positivity) (hB_pos r))).mp hrat
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * L_ω)]
      linarith
    have hexp : -(p₁ + 1) + 1 ≤ -q r := by
      rw [hq_eq r (by omega)]
      have hstep := hp_step r (by omega)
      have hanti := hp_anti 1 r hr1 (by omega)
      dsimp only [p₁]; linarith
    dsimp only [η_fn]
    calc
      2 * ρ_tr ≤ 2 * ((A₁ / (4 * L_ω)) * K ^ (-(p₁ + 1))) := by linarith
      _ = (A₁ / (2 * L_ω)) * K ^ (-(p₁ + 1)) := by ring
      _ ≤ (B r * K) * K ^ (-(p₁ + 1)) :=
        mul_le_mul_of_nonneg_right hA_le (Real.rpow_pos_of_pos hK_pos _).le
      _ = B r * K ^ (-(p₁ + 1) + 1) := by rw [Real.rpow_add hK_pos, Real.rpow_one]; ring
      _ ≤ B r * K ^ (-q r) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK_one hexp) (hB_pos r).le
  have hρ_steep : ∀ r, 1 ≤ r → r ≤ n - 1 → L_ω * ρ_tr ≤ (C / 4) * (η_fn r) ^ α := by
    intro r hr1 hrn
    have hrat : A₁ / (C * B r ^ α) ≤ K :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
        (hsup_le r hr1 hrn)
    have hA_le : A₁ / 4 ≤ (C / 4) * B r ^ α * K := by
      have h1 := (div_le_iff₀ (mul_pos hC (Real.rpow_pos_of_pos (hB_pos r) α))).mp hrat
      linarith
    have hexp : -(p₁ + 1) + 1 ≤ -q r * α := by
      have hpr := hp_eq r (by omega)
      have hanti := hp_anti 1 r hr1 (by omega)
      dsimp only [p₁]; nlinarith
    dsimp only [η_fn]
    rw [Real.mul_rpow (hB_pos r).le (Real.rpow_pos_of_pos hK_pos _).le,
      ← Real.rpow_mul hK_pos.le]
    have hCB_nn : 0 ≤ (C / 4) * B r ^ α :=
      mul_nonneg (by positivity) (Real.rpow_pos_of_pos (hB_pos r) α).le
    calc
      L_ω * ρ_tr ≤ L_ω * ((A₁ / (4 * L_ω)) * K ^ (-(p₁ + 1))) :=
        mul_le_mul_of_nonneg_left hρ_le hL_ω.le
      _ = (A₁ / 4) * K ^ (-(p₁ + 1)) := by field_simp [hL_ω.ne']
      _ ≤ ((C / 4) * B r ^ α * K) * K ^ (-(p₁ + 1)) :=
        mul_le_mul_of_nonneg_right hA_le (Real.rpow_pos_of_pos hK_pos _).le
      _ = (C / 4) * B r ^ α * K ^ (-(p₁ + 1) + 1) := by
        rw [Real.rpow_add hK_pos, Real.rpow_one]; ring
      _ ≤ (C / 4) * B r ^ α * K ^ (-q r * α) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK_one hexp) hCB_nn
      _ = (C / 4) * (B r ^ α * K ^ (-q r * α)) := by ring
  let budget : ℕ → ℝ := fun r ↦ ρ_tr + 3 * ∑ j ∈ Finset.Icc 1 r, η_fn j
  have hbudget_top_le : budget (n - 1) ≤ R_geom * K ^ (-q_top) := by
    dsimp only [budget, R_geom]
    have hsum_le : ∑ j ∈ Finset.Icc 1 (n - 1), η_fn j ≤
        (∑ j ∈ Finset.Icc 1 (n - 1), B j) * K ^ (-q_top) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
      have hq_ge : q_top ≤ q j := by
        rw [hq_top_eq, hq_eq j (by omega)]
        linarith [hp_anti (j + 1) n (by omega) le_rfl]
      dsimp only [η_fn]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hK_one (by linarith)) (hB_pos j).le
    nlinarith
  have hR_geom_le_r2 : R_geom * K ^ (-q_top) ≤ r₂ / 2 := by
    have hrat : (2 * R_geom) / r₂ ≤ K :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hM_le_K
    have hR_le : 2 * R_geom ≤ r₂ * K := by rw [div_le_iff₀ hr₂] at hrat; linarith
    have hq_ge1 : 1 ≤ q_top := by linarith [hq_top_eq, hp_pos n]
    have hpow : K ^ (-q_top) ≤ K ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK_one (by linarith)
    calc
      R_geom * K ^ (-q_top) ≤ ((r₂ / 2) * K) * K ^ (-1 : ℝ) :=
        mul_le_mul (by linarith) hpow (Real.rpow_pos_of_pos hK_pos _).le (by positivity)
      _ = r₂ / 2 := by rw [Real.rpow_neg_one]; field_simp [hK_pos.ne']
  let scales : TrappingScales (Fintype.card ι) g₀ C δ α
      (min (g₀ / 2) (g₀ * C / (8 * (M₁ + L_ω * δ + 1)))) L_ω r₂ K ρ_tr :=
    { p₁ := p₁
      q_top := q_top
      A₁ := A₁
      R_geom := R_geom
      δ_fn := δ_fn
      η_fn := η_fn
      budget := budget
      hδ_pos := hδ_pos
      hη_pos := hη_pos
      hδ1_eq := by dsimp only [δ_fn, A₁, p₁]; ring
      hδ_step := hδ_step
      hδ_mono := hδ_mono
      hη_le_one := fun r h1 h2 ↦ (hη_le_cap r h1 h2).trans (min_le_left _ _)
      hη_le_δ := fun r h1 h2 ↦
        (hη_le_cap r h1 h2).trans ((min_le_right _ _).trans (min_le_left _ _))
      h3η_δ := h3η_δ
      hGram_δ := hGram_δ
      hGram_top := hGram_top
      hρ_δ1 := hρ_δ1
      hρ_le_η := hρ_le_η
      hρ_steep := hρ_steep
      hbudget_zero := by simp [budget]
      hbudget_nonneg := fun r ↦ by
        dsimp only [budget]
        have hsum := Finset.sum_nonneg fun j (_ : j ∈ Finset.Icc 1 r) ↦ (hη_pos j).le
        linarith
      hbudget_succ := fun r ↦ by
        dsimp only [budget]
        have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        ring
      hbudget_mono := fun r₁ r₂ h12 ↦ by
        dsimp only [budget]
        have hsub : Finset.Icc 1 r₁ ⊆ Finset.Icc 1 r₂ := Finset.Icc_subset_Icc_right h12
        linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (hη_pos j).le]
      hbudget_top_le := hbudget_top_le
      hbudget_top_r2 := hbudget_top_le.trans hR_geom_le_r2
      h2ρ_r2 := by
        have h1 : 2 * ρ_tr ≤ η_fn 1 := hρ_le_η 1 le_rfl (by omega)
        have h2 : η_fn 1 ≤ η_cap := hη_le_cap 1 le_rfl (by omega)
        have h3 : η_cap ≤ r₂ / 8 := (min_le_right _ _).trans (min_le_right _ _)
        linarith }
  exact trapping_ind_proof hn hsteep hM₁ hL_ω hr₂ hK_one hρ_pos hT hU_thick hgrad_bd hgrad_lip
    scales hcont hinit horacle

end GeometricTrapping

end Dynamics
