module

public import PaperLib.NumberTheory.DifferingDegreeForms.Defs

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Davenport's Geometry-of-Numbers Shrinking Lemma

This module proves Davenport's geometry-of-numbers shrinking lemma for symmetric real matrices
(H. Davenport, *Analytic Methods for Diophantine Equations and Diophantine Inequalities*, 2nd ed.,
Cambridge University Press, 2005, Lemma 12.6; B. J. Birch, *Forms in many variables*,
Proc. R. Soc. Lond. A 265 (1962), 245--263, Lemma 2.3) under standard Lean axioms.

Given a symmetric $n \times n$ real matrix $L$, bounds $B > 0$, $0 < \delta \le 1/2$ with
$B \delta \le 2$, and a shrinking ratio $0 < \tau \le 1$, we embed the Diophantine count set
$\{u \in \mathbb{Z}^n : |u|_\infty < B,\ \|L u\|_\infty < \delta\}$ into a $2n$-dimensional
symplectically self-dual Euclidean lattice $\Lambda \subset \mathbb{R}^{2n}$. A greedy finite
minimization constructs linearly independent successive-minimum vectors $v_0, \dots, v_{2n-1}$
of $\Lambda$; symplectic self-duality implies $\|v_i\|_2 \ge 1$ for all $i \ge n$, Gram--Schmidt
box packing bounds $|\Lambda \cap \overline{B}_2(R)|$ from above, and integer combinations of
$v_0, \dots, v_{2n-1}$ bound $|\Lambda \cap B_2(\tau R)|$ from below.

## Main definitions

- `PaperLib.NumberTheory.DifferingDegreeForms.symmMatrixTorusFinset`: the finite set of integer
  vectors $u \in \mathbb{Z}^n$ with $|u_i| < B$ and $\| (L u)_j \|_{\mathbb{T}} < \delta$.

## Main results

- `PaperLib.NumberTheory.DifferingDegreeForms.card_symmMatrixTorusFinset_le_shrunk`: Davenport's
  shrinking inequality
  $\#S(L; B, \delta) \le C_n \tau^{-n} \#S(L; \tau B, \tau \delta)$ for every symmetric
  $n \times n$ real matrix $L$.

## References

- H. Davenport, *Analytic Methods for Diophantine Equations and Diophantine Inequalities*, 2nd ed.
  (edited by T. D. Browning), Cambridge University Press, 2005, Lemma 12.6,
  DOI `10.1017/CBO9780511542893`.
- B. J. Birch, *Forms in many variables*, Proc. R. Soc. Lond. A 265 (1962), no. 1321, 245--263,
  Lemma 2.3, DOI `10.1098/rspa.1962.0007`.

## Tags

geometry of numbers, shrinking lemma, successive minima, Davenport, Birch
-/

public section

open Finset MeasureTheory

namespace PaperLib.NumberTheory.Analytic.DifferingDegreeForms

/-- The finite set of integer vectors `u : Fin n → ℤ` satisfying `|(u i : ℝ)| < B` for all `i`
and `‖((∑ i, L j i * (u i : ℝ) : ℝ) : UnitAddCircle)‖ < δ` for all `j`. -/
noncomputable def symmMatrixTorusFinset {n : ℕ} (L : Fin n → Fin n → ℝ) (B δ : ℝ) :
    Finset (Fin n → ℤ) :=
  let M : ℤ := ⌈B⌉
  (Fintype.piFinset fun _ : Fin n ↦ Icc (-M) M).filter fun u ↦
    (∀ i : Fin n, |(u i : ℝ)| < B) ∧
    (∀ j : Fin n, ‖((∑ i : Fin n, L j i * (u i : ℝ) : ℝ) : UnitAddCircle)‖ < δ)

/-- Membership characterization for `symmMatrixTorusFinset`. -/
@[simp, grind =]
theorem mem_symmMatrixTorusFinset {n : ℕ} {L : Fin n → Fin n → ℝ} {B δ : ℝ} {u : Fin n → ℤ} :
    u ∈ symmMatrixTorusFinset L B δ ↔
      (∀ i : Fin n, |(u i : ℝ)| < B) ∧
      (∀ j : Fin n, ‖((∑ i : Fin n, L j i * (u i : ℝ) : ℝ) : UnitAddCircle)‖ < δ) := by
  simp only [symmMatrixTorusFinset, mem_filter, Fintype.mem_piFinset, mem_Icc,
    and_iff_right_iff_imp]
  rintro ⟨hB, _⟩ i
  have hlt := hB i
  rw [abs_lt] at hlt
  have hceil : B ≤ (⌈B⌉ : ℝ) := Int.le_ceil B
  exact ⟨by exact_mod_cast (by linarith : (-(⌈B⌉ : ℤ) : ℝ) ≤ (u i : ℝ)),
    by exact_mod_cast (by linarith : (u i : ℝ) ≤ (⌈B⌉ : ℝ))⟩

section LatticeInfrastructure

private abbrev SymmEuc (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin n)

private noncomputable def latticeMap {n : ℕ} (L : Fin n → Fin n → ℝ) (A : ℝ) :
    (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] SymmEuc n where
  toFun w := WithLp.toLp 2 fun k ↦
    match k with
    | Sum.inl i => A⁻¹ * w (Sum.inl i)
    | Sum.inr j => A * ((∑ i : Fin n, L j i * w (Sum.inl i)) - w (Sum.inr j))
  map_add' x y := by
    ext k
    cases k with
    | inl i => simp [mul_add]
    | inr j =>
      simp only [Pi.add_apply, WithLp.ofLp_add]
      have hsum : (∑ i : Fin n, L j i * (x (Sum.inl i) + y (Sum.inl i))) =
          (∑ i : Fin n, L j i * x (Sum.inl i)) + ∑ i : Fin n, L j i * y (Sum.inl i) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun _ _ ↦ by ring
      rw [hsum]
      ring
  map_smul' c x := by
    ext k
    cases k with
    | inl i => simp [mul_left_comm]
    | inr j =>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, WithLp.ofLp_smul]
      have hsum : (∑ i : Fin n, L j i * (c * x (Sum.inl i))) =
          c * ∑ i : Fin n, L j i * x (Sum.inl i) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
      rw [hsum]
      ring

private noncomputable def latticeInv {n : ℕ} (L : Fin n → Fin n → ℝ) (A : ℝ) :
    SymmEuc n →ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) where
  toFun z k :=
    match k with
    | Sum.inl i => A * z.ofLp (Sum.inl i)
    | Sum.inr j => (∑ i : Fin n, L j i * (A * z.ofLp (Sum.inl i))) - A⁻¹ * z.ofLp (Sum.inr j)
  map_add' x y := by
    ext k
    cases k with
    | inl i => simp [mul_add]
    | inr j =>
      simp only [WithLp.ofLp_add, Pi.add_apply]
      have hsum : (∑ i : Fin n, L j i * (A * (x.ofLp (Sum.inl i) + y.ofLp (Sum.inl i)))) =
          (∑ i : Fin n, L j i * (A * x.ofLp (Sum.inl i))) +
            ∑ i : Fin n, L j i * (A * y.ofLp (Sum.inl i)) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun _ _ ↦ by ring
      rw [hsum]
      ring
  map_smul' c x := by
    ext k
    cases k with
    | inl i => simp [mul_left_comm]
    | inr j =>
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hsum : (∑ i : Fin n, L j i * (A * (c * x.ofLp (Sum.inl i)))) =
          c * ∑ i : Fin n, L j i * (A * x.ofLp (Sum.inl i)) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
      rw [hsum]
      ring

private lemma latticeInv_latticeMap {n : ℕ} (L : Fin n → Fin n → ℝ) {A : ℝ} (hA : A ≠ 0)
    (w : Fin n ⊕ Fin n → ℝ) :
    latticeInv L A (latticeMap L A w) = w := by
  ext k
  cases k with
  | inl i => simp [latticeInv, latticeMap, mul_inv_cancel_left₀ hA]
  | inr j =>
    simp only [latticeInv, latticeMap, LinearMap.coe_mk, AddHom.coe_mk,
      mul_inv_cancel_left₀ hA, inv_mul_cancel_left₀ hA, sub_sub_cancel]

private lemma latticeMap_latticeInv {n : ℕ} (L : Fin n → Fin n → ℝ) {A : ℝ} (hA : A ≠ 0)
    (z : SymmEuc n) :
    latticeMap L A (latticeInv L A z) = z := by
  ext k
  cases k with
  | inl i => simp [latticeInv, latticeMap, inv_mul_cancel_left₀ hA]
  | inr j =>
    simp only [latticeInv, latticeMap, LinearMap.coe_mk, AddHom.coe_mk, sub_sub_cancel,
      mul_inv_cancel_left₀ hA]

private noncomputable def latticeSubgroup {n : ℕ} (L : Fin n → Fin n → ℝ) (A : ℝ) :
    AddSubgroup (SymmEuc n) :=
  (AddMonoidHom.comp (latticeMap L A).toAddMonoidHom
    (AddMonoidHom.pi fun k : Fin n ⊕ Fin n ↦
      (Int.castAddHom ℝ).comp (Pi.evalAddMonoidHom (fun _ : Fin n ⊕ Fin n ↦ ℤ) k))).range

private lemma mem_latticeSubgroup_iff {n : ℕ} (L : Fin n → Fin n → ℝ) (A : ℝ) (z : SymmEuc n) :
    z ∈ latticeSubgroup L A ↔
      ∃ w : Fin n ⊕ Fin n → ℤ, latticeMap L A (fun k ↦ (w k : ℝ)) = z := by
  rfl

private lemma span_latticeSubgroup_eq_top {n : ℕ} (L : Fin n → Fin n → ℝ) {A : ℝ} (hA : A ≠ 0) :
    Submodule.span ℝ (latticeSubgroup L A : Set (SymmEuc n)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  let w := latticeInv L A z
  have hz : z = ∑ k : Fin n ⊕ Fin n, w k • latticeMap L A (Pi.single k 1) := by
    have hw : w = ∑ k : Fin n ⊕ Fin n, w k • (Pi.single k (1 : ℝ) : Fin n ⊕ Fin n → ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← latticeMap_latticeInv L hA z]
    change latticeMap L A w = _
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul]
  rw [hz]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ?_
  rw [SetLike.mem_coe, mem_latticeSubgroup_iff]
  refine ⟨Pi.single k (1 : ℤ), ?_⟩
  congr 1
  ext j
  by_cases h : j = k <;> simp [h]

private lemma finite_latticeSubgroup_ball {n : ℕ} (L : Fin n → Fin n → ℝ) {A : ℝ} (hA : 0 < A)
    (R : ℝ) :
    Set.Finite {z : SymmEuc n | z ∈ latticeSubgroup L A ∧ ‖z‖ ≤ R} := by
  let C_L : ℝ := 1 + ∑ j : Fin n, ∑ i : Fin n, |L j i|
  have hCL : 0 ≤ C_L := by
    dsimp [C_L]
    positivity
  let B : ℝ := (A * C_L + A⁻¹) * max 0 R
  let M : ℤ := ⌈B⌉
  let S : Finset (Fin n ⊕ Fin n → ℤ) := Fintype.piFinset fun _ ↦ Icc (-M) M
  refine (S.finite_toSet.image (fun w : Fin n ⊕ Fin n → ℤ ↦
    latticeMap L A (fun k ↦ (w k : ℝ)))).subset ?_
  rintro z ⟨hz, hnorm⟩
  rw [mem_latticeSubgroup_iff] at hz
  rcases hz with ⟨w, rfl⟩
  refine ⟨w, ?_, rfl⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  have hRnn : 0 ≤ max 0 R := le_max_left _ _
  have hnorm' : ‖latticeMap L A (fun k ↦ (w k : ℝ))‖ ≤ max 0 R := hnorm.trans (le_max_right _ _)
  have hcoord : ∀ k : Fin n ⊕ Fin n,
      |(latticeMap L A (fun k ↦ (w k : ℝ))).ofLp k| ≤ max 0 R := fun k ↦ by
    simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (latticeMap L A (fun k ↦ (w k : ℝ))) k).trans hnorm'
  have hinv_eq := latticeInv_latticeMap L hA.ne' (fun k ↦ (w k : ℝ))
  intro k
  rw [mem_Icc]
  have hwk : |(w k : ℝ)| ≤ B := by
    have hk_eq : (w k : ℝ) = latticeInv L A (latticeMap L A (fun j ↦ (w j : ℝ))) k := by
      exact (congrFun hinv_eq k).symm
    rw [hk_eq]
    cases k with
    | inl i =>
      change |A * (latticeMap L A (fun j ↦ (w j : ℝ))).ofLp (Sum.inl i)| ≤ B
      rw [abs_mul, abs_of_pos hA]
      have h1 : A * |(latticeMap L A (fun j ↦ (w j : ℝ))).ofLp (Sum.inl i)| ≤ A * max 0 R :=
        mul_le_mul_of_nonneg_left (hcoord (Sum.inl i)) hA.le
      have h2 : A ≤ A * C_L + A⁻¹ := by
        have : 1 ≤ C_L := by
          dsimp [C_L]
          linarith [Finset.sum_nonneg fun j (_ : j ∈ univ) ↦
            Finset.sum_nonneg fun i (_ : i ∈ univ) ↦ abs_nonneg (L j i)]
        have : 0 ≤ A⁻¹ := by positivity
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hRnn)
    | inr j =>
      change |(∑ i : Fin n, L j i * (A * (latticeMap L A (fun m ↦ (w m : ℝ))).ofLp (Sum.inl i))) -
          A⁻¹ * (latticeMap L A (fun m ↦ (w m : ℝ))).ofLp (Sum.inr j)| ≤ B
      have hsub := abs_sub
        (∑ i : Fin n, L j i * (A * (latticeMap L A (fun m ↦ (w m : ℝ))).ofLp (Sum.inl i)))
        (A⁻¹ * (latticeMap L A (fun m ↦ (w m : ℝ))).ofLp (Sum.inr j))
      have hterm1 : |∑ i : Fin n, L j i *
            (A * (latticeMap L A (fun m ↦ (w m : ℝ))).ofLp (Sum.inl i))| ≤
          A * C_L * max 0 R := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ i : Fin n, |L j i * (A * (latticeMap L A (fun m ↦ (w m : ℝ))).ofLp (Sum.inl i))| ≤
              ∑ i : Fin n, |L j i| * (A * max 0 R) := by
            refine sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_pos hA]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hcoord (Sum.inl i)) hA.le) (abs_nonneg _)
          _ = (∑ i : Fin n, |L j i|) * (A * max 0 R) := (sum_mul _ _ _).symm
          _ ≤ C_L * (A * max 0 R) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp [C_L]
            have hle : ∑ i : Fin n, |L j i| ≤ ∑ j' : Fin n, ∑ i : Fin n, |L j' i| :=
              single_le_sum (f := fun j' ↦ ∑ i : Fin n, |L j' i|)
                (fun j' _ ↦ sum_nonneg fun i _ ↦ abs_nonneg _) (mem_univ j)
            linarith
          _ = A * C_L * max 0 R := by ring
      have hterm2 : |A⁻¹ * (latticeMap L A (fun m ↦ (w m : ℝ))).ofLp (Sum.inr j)| ≤
          A⁻¹ * max 0 R := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hA)]
        exact mul_le_mul_of_nonneg_left (hcoord (Sum.inr j)) (by positivity)
      dsimp [B]
      linarith
  rw [abs_le] at hwk
  have hceil : B ≤ (M : ℝ) := Int.le_ceil B
  exact ⟨by exact_mod_cast (by linarith : (-(M : ℤ) : ℝ) ≤ (w k : ℝ)),
    by exact_mod_cast (by linarith : (w k : ℝ) ≤ (M : ℝ))⟩

private noncomputable def sympJ (n : ℕ) : SymmEuc n ≃ₗᵢ[ℝ] SymmEuc n where
  toFun z := WithLp.toLp 2 fun k ↦
    match k with
    | Sum.inl i => z.ofLp (Sum.inr i)
    | Sum.inr j => -z.ofLp (Sum.inl j)
  map_add' x y := by ext k; cases k <;> simp; ring
  map_smul' c x := by ext k; cases k <;> simp
  invFun z := WithLp.toLp 2 fun k ↦
    match k with
    | Sum.inl i => -z.ofLp (Sum.inr i)
    | Sum.inr j => z.ofLp (Sum.inl j)
  left_inv z := by ext k; cases k <;> simp
  right_inv z := by ext k; cases k <;> simp
  norm_map' z := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    congr 1
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_comm]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    simp [sq]

private lemma inner_sympJ_mem_int {n : ℕ} {L : Fin n → Fin n → ℝ} (hL : ∀ i j, L i j = L j i)
    {A : ℝ} (hA : A ≠ 0) {z₁ z₂ : SymmEuc n}
    (hz₁ : z₁ ∈ latticeSubgroup L A) (hz₂ : z₂ ∈ latticeSubgroup L A) :
    ∃ m : ℤ, inner ℝ z₁ (sympJ n z₂) = (m : ℝ) := by
  rw [mem_latticeSubgroup_iff] at hz₁ hz₂
  rcases hz₁ with ⟨w₁, rfl⟩
  rcases hz₂ with ⟨w₂, rfl⟩
  refine ⟨∑ j : Fin n, (w₁ (Sum.inr j) * w₂ (Sum.inl j) - w₁ (Sum.inl j) * w₂ (Sum.inr j)), ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ k : Fin n ⊕ Fin n, (sympJ n (latticeMap L A (fun t ↦ (w₂ t : ℝ)))).ofLp k *
      (latticeMap L A (fun t ↦ (w₁ t : ℝ))).ofLp k) = _
  rw [Fintype.sum_sum_type]
  have h1 : (∑ i : Fin n,
      (sympJ n (latticeMap L A (fun t ↦ (w₂ t : ℝ)))).ofLp (Sum.inl i) *
        (latticeMap L A (fun t ↦ (w₁ t : ℝ))).ofLp (Sum.inl i)) =
      (∑ i : Fin n, ∑ j : Fin n, L i j * (w₂ (Sum.inl j) : ℝ) * (w₁ (Sum.inl i) : ℝ)) -
        ∑ i : Fin n, (w₁ (Sum.inl i) : ℝ) * (w₂ (Sum.inr i) : ℝ) := by
    have hsimp : ∀ i : Fin n,
        (sympJ n (latticeMap L A (fun t ↦ (w₂ t : ℝ)))).ofLp (Sum.inl i) *
          (latticeMap L A (fun t ↦ (w₁ t : ℝ))).ofLp (Sum.inl i) =
        (∑ j : Fin n, L i j * (w₂ (Sum.inl j) : ℝ) * (w₁ (Sum.inl i) : ℝ)) -
          (w₁ (Sum.inl i) : ℝ) * (w₂ (Sum.inr i) : ℝ) := fun i ↦ by
      dsimp [sympJ, latticeMap]
      rw [show A * ((∑ j : Fin n, L i j * (w₂ (Sum.inl j) : ℝ)) - (w₂ (Sum.inr i) : ℝ)) *
            (A⁻¹ * (w₁ (Sum.inl i) : ℝ)) =
          (A * A⁻¹) * (((∑ j : Fin n, L i j * (w₂ (Sum.inl j) : ℝ)) - (w₂ (Sum.inr i) : ℝ)) *
            (w₁ (Sum.inl i) : ℝ)) by ring,
        mul_inv_cancel₀ hA, one_mul, sub_mul, sum_mul]
      ring
    simp_rw [hsimp, sum_sub_distrib]
  have h2 : (∑ j : Fin n,
      (sympJ n (latticeMap L A (fun t ↦ (w₂ t : ℝ)))).ofLp (Sum.inr j) *
        (latticeMap L A (fun t ↦ (w₁ t : ℝ))).ofLp (Sum.inr j)) =
      -(∑ j : Fin n, ∑ i : Fin n, L j i * (w₁ (Sum.inl i) : ℝ) * (w₂ (Sum.inl j) : ℝ)) +
        ∑ j : Fin n, (w₁ (Sum.inr j) : ℝ) * (w₂ (Sum.inl j) : ℝ) := by
    have hsimp : ∀ j : Fin n,
        (sympJ n (latticeMap L A (fun t ↦ (w₂ t : ℝ)))).ofLp (Sum.inr j) *
          (latticeMap L A (fun t ↦ (w₁ t : ℝ))).ofLp (Sum.inr j) =
        -(∑ i : Fin n, L j i * (w₁ (Sum.inl i) : ℝ) * (w₂ (Sum.inl j) : ℝ)) +
          (w₁ (Sum.inr j) : ℝ) * (w₂ (Sum.inl j) : ℝ) := fun j ↦ by
      dsimp [sympJ, latticeMap]
      rw [show -(A⁻¹ * (w₂ (Sum.inl j) : ℝ)) *
            (A * ((∑ i : Fin n, L j i * (w₁ (Sum.inl i) : ℝ)) - (w₁ (Sum.inr j) : ℝ))) =
          -(A⁻¹ * A) * (((∑ i : Fin n, L j i * (w₁ (Sum.inl i) : ℝ)) - (w₁ (Sum.inr j) : ℝ)) *
            (w₂ (Sum.inl j) : ℝ)) by ring,
        inv_mul_cancel₀ hA, neg_one_mul, sub_mul, sum_mul]
      ring
    simp_rw [hsimp, sum_add_distrib, sum_neg_distrib]
  have hsymm : (∑ i : Fin n, ∑ j : Fin n, L i j * (w₂ (Sum.inl j) : ℝ) * (w₁ (Sum.inl i) : ℝ)) =
      ∑ j : Fin n, ∑ i : Fin n, L j i * (w₁ (Sum.inl i) : ℝ) * (w₂ (Sum.inl j) : ℝ) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
    rw [hL i j]; ring
  rw [h1, h2, hsymm]
  push_cast
  rw [sum_sub_distrib]
  ring

private lemma exists_successive_minima_aux {n : ℕ} (Λ : AddSubgroup (SymmEuc n))
    (hspan : Submodule.span ℝ (Λ : Set (SymmEuc n)) = ⊤)
    (hfin : ∀ R : ℝ, Set.Finite {z : SymmEuc n | z ∈ Λ ∧ ‖z‖ ≤ R}) :
    ∀ k ≤ 2 * n, ∃ v : Fin k → SymmEuc n,
      (∀ i, v i ∈ Λ) ∧
      LinearIndependent ℝ v ∧
      (∀ (i : Fin k) (z : SymmEuc n), z ∈ Λ →
        z ∉ Submodule.span ℝ (v '' Set.Iio i) → ‖v i‖ ≤ ‖z‖) := by
  intro k hk
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨v, hv_mem, hv_li, hv_min⟩ := ih (by omega)
    let W : Submodule ℝ (SymmEuc n) := Submodule.span ℝ (Set.range v)
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      have hcard : Module.finrank ℝ (SymmEuc n) = 2 * n := by
        rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]
        omega
      have hdimW : Module.finrank ℝ W = m := by
        rw [finrank_span_eq_card hv_li, Fintype.card_fin]
      have hdim_top : Module.finrank ℝ W = Module.finrank ℝ (SymmEuc n) := by
        rw [htop, finrank_top]
      omega
    have hex_out : ∃ z₀ : SymmEuc n, z₀ ∈ Λ ∧ z₀ ∉ W := by
      by_contra! hall
      have hle : Submodule.span ℝ (Λ : Set (SymmEuc n)) ≤ W :=
        Submodule.span_le.mpr fun z hz ↦ hall z hz
      rw [hspan] at hle
      exact hW_ne_top (top_unique hle)
    rcases hex_out with ⟨z₀, hz₀_mem, hz₀_out⟩
    let S_set : Set (SymmEuc n) := {z | z ∈ Λ ∧ z ∉ W ∧ ‖z‖ ≤ ‖z₀‖}
    have hS_fin : S_set.Finite :=
      (hfin ‖z₀‖).subset fun z hz ↦ ⟨hz.1, hz.2.2⟩
    let S : Finset (SymmEuc n) := hS_fin.toFinset
    have hS_ne : S.Nonempty := ⟨z₀, hS_fin.mem_toFinset.mpr ⟨hz₀_mem, hz₀_out, le_rfl⟩⟩
    obtain ⟨vm, hvm_memS, hvm_min⟩ := S.exists_min_image (fun z ↦ ‖z‖) hS_ne
    have hvm_prop := hS_fin.mem_toFinset.mp hvm_memS
    let v' : Fin (m + 1) → SymmEuc n := Fin.snoc v vm
    have hv'_mem : ∀ i, v' i ∈ Λ := fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [v'] using hvm_prop.1
      · simpa [v'] using hv_mem j
    have hv'_li : LinearIndependent ℝ v' := by
      rw [Fintype.linearIndependent_iff]
      intro g hsum
      rw [Fin.sum_univ_castSucc] at hsum
      have hgm0 : g (Fin.last m) = 0 := by
        by_contra hne
        have hvm_in : vm ∈ W := by
          have h1 : g (Fin.last m) • vm = -(∑ j : Fin m, g j.castSucc • v j) := by
            have hsum' : (∑ j : Fin m, g j.castSucc • v j) + g (Fin.last m) • vm = 0 := by
              simpa [v'] using hsum
            exact eq_neg_of_add_eq_zero_right hsum'
          have h2 : vm = (g (Fin.last m))⁻¹ • (g (Fin.last m) • vm) := by
            rw [inv_smul_smul₀ hne]
          rw [h2, h1]
          refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ ↦ ?_))
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        exact hvm_prop.2.1 hvm_in
      have hsum_prev : ∑ j : Fin m, g j.castSucc • v j = 0 := by
        simpa [v', hgm0] using hsum
      have hprev0 := Fintype.linearIndependent_iff.mp hv_li (fun j ↦ g j.castSucc) hsum_prev
      intro i
      refine Fin.lastCases hgm0 (fun j ↦ hprev0 j) i
    refine ⟨v', hv'_mem, hv'_li, fun i z hz hz_out ↦ ?_⟩
    revert hz_out
    refine Fin.lastCases (fun hz_out ↦ ?_) (fun j hz_out ↦ ?_) i
    · have himg : v' '' Set.Iio (Fin.last m) = Set.range v := by
        ext y
        simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
        constructor
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨a₀, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt ha)
          exact ⟨a₀, by simp [v']⟩
        · rintro ⟨a₀, rfl⟩
          exact ⟨a₀.castSucc, Fin.castSucc_lt_last a₀, by simp [v']⟩
      rw [himg] at hz_out
      simp only [v', Fin.snoc_last]
      by_cases hle : ‖z‖ ≤ ‖z₀‖
      · exact hvm_min z (hS_fin.mem_toFinset.mpr ⟨hz, hz_out, hle⟩)
      · exact hvm_prop.2.2.trans (le_of_not_ge hle)
    · have himg : v' '' Set.Iio j.castSucc = v '' Set.Iio j := by
        ext y
        simp only [Set.mem_image, Set.mem_Iio]
        constructor
        · rintro ⟨a, ha, rfl⟩
          have ha_ne : a ≠ Fin.last m := ne_of_lt (ha.trans (Fin.castSucc_lt_last j))
          obtain ⟨a₀, rfl⟩ := Fin.exists_castSucc_eq.mpr ha_ne
          exact ⟨a₀, Fin.castSucc_lt_castSucc_iff.mp ha, by simp [v']⟩
        · rintro ⟨a₀, ha₀, rfl⟩
          exact ⟨a₀.castSucc, Fin.castSucc_lt_castSucc_iff.mpr ha₀, by simp [v']⟩
      rw [himg] at hz_out
      simpa [v'] using hv_min j z hz hz_out

private lemma norm_ge_one_of_ge_n {n : ℕ} (Λ : AddSubgroup (SymmEuc n))
    (hself : ∀ z₁ ∈ Λ, ∀ z₂ ∈ Λ, ∃ m : ℤ, inner ℝ z₁ (sympJ n z₂) = (m : ℝ))
    {v : Fin (2 * n) → SymmEuc n} (hv_mem : ∀ i, v i ∈ Λ) (hv_li : LinearIndependent ℝ v)
    (hv_mono : ∀ i j : Fin (2 * n), i ≤ j → ‖v i‖ ≤ ‖v j‖)
    {i : Fin (2 * n)} (hi : n ≤ i.val) :
    1 ≤ ‖v i‖ := by
  let j : Fin (2 * n) := ⟨2 * n - 1 - i.val, by omega⟩
  have hji : j ≤ i := by
    change j.val ≤ i.val
    dsimp [j]; omega
  let U : Submodule ℝ (SymmEuc n) := Submodule.span ℝ (v '' Set.Iic i)
  let W : Submodule ℝ (SymmEuc n) := Submodule.span ℝ ((sympJ n ∘ v) '' Set.Iic j)
  have hnot_le : ¬ W ≤ Uᗮ := by
    intro hle
    have hfinE : Module.finrank ℝ (SymmEuc n) = 2 * n := by
      rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]; omega
    have hU : Module.finrank ℝ U = i.val + 1 := by
      have hliU : LinearIndependent ℝ (fun x : Set.Iic i ↦ v x.val) :=
        hv_li.comp (fun x : Set.Iic i ↦ x.val) Subtype.val_injective
      have hrange : Set.range (fun x : Set.Iic i ↦ v x.val) = v '' Set.Iic i := by
        ext y; simp
      change Module.finrank ℝ (Submodule.span ℝ (v '' Set.Iic i)) = i.val + 1
      rw [← hrange, finrank_span_eq_card hliU]
      have hcard : Fintype.card (Set.Iic i) = #(Finset.Iic i) :=
        Fintype.card_of_subtype (Finset.Iic i) (fun _ ↦ by simp)
      rw [hcard, Fin.card_Iic]
    have hW : Module.finrank ℝ W = j.val + 1 := by
      have hliW : LinearIndependent ℝ (fun x : Set.Iic j ↦ sympJ n (v x.val)) :=
        (hv_li.map' (sympJ n).toLinearMap (sympJ n).toLinearEquiv.ker).comp
          (fun x : Set.Iic j ↦ x.val) Subtype.val_injective
      have hrange : Set.range (fun x : Set.Iic j ↦ sympJ n (v x.val)) =
          (sympJ n ∘ v) '' Set.Iic j := by
        ext y; simp
      change Module.finrank ℝ (Submodule.span ℝ ((sympJ n ∘ v) '' Set.Iic j)) = j.val + 1
      rw [← hrange, finrank_span_eq_card hliW]
      have hcard : Fintype.card (Set.Iic j) = #(Finset.Iic j) :=
        Fintype.card_of_subtype (Finset.Iic j) (fun _ ↦ by simp)
      rw [hcard, Fin.card_Iic]
    have hUperp : Module.finrank ℝ U + Module.finrank ℝ Uᗮ = Module.finrank ℝ (SymmEuc n) :=
      Submodule.finrank_add_finrank_orthogonal U
    have hle_dim : Module.finrank ℝ W ≤ Module.finrank ℝ Uᗮ := Submodule.finrank_mono hle
    dsimp [j] at hW
    omega
  have hex : ∃ r ≤ i, ∃ s ≤ j, inner ℝ (v r) (sympJ n (v s)) ≠ 0 := by
    by_contra! hall
    apply hnot_le
    refine Submodule.span_le.mpr ?_
    rintro y ⟨s, hs, rfl⟩
    change sympJ n (v s) ∈ Uᗮ
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
    rcases hx with ⟨r, hr, rfl⟩
    exact hall r hr s hs
  rcases hex with ⟨r, hr, s, hs, hne⟩
  obtain ⟨m, hm⟩ := hself (v r) (hv_mem r) (v s) (hv_mem s)
  have hm_ne : m ≠ 0 := fun h0 ↦ hne (by rw [hm, h0, Int.cast_zero])
  have habs1 : (1 : ℝ) ≤ |inner ℝ (v r) (sympJ n (v s))| := by
    rw [hm, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm_ne
  have hcs : |inner ℝ (v r) (sympJ n (v s))| ≤ ‖v r‖ * ‖v s‖ := by
    have := abs_real_inner_le_norm (v r) (sympJ n (v s))
    rwa [(sympJ n).norm_map (v s)] at this
  have hsq : (1 : ℝ) ≤ ‖v i‖ ^ 2 := by
    calc (1 : ℝ) ≤ ‖v r‖ * ‖v s‖ := habs1.trans hcs
      _ ≤ ‖v i‖ * ‖v i‖ := mul_le_mul (hv_mono r i hr) (hv_mono s i (hs.trans hji))
            (norm_nonneg _) (norm_nonneg _)
      _ = ‖v i‖ ^ 2 := (sq ‖v i‖).symm
  nlinarith [norm_nonneg (v i)]

private lemma gramSchmidt_repr_eq_zero_of_mem_span {n : ℕ}
    {v : Fin (2 * n) → SymmEuc n} (hv_li : LinearIndependent ℝ v)
    (hdim : Module.finrank ℝ (SymmEuc n) = Fintype.card (Fin (2 * n)))
    {k j : Fin (2 * n)} (hkj : k ≤ j) {z : SymmEuc n}
    (hz : z ∈ Submodule.span ℝ (v '' Set.Iio k)) :
    ((InnerProductSpace.gramSchmidtOrthonormalBasis hdim v).repr z).ofLp j = 0 := by
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hdim v
  change (b.repr z).ofLp j = 0
  rw [OrthonormalBasis.repr_apply_apply]
  have hb_eq : b j = InnerProductSpace.gramSchmidtNormed ℝ v j :=
    InnerProductSpace.gramSchmidtOrthonormalBasis_apply hdim
      (InnerProductSpace.gramSchmidtNormed_linearIndependent hv_li |>.ne_zero j)
  rw [hb_eq]
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hz
  rcases hx with ⟨i, hi, rfl⟩
  have hij : i < j := lt_of_lt_of_le hi hkj
  rw [InnerProductSpace.gramSchmidtNormed, inner_smul_left,
    InnerProductSpace.gramSchmidt_inv_triangular (𝕜 := ℝ) v hij, mul_zero]

private lemma card_lattice_ball_le_prod {n : ℕ} (hn : 1 ≤ n) (Λ : AddSubgroup (SymmEuc n))
    {v : Fin (2 * n) → SymmEuc n} (hv_mem : ∀ i, v i ∈ Λ) (hv_li : LinearIndependent ℝ v)
    (hv_min : ∀ (i : Fin (2 * n)) (z : SymmEuc n), z ∈ Λ →
      z ∉ Submodule.span ℝ (v '' Set.Iio i) → ‖v i‖ ≤ ‖z‖)
    {R : ℝ} (hR : 0 ≤ R) (S : Finset (SymmEuc n))
    (hS : ∀ z ∈ S, z ∈ Λ ∧ ‖z‖ ≤ R) :
    (#S : ℝ) ≤ (2 * Real.sqrt (2 * (n : ℝ)) + 1) ^ (2 * n) *
      ∏ j : Fin (2 * n), max 1 (R / ‖v j‖) := by
  have hdim : Module.finrank ℝ (SymmEuc n) = Fintype.card (Fin (2 * n)) := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hdim v
  have hv_pos : ∀ j, 0 < ‖v j‖ := fun j ↦ norm_pos_iff.mpr (hv_li.ne_zero j)
  have hv_mono : ∀ i j : Fin (2 * n), i ≤ j → ‖v i‖ ≤ ‖v j‖ := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · refine hv_min i (v j) (hv_mem j) ?_
      intro hmem
      have hnot : j ∉ Set.Iio i := by simp [not_lt.mpr hij]
      exact hv_li.notMem_span_image hnot hmem
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr h2n_pos
  let r : Fin (2 * n) → ℝ := fun j ↦ ‖v j‖ / (2 * Real.sqrt (2 * (n : ℝ)))
  have hr_pos : ∀ j, 0 < r j := fun j ↦ div_pos (hv_pos j) (by positivity)
  let c : SymmEuc n → (Fin (2 * n) → ℝ) := fun z ↦ (b.repr z).ofLp
  let Ebox : Set (Fin (2 * n) → ℝ) := Set.univ.pi fun j ↦ Set.Ioo (-r j) (r j)
  let Bbound : Fin (2 * n) → ℝ := fun j ↦ if ‖v j‖ ≤ R then R + r j else r j
  let Qbox : Set (Fin (2 * n) → ℝ) := Set.univ.pi fun j ↦ Set.Icc (-Bbound j) (Bbound j)
  have hdisj : Set.Pairwise (S : Set (SymmEuc n)) fun z₁ z₂ ↦
      Disjoint ((fun x ↦ c z₁ + x) '' Ebox) ((fun x ↦ c z₂ + x) '' Ebox) := by
    intro z₁ hz₁ z₂ hz₂ hne
    rw [Set.disjoint_left]
    rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    let z : SymmEuc n := z₁ - z₂
    have hz_mem : z ∈ Λ := Λ.sub_mem (hS z₁ hz₁).1 (hS z₂ hz₂).1
    have hz_ne : z ≠ 0 := sub_ne_zero.mpr hne
    have hcz : ∀ j : Fin (2 * n), |c z j| < 2 * r j := fun j ↦ by
      have hdiff : c z j = x₂ j - x₁ j := by
        have h1 : c z j = c z₁ j - c z₂ j := by
          dsimp [c, z]
          rw [map_sub]
          rfl
        have h2 : c z₁ j + x₁ j = c z₂ j + x₂ j := (congrFun heq j).symm
        linarith
      rw [hdiff]
      have h1 := hx₁ j (Set.mem_univ j)
      have h2 := hx₂ j (Set.mem_univ j)
      rw [Set.mem_Ioo] at h1 h2
      rw [abs_lt]
      constructor <;> linarith
    have hex_nz : ∃ j : Fin (2 * n), c z j ≠ 0 := by
      by_contra! hall
      apply hz_ne
      apply b.repr.injective
      ext j
      simpa [c] using hall j
    let nzS : Finset (Fin (2 * n)) := Finset.univ.filter fun j ↦ c z j ≠ 0
    have hnz_ne : nzS.Nonempty := by
      rcases hex_nz with ⟨j, hj⟩
      exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
    let m : Fin (2 * n) := nzS.max' hnz_ne
    have hm_nz : c z m ≠ 0 := (mem_filter.mp (Finset.max'_mem nzS hnz_ne)).2
    have hzero_gt : ∀ j : Fin (2 * n), m < j → c z j = 0 := fun j hmj ↦ by
      by_contra hj_nz
      have hj_mem : j ∈ nzS := mem_filter.mpr ⟨mem_univ j, hj_nz⟩
      exact not_le_of_gt hmj (Finset.le_max' nzS j hj_mem)
    have hz_not_span : z ∉ Submodule.span ℝ (v '' Set.Iio m) := fun hmem ↦
      hm_nz (gramSchmidt_repr_eq_zero_of_mem_span hv_li hdim le_rfl hmem)
    have hge : ‖v m‖ ≤ ‖z‖ := hv_min m z hz_mem hz_not_span
    have hnorm_sq : ‖z‖ ^ 2 = ∑ j : Fin (2 * n), (c z j) ^ 2 := by
      rw [← b.repr.norm_map z, EuclideanSpace.norm_eq, Real.sq_sqrt]
      · refine sum_congr rfl fun j _ ↦ ?_
        simp [c, Real.norm_eq_abs, sq_abs]
      · exact sum_nonneg fun j _ ↦ sq_nonneg _
    have hsum_lt : ∑ j : Fin (2 * n), (c z j) ^ 2 < ‖v m‖ ^ 2 := by
      have hterm_le : ∀ j : Fin (2 * n), (c z j) ^ 2 ≤ ‖v m‖ ^ 2 / (2 * (n : ℝ)) := fun j ↦ by
        rcases le_or_gt j m with hjm | hmj
        · have h1 : |c z j| < ‖v j‖ / Real.sqrt (2 * (n : ℝ)) := by
            have := hcz j
            dsimp [r] at this
            have hmul : 2 * (‖v j‖ / (2 * Real.sqrt (2 * (n : ℝ)))) =
                ‖v j‖ / Real.sqrt (2 * (n : ℝ)) := by ring
            rwa [hmul] at this
          have h2 : |c z j| < ‖v m‖ / Real.sqrt (2 * (n : ℝ)) :=
            h1.trans_le (div_le_div_of_nonneg_right (hv_mono j m hjm) hsqrt_pos.le)
          have hsq := sq_lt_sq' (by linarith [abs_nonneg (c z j)]) h2
          rw [sq_abs, div_pow, Real.sq_sqrt h2n_pos.le] at hsq
          exact hsq.le
        · rw [hzero_gt j hmj, zero_pow two_ne_zero]
          positivity
      have hm_lt : (c z m) ^ 2 < ‖v m‖ ^ 2 / (2 * (n : ℝ)) := by
        have h1 : |c z m| < ‖v m‖ / Real.sqrt (2 * (n : ℝ)) := by
          have := hcz m
          dsimp [r] at this
          have hmul : 2 * (‖v m‖ / (2 * Real.sqrt (2 * (n : ℝ)))) =
              ‖v m‖ / Real.sqrt (2 * (n : ℝ)) := by ring
          rwa [hmul] at this
        have hsq := sq_lt_sq' (by linarith [abs_nonneg (c z m)]) h1
        rwa [sq_abs, div_pow, Real.sq_sqrt h2n_pos.le] at hsq
      calc
        ∑ j : Fin (2 * n), (c z j) ^ 2 <
            ∑ _j : Fin (2 * n), (‖v m‖ ^ 2 / (2 * (n : ℝ))) :=
          sum_lt_sum (fun j _ ↦ hterm_le j) ⟨m, mem_univ m, hm_lt⟩
        _ = ‖v m‖ ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
          field_simp
    have hge_sq : ‖v m‖ ^ 2 ≤ ‖z‖ ^ 2 := sq_le_sq' (by linarith [hv_pos m, norm_nonneg z]) hge
    linarith
  have hsub : (⋃ z ∈ S, (fun x ↦ c z + x) '' Ebox) ⊆ Qbox := by
    rintro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨z, hzS, x, hxE, rfl⟩
    intro j _
    rw [Set.mem_Icc]
    have hxj := hxE j (Set.mem_univ j)
    rw [Set.mem_Ioo] at hxj
    dsimp [Bbound]
    split_ifs with hle
    · have hczj : |c z j| ≤ R := by
        have h1 : |c z j| ≤ ‖b.repr z‖ := by
          simpa [c, Real.norm_eq_abs] using PiLp.norm_apply_le (b.repr z) j
        rw [b.repr.norm_map z] at h1
        exact h1.trans (hS z hzS).2
      rw [abs_le] at hczj
      change -(R + r j) ≤ c z j + x j ∧ c z j + x j ≤ R + r j
      constructor <;> linarith
    · have hlt : ‖z‖ < ‖v j‖ := lt_of_le_of_lt (hS z hzS).2 (lt_of_not_ge hle)
      have hz_span : z ∈ Submodule.span ℝ (v '' Set.Iio j) := by
        by_contra hout
        exact not_le_of_gt hlt (hv_min j z (hS z hzS).1 hout)
      have hcz0 : c z j = 0 := gramSchmidt_repr_eq_zero_of_mem_span hv_li hdim le_rfl hz_span
      change -r j ≤ c z j + x j ∧ c z j + x j ≤ r j
      rw [hcz0, zero_add]
      constructor <;> linarith
  have hmeas_E : MeasurableSet Ebox :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hvol_E : volume Ebox = ∏ j : Fin (2 * n), ENNReal.ofReal (2 * r j) := by
    change (Measure.pi fun _ : Fin (2 * n) ↦ volume) Ebox = _
    rw [Measure.pi_pi]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [Real.volume_Ioo]
    ring_nf
  have hvol_Q : volume Qbox = ∏ j : Fin (2 * n), ENNReal.ofReal (2 * Bbound j) := by
    change (Measure.pi fun _ : Fin (2 * n) ↦ volume) Qbox = _
    rw [Measure.pi_pi]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [Real.volume_Icc]
    ring_nf
  have hvol_trans : ∀ z : SymmEuc n, volume ((fun x ↦ c z + x) '' Ebox) = volume Ebox := fun z ↦ by
    rw [Set.image_add_left, measure_preimage_add]
  have hvol_le : (#S : ENNReal) * volume Ebox ≤ volume Qbox := by
    calc
      (#S : ENNReal) * volume Ebox = ∑ z ∈ S, volume ((fun x ↦ c z + x) '' Ebox) := by
        simp_rw [hvol_trans, sum_const, nsmul_eq_mul]
      _ = volume (⋃ z ∈ S, (fun x ↦ c z + x) '' Ebox) := by
        rw [measure_biUnion_finset hdisj fun z _ ↦ by
          rw [Set.image_add_left]
          exact measurable_const_add _ hmeas_E]
      _ ≤ volume Qbox := measure_mono hsub
  rw [hvol_E, hvol_Q] at hvol_le
  have hprod_E : (∏ j : Fin (2 * n), ENNReal.ofReal (2 * r j)) =
      ENNReal.ofReal (∏ j : Fin (2 * n), (2 * r j)) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by linarith [hr_pos j]]
  have hprod_Q : (∏ j : Fin (2 * n), ENNReal.ofReal (2 * Bbound j)) =
      ENNReal.ofReal (∏ j : Fin (2 * n), (2 * Bbound j)) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by
      dsimp [Bbound]; split_ifs <;> linarith [hr_pos j]]
  rw [hprod_E, hprod_Q, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg #S)]
    at hvol_le
  have hreal_le : (#S : ℝ) * (∏ j : Fin (2 * n), (2 * r j)) ≤
      ∏ j : Fin (2 * n), (2 * Bbound j) := by
    have hpos_Q : 0 ≤ ∏ j : Fin (2 * n), (2 * Bbound j) :=
      prod_nonneg fun j _ ↦ by dsimp [Bbound]; split_ifs <;> linarith [hr_pos j]
    exact (ENNReal.ofReal_le_ofReal_iff hpos_Q).mp hvol_le
  have hpos_E : 0 < ∏ j : Fin (2 * n), (2 * r j) := prod_pos fun j _ ↦ by linarith [hr_pos j]
  have hdiv : (#S : ℝ) ≤ (∏ j : Fin (2 * n), (2 * Bbound j)) /
      (∏ j : Fin (2 * n), (2 * r j)) := (le_div_iff₀ hpos_E).mpr hreal_le
  refine hdiv.trans ?_
  rw [← prod_div_distrib]
  have hterm : ∀ j : Fin (2 * n),
      (2 * Bbound j) / (2 * r j) ≤
        (2 * Real.sqrt (2 * (n : ℝ)) + 1) * max 1 (R / ‖v j‖) := fun j ↦ by
    have h2r : (2 * Bbound j) / (2 * r j) = Bbound j / r j := by
      have : r j ≠ 0 := (hr_pos j).ne'
      field_simp
    rw [h2r]
    dsimp [Bbound]
    split_ifs with hle
    · rw [add_div, div_self (hr_pos j).ne']
      have hRr : R / r j = 2 * Real.sqrt (2 * (n : ℝ)) * (R / ‖v j‖) := by
        dsimp [r]
        have : ‖v j‖ ≠ 0 := (hv_pos j).ne'
        field_simp
      rw [hRr]
      have hge1 : 1 ≤ R / ‖v j‖ := (one_le_div (hv_pos j)).mpr hle
      rw [max_eq_right hge1]
      nlinarith
    · rw [div_self (hr_pos j).ne']
      have hge1 : (1 : ℝ) ≤ max 1 (R / ‖v j‖) := le_max_left _ _
      nlinarith
  calc
    ∏ j : Fin (2 * n), (2 * Bbound j) / (2 * r j) ≤
        ∏ j : Fin (2 * n), ((2 * Real.sqrt (2 * (n : ℝ)) + 1) * max 1 (R / ‖v j‖)) := by
      refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ hterm j)
      have : 0 ≤ Bbound j := by dsimp [Bbound]; split_ifs <;> linarith [hr_pos j]
      positivity
    _ = (2 * Real.sqrt (2 * (n : ℝ)) + 1) ^ (2 * n) *
          ∏ j : Fin (2 * n), max 1 (R / ‖v j‖) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

private lemma prod_le_card_lattice_open_ball {n : ℕ} (hn : 1 ≤ n) (Λ : AddSubgroup (SymmEuc n))
    {v : Fin (2 * n) → SymmEuc n} (hv_mem : ∀ i, v i ∈ Λ) (hv_li : LinearIndependent ℝ v)
    {R : ℝ} (hR : 0 < R) (S : Finset (SymmEuc n))
    (hS : ∀ z : SymmEuc n, z ∈ Λ → ‖z‖ < R → z ∈ S) :
    ∏ j : Fin (2 * n), max 1 (R / (4 * (n : ℝ) * ‖v j‖)) ≤ (#S : ℝ) := by
  have hv_pos : ∀ j, 0 < ‖v j‖ := fun j ↦ norm_pos_iff.mpr (hv_li.ne_zero j)
  let M : Fin (2 * n) → ℕ := fun j ↦ ⌊R / (4 * (n : ℝ) * ‖v j‖)⌋₊
  let box : Finset (Fin (2 * n) → ℤ) :=
    Fintype.piFinset fun j ↦ Icc (-(M j : ℤ)) (M j : ℤ)
  let f : (Fin (2 * n) → ℤ) → SymmEuc n := fun c ↦ ∑ j : Fin (2 * n), (c j : ℝ) • v j
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ heq
    have hsub : ∑ j : Fin (2 * n), ((c₁ j - c₂ j : ℤ) : ℝ) • v j = 0 := by
      have : f c₁ - f c₂ = 0 := sub_eq_zero.mpr heq
      rw [← this]
      dsimp [f]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Int.cast_sub, sub_smul]
    have h0 := Fintype.linearIndependent_iff.mp hv_li (fun j ↦ ((c₁ j - c₂ j : ℤ) : ℝ)) hsub
    ext j
    have hj : (c₁ j : ℝ) - (c₂ j : ℝ) = 0 := by simpa using h0 j
    exact_mod_cast sub_eq_zero.mp hj
  have hf_mem : ∀ c ∈ box, f c ∈ S := fun c hc ↦ by
    refine hS (f c) ?_ ?_
    · dsimp [f]
      refine Λ.sum_mem fun j _ ↦ ?_
      rw [Int.cast_smul_eq_zsmul ℝ (c j) (v j)]
      exact Λ.zsmul_mem (hv_mem j) (c j)
    · rw [Fintype.mem_piFinset] at hc
      have hnorm : ‖f c‖ ≤ ∑ j : Fin (2 * n), |(c j : ℝ)| * ‖v j‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        refine sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
      have hterm : ∀ j : Fin (2 * n), |(c j : ℝ)| * ‖v j‖ ≤ R / (4 * (n : ℝ)) := fun j ↦ by
        have hcj := mem_Icc.mp (hc j)
        have habs : |(c j : ℝ)| ≤ (M j : ℝ) :=
          abs_le.mpr ⟨by exact_mod_cast hcj.1, by exact_mod_cast hcj.2⟩
        have hM_le : (M j : ℝ) ≤ R / (4 * (n : ℝ) * ‖v j‖) :=
          Nat.floor_le (by have := hv_pos j; positivity)
        have hle := habs.trans hM_le
        calc
          |(c j : ℝ)| * ‖v j‖ ≤ (R / (4 * (n : ℝ) * ‖v j‖)) * ‖v j‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ = R / (4 * (n : ℝ)) := by
            have : ‖v j‖ ≠ 0 := (hv_pos j).ne'
            field_simp
      calc
        ‖f c‖ ≤ ∑ _j : Fin (2 * n), (R / (4 * (n : ℝ))) :=
          hnorm.trans (sum_le_sum fun j _ ↦ hterm j)
        _ = R / 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp; ring
        _ < R := by linarith
  have hcard_le : #box ≤ #S := card_le_card_of_injOn f (fun c hc ↦ hf_mem c hc)
    (fun _ _ _ _ h ↦ hf_inj h)
  have hcard_box : (#box : ℝ) = ∏ j : Fin (2 * n), (2 * (M j : ℝ) + 1) := by
    have : #box = ∏ j : Fin (2 * n), (2 * M j + 1) := by
      dsimp [box]
      rw [Fintype.card_piFinset]
      refine prod_congr rfl fun j _ ↦ ?_
      rw [Int.card_Icc]
      omega
    rw [this, Nat.cast_prod]
    refine prod_congr rfl fun j _ ↦ ?_
    push_cast; ring
  have hprod_le : (∏ j : Fin (2 * n), max 1 (R / (4 * (n : ℝ) * ‖v j‖))) ≤
      ∏ j : Fin (2 * n), (2 * (M j : ℝ) + 1) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
    refine max_le (by linarith [Nat.cast_nonneg (α := ℝ) (M j)]) ?_
    have hlt := Nat.lt_floor_add_one (R / (4 * (n : ℝ) * ‖v j‖))
    dsimp [M]
    linarith
  exact hprod_le.trans (hcard_box ▸ (by exact_mod_cast hcard_le))

end LatticeInfrastructure

/-- **Davenport's geometry-of-numbers shrinking lemma** for symmetric `n × n` real matrices:
there exists `C > 0` depending only on `n` such that for every symmetric `L : Fin n → Fin n → ℝ`,
all `B > 0`, `0 < δ ≤ 1 / 2` with `B * δ ≤ 2`, and every shrinking ratio `0 < τ ≤ 1`,
`#(symmMatrixTorusFinset L B δ) ≤ C * τ ^ (-n) * #(symmMatrixTorusFinset L (τ * B) (τ * δ))`. -/
theorem card_symmMatrixTorusFinset_le_shrunk (n : ℕ) :
    ∃ C > 0, ∀ (L : Fin n → Fin n → ℝ), (∀ i j, L i j = L j i) →
      ∀ {B δ τ : ℝ}, 0 < B → 0 < δ → δ ≤ 1 / 2 → B * δ ≤ 2 → 0 < τ → τ ≤ 1 →
        (#(symmMatrixTorusFinset L B δ) : ℝ) ≤
          C * τ ^ (-(n : ℝ)) * (#(symmMatrixTorusFinset L (τ * B) (τ * δ)) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun L _ {B δ τ} _ _ _ _ _ _ ↦ ?_⟩
    have hcard : ∀ (B' δ' : ℝ), #(symmMatrixTorusFinset L B' δ') = 1 := fun B' δ' ↦ by
      have heq : symmMatrixTorusFinset L B' δ' = {Fin.elim0} := by
        ext u
        simp only [mem_symmMatrixTorusFinset, mem_singleton]
        constructor
        · intro _; ext i; exact i.elim0
        · intro _; exact ⟨fun i ↦ i.elim0, fun j ↦ j.elim0⟩
      rw [heq, card_singleton]
    simp [hcard]
  · let C_geom : ℝ := (2 * Real.sqrt (2 * (n : ℝ)) + 1) ^ (2 * n)
    let C_top : ℝ := (4 * (n : ℝ) * Real.sqrt (2 * (n : ℝ))) ^ n
    let C_bot : ℝ := (2 * Real.sqrt (n : ℝ)) ^ n
    refine ⟨C_geom * C_top * C_bot, by
      have h1 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      positivity, fun L hL {B δ τ} hB hδ hδhalf hBδ hτ0 hτ1 ↦ ?_⟩
    let A : ℝ := Real.sqrt (B / δ)
    have hA_pos : 0 < A := Real.sqrt_pos.mpr (div_pos hB hδ)
    let R₀ : ℝ := Real.sqrt (B * δ)
    have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr (mul_pos hB hδ)
    have hAR₀ : A * R₀ = B := by
      dsimp [A, R₀]
      rw [← Real.sqrt_mul (div_pos hB hδ).le,
        show (B / δ) * (B * δ) = B * B by field_simp, Real.sqrt_mul_self hB.le]
    have hAinvR₀ : A⁻¹ * R₀ = δ := by
      dsimp [A, R₀]
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
        show (B / δ)⁻¹ * (B * δ) = δ * δ by field_simp, Real.sqrt_mul_self hδ.le]
    let Λ := latticeSubgroup L A
    obtain ⟨v, hv_mem, hv_li, hv_min⟩ :=
      exists_successive_minima_aux Λ (span_latticeSubgroup_eq_top L hA_pos.ne')
        (finite_latticeSubgroup_ball L hA_pos) (2 * n) le_rfl
    have hv_pos : ∀ j, 0 < ‖v j‖ := fun j ↦ norm_pos_iff.mpr (hv_li.ne_zero j)
    have hv_mono : ∀ i j : Fin (2 * n), i ≤ j → ‖v i‖ ≤ ‖v j‖ := fun i j hij ↦ by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact hv_min i (v j) (hv_mem j) (hv_li.notMem_span_image (by simp [not_lt.mpr hij]))
    have hge1 : ∀ j : Fin (2 * n), n ≤ j.val → 1 ≤ ‖v j‖ := fun j hj ↦
      norm_ge_one_of_ge_n Λ (fun z₁ hz₁ z₂ hz₂ ↦ inner_sympJ_mem_int hL hA_pos.ne' hz₁ hz₂)
        hv_mem hv_li hv_mono hj
    -- Step 1: Embed symmMatrixTorusFinset L B δ into Λ ∩ closedBall 0 R₁
    let R₁ : ℝ := Real.sqrt (2 * (n : ℝ)) * R₀
    have hR₁_pos : 0 < R₁ := by positivity
    have hR₁_le : R₁ ≤ 2 * Real.sqrt (n : ℝ) := by
      have hR₀_le : R₀ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hBδ
      calc
        R₁ = Real.sqrt (2 * (n : ℝ)) * R₀ := rfl
        _ ≤ Real.sqrt (2 * (n : ℝ)) * Real.sqrt 2 :=
            mul_le_mul_of_nonneg_left hR₀_le (Real.sqrt_nonneg _)
        _ = Real.sqrt (2 * (n : ℝ) * 2) := (Real.sqrt_mul (by positivity) 2).symm
        _ = Real.sqrt (2 * 2 * (n : ℝ)) := by ring_nf
        _ = 2 * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by norm_num)]
    let emb : (Fin n → ℤ) → SymmEuc n := fun u ↦
      latticeMap L A (fun k ↦ match k with
        | Sum.inl i => (u i : ℝ)
        | Sum.inr j => (round (∑ i : Fin n, L j i * (u i : ℝ)) : ℝ))
    have hemb_inj : Function.Injective emb := by
      intro u₁ u₂ heq
      ext i
      have h1 := congrArg (fun z : SymmEuc n ↦ z.ofLp (Sum.inl i)) heq
      change A⁻¹ * (u₁ i : ℝ) = A⁻¹ * (u₂ i : ℝ) at h1
      have h2 := mul_left_cancel₀ (inv_ne_zero hA_pos.ne') h1
      exact_mod_cast h2
    let S₁ : Finset (SymmEuc n) := (symmMatrixTorusFinset L B δ).image emb
    have hS₁_card : #S₁ = #(symmMatrixTorusFinset L B δ) :=
      card_image_of_injective _ hemb_inj
    have hS₁_prop : ∀ z ∈ S₁, z ∈ Λ ∧ ‖z‖ ≤ R₁ := by
      intro z hz
      rcases mem_image.mp hz with ⟨u, hu, rfl⟩
      rw [mem_symmMatrixTorusFinset] at hu
      refine ⟨?_, ?_⟩
      · rw [mem_latticeSubgroup_iff]
        exact ⟨fun k ↦ match k with
          | Sum.inl i => u i
          | Sum.inr j => round (∑ i : Fin n, L j i * (u i : ℝ)), by
          congr 1; ext k; cases k <;> rfl⟩
      · rw [EuclideanSpace.norm_eq]
        have hcoord : ∀ k : Fin n ⊕ Fin n, ‖(emb u).ofLp k‖ ^ 2 ≤ R₀ ^ 2 := fun k ↦ by
          rw [Real.norm_eq_abs, sq_abs]
          cases k with
          | inl i =>
            change (A⁻¹ * (u i : ℝ)) ^ 2 ≤ R₀ ^ 2
            have habs : |A⁻¹ * (u i : ℝ)| ≤ R₀ := by
              rw [abs_mul, abs_of_pos (inv_pos.mpr hA_pos)]
              have hlt := (hu.1 i).le
              calc
                A⁻¹ * |(u i : ℝ)| ≤ A⁻¹ * B := mul_le_mul_of_nonneg_left hlt (by positivity)
                _ = R₀ := by rw [← hAR₀, inv_mul_cancel_left₀ hA_pos.ne']
            exact sq_le_sq.mpr (by rwa [abs_of_pos hR₀_pos])
          | inr j =>
            change (A * ((∑ i : Fin n, L j i * (u i : ℝ)) -
              (round (∑ i : Fin n, L j i * (u i : ℝ)) : ℝ))) ^ 2 ≤ R₀ ^ 2
            have habs : |A * ((∑ i : Fin n, L j i * (u i : ℝ)) -
                (round (∑ i : Fin n, L j i * (u i : ℝ)) : ℝ))| ≤ R₀ := by
              rw [abs_mul, abs_of_pos hA_pos]
              have hdist : |(∑ i : Fin n, L j i * (u i : ℝ)) -
                  (round (∑ i : Fin n, L j i * (u i : ℝ)) : ℝ)| ≤ δ := by
                have := hu.2 j
                rw [UnitAddCircle.norm_eq] at this
                exact this.le
              calc
                A * |(∑ i : Fin n, L j i * (u i : ℝ)) -
                    (round (∑ i : Fin n, L j i * (u i : ℝ)) : ℝ)| ≤ A * δ :=
                  mul_le_mul_of_nonneg_left hdist hA_pos.le
                _ = R₀ := by rw [← hAinvR₀, mul_inv_cancel_left₀ hA_pos.ne']
            exact sq_le_sq.mpr (by rwa [abs_of_pos hR₀_pos])
        have hsum : (∑ k : Fin n ⊕ Fin n, ‖(emb u).ofLp k‖ ^ 2) ≤ (2 * (n : ℝ)) * R₀ ^ 2 := by
          calc
            (∑ k : Fin n ⊕ Fin n, ‖(emb u).ofLp k‖ ^ 2) ≤ ∑ _k : Fin n ⊕ Fin n, R₀ ^ 2 :=
              sum_le_sum fun k _ ↦ hcoord k
            _ = (2 * (n : ℝ)) * R₀ ^ 2 := by
              rw [sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
        calc
          Real.sqrt (∑ k : Fin n ⊕ Fin n, ‖(emb u).ofLp k‖ ^ 2) ≤
              Real.sqrt ((2 * (n : ℝ)) * R₀ ^ 2) := Real.sqrt_le_sqrt hsum
          _ = R₁ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hR₀_pos.le]
    have hupper := card_lattice_ball_le_prod hn Λ hv_mem hv_li hv_min hR₁_pos.le S₁ hS₁_prop
    rw [hS₁_card] at hupper
    -- Step 2: Embed Λ ∩ openBall 0 (τ * R₀) into symmMatrixTorusFinset L (τ * B) (τ * δ)
    let R₂ : ℝ := τ * R₀
    have hR₂_pos : 0 < R₂ := mul_pos hτ0 hR₀_pos
    have hfin₂ : Set.Finite {z : SymmEuc n | z ∈ Λ ∧ ‖z‖ < R₂} :=
      (finite_latticeSubgroup_ball L hA_pos R₂).subset fun z hz ↦ ⟨hz.1, hz.2.le⟩
    let S₂ : Finset (SymmEuc n) := hfin₂.toFinset
    have hS₂_mem : ∀ z : SymmEuc n, z ∈ Λ → ‖z‖ < R₂ → z ∈ S₂ := fun z hz hlt ↦
      hfin₂.mem_toFinset.mpr ⟨hz, hlt⟩
    have hlower := prod_le_card_lattice_open_ball hn Λ hv_mem hv_li hR₂_pos S₂ hS₂_mem
    let proj : SymmEuc n → (Fin n → ℤ) := fun z i ↦ round (A * z.ofLp (Sum.inl i))
    have hproj_maps : ∀ z ∈ S₂, proj z ∈ symmMatrixTorusFinset L (τ * B) (τ * δ) := by
      intro z hz
      have hzp := hfin₂.mem_toFinset.mp hz
      rcases (mem_latticeSubgroup_iff L A z).mp hzp.1 with ⟨w, rfl⟩
      have hproj_eq : ∀ i : Fin n, proj (latticeMap L A (fun k ↦ (w k : ℝ))) i = w (Sum.inl i) := by
        intro i
        dsimp [proj, latticeMap]
        rw [mul_inv_cancel_left₀ hA_pos.ne', round_intCast]
      rw [mem_symmMatrixTorusFinset]
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [hproj_eq i]
        have hcoord : |(latticeMap L A (fun k ↦ (w k : ℝ))).ofLp (Sum.inl i)| < R₂ := by
          have hle : |(latticeMap L A (fun k ↦ (w k : ℝ))).ofLp (Sum.inl i)| ≤
              ‖latticeMap L A (fun k ↦ (w k : ℝ))‖ := by
            simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le (latticeMap L A (fun k ↦ (w k : ℝ))) (Sum.inl i)
          exact hle.trans_lt hzp.2
        change |A⁻¹ * (w (Sum.inl i) : ℝ)| < τ * R₀ at hcoord
        rw [abs_mul, abs_of_pos (inv_pos.mpr hA_pos)] at hcoord
        calc
          |(w (Sum.inl i) : ℝ)| = A * (A⁻¹ * |(w (Sum.inl i) : ℝ)|) := by
            rw [mul_inv_cancel_left₀ hA_pos.ne']
          _ < A * (τ * R₀) := mul_lt_mul_of_pos_left hcoord hA_pos
          _ = τ * B := by rw [← hAR₀]; ring
      · simp_rw [hproj_eq]
        have hcoord : |(latticeMap L A (fun k ↦ (w k : ℝ))).ofLp (Sum.inr j)| < R₂ := by
          have hle : |(latticeMap L A (fun k ↦ (w k : ℝ))).ofLp (Sum.inr j)| ≤
              ‖latticeMap L A (fun k ↦ (w k : ℝ))‖ := by
            simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le (latticeMap L A (fun k ↦ (w k : ℝ))) (Sum.inr j)
          exact hle.trans_lt hzp.2
        change |A * ((∑ i : Fin n, L j i * (w (Sum.inl i) : ℝ)) - (w (Sum.inr j) : ℝ))| <
          τ * R₀ at hcoord
        rw [abs_mul, abs_of_pos hA_pos] at hcoord
        have hdist : |(∑ i : Fin n, L j i * (w (Sum.inl i) : ℝ)) - (w (Sum.inr j) : ℝ)| <
            τ * δ := by
          calc
            |(∑ i : Fin n, L j i * (w (Sum.inl i) : ℝ)) - (w (Sum.inr j) : ℝ)| =
                A⁻¹ * (A * |(∑ i : Fin n, L j i * (w (Sum.inl i) : ℝ)) -
                  (w (Sum.inr j) : ℝ)|) := by
              rw [inv_mul_cancel_left₀ hA_pos.ne']
            _ < A⁻¹ * (τ * R₀) := mul_lt_mul_of_pos_left hcoord (inv_pos.mpr hA_pos)
            _ = τ * δ := by rw [← hAinvR₀]; ring
        rw [← Real.distInt_eq_norm_unitAddCircle]
        exact (Real.distInt_le_abs_sub_int _ (w (Sum.inr j))).trans_lt hdist
    have hproj_inj : Set.InjOn proj (S₂ : Set (SymmEuc n)) := by
      intro z₁ hz₁ z₂ hz₂ heq
      have hzp₁ := hfin₂.mem_toFinset.mp hz₁
      have hzp₂ := hfin₂.mem_toFinset.mp hz₂
      rcases (mem_latticeSubgroup_iff L A z₁).mp hzp₁.1 with ⟨w₁, rfl⟩
      rcases (mem_latticeSubgroup_iff L A z₂).mp hzp₂.1 with ⟨w₂, rfl⟩
      have hproj_eq : ∀ (w : Fin n ⊕ Fin n → ℤ) (i : Fin n),
          proj (latticeMap L A (fun k ↦ (w k : ℝ))) i = w (Sum.inl i) := fun w i ↦ by
        dsimp [proj, latticeMap]
        rw [mul_inv_cancel_left₀ hA_pos.ne', round_intCast]
      have hinl : ∀ i : Fin n, w₁ (Sum.inl i) = w₂ (Sum.inl i) := fun i ↦ by
        have := congrFun heq i
        rwa [hproj_eq w₁ i, hproj_eq w₂ i] at this
      have hinr : ∀ j : Fin n, w₁ (Sum.inr j) = w₂ (Sum.inr j) := fun j ↦ by
        have hbd : ∀ (w : Fin n ⊕ Fin n → ℤ),
            ‖latticeMap L A (fun k ↦ (w k : ℝ))‖ < R₂ →
            |(∑ i : Fin n, L j i * (w (Sum.inl i) : ℝ)) - (w (Sum.inr j) : ℝ)| < τ * δ := by
          intro w hw
          have hc : |(latticeMap L A (fun k ↦ (w k : ℝ))).ofLp (Sum.inr j)| < R₂ := by
            have hle : |(latticeMap L A (fun k ↦ (w k : ℝ))).ofLp (Sum.inr j)| ≤
                ‖latticeMap L A (fun k ↦ (w k : ℝ))‖ := by
              simpa [Real.norm_eq_abs] using
                PiLp.norm_apply_le (latticeMap L A (fun k ↦ (w k : ℝ))) (Sum.inr j)
            exact hle.trans_lt hw
          change |A * ((∑ i : Fin n, L j i * (w (Sum.inl i) : ℝ)) - (w (Sum.inr j) : ℝ))| <
            τ * R₀ at hc
          rw [abs_mul, abs_of_pos hA_pos] at hc
          calc
            |(∑ i : Fin n, L j i * (w (Sum.inl i) : ℝ)) - (w (Sum.inr j) : ℝ)| =
                A⁻¹ * (A * |(∑ i : Fin n, L j i * (w (Sum.inl i) : ℝ)) -
                  (w (Sum.inr j) : ℝ)|) := by
              rw [inv_mul_cancel_left₀ hA_pos.ne']
            _ < A⁻¹ * (τ * R₀) := mul_lt_mul_of_pos_left hc (inv_pos.mpr hA_pos)
            _ = τ * δ := by rw [← hAinvR₀]; ring
        have h1 := hbd w₁ hzp₁.2
        have h2 := hbd w₂ hzp₂.2
        have hsum_eq : (∑ i : Fin n, L j i * (w₁ (Sum.inl i) : ℝ)) =
            ∑ i : Fin n, L j i * (w₂ (Sum.inl i) : ℝ) :=
          sum_congr rfl fun i _ ↦ by rw [hinl i]
        rw [hsum_eq] at h1
        have hdiff : |(w₁ (Sum.inr j) : ℝ) - (w₂ (Sum.inr j) : ℝ)| < 1 := by
          have htri : |(w₁ (Sum.inr j) : ℝ) - (w₂ (Sum.inr j) : ℝ)| ≤
              |(∑ i : Fin n, L j i * (w₂ (Sum.inl i) : ℝ)) - (w₁ (Sum.inr j) : ℝ)| +
                |(∑ i : Fin n, L j i * (w₂ (Sum.inl i) : ℝ)) - (w₂ (Sum.inr j) : ℝ)| := by
            linarith [abs_sub_le (w₁ (Sum.inr j) : ℝ)
                (∑ i : Fin n, L j i * (w₂ (Sum.inl i) : ℝ)) (w₂ (Sum.inr j) : ℝ),
              abs_sub_comm (w₁ (Sum.inr j) : ℝ) (∑ i : Fin n, L j i * (w₂ (Sum.inl i) : ℝ))]
          have h2τδ : 2 * (τ * δ) ≤ 1 := by nlinarith
          linarith
        have hdiff_int : |(w₁ (Sum.inr j) - w₂ (Sum.inr j) : ℤ)| < 1 := by
          exact_mod_cast (show |((w₁ (Sum.inr j) - w₂ (Sum.inr j) : ℤ) : ℝ)| < ((1 : ℤ) : ℝ) by
            simpa [Int.cast_sub] using hdiff)
        rw [abs_lt] at hdiff_int
        omega
      congr 1
      ext k
      cases k with
      | inl i => rw [hinl i]
      | inr j => rw [hinr j]
    have hS₂_le : (#S₂ : ℝ) ≤ (#(symmMatrixTorusFinset L (τ * B) (τ * δ)) : ℝ) := by
      exact_mod_cast card_le_card_of_injOn proj hproj_maps hproj_inj
    -- Step 3: Compare the two products over Fin (2 * n)
    have hratio : (∏ j : Fin (2 * n), max 1 (R₁ / ‖v j‖)) ≤
        C_top * C_bot * τ ^ (-(n : ℝ)) *
          (∏ j : Fin (2 * n), max 1 (R₂ / (4 * (n : ℝ) * ‖v j‖))) := by
      let fac : Fin (2 * n) → ℝ := fun j ↦
        if j.val < n then 4 * (n : ℝ) * Real.sqrt (2 * (n : ℝ)) * τ⁻¹
        else 2 * Real.sqrt (n : ℝ)
      have hterm : ∀ j : Fin (2 * n),
          max 1 (R₁ / ‖v j‖) ≤ fac j * max 1 (R₂ / (4 * (n : ℝ) * ‖v j‖)) := fun j ↦ by
        dsimp [fac]
        split_ifs with hlt
        · have hfac_ge1 : 1 ≤ 4 * (n : ℝ) * Real.sqrt (2 * (n : ℝ)) * τ⁻¹ := by
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
            have hsq1 : 1 ≤ Real.sqrt (2 * (n : ℝ)) := by
              rw [Real.one_le_sqrt]; linarith
            have hτinv : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ0).mpr hτ1
            have h4 : (1 : ℝ) ≤ 4 * (n : ℝ) * Real.sqrt (2 * (n : ℝ)) := by nlinarith
            nlinarith
          refine max_le
            (hfac_ge1.trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))) ?_
          have hmatch : R₁ / ‖v j‖ =
              (4 * (n : ℝ) * Real.sqrt (2 * (n : ℝ)) * τ⁻¹) * (R₂ / (4 * (n : ℝ) * ‖v j‖)) := by
            dsimp [R₁, R₂]
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hv0 : ‖v j‖ ≠ 0 := (hv_pos j).ne'
            field_simp [hn0, hv0, hτ0.ne']
          rw [hmatch]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
        · have hj_ge : n ≤ j.val := not_lt.mp hlt
          have hv1 : 1 ≤ ‖v j‖ := hge1 j hj_ge
          have h2sn_ge1 : 1 ≤ 2 * Real.sqrt (n : ℝ) := by
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
            have : 1 ≤ Real.sqrt (n : ℝ) := by rw [Real.one_le_sqrt]; linarith
            linarith
          have hle_2sn : max 1 (R₁ / ‖v j‖) ≤ 2 * Real.sqrt (n : ℝ) := by
            refine max_le h2sn_ge1 ?_
            exact (div_le_self hR₁_pos.le hv1).trans hR₁_le
          exact hle_2sn.trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
      have hprod_fac : (∏ j : Fin (2 * n), fac j) = C_top * C_bot * τ ^ (-(n : ℝ)) := by
        let S_lo : Finset (Fin (2 * n)) := Finset.univ.filter fun j ↦ j.val < n
        let S_hi : Finset (Fin (2 * n)) := Finset.univ.filter fun j ↦ ¬ j.val < n
        have hdisj_S : Disjoint S_lo S_hi := disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hunion_S : S_lo ∪ S_hi = Finset.univ := filter_union_filter_not_eq _ _
        have hcard_lo : #S_lo = n := by
          have heq : S_lo = Finset.univ.image (Fin.castLE (by omega : n ≤ 2 * n)) := by
            ext j
            simp only [S_lo, mem_filter, mem_univ, true_and, mem_image]
            constructor
            · intro h; exact ⟨⟨j.val, h⟩, by ext; rfl⟩
            · rintro ⟨a, rfl⟩; exact a.isLt
          rw [heq, card_image_of_injective _ (Fin.castLE_injective _), card_univ, Fintype.card_fin]
        have hcard_hi : #S_hi = n := by
          have hadd := card_union_of_disjoint hdisj_S
          rw [hunion_S, card_univ, Fintype.card_fin, hcard_lo] at hadd
          omega
        rw [← hunion_S, prod_union hdisj_S]
        have h1 : (∏ j ∈ S_lo, fac j) = C_top * τ ^ (-(n : ℝ)) := by
          have hcongr : (∏ j ∈ S_lo, fac j) =
              ∏ _j ∈ S_lo, (4 * (n : ℝ) * Real.sqrt (2 * (n : ℝ)) * τ⁻¹) :=
            prod_congr rfl fun j hj ↦ by dsimp [fac]; simp [(mem_filter.mp hj).2]
          rw [hcongr, prod_const, hcard_lo, mul_pow, inv_pow, ← Real.rpow_natCast τ n,
            ← Real.rpow_neg hτ0.le]
        have h2 : (∏ j ∈ S_hi, fac j) = C_bot := by
          have hcongr : (∏ j ∈ S_hi, fac j) = ∏ _j ∈ S_hi, (2 * Real.sqrt (n : ℝ)) :=
            prod_congr rfl fun j hj ↦ by dsimp [fac]; simp [(mem_filter.mp hj).2]
          rw [hcongr, prod_const, hcard_hi]
        rw [h1, h2]; ring
      calc
        ∏ j : Fin (2 * n), max 1 (R₁ / ‖v j‖) ≤
            ∏ j : Fin (2 * n), (fac j * max 1 (R₂ / (4 * (n : ℝ) * ‖v j‖))) :=
          Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ hterm j
        _ = (∏ j : Fin (2 * n), fac j) *
              ∏ j : Fin (2 * n), max 1 (R₂ / (4 * (n : ℝ) * ‖v j‖)) := prod_mul_distrib
        _ = C_top * C_bot * τ ^ (-(n : ℝ)) *
              ∏ j : Fin (2 * n), max 1 (R₂ / (4 * (n : ℝ) * ‖v j‖)) := by rw [hprod_fac]
    calc
      (#(symmMatrixTorusFinset L B δ) : ℝ) ≤
          C_geom * ∏ j : Fin (2 * n), max 1 (R₁ / ‖v j‖) := hupper
      _ ≤ C_geom * (C_top * C_bot * τ ^ (-(n : ℝ)) *
            ∏ j : Fin (2 * n), max 1 (R₂ / (4 * (n : ℝ) * ‖v j‖))) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ ≤ C_geom * (C_top * C_bot * τ ^ (-(n : ℝ)) * (#S₂ : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlower (by positivity)) (by positivity)
      _ ≤ C_geom * (C_top * C_bot * τ ^ (-(n : ℝ)) *
            (#(symmMatrixTorusFinset L (τ * B) (τ * δ)) : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hS₂_le (by positivity)) (by positivity)
      _ = C_geom * C_top * C_bot * τ ^ (-(n : ℝ)) *
            (#(symmMatrixTorusFinset L (τ * B) (τ * δ)) : ℝ) := by ring

end PaperLib.NumberTheory.Analytic.DifferingDegreeForms
