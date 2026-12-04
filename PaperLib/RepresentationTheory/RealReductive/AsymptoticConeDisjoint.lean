module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Asymptotic K-Support Cone Disjointness and Discrete Branching for Indefinite Unitary Groups

This module develops Toshiyuki Kobayashi's symplectic and coadjoint asymptotic $K$-support cone
disjointness criterion (Kobayashi 1994, *Invent. Math.* **117**, 181--205, and Kobayashi 1998,
*Ann. of Math.* (2) **147**, 709--729) governing algebraic discrete decomposability, finite
$K_H$-multiplicities, and absence of continuous spectrum upon restricting Harish-Chandra discrete
series of $G = \mathrm{U}(p, q + 1)$ to $H_1 = \mathrm{U}(p, q) \times \mathrm{U}(0, 1)$ and
$H = \mathrm{U}(p, q)$.

## Main declarations

* Cartan and coadjoint slices: `restrictToSubgroupCartan`, `ker_restrictCartan_eq_span`,
  `finrank_ker_restrictCartan`, `offDiagPauliMatrix`, `cayleyRootUnitary`, `coadjointPerpSlice`,
  `HasAtMostOnePosNeg`, `mem_coadjointPerpSlice_iff`, `fullCoadjointPerpSlice`, `fullLeviPerpSlice`.
* Cones and Kobayashi equivalence: `HarishChandraWeight`, `IsRegularHCWeight`, `noncompactRootGen`,
  `asymptoticSupportCone`, `IsAsymptoticConeDisjoint`, `IsCoadjointSliceDisjoint`,
  `IsLeviSliceDisjoint`, `IsBlockSeparatedChamber`, `asymptoticDisjoint_iff_sep`,
  `coadjointDisjoint_iff_sep`, `leviDisjoint_iff_sep`.
* Chambers, Blattner fibers, spectrum, and counterexamples: `IsHolomorphicChamber`,
  `IsAntiholomorphicChamber`, `contragredientHCWeight`, `kgWeylChambers`, `decomposableChambers`,
  `card_decomposableChambers`, `blattnerPosFiber`, `khBranchingFiber`,
  `finite_khFiber_of_separated`, `infinite_posFiber_of_straddle`, `finite_fibers_iff_disjoint`,
  `HasPurelyDiscreteSpectrum`, `purelyDiscrete_iff_zero_cont`, `purelyDiscrete_trans_chain`,
  `finite_tensorBlattnerFiber`, `holomorphicRankTwoWeight`, `antiholomorphicRankTwoWeight`,
  `splitBlockRankThreeWeight`, `straddledRankTwoWeight`, `rankOneCompact_all_disjoint`,
  `holomorphicRankTwo_realForm`.
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.AsymptoticConeDisjoint

/-! ### Section 1: Concrete Cartan Duals and Subgroup Restriction -/

section CartanRestriction

/-- Coordinate restriction linear map from the Cartan dual of
$K_G = \mathrm{U}(p) \times \mathrm{U}(q + 1)$ to $K_H = \mathrm{U}(p) \times \mathrm{U}(q)$. -/
def restrictToSubgroupCartan (p q : ℕ) :
    ((Fin p → ℝ) × (Fin (q + 1) → ℝ)) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)) where
  toFun v := (v.1, fun r ↦ v.2 r.castSucc)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- First component of `restrictToSubgroupCartan`. -/
@[scoped simp]
theorem restrictToSubgroupCartan_fst (p q : ℕ) (v : (Fin p → ℝ) × (Fin (q + 1) → ℝ)) :
    (restrictToSubgroupCartan p q v).1 = v.1 := rfl

/-- Second component of `restrictToSubgroupCartan` evaluated at `r : Fin q`. -/
@[scoped simp]
theorem restrictToSubgroupCartan_snd (p q : ℕ) (v : (Fin p → ℝ) × (Fin (q + 1) → ℝ)) (r : Fin q) :
    (restrictToSubgroupCartan p q v).2 r = v.2 r.castSucc := rfl

/-- Coordinate restriction `restrictToSubgroupCartan p q` is surjective. -/
theorem restrictToSubgroupCartan_surj (p q : ℕ) :
    Function.Surjective (restrictToSubgroupCartan p q) := fun w ↦
  ⟨(w.1, Fin.snoc w.2 0), Prod.ext rfl (funext fun _ ↦ by simp [restrictToSubgroupCartan])⟩

/-- Kernel membership for `restrictToSubgroupCartan` via vanishing coordinates. -/
theorem mem_ker_restrictCartan_iff (p q : ℕ) (v : (Fin p → ℝ) × (Fin (q + 1) → ℝ)) :
    v ∈ LinearMap.ker (restrictToSubgroupCartan p q) ↔
      v.1 = 0 ∧ ∀ r : Fin q, v.2 r.castSucc = 0 := by
  rw [LinearMap.mem_ker, Prod.ext_iff]
  simp [funext_iff, restrictToSubgroupCartan]

/-- The kernel of `restrictToSubgroupCartan` is spanned over `ℝ` by `(0, e_{last})`. -/
theorem ker_restrictCartan_eq_span (p q : ℕ) :
    LinearMap.ker (restrictToSubgroupCartan p q) = Submodule.span ℝ
      {((0 : Fin p → ℝ), (Pi.single (Fin.last q) (1 : ℝ) : Fin (q + 1) → ℝ))} := by
  ext v
  rw [mem_ker_restrictCartan_iff, Submodule.mem_span_singleton]
  refine ⟨fun ⟨hv1, hv2⟩ ↦ ⟨v.2 (Fin.last q), Prod.ext (by simp [hv1]) (funext fun i ↦
    Fin.lastCases (by simp) (fun r ↦ by simp [Fin.castSucc_ne_last, hv2 r]) i)⟩, ?_⟩
  rintro ⟨c, rfl⟩
  exact ⟨by simp, fun _ ↦ by simp [Fin.castSucc_ne_last]⟩

/-- The kernel of `restrictToSubgroupCartan` is one-dimensional over `ℝ` for all `p` and `q`. -/
theorem finrank_ker_restrictCartan (p q : ℕ) :
    Module.finrank ℝ (LinearMap.ker (restrictToSubgroupCartan p q)) = 1 := by
  rw [ker_restrictCartan_eq_span]
  refine finrank_span_singleton fun hzero ↦ ?_
  have hlast := congr_fun (congr_arg Prod.snd hzero) (Fin.last q)
  simp at hlast
end CartanRestriction

/-! ### Section 2: Coadjoint Annihilator Slice and $2 \times 2$ Hermitian Unitary Conjugation -/

section CoadjointSlice

/-- Concrete $2 \times 2$ off-diagonal Pauli Hermitian matrix realizing a traceless element of
$\mathfrak{u}(1)^\perp \subset \mathfrak{u}(2)^*$ with eigenvalues $+1$ and $-1$. -/
def offDiagPauliMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Concrete $2 \times 2$ unitary rotation matrix conjugating $\mathrm{diag}(1, -1)$ to
`offDiagPauliMatrix`. -/
noncomputable def cayleyRootUnitary : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then 1 else if j = 0 then -1 else 1

/-- `offDiagPauliMatrix` is Hermitian. -/
theorem isHermitian_offDiagPauliMatrix : offDiagPauliMatrix.IsHermitian :=
  Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · simp [offDiagPauliMatrix, hij]
    · simp [offDiagPauliMatrix, hij, Ne.symm hij]

/-- Every diagonal entry of `offDiagPauliMatrix` vanishes. -/
@[scoped simp]
theorem offDiagPauliMatrix_diag_zero (i : Fin 2) : offDiagPauliMatrix i i = 0 := by
  simp [offDiagPauliMatrix]

/-- The trace of `offDiagPauliMatrix` vanishes. -/
theorem trace_offDiagPauliMatrix : Matrix.trace offDiagPauliMatrix = 0 := by simp [Matrix.trace]
private theorem inv_sqrt_two_sq_add : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ +
      ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 := by
  have hsq : ((Real.sqrt 2 : ℂ)) * ((Real.sqrt 2 : ℂ)) = (2 : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (by positivity)
  rw [← mul_inv, hsq]
  norm_num

/-- `cayleyRootUnitary` belongs to the $2 \times 2$ complex unitary group. -/
theorem cayleyRootUnitary_mem_unitary : cayleyRootUnitary ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i
  · fin_cases j
    · simpa [cayleyRootUnitary, Matrix.star_apply] using inv_sqrt_two_sq_add
    · simp [cayleyRootUnitary, Matrix.star_apply]
  · fin_cases j
    · simp [cayleyRootUnitary, Matrix.star_apply]
    · simpa [cayleyRootUnitary, Matrix.star_apply] using inv_sqrt_two_sq_add

/-- Unitary conjugation of $\mathrm{diag}(1, -1)$ by `cayleyRootUnitary` yields
`offDiagPauliMatrix`. -/
theorem conj_diag_eq_offDiagPauli :
    star cayleyRootUnitary * Matrix.diagonal (![(1 : ℂ), -1]) * cayleyRootUnitary =
      offDiagPauliMatrix := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  fin_cases i
  · fin_cases j
    · simp [cayleyRootUnitary, offDiagPauliMatrix, Matrix.star_apply]
    · simpa [cayleyRootUnitary, offDiagPauliMatrix, Matrix.star_apply] using inv_sqrt_two_sq_add
  · fin_cases j
    · simpa [cayleyRootUnitary, offDiagPauliMatrix, Matrix.star_apply] using inv_sqrt_two_sq_add
    · simp [cayleyRootUnitary, offDiagPauliMatrix, Matrix.star_apply]

/-- Predicate cutting out $\mathfrak{u}(q)^\perp \subset \mathfrak{u}(q + 1)^*$ via Hermiticity
and vanishing top-left $q \times q$ block. -/
def IsSubgroupPerpMatrix {q : ℕ} (X : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) : Prop :=
  X.IsHermitian ∧ X.submatrix Fin.castSucc Fin.castSucc = 0

/-- Predicate cutting out $(\mathfrak{u}(q) \oplus \mathfrak{u}(1))^\perp \subset
\mathfrak{u}(q + 1)^*$ for $H_1 = \mathrm{U}(p, q) \times \mathrm{U}(0, 1)$. -/
def IsLeviPerpMatrix {q : ℕ} (X : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) : Prop :=
  IsSubgroupPerpMatrix X ∧ X (Fin.last q) (Fin.last q) = 0

/-- Inertia condition stating that `y : Fin n → ℝ` has at most one positive and one negative
entry. -/
def HasAtMostOnePosNeg {n : ℕ} (y : Fin n → ℝ) : Prop :=
  (∀ j₁ j₂ : Fin n, 0 < y j₁ → 0 < y j₂ → j₁ = j₂) ∧
    (∀ j₁ j₂ : Fin n, y j₁ < 0 → y j₂ < 0 → j₁ = j₂)

/-- Non-abelian coadjoint slice $\mathfrak{t}_{q+1}^* \cap \mathrm{Ad}^*(\mathrm{U}(q + 1))
\mathfrak{u}(q)^\perp$. -/
def coadjointPerpSlice (q : ℕ) : Set (Fin (q + 1) → ℝ) :=
  {y | ∃ U ∈ Matrix.unitaryGroup (Fin (q + 1)) ℂ,
    IsSubgroupPerpMatrix (star U * Matrix.diagonal (fun j ↦ (y j : ℂ)) * U)}
private theorem isHermitian_conj_real_diag {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℝ) :
    (star U * Matrix.diagonal (fun j ↦ (y j : ℂ)) * U).IsHermitian := by
  have hdiag : (Matrix.diagonal (fun j ↦ (y j : ℂ))).IsHermitian := Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hdiag.eq]
  simp [Matrix.star_eq_conjTranspose, mul_assoc]
private theorem conj_diagonal_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (i j : Fin n) :
    (star A * Matrix.diagonal d * A) i j = ∑ k : Fin n, (star A) i k * d k * A k j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl])
    (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
  simp
private theorem sum_pair_subset {n : ℕ} {α : Type*} [AddCommMonoid α] {p₁ p₂ : Fin n}
    (hp : p₁ ≠ p₂) (f : Fin n → α) (hzero : ∀ k : Fin n, k ≠ p₁ → k ≠ p₂ → f k = 0) :
    ∑ k : Fin n, f k = f p₁ + f p₂ := by
  refine (Finset.sum_subset (Finset.subset_univ ({p₁, p₂} : Finset (Fin n)))
    fun k _ hknot ↦ ?_).symm.trans (Finset.sum_pair hp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hknot
  exact hzero k hknot.1 hknot.2
private theorem mulVec_eq_zero_of_perp {q : ℕ} {X : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ}
    (hsub : X.submatrix Fin.castSucc Fin.castSucc = 0) {w : Fin (q + 1) → ℂ}
    (hw : w (Fin.last q) = 0) : ∑ k : Fin (q + 1), star (w k) * (X.mulVec w) k = 0 := by
  rw [Fin.sum_univ_castSucc, show star (w (Fin.last q)) * (X.mulVec w) (Fin.last q) = 0 by
    simp [hw], add_zero]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
    show X r.castSucc (Fin.last q) * w (Fin.last q) = 0 by simp [hw], add_zero,
    Finset.sum_eq_zero fun s _ ↦ by
      have hXrs : X r.castSucc s.castSucc = 0 := by
        simpa [Matrix.submatrix_apply] using congr_fun (congr_fun hsub r) s
      simp [hXrs], mul_zero]
private theorem mulVec_conj_diag_re {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (y : Fin n → ℝ) (u : Fin n → ℂ) :
    (∑ k : Fin n, star (((star U).mulVec u) k) *
      ((star U * Matrix.diagonal (fun j ↦ (y j : ℂ)) * U).mulVec ((star U).mulVec u)) k).re =
      ∑ j : Fin n, y j * Complex.normSq (u j) := by
  let w : Fin n → ℂ := (star U).mulVec u
  have hUw : U.mulVec w = u := by
    change U.mulVec ((star U).mulVec u) = u
    rw [Matrix.mulVec_mulVec, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mulVec]
  have hmv : (star U * Matrix.diagonal (fun j ↦ (y j : ℂ)) * U).mulVec w =
      (star U).mulVec (fun j ↦ (y j : ℂ) * u j) := by
    rw [mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUw]
    exact congr_arg _ (funext fun j ↦ by simp [Matrix.mulVec_diagonal])
  have hsum : ∑ k : Fin n, star (w k) *
      ((star U * Matrix.diagonal (fun j ↦ (y j : ℂ)) * U).mulVec w) k =
      ∑ j : Fin n, (y j : ℂ) * ((Complex.normSq (u j) : ℝ) : ℂ) := by
    rw [hmv]
    calc
      ∑ k : Fin n, star (w k) * ((star U).mulVec (fun j ↦ (y j : ℂ) * u j)) k
        = ∑ k : Fin n, ∑ j : Fin n, star (w k) * ((star U) k j * ((y j : ℂ) * u j)) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      _ = ∑ j : Fin n, ∑ k : Fin n, ((y j : ℂ) * u j) * (star (U j k * w k)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Matrix.star_apply, star_mul']
          ring
      _ = ∑ j : Fin n, (y j : ℂ) * ((Complex.normSq (u j) : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum, ← star_sum, show ∑ k : Fin n, U j k * w k = u j from
            congr_fun hUw j, mul_assoc, Complex.star_def, Complex.mul_conj]
  change (∑ k : Fin n, star (w k) *
    ((star U * Matrix.diagonal (fun j ↦ (y j : ℂ)) * U).mulVec w) k).re = _
  rw [hsum, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by norm_cast
private theorem at_most_one_pos_of_slice {q : ℕ} {y : Fin (q + 1) → ℝ}
    (hy : y ∈ coadjointPerpSlice q) :
    ∀ j₁ j₂ : Fin (q + 1), 0 < y j₁ → 0 < y j₂ → j₁ = j₂ := by
  rcases hy with ⟨U, hU, hperp⟩
  intro j₁ j₂ hy1 hy2
  by_contra hne
  let a : ℂ := (star U) (Fin.last q) j₁
  let b : ℂ := (star U) (Fin.last q) j₂
  let u : Fin (q + 1) → ℂ := if a = 0 then Pi.single j₁ 1
    else b • (Pi.single j₁ (1 : ℂ) : Fin (q + 1) → ℂ) -
      a • (Pi.single j₂ (1 : ℂ) : Fin (q + 1) → ℂ)
  have hw_last : ((star U).mulVec u) (Fin.last q) = 0 := by
    by_cases ha : a = 0
    · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j₁]
      · simp [u, ha, a]
      · exact fun j _ hj ↦ by simp [u, ha, hj]
      · exact fun hj1 ↦ False.elim (hj1 (Finset.mem_univ j₁))
    · rw [show u = b • (Pi.single j₁ (1 : ℂ) : Fin (q + 1) → ℂ) -
        a • (Pi.single j₂ (1 : ℂ) : Fin (q + 1) → ℂ) by simp [u, ha], Matrix.mulVec, dotProduct]
      have hpair : ∑ j : Fin (q + 1), (star U) (Fin.last q) j *
          ((b • (Pi.single j₁ (1 : ℂ) : Fin (q + 1) → ℂ) -
            a • (Pi.single j₂ (1 : ℂ) : Fin (q + 1) → ℂ)) j) = a * b + b * (-a) :=
        (sum_pair_subset hne _ fun j hj1 hj2 ↦ by simp [hj1, hj2]).trans
          (by simp [hne, Ne.symm hne, a, b])
      exact hpair.trans (by ring)
  have hzero_re : ∑ j : Fin (q + 1), y j * Complex.normSq (u j) = 0 := by
    rw [← mulVec_conj_diag_re hU y u, mulVec_eq_zero_of_perp hperp.2 hw_last, Complex.zero_re]
  by_cases ha : a = 0
  · have hval : ∑ j : Fin (q + 1), y j * Complex.normSq (u j) = y j₁ := by
      rw [Finset.sum_eq_single j₁]
      · simp [u, ha]
      · exact fun j _ hj ↦ by simp [u, ha, hj]
      · exact fun hj1 ↦ False.elim (hj1 (Finset.mem_univ j₁))
    linarith
  · have hpair : ∑ j : Fin (q + 1), y j * Complex.normSq (u j) =
        y j₁ * Complex.normSq (u j₁) + y j₂ * Complex.normSq (u j₂) :=
      sum_pair_subset hne _ fun j hj1 hj2 ↦ by
        rw [show u j = 0 by simp [u, ha, hj1, hj2]]
        simp
    have hnorm2 : 0 < Complex.normSq (u j₂) := by
      rw [show u j₂ = -a by simp [u, ha, Ne.symm hne], Complex.normSq_neg, Complex.normSq_pos]
      exact ha
    linarith [mul_nonneg (le_of_lt hy1) (Complex.normSq_nonneg (u j₁)), mul_pos hy2 hnorm2]

private def permUnitary {n : ℕ} (σ : Fin n ≃ Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i = σ j then 1 else 0
private theorem permUnitary_mem_unitary {n : ℕ} (σ : Fin n ≃ Fin n) :
    permUnitary σ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)
    (fun k _ hk ↦ by simp [permUnitary, Matrix.star_apply, hk])
    (fun hmem ↦ False.elim (hmem (Finset.mem_univ (σ i))))]
  by_cases hij : i = j
  · subst hij
    simp [permUnitary, Matrix.star_apply]
  · simp [permUnitary, Matrix.star_apply, hij]
private theorem conj_diag_permUnitary {n : ℕ} (σ : Fin n ≃ Fin n) (d : Fin n → ℂ) :
    star (permUnitary σ) * Matrix.diagonal d * permUnitary σ =
      Matrix.diagonal (fun j ↦ d (σ j)) := by
  ext i j
  rw [conj_diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single (σ i) (fun k _ hk ↦ by simp [permUnitary, Matrix.star_apply, hk])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ (σ i))))]
    simp [permUnitary, Matrix.star_apply]
  · have hσ : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).trans (Matrix.diagonal_apply_ne _ hij).symm
    by_cases hk : k = σ i
    · simp [permUnitary, Matrix.star_apply, hk, hσ]
    · simp [permUnitary, Matrix.star_apply, hk]
private def embeddedTwoRot {n : ℕ} (p₁ p₂ : Fin n) (c s : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if i = p₁ ∧ j = p₁ then (c : ℂ) else if i = p₁ ∧ j = p₂ then (s : ℂ)
    else if i = p₂ ∧ j = p₁ then (-s : ℂ) else if i = p₂ ∧ j = p₂ then (c : ℂ)
    else if i = j then 1 else 0
private theorem embeddedTwoRot_off_col {n : ℕ} {p₁ p₂ k j : Fin n} (c s : ℝ)
    (hj1 : j ≠ p₁) (hj2 : j ≠ p₂) (hk : k = p₁ ∨ k = p₂) :
    embeddedTwoRot p₁ p₂ c s k j = 0 :=
  hk.elim (fun h ↦ by simp [embeddedTwoRot, h, hj1, hj2, Ne.symm hj1])
    (fun h ↦ by simp [embeddedTwoRot, h, hj1, hj2, Ne.symm hj2])
private theorem embeddedTwoRot_off_row {n : ℕ} {p₁ p₂ k i : Fin n} (c s : ℝ)
    (hk1 : k ≠ p₁) (hk2 : k ≠ p₂) (hi : i = p₁ ∨ i = p₂) :
    embeddedTwoRot p₁ p₂ c s k i = 0 :=
  hi.elim (fun h ↦ by simp [embeddedTwoRot, h, hk1, hk2])
    (fun h ↦ by simp [embeddedTwoRot, h, hk1, hk2])
private theorem embeddedTwoRot_mem_unitary {n : ℕ} {p₁ p₂ : Fin n} (hp : p₁ ≠ p₂)
    {c s : ℝ} (hcs : c * c + s * s = 1) :
    embeddedTwoRot p₁ p₂ c s ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have hcsC : (c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ) = 1 := by exact_mod_cast hcs
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i = p₁ ∨ i = p₂
  · rw [sum_pair_subset hp _ fun k hk1 hk2 ↦ by
      simp [Matrix.star_apply, embeddedTwoRot_off_row c s hk1 hk2 hi]]
    rcases hi with rfl | rfl
    · by_cases hj1 : j = i
      · rw [hj1, Matrix.one_apply_eq, ← hcsC]
        simp [embeddedTwoRot, Matrix.star_apply, Ne.symm hp]
      · by_cases hj2 : j = p₂
        · rw [hj2, Matrix.one_apply_ne hp]
          simp [embeddedTwoRot, Matrix.star_apply, hp, Ne.symm hp]
          ring
        · rw [embeddedTwoRot_off_col c s hj1 hj2 (Or.inl rfl),
            embeddedTwoRot_off_col c s hj1 hj2 (Or.inr rfl)]
          simp [Matrix.one_apply_ne (Ne.symm hj1)]
    · by_cases hj1 : j = p₁
      · rw [hj1, Matrix.one_apply_ne (Ne.symm hp)]
        simp [embeddedTwoRot, Matrix.star_apply, hp, Ne.symm hp]
        ring
      · by_cases hj2 : j = i
        · rw [hj2, Matrix.one_apply_eq, ← hcsC, add_comm]
          simp [embeddedTwoRot, Matrix.star_apply, Ne.symm hp]
        · rw [embeddedTwoRot_off_col c s hj1 hj2 (Or.inl rfl),
            embeddedTwoRot_off_col c s hj1 hj2 (Or.inr rfl)]
          simp [Matrix.one_apply_ne (Ne.symm hj2)]
  · push Not at hi
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by
        have hzero : embeddedTwoRot p₁ p₂ c s k i = 0 := by
          by_cases hk12 : k = p₁ ∨ k = p₂
          · exact embeddedTwoRot_off_col c s hi.1 hi.2 hk12
          · push Not at hk12
            simp [embeddedTwoRot, hk12.1, hk12.2, hk]
        simp [Matrix.star_apply, hzero])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ i)))]
    by_cases hij : i = j
    · subst hij
      simp [embeddedTwoRot, Matrix.star_apply, hi.1, hi.2]
    · simp [embeddedTwoRot, Matrix.star_apply, hi.1, hi.2, hij, Matrix.one_apply_ne hij]
private theorem two_swap_equiv {n : ℕ} {p₁ p₂ j₁ j₂ : Fin n} (hp : p₁ ≠ p₂) (hj : j₁ ≠ j₂) :
    ∃ σ : Fin n ≃ Fin n, σ p₁ = j₁ ∧ σ p₂ = j₂ := by
  let τ₁ : Fin n ≃ Fin n := Equiv.swap p₁ j₁
  let τ₂ : Fin n ≃ Fin n := Equiv.swap p₂ (τ₁.symm j₂)
  refine ⟨τ₂.trans τ₁, ?_, by simp [τ₂]⟩
  have hnep1 : τ₁.symm j₂ ≠ p₁ := fun heq ↦ hj ((Equiv.apply_symm_apply τ₁ j₂).symm.trans
    (by rw [heq, Equiv.swap_apply_left])).symm
  simp only [Equiv.trans_apply]
  rw [Equiv.swap_apply_of_ne_of_ne hp hnep1.symm, Equiv.swap_apply_left]
private theorem conj_perm_rot_perp {q : ℕ} {y : Fin (q + 1) → ℝ} {j₁ j₂ : Fin (q + 1)}
    (hne : j₁ ≠ j₂) (hy_supp : ∀ j : Fin (q + 1), j ≠ j₁ → j ≠ j₂ → y j = 0)
    {c s : ℝ} (hcs : c * c + s * s = 1) (hnull : c * c * y j₁ + s * s * y j₂ = 0) :
    ∃ U ∈ Matrix.unitaryGroup (Fin (q + 1)) ℂ,
      IsSubgroupPerpMatrix (star U * Matrix.diagonal (fun j ↦ (y j : ℂ)) * U) ∧
        (star U * Matrix.diagonal (fun j ↦ (y j : ℂ)) * U) (Fin.last q) (Fin.last q) =
          ((s * s * y j₁ + c * c * y j₂ : ℝ) : ℂ) := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by
    subst hq0
    exact hne (Fin.ext (by omega))
  let p₁ : Fin (q + 1) := (⟨0, hq⟩ : Fin q).castSucc
  let p₂ : Fin (q + 1) := Fin.last q
  have hp : p₁ ≠ p₂ := Fin.castSucc_ne_last _
  rcases two_swap_equiv hp hne with ⟨σ, hσ1, hσ2⟩
  let R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ := embeddedTwoRot p₁ p₂ c s
  let U : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ := permUnitary σ * R
  have hU : U ∈ Matrix.unitaryGroup (Fin (q + 1)) ℂ :=
    Submonoid.mul_mem _ (permUnitary_mem_unitary σ) (embeddedTwoRot_mem_unitary hp hcs)
  have hrew : star U * Matrix.diagonal (fun j ↦ (y j : ℂ)) * U =
      star R * Matrix.diagonal (fun k ↦ (y (σ k) : ℂ)) * R := by
    dsimp [U]
    rw [star_mul, ← conj_diag_permUnitary σ (fun j ↦ (y j : ℂ))]
    simp only [mul_assoc]
  have hentry : ∀ a b : Fin (q + 1),
      (star R * Matrix.diagonal (fun k ↦ (y (σ k) : ℂ)) * R) a b =
        (star R) a p₁ * (y j₁ : ℂ) * R p₁ b + (star R) a p₂ * (y j₂ : ℂ) * R p₂ b := fun a b ↦ by
    rw [conj_diagonal_apply]
    refine (sum_pair_subset hp _ fun k hk1 hk2 ↦ ?_).trans (by rw [hσ1, hσ2])
    simp [hy_supp (σ k) (fun h ↦ hk1 (σ.injective (h.trans hσ1.symm)))
      (fun h ↦ hk2 (σ.injective (h.trans hσ2.symm)))]
  refine ⟨U, hU, ⟨isHermitian_conj_real_diag U y, ?_⟩, ?_⟩
  · rw [hrew]
    ext r t
    simp only [Matrix.submatrix_apply, Matrix.zero_apply, hentry]
    have hr2 : r.castSucc ≠ p₂ := Fin.castSucc_ne_last r
    have ht2 : t.castSucc ≠ p₂ := Fin.castSucc_ne_last t
    by_cases hr1 : r.castSucc = p₁
    · by_cases ht1 : t.castSucc = p₁
      · rw [hr1, ht1, show (star R) p₁ p₁ * (y j₁ : ℂ) * R p₁ p₁ +
            (star R) p₁ p₂ * (y j₂ : ℂ) * R p₂ p₁ = ((c * c * y j₁ + s * s * y j₂ : ℝ) : ℂ) by
          simp [R, embeddedTwoRot, Matrix.star_apply, hp, Ne.symm hp]
          ring]
        exact_mod_cast hnull
      · dsimp [R]
        rw [embeddedTwoRot_off_col c s ht1 ht2 (Or.inl rfl),
          embeddedTwoRot_off_col c s ht1 ht2 (Or.inr rfl)]
        simp
    · have ha1 : (star R) r.castSucc p₁ = 0 := by
        rw [Matrix.star_apply, show R p₁ r.castSucc = 0 from
          embeddedTwoRot_off_col c s hr1 hr2 (Or.inl rfl), star_zero]
      have ha2 : (star R) r.castSucc p₂ = 0 := by
        rw [Matrix.star_apply, show R p₂ r.castSucc = 0 from
          embeddedTwoRot_off_col c s hr1 hr2 (Or.inr rfl), star_zero]
      simp [ha1, ha2]
  · rw [hrew, hentry p₂ p₂]
    simp [R, embeddedTwoRot, Matrix.star_apply, Ne.symm hp]
    ring
private theorem rootDiff_exists_levi {q : ℕ} {j₁ j₂ : Fin (q + 1)} (hne : j₁ ≠ j₂) :
    ∃ U ∈ Matrix.unitaryGroup (Fin (q + 1)) ℂ,
      IsLeviPerpMatrix (star U * Matrix.diagonal (fun j ↦
        (((Pi.single j₁ (1 : ℝ) - Pi.single j₂ (1 : ℝ) : Fin (q + 1) → ℝ) j) : ℂ)) * U) := by
  let y : Fin (q + 1) → ℝ := Pi.single j₁ 1 - Pi.single j₂ 1
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc2 : c * c = 2⁻¹ := (mul_inv (Real.sqrt 2) (Real.sqrt 2)).symm.trans
    (congr_arg Inv.inv (Real.mul_self_sqrt (by positivity)))
  have hy1 : y j₁ = 1 := by simp [y, hne]
  have hy2 : y j₂ = -1 := by simp [y, Ne.symm hne]
  have hnull : c * c * y j₁ + c * c * y j₂ = 0 := by
    rw [hy1, hy2]
    ring
  rcases conj_perm_rot_perp (y := y) (c := c) (s := c) hne
      (fun j h1 h2 ↦ by simp [y, h1, h2]) (by linarith) hnull with ⟨U, hU, hperp, hlast⟩
  exact ⟨U, hU, hperp, hlast.trans (by simp [hnull])⟩

/-- Exact inertia characterization of the non-abelian coadjoint slice:
`y ∈ coadjointPerpSlice q` if and only if `HasAtMostOnePosNeg y`. -/
theorem mem_coadjointPerpSlice_iff (q : ℕ) (y : Fin (q + 1) → ℝ) :
    y ∈ coadjointPerpSlice q ↔ HasAtMostOnePosNeg y := by
  refine ⟨fun hy ↦ ⟨at_most_one_pos_of_slice hy, fun j₁ j₂ hj1 hj2 ↦ ?_⟩, ?_⟩
  · have hnegy : (-y) ∈ coadjointPerpSlice q := by
      rcases hy with ⟨U, hU, hperp⟩
      refine ⟨U, hU, ⟨isHermitian_conj_real_diag U (-y), ?_⟩⟩
      rw [show star U * Matrix.diagonal (fun j ↦ ((-y) j : ℂ)) * U =
          -(star U * Matrix.diagonal (fun j ↦ (y j : ℂ)) * U) from
        Matrix.ext fun i j ↦ by simp [conj_diagonal_apply, Finset.sum_neg_distrib]]
      exact Matrix.ext fun r s ↦ by
        simpa [Matrix.submatrix_apply] using congr_fun (congr_fun hperp.2 r) s
    exact at_most_one_pos_of_slice hnegy j₁ j₂ (by simpa using hj1) (by simpa using hj2)
  · rintro ⟨hpos, hneg⟩
    by_cases hboth : (∃ j₁ : Fin (q + 1), 0 < y j₁) ∧ (∃ j₂ : Fin (q + 1), y j₂ < 0)
    · rcases hboth with ⟨⟨j₁, hj1⟩, ⟨j₂, hj2⟩⟩
      have hne : j₁ ≠ j₂ := fun heq ↦ lt_asymm hj2 (heq ▸ hj1)
      have hab : 0 < y j₁ + (-y j₂) := add_pos hj1 (neg_pos.mpr hj2)
      let c : ℝ := Real.sqrt ((-y j₂) / (y j₁ + (-y j₂)))
      let s : ℝ := Real.sqrt (y j₁ / (y j₁ + (-y j₂)))
      have hc2 : c * c = (-y j₂) / (y j₁ + (-y j₂)) :=
        Real.mul_self_sqrt (div_nonneg (le_of_lt (neg_pos.mpr hj2)) (le_of_lt hab))
      have hs2 : s * s = y j₁ / (y j₁ + (-y j₂)) :=
        Real.mul_self_sqrt (div_nonneg (le_of_lt hj1) (le_of_lt hab))
      have hcs : c * c + s * s = 1 := by
        rw [hc2, hs2, ← add_div, add_comm (-y j₂), div_self (ne_of_gt hab)]
      have hnull : c * c * y j₁ + s * s * y j₂ = 0 := by
        rw [hc2, hs2]
        field_simp [ne_of_gt hab]
        ring
      have hsupp : ∀ j : Fin (q + 1), j ≠ j₁ → j ≠ j₂ → y j = 0 := fun j h1 h2 ↦
        by_contradiction fun hynz ↦ (lt_or_gt_of_ne hynz).elim
          (fun h ↦ h2 (hneg j j₂ h hj2)) (fun h ↦ h1 (hpos j j₁ h hj1))
      rcases conj_perm_rot_perp hne hsupp hcs hnull with ⟨U, hU, hperp, _⟩
      exact ⟨U, hU, hperp⟩
    · have honenz : ∀ j₁ j₂ : Fin (q + 1), y j₁ ≠ 0 → y j₂ ≠ 0 → j₁ = j₂ := fun j₁ j₂ z1 z2 ↦
        if hex : ∃ j : Fin (q + 1), 0 < y j then
          hpos j₁ j₂ ((lt_or_gt_of_ne z1).resolve_left fun h ↦ hboth ⟨hex, ⟨j₁, h⟩⟩)
            ((lt_or_gt_of_ne z2).resolve_left fun h ↦ hboth ⟨hex, ⟨j₂, h⟩⟩)
        else
          hneg j₁ j₂ ((lt_or_gt_of_ne z1).resolve_right fun h ↦ hex ⟨j₁, h⟩)
            ((lt_or_gt_of_ne z2).resolve_right fun h ↦ hex ⟨j₂, h⟩)
      by_cases hex_nz : ∃ j₀ : Fin (q + 1), y j₀ ≠ 0
      · rcases hex_nz with ⟨j₀, hj0⟩
        let σ : Fin (q + 1) ≃ Fin (q + 1) := Equiv.swap (Fin.last q) j₀
        refine ⟨permUnitary σ, permUnitary_mem_unitary σ,
          ⟨isHermitian_conj_real_diag (permUnitary σ) y, ?_⟩⟩
        rw [conj_diag_permUnitary]
        ext r t
        simp only [Matrix.submatrix_apply, Matrix.zero_apply]
        by_cases hrt : r = t
        · subst hrt
          simp only [Matrix.diagonal_apply_eq, Complex.ofReal_eq_zero]
          exact by_contradiction fun hynz ↦ Fin.castSucc_ne_last r (σ.injective
            ((honenz (σ r.castSucc) j₀ hynz hj0).trans
              (Equiv.swap_apply_left (Fin.last q) j₀).symm))
        · exact Matrix.diagonal_apply_ne _ fun h ↦ hrt (Fin.castSucc_injective q h)
      · push Not at hex_nz
        exact ⟨1, Submonoid.one_mem _, ⟨isHermitian_conj_real_diag 1 y,
          Matrix.ext fun r t ↦ by simp [hex_nz, Matrix.submatrix_apply]⟩⟩

/-- Every distinct pair `j₁ ≠ j₂` in `Fin (q + 1)` gives a root-difference vector
`e_{j₁} - e_{j₂}` in `coadjointPerpSlice q` satisfying `HasAtMostOnePosNeg` and conjugating into
both `IsSubgroupPerpMatrix` and `IsLeviPerpMatrix`. -/
theorem rootDiff_mem_coadjointSlice {q : ℕ} {j₁ j₂ : Fin (q + 1)} (hne : j₁ ≠ j₂) :
    (Pi.single j₁ (1 : ℝ) - Pi.single j₂ (1 : ℝ)) ∈ coadjointPerpSlice q ∧
      HasAtMostOnePosNeg (Pi.single j₁ (1 : ℝ) - Pi.single j₂ (1 : ℝ)) ∧
      ∃ U ∈ Matrix.unitaryGroup (Fin (q + 1)) ℂ,
        IsSubgroupPerpMatrix (star U * Matrix.diagonal (fun j ↦
          (((Pi.single j₁ (1 : ℝ) - Pi.single j₂ (1 : ℝ) : Fin (q + 1) → ℝ) j) : ℂ)) * U) ∧
        IsLeviPerpMatrix (star U * Matrix.diagonal (fun j ↦
          (((Pi.single j₁ (1 : ℝ) - Pi.single j₂ (1 : ℝ) : Fin (q + 1) → ℝ) j) : ℂ)) * U) := by
  rcases rootDiff_exists_levi hne with ⟨U, hU, hlev⟩
  exact ⟨⟨U, hU, hlev.1⟩, (mem_coadjointPerpSlice_iff q _).mp ⟨U, hU, hlev.1⟩, U, hU, hlev.1, hlev⟩

/-- Full $K_G = \mathrm{U}(p) \times \mathrm{U}(q + 1)$ coadjoint annihilator slice in
$\mathfrak{t}_G^*$ for $H = \mathrm{U}(p, q)$. -/
def fullCoadjointPerpSlice (p q : ℕ) : Set ((Fin p → ℝ) × (Fin (q + 1) → ℝ)) :=
  {v | ∃ U₁ ∈ Matrix.unitaryGroup (Fin p) ℂ, ∃ U₂ ∈ Matrix.unitaryGroup (Fin (q + 1)) ℂ,
    star U₁ * Matrix.diagonal (fun i ↦ (v.1 i : ℂ)) * U₁ = 0 ∧
      IsSubgroupPerpMatrix (star U₂ * Matrix.diagonal (fun j ↦ (v.2 j : ℂ)) * U₂)}

/-- Full $K_G = \mathrm{U}(p) \times \mathrm{U}(q + 1)$ coadjoint annihilator slice in
$\mathfrak{t}_G^*$ for $H_1 = \mathrm{U}(p, q) \times \mathrm{U}(0, 1)$. -/
def fullLeviPerpSlice (p q : ℕ) : Set ((Fin p → ℝ) × (Fin (q + 1) → ℝ)) :=
  {v | ∃ U₁ ∈ Matrix.unitaryGroup (Fin p) ℂ, ∃ U₂ ∈ Matrix.unitaryGroup (Fin (q + 1)) ℂ,
    star U₁ * Matrix.diagonal (fun i ↦ (v.1 i : ℂ)) * U₁ = 0 ∧
      IsLeviPerpMatrix (star U₂ * Matrix.diagonal (fun j ↦ (v.2 j : ℂ)) * U₂)}

/-- Characterization of `fullCoadjointPerpSlice p q` by `v.1 = 0` and `HasAtMostOnePosNeg v.2`. -/
theorem mem_fullCoadjointSlice_iff (p q : ℕ) (v : (Fin p → ℝ) × (Fin (q + 1) → ℝ)) :
    v ∈ fullCoadjointPerpSlice p q ↔ v.1 = 0 ∧ HasAtMostOnePosNeg v.2 := by
  refine ⟨fun ⟨U₁, hU₁, U₂, hU₂, hv1, hv2⟩ ↦ ?_, fun ⟨hv1, hv2⟩ ↦ ?_⟩
  · have hUU₁ : U₁ * star U₁ = 1 := Matrix.mem_unitaryGroup_iff.mp hU₁
    have hdiag0 : Matrix.diagonal (fun i ↦ (v.1 i : ℂ)) = 0 :=
      (by simp [hUU₁] : Matrix.diagonal (fun i ↦ (v.1 i : ℂ)) =
          (U₁ * star U₁) * Matrix.diagonal (fun i ↦ (v.1 i : ℂ)) * (U₁ * star U₁)).trans
        ((by simp only [mul_assoc] : _ =
            U₁ * (star U₁ * Matrix.diagonal (fun i ↦ (v.1 i : ℂ)) * U₁) * star U₁).trans
          (by simp [hv1]))
    exact ⟨funext fun i ↦ by simpa using congr_fun (congr_fun hdiag0 i) i,
      (mem_coadjointPerpSlice_iff q v.2).mp ⟨U₂, hU₂, hv2⟩⟩
  · rcases (mem_coadjointPerpSlice_iff q v.2).mpr hv2 with ⟨U₂, hU₂, hperp⟩
    exact ⟨1, Submonoid.one_mem _, U₂, hU₂, by simp [hv1], hperp⟩
end CoadjointSlice

/-! ### Section 3: Regular Harish-Chandra Weights and Asymptotic $K$-Support Cones -/

section AsymptoticCone

/-- Integral Harish-Chandra Cartan weight pair $(\lambda, \mu')$ on
$K_G = \mathrm{U}(p) \times \mathrm{U}(q + 1)$. -/
@[scoped ext]
structure HarishChandraWeight (p q : ℕ) where
  /-- Weight coordinates $\lambda_i$ on the compact factor $\mathrm{U}(p)$. -/
  posWeight : Fin p → ℤ
  /-- Weight coordinates $\mu'_j$ on the compact factor $\mathrm{U}(q + 1)$. -/
  negWeight : Fin (q + 1) → ℤ

/-- Decidable equality on `HarishChandraWeight p q`. -/
scoped instance instDecidableEqHCWeight {p q : ℕ} : DecidableEq (HarishChandraWeight p q) :=
  fun a b ↦ decidable_of_iff (a.posWeight = b.posWeight ∧ a.negWeight = b.negWeight)
    HarishChandraWeight.ext_iff.symm

/-- Regularity and $K_G$-dominance predicate on `HarishChandraWeight p q`. -/
def IsRegularHCWeight {p q : ℕ} (wt : HarishChandraWeight p q) : Prop :=
  StrictAnti wt.posWeight ∧ StrictAnti wt.negWeight ∧
    ∀ (i : Fin p) (j : Fin (q + 1)), wt.posWeight i ≠ wt.negWeight j

/-- Decidability instance for `IsRegularHCWeight`. -/
scoped instance instDecidableIsRegularHC {p q : ℕ} (wt : HarishChandraWeight p q) :
    Decidable (IsRegularHCWeight wt) := by
  unfold IsRegularHCWeight StrictAnti
  infer_instance

/-- Signed noncompact positive root generator $\alpha_{i, j}(\lambda, \mu')$ in the real Cartan
dual of $K_G = \mathrm{U}(p) \times \mathrm{U}(q + 1)$. -/
noncomputable def noncompactRootGen {p q : ℕ} (wt : HarishChandraWeight p q) (i : Fin p)
    (j : Fin (q + 1)) : (Fin p → ℝ) × (Fin (q + 1) → ℝ) :=
  if wt.negWeight j < wt.posWeight i then
    (Pi.single i (1 : ℝ), -(Pi.single j (1 : ℝ) : Fin (q + 1) → ℝ))
  else
    (-(Pi.single i (1 : ℝ) : Fin p → ℝ), Pi.single j (1 : ℝ))

/-- Evaluation of `noncompactRootGen` when `wt.negWeight j < wt.posWeight i`. -/
@[scoped simp]
theorem noncompactRootGen_of_gt {p q : ℕ} {wt : HarishChandraWeight p q} {i : Fin p}
    {j : Fin (q + 1)} (h : wt.negWeight j < wt.posWeight i) : noncompactRootGen wt i j =
      (Pi.single i (1 : ℝ), -(Pi.single j (1 : ℝ) : Fin (q + 1) → ℝ)) := by
  simp [noncompactRootGen, h]

/-- Evaluation of `noncompactRootGen` when `wt.posWeight i < wt.negWeight j`. -/
@[scoped simp]
theorem noncompactRootGen_of_lt {p q : ℕ} {wt : HarishChandraWeight p q} {i : Fin p}
    {j : Fin (q + 1)} (h : wt.posWeight i < wt.negWeight j) : noncompactRootGen wt i j =
      (-(Pi.single i (1 : ℝ) : Fin p → ℝ), Pi.single j (1 : ℝ)) := by
  simp [noncompactRootGen, not_lt.mpr (le_of_lt h)]

/-- Every noncompact root generator `noncompactRootGen wt i j` is nonzero. -/
theorem noncompactRootGen_ne_zero {p q : ℕ} (wt : HarishChandraWeight p q) (i : Fin p)
    (j : Fin (q + 1)) : noncompactRootGen wt i j ≠ 0 := fun hzero ↦ by
  have hi : (noncompactRootGen wt i j).1 i = 0 := congr_fun (congr_arg Prod.fst hzero) i
  by_cases h : wt.negWeight j < wt.posWeight i
  · simp [noncompactRootGen, h] at hi
  · simp [noncompactRootGen, h] at hi

/-- Entrywise nonnegativity predicate for a real root-multiplicity matrix. -/
def IsNonnegWeightMatrix {p q : ℕ} (w : Fin p → Fin (q + 1) → ℝ) : Prop :=
  ∀ (i : Fin p) (j : Fin (q + 1)), 0 ≤ w i j

/-- Real linear combination $\sum_{i, j} w_{i, j} \alpha_{i, j}(\lambda, \mu')$. -/
noncomputable def rootConeCombo {p q : ℕ} (wt : HarishChandraWeight p q)
    (w : Fin p → Fin (q + 1) → ℝ) : (Fin p → ℝ) × (Fin (q + 1) → ℝ) :=
  ∑ i : Fin p, ∑ j : Fin (q + 1), w i j • noncompactRootGen wt i j

/-- `rootConeCombo` maps the zero weight matrix to `0`. -/
@[scoped simp]
theorem rootConeCombo_zero {p q : ℕ} (wt : HarishChandraWeight p q) : rootConeCombo wt 0 = 0 := by
  simp [rootConeCombo]

/-- Asymptotic $K_G$-support cone $\mathrm{AS}_K(\lambda, \mu')$ realized as a `PointedCone`
over `ℝ` in `(Fin p → ℝ) × (Fin (q + 1) → ℝ)`. -/
noncomputable def asymptoticSupportCone {p q : ℕ} (wt : HarishChandraWeight p q) :
    PointedCone ℝ ((Fin p → ℝ) × (Fin (q + 1) → ℝ)) where
  carrier := {v | ∃ w : Fin p → Fin (q + 1) → ℝ, IsNonnegWeightMatrix w ∧ rootConeCombo wt w = v}
  add_mem' := by
    rintro u v ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
    refine ⟨w₁ + w₂, fun i j ↦ add_nonneg (hw₁ i j) (hw₂ i j), ?_⟩
    simp only [rootConeCombo, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  zero_mem' := ⟨0, fun _ _ ↦ le_refl 0, rootConeCombo_zero wt⟩
  smul_mem' := by
    rintro c v ⟨w, hw, rfl⟩
    refine ⟨(c : ℝ) • w, fun i j ↦ mul_nonneg c.2 (hw i j), ?_⟩
    change rootConeCombo wt ((c : ℝ) • w) = (c : ℝ) • rootConeCombo wt w
    simp only [rootConeCombo, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Membership in `asymptoticSupportCone wt` via a nonnegative weight matrix. -/
@[scoped simp]
theorem mem_asymptoticSupportCone_iff {p q : ℕ} (wt : HarishChandraWeight p q)
    (v : (Fin p → ℝ) × (Fin (q + 1) → ℝ)) :
    v ∈ asymptoticSupportCone wt ↔
      ∃ w : Fin p → Fin (q + 1) → ℝ, IsNonnegWeightMatrix w ∧ rootConeCombo wt w = v := Iff.rfl

/-- Every unit root-weight matrix satisfies `IsNonnegWeightMatrix`, and every signed noncompact
root generator lies in `asymptoticSupportCone wt`. -/
theorem noncompactRootGen_mem_cone {p q : ℕ} (wt : HarishChandraWeight p q) (i : Fin p)
    (j : Fin (q + 1)) :
    IsNonnegWeightMatrix (fun a b ↦ if a = i ∧ b = j then (1 : ℝ) else 0) ∧
      noncompactRootGen wt i j ∈ asymptoticSupportCone wt := by
  let w : Fin p → Fin (q + 1) → ℝ := fun a b ↦ if a = i ∧ b = j then 1 else 0
  have hw : IsNonnegWeightMatrix w := fun a b ↦
    if h : a = i ∧ b = j then by simp [w, h] else by simp [w, h]
  refine ⟨hw, w, hw, ?_⟩
  simp only [rootConeCombo, w]
  rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i))),
    Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
  simp
end AsymptoticCone

/-! ### Section 4: Kobayashi's Symplectic and Coadjoint Asymptotic Cone Disjointness Theorem -/

section KobayashiEquivalence

/-- Compact-factor asymptotic cone disjointness (Condition A). -/
def IsAsymptoticConeDisjoint {p q : ℕ} (wt : HarishChandraWeight p q) : Prop :=
  ∀ w : Fin p → Fin (q + 1) → ℝ, IsNonnegWeightMatrix w → (rootConeCombo wt w).1 = 0 → w = 0

/-- Full non-abelian coadjoint slice disjointness for $H = \mathrm{U}(p, q)$. -/
def IsCoadjointSliceDisjoint {p q : ℕ} (wt : HarishChandraWeight p q) : Prop :=
  ∀ v : (Fin p → ℝ) × (Fin (q + 1) → ℝ),
    v ∈ asymptoticSupportCone wt → v ∈ fullCoadjointPerpSlice p q → v = 0

/-- Full Levi coadjoint slice disjointness for
$H_1 = \mathrm{U}(p, q) \times \mathrm{U}(0, 1) \le \mathrm{U}(p, q + 1)$. -/
def IsLeviSliceDisjoint {p q : ℕ} (wt : HarishChandraWeight p q) : Prop :=
  ∀ v : (Fin p → ℝ) × (Fin (q + 1) → ℝ),
    v ∈ asymptoticSupportCone wt → v ∈ fullLeviPerpSlice p q → v = 0

/-- Uniform row-sign condition (Condition B) across `j : Fin (q + 1)` for each `i : Fin p`. -/
def HasUniformRowSign {p q : ℕ} (wt : HarishChandraWeight p q) : Prop :=
  ∀ i : Fin p,
    (∀ j : Fin (q + 1), wt.negWeight j < wt.posWeight i) ∨
      (∀ j : Fin (q + 1), wt.posWeight i < wt.negWeight j)

/-- Block-separated (unstraddled) Harish-Chandra chamber condition. -/
def IsBlockSeparatedChamber {p q : ℕ} (wt : HarishChandraWeight p q) : Prop :=
  ∀ i : Fin p, wt.negWeight 0 < wt.posWeight i ∨ wt.posWeight i < wt.negWeight (Fin.last q)

/-- Decidability instance for `IsBlockSeparatedChamber`. -/
scoped instance instDecidableBlockSeparated {p q : ℕ} (wt : HarishChandraWeight p q) :
    Decidable (IsBlockSeparatedChamber wt) := by
  unfold IsBlockSeparatedChamber
  infer_instance

/-- On regular Harish-Chandra weights, `HasUniformRowSign ↔ IsBlockSeparatedChamber`. -/
theorem uniformRowSign_iff_separated {p q : ℕ} {wt : HarishChandraWeight p q}
    (hreg : IsRegularHCWeight wt) : HasUniformRowSign wt ↔ IsBlockSeparatedChamber wt :=
  ⟨fun hunif i ↦ (hunif i).elim (fun h ↦ Or.inl (h 0)) (fun h ↦ Or.inr (h (Fin.last q))),
    fun hsep i ↦ (hsep i).elim
      (fun h ↦ Or.inl fun j ↦ lt_of_le_of_lt (hreg.2.1.antitone (Fin.zero_le j)) h)
      (fun h ↦ Or.inr fun j ↦ lt_of_lt_of_le h (hreg.2.1.antitone (Fin.le_last j)))⟩

/-- On regular Harish-Chandra weights, `IsBlockSeparatedChamber` holds iff no `posWeight i`
straddles `negWeight j₂ < posWeight i < negWeight j₁`. -/
theorem blockSeparated_iff_no_straddle {p q : ℕ} {wt : HarishChandraWeight p q}
    (hreg : IsRegularHCWeight wt) :
    IsBlockSeparatedChamber wt ↔
      ¬ ∃ (i : Fin p) (j₁ j₂ : Fin (q + 1)),
        wt.posWeight i < wt.negWeight j₁ ∧ wt.negWeight j₂ < wt.posWeight i := by
  rw [← uniformRowSign_iff_separated hreg]
  refine ⟨fun hunif ⟨i, j₁, j₂, hj1, hj2⟩ ↦
    (hunif i).elim (fun h ↦ lt_asymm hj1 (h j₁)) (fun h ↦ lt_asymm hj2 (h j₂)), fun hno i ↦ ?_⟩
  by_cases hex : ∃ j₁ : Fin (q + 1), wt.posWeight i < wt.negWeight j₁
  · rcases hex with ⟨j₁, hj1⟩
    exact Or.inr fun j ↦ (lt_or_gt_of_ne (hreg.2.2 i j)).resolve_right fun hgt ↦
      hno ⟨i, j₁, j, hj1, hgt⟩
  · push Not at hex
    exact Or.inl fun j ↦ lt_of_le_of_ne (hex j) (hreg.2.2 i j).symm
private theorem rootConeCombo_fst_apply {p q : ℕ} (wt : HarishChandraWeight p q)
    (w : Fin p → Fin (q + 1) → ℝ) (i : Fin p) : (rootConeCombo wt w).1 i =
      ∑ j : Fin (q + 1), w i j * if wt.negWeight j < wt.posWeight i then 1 else -1 := by
  rw [show (rootConeCombo wt w).1 i =
      ∑ a : Fin p, ∑ j : Fin (q + 1), w a j * (noncompactRootGen wt a j).1 i by
    simp [rootConeCombo, Prod.fst_sum, Finset.sum_apply], Finset.sum_eq_single i
    (fun a _ ha ↦ Finset.sum_eq_zero fun j _ ↦ by
      by_cases h : wt.negWeight j < wt.posWeight a
      · simp [noncompactRootGen, h, Pi.single_eq_of_ne' ha]
      · simp [noncompactRootGen, h, Pi.single_eq_of_ne' ha])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : wt.negWeight j < wt.posWeight i
  · simp [noncompactRootGen, h]
  · simp [noncompactRootGen, h]
private theorem asymptoticDisjoint_of_uniform {p q : ℕ} {wt : HarishChandraWeight p q}
    (hunif : HasUniformRowSign wt) : IsAsymptoticConeDisjoint wt := by
  intro w hw hzero
  ext i j
  have hi0 : (rootConeCombo wt w).1 i = 0 := congr_fun hzero i
  rw [rootConeCombo_fst_apply] at hi0
  rcases hunif i with habove | hbelow
  · have hsum : ∑ k : Fin (q + 1), w i k = 0 := by simpa [habove] using hi0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hw i k).mp hsum j (Finset.mem_univ j)
  · have hnot : ∀ k : Fin (q + 1), ¬ wt.negWeight k < wt.posWeight i :=
      fun k hk ↦ lt_asymm hk (hbelow k)
    have hsum_neg : ∑ k : Fin (q + 1), -(w i k) = 0 := by simpa [hnot] using hi0
    rw [Finset.sum_neg_distrib, neg_eq_zero] at hsum_neg
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hw i k).mp hsum_neg j (Finset.mem_univ j)
private theorem coadjointDisjoint_of_asymptotic {p q : ℕ} {wt : HarishChandraWeight p q}
    (hasym : IsAsymptoticConeDisjoint wt) : IsCoadjointSliceDisjoint wt := by
  rintro v ⟨w, hw, rfl⟩ hslice
  rw [hasym w hw ((mem_fullCoadjointSlice_iff p q _).mp hslice).1, rootConeCombo_zero]

/-- Constructive necessity `(¬B → ¬A)`: straddling produces a nonzero ray
$(0, f_{j_1} - f_{j_2})$ in `asymptoticSupportCone wt ∩ fullLeviPerpSlice p q`. -/
theorem exists_leviRay_of_straddle {p q : ℕ} {wt : HarishChandraWeight p q} {i : Fin p}
    {j₁ j₂ : Fin (q + 1)} (hj1 : wt.posWeight i < wt.negWeight j₁)
    (hj2 : wt.negWeight j₂ < wt.posWeight i) :
    ∃ v : (Fin p → ℝ) × (Fin (q + 1) → ℝ),
      v ≠ 0 ∧ v ∈ asymptoticSupportCone wt ∧ v ∈ fullLeviPerpSlice p q := by
  have hne : j₁ ≠ j₂ := fun heq ↦ lt_asymm hj1 (heq ▸ hj2)
  let v := noncompactRootGen wt i j₁ + noncompactRootGen wt i j₂
  have hv_eq : v = ((0 : Fin p → ℝ), Pi.single j₁ (1 : ℝ) - Pi.single j₂ (1 : ℝ)) := by
    dsimp [v]
    rw [noncompactRootGen_of_lt hj1, noncompactRootGen_of_gt hj2]
    exact Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp [sub_eq_add_neg, add_comm])
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h := congr_fun (congr_arg Prod.snd (hv_eq.symm.trans hv0)) j₁
    simp [hne] at h
  rcases rootDiff_exists_levi hne with ⟨U₂, hU₂, hlevi⟩
  refine ⟨v, hv_ne, (asymptoticSupportCone wt).add_mem (noncompactRootGen_mem_cone wt i j₁).2
    (noncompactRootGen_mem_cone wt i j₂).2, ⟨1, Submonoid.one_mem _, U₂, hU₂, ?_, ?_⟩⟩
  · rw [hv_eq]
    simp
  · rw [hv_eq]
    exact hlevi

/-- Kobayashi's Levi coadjoint slice disjointness theorem for
$\mathrm{U}(p, q + 1) \downarrow \mathrm{U}(p, q) \times \mathrm{U}(0, 1)$. -/
theorem leviDisjoint_iff_sep {p q : ℕ} {wt : HarishChandraWeight p q}
    (hreg : IsRegularHCWeight wt) : IsLeviSliceDisjoint wt ↔ IsBlockSeparatedChamber wt := by
  refine ⟨fun hlevi ↦ ?_, fun hsep v hv ⟨U₁, hU₁, U₂, hU₂, hv1, hlev⟩ ↦
    coadjointDisjoint_of_asymptotic
      (asymptoticDisjoint_of_uniform ((uniformRowSign_iff_separated hreg).mpr hsep))
      v hv ⟨U₁, hU₁, U₂, hU₂, hv1, hlev.1⟩⟩
  rw [blockSeparated_iff_no_straddle hreg]
  rintro ⟨i, j₁, j₂, hj1, hj2⟩
  rcases exists_leviRay_of_straddle hj1 hj2 with ⟨v, hv_ne, hv_cone, hv_levi⟩
  exact hv_ne (hlevi v hv_cone hv_levi)

/-- Kobayashi's full coadjoint slice disjointness theorem for
$\mathrm{U}(p, q + 1) \downarrow \mathrm{U}(p, q)$. -/
theorem coadjointDisjoint_iff_sep {p q : ℕ} {wt : HarishChandraWeight p q}
    (hreg : IsRegularHCWeight wt) : IsCoadjointSliceDisjoint wt ↔ IsBlockSeparatedChamber wt :=
  ⟨fun hcoadj ↦ (leviDisjoint_iff_sep hreg).mp fun v hv ⟨U₁, hU₁, U₂, hU₂, hv1, hlev⟩ ↦
    hcoadj v hv ⟨U₁, hU₁, U₂, hU₂, hv1, hlev.1⟩,
    fun hsep ↦ coadjointDisjoint_of_asymptotic
      (asymptoticDisjoint_of_uniform ((uniformRowSign_iff_separated hreg).mpr hsep))⟩

/-- Kobayashi's asymptotic cone disjointness equivalence (block-separated chamber form). -/
theorem asymptoticDisjoint_iff_sep {p q : ℕ} {wt : HarishChandraWeight p q}
    (hreg : IsRegularHCWeight wt) : IsAsymptoticConeDisjoint wt ↔ IsBlockSeparatedChamber wt :=
  ⟨fun hasym ↦ (coadjointDisjoint_iff_sep hreg).mp (coadjointDisjoint_of_asymptotic hasym),
    fun hsep ↦ asymptoticDisjoint_of_uniform ((uniformRowSign_iff_separated hreg).mpr hsep)⟩

/-- Kobayashi's asymptotic cone disjointness equivalence (uniform sign form). -/
theorem asymptoticDisjoint_iff_uniform {p q : ℕ} {wt : HarishChandraWeight p q}
    (hreg : IsRegularHCWeight wt) : IsAsymptoticConeDisjoint wt ↔ HasUniformRowSign wt :=
  (asymptoticDisjoint_iff_sep hreg).trans (uniformRowSign_iff_separated hreg).symm
end KobayashiEquivalence

/-! ### Section 5: Holomorphic Chambers, Contragredient Symmetry, and Chamber Enumeration -/

section ChambersAndCounting

/-- Holomorphic discrete series chamber condition: `negWeight j < posWeight i` for all `i, j`. -/
def IsHolomorphicChamber {p q : ℕ} (wt : HarishChandraWeight p q) : Prop :=
  ∀ (i : Fin p) (j : Fin (q + 1)), wt.negWeight j < wt.posWeight i

/-- Antiholomorphic chamber condition: `posWeight i < negWeight j` for all `i, j`. -/
def IsAntiholomorphicChamber {p q : ℕ} (wt : HarishChandraWeight p q) : Prop :=
  ∀ (i : Fin p) (j : Fin (q + 1)), wt.posWeight i < wt.negWeight j

/-- Every holomorphic chamber is block-separated. -/
theorem holomorphic_imp_separated {p q : ℕ} {wt : HarishChandraWeight p q}
    (hhol : IsHolomorphicChamber wt) : IsBlockSeparatedChamber wt := fun i ↦ Or.inl (hhol i 0)

/-- Every holomorphic chamber satisfies uniform row signs, asymptotic cone disjointness, Levi
slice disjointness, and full non-abelian coadjoint slice disjointness. -/
theorem holomorphic_imp_disjoint {p q : ℕ} {wt : HarishChandraWeight p q}
    (hhol : IsHolomorphicChamber wt) :
    HasUniformRowSign wt ∧ IsAsymptoticConeDisjoint wt ∧
      IsLeviSliceDisjoint wt ∧ IsCoadjointSliceDisjoint wt := by
  have hunif : HasUniformRowSign wt := fun i ↦ Or.inl (hhol i)
  have hasym : IsAsymptoticConeDisjoint wt := asymptoticDisjoint_of_uniform hunif
  have hcoadj : IsCoadjointSliceDisjoint wt := coadjointDisjoint_of_asymptotic hasym
  exact ⟨hunif, hasym,
    fun v hv ⟨U₁, hU₁, U₂, hU₂, hv1, h2⟩ ↦ hcoadj v hv ⟨U₁, hU₁, U₂, hU₂, hv1, h2.1⟩, hcoadj⟩

/-- Every antiholomorphic chamber is block-separated. -/
theorem antiholomorphic_imp_separated {p q : ℕ} {wt : HarishChandraWeight p q}
    (hanti : IsAntiholomorphicChamber wt) : IsBlockSeparatedChamber wt :=
  fun i ↦ Or.inr (hanti i (Fin.last q))

/-- Every antiholomorphic chamber satisfies full non-abelian coadjoint slice disjointness. -/
theorem antiholomorphic_imp_disjoint {p q : ℕ} {wt : HarishChandraWeight p q}
    (hanti : IsAntiholomorphicChamber wt) : IsCoadjointSliceDisjoint wt :=
  coadjointDisjoint_of_asymptotic (asymptoticDisjoint_of_uniform fun i ↦ Or.inr (hanti i))

/-- Contragredient Harish-Chandra parameter reversing indices and negating coordinates. -/
def contragredientHCWeight {p q : ℕ} (wt : HarishChandraWeight p q) : HarishChandraWeight p q where
  posWeight i := -wt.posWeight i.rev
  negWeight j := -wt.negWeight j.rev

/-- Contragredient duality on `HarishChandraWeight` is an involution. -/
@[scoped simp]
theorem contragredientHCWeight_invol {p q : ℕ} (wt : HarishChandraWeight p q) :
    contragredientHCWeight (contragredientHCWeight wt) = wt :=
  HarishChandraWeight.ext (funext fun _ ↦ by simp [contragredientHCWeight])
    (funext fun _ ↦ by simp [contragredientHCWeight])
private theorem strictAnti_neg_rev {k : ℕ} {f : Fin k → ℤ} (hf : StrictAnti f) :
    StrictAnti (fun i : Fin k ↦ -f i.rev) :=
  fun _ _ hab ↦ neg_lt_neg (hf (Fin.rev_lt_rev.mpr hab))

/-- Contragredient duality preserves `IsRegularHCWeight`. -/
theorem isRegular_contragredient_iff {p q : ℕ} (wt : HarishChandraWeight p q) :
    IsRegularHCWeight (contragredientHCWeight wt) ↔ IsRegularHCWeight wt := by
  have hfwd : ∀ w : HarishChandraWeight p q,
      IsRegularHCWeight w → IsRegularHCWeight (contragredientHCWeight w) :=
    fun w hw ↦ ⟨strictAnti_neg_rev hw.1, strictAnti_neg_rev hw.2.1,
      fun i j hij ↦ hw.2.2 i.rev j.rev (neg_inj.mp hij)⟩
  exact ⟨fun h ↦ by simpa using hfwd (contragredientHCWeight wt) h, hfwd wt⟩

/-- Contragredient duality swaps holomorphic and antiholomorphic chambers. -/
theorem holomorphic_contragredient_iff {p q : ℕ} (wt : HarishChandraWeight p q) :
    IsHolomorphicChamber (contragredientHCWeight wt) ↔ IsAntiholomorphicChamber wt :=
  ⟨fun hhol i j ↦ by
    have hij := hhol i.rev j.rev
    simp only [contragredientHCWeight, Fin.rev_rev] at hij
    linarith, fun hanti i j ↦ neg_lt_neg (hanti i.rev j.rev)⟩

/-- Contragredient duality preserves `IsBlockSeparatedChamber`. -/
theorem separated_contragredient_iff {p q : ℕ} (wt : HarishChandraWeight p q) :
    IsBlockSeparatedChamber (contragredientHCWeight wt) ↔ IsBlockSeparatedChamber wt := by
  have hfwd : ∀ w : HarishChandraWeight p q,
      IsBlockSeparatedChamber w → IsBlockSeparatedChamber (contragredientHCWeight w) :=
    fun w hw i ↦ (hw i.rev).elim
      (fun h ↦ Or.inr (by simpa [contragredientHCWeight, Fin.rev_last] using neg_lt_neg h))
      (fun h ↦ Or.inl (by simpa [contragredientHCWeight, Fin.rev_zero] using neg_lt_neg h))
  exact ⟨fun h ↦ by simpa using hfwd (contragredientHCWeight wt) h, hfwd wt⟩

/-- Contragredient duality preserves coadjoint slice disjointness on regular weights. -/
theorem disjoint_contragredient_iff {p q : ℕ} {wt : HarishChandraWeight p q}
    (hreg : IsRegularHCWeight wt) :
    IsCoadjointSliceDisjoint (contragredientHCWeight wt) ↔ IsCoadjointSliceDisjoint wt := by
  rw [coadjointDisjoint_iff_sep ((isRegular_contragredient_iff wt).mpr hreg),
    coadjointDisjoint_iff_sep hreg, separated_contragredient_iff]

/-- Finite set of all $K_G$-dominant Weyl chambers of $\mathfrak{gl}_{p+q+1}(\mathbb{C})$. -/
def kgWeylChambers (p q : ℕ) : Finset (Finset (Fin (p + q + 1))) :=
  Finset.powersetCard p Finset.univ

/-- The number of $K_G$-dominant Weyl chambers equals $\binom{p + q + 1}{p}$. -/
theorem card_kgWeylChambers (p q : ℕ) :
    (kgWeylChambers p q).card = Nat.choose (p + q + 1) p := by simp [kgWeylChambers]

/-- Combinatorial unstraddled chamber predicate on a position subset `S` of `Fin (p + q + 1)`. -/
def IsUnstraddledChamberSet {p q : ℕ} (S : Finset (Fin (p + q + 1))) : Prop :=
  ∀ a ∈ S, (∀ b : Fin (p + q + 1), b ∉ S → a < b) ∨ (∀ b : Fin (p + q + 1), b ∉ S → b < a)

/-- Decidability instance for `IsUnstraddledChamberSet`. -/
scoped instance instDecidableUnstraddledSet {p q : ℕ} (S : Finset (Fin (p + q + 1))) :
    Decidable (IsUnstraddledChamberSet S) := by
  unfold IsUnstraddledChamberSet
  infer_instance

/-- Finite set of $K_G$-dominant Weyl chambers discretely decomposable on $\mathrm{U}(p, q)$. -/
def decomposableChambers (p q : ℕ) : Finset (Finset (Fin (p + q + 1))) :=
  (kgWeylChambers p q).filter IsUnstraddledChamberSet

/-- The $r$-th block-separated chamber (`r : Fin (p + 1)`). -/
def splitBlockChamber (p q : ℕ) (r : Fin (p + 1)) : Finset (Fin (p + q + 1)) :=
  Finset.univ.filter fun k ↦ k.val < r.val ∨ r.val + q + 1 ≤ k.val

/-- Every `splitBlockChamber p q r` has cardinality `p`. -/
theorem card_splitBlockChamber (p q : ℕ) (r : Fin (p + 1)) :
    (splitBlockChamber p q r).card = p := by
  have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (splitBlockChamber p q r))
  let emb : Fin (q + 1) → Fin (p + q + 1) := fun j ↦ ⟨r.val + j.val, by omega⟩
  have hemb_inj : Function.Injective emb := fun j₁ j₂ h ↦
    Fin.ext (Nat.add_left_cancel (congr_arg Fin.val h))
  have hcomp_eq : Finset.univ \ splitBlockChamber p q r = Finset.univ.image emb := by
    ext k
    simp only [Finset.mem_sdiff, splitBlockChamber, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, not_or, not_lt]
    refine ⟨fun ⟨hge, hlt⟩ ↦ ⟨⟨k.val - r.val, by omega⟩, Fin.ext ?_⟩, fun ⟨j, hj⟩ ↦ ?_⟩
    · dsimp [emb]
      omega
    · subst hj
      dsimp [emb]
      omega
  rw [hcomp_eq, Finset.card_image_of_injective _ hemb_inj] at hpart
  simp only [Finset.card_fin] at hpart
  omega

/-- Every `splitBlockChamber p q r` belongs to `decomposableChambers p q`. -/
theorem splitBlockChamber_mem_decomp (p q : ℕ) (r : Fin (p + 1)) :
    splitBlockChamber p q r ∈ decomposableChambers p q := by
  rw [decomposableChambers, Finset.mem_filter, kgWeylChambers, Finset.mem_powersetCard]
  refine ⟨⟨Finset.subset_univ _, card_splitBlockChamber p q r⟩, fun a ha ↦ ?_⟩
  simp only [splitBlockChamber, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  refine ha.imp (fun hlt b hb ↦ ?_) (fun hge b hb ↦ ?_)
  · simp only [splitBlockChamber, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      not_lt] at hb
    exact Fin.lt_def.mpr (lt_of_lt_of_le hlt hb.1)
  · simp only [splitBlockChamber, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hb
    exact Fin.lt_def.mpr (lt_of_lt_of_le (Nat.lt_of_not_ge hb.2) hge)

/-- The map `r ↦ splitBlockChamber p q r` is injective on `Fin (p + 1)`. -/
theorem splitBlockChamber_injective (p q : ℕ) :
    Function.Injective (splitBlockChamber p q) := fun r₁ r₂ heq ↦ by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hk : (⟨r₁.val, by omega⟩ : Fin (p + q + 1)) ∈ splitBlockChamber p q r₂ := by
      simp [splitBlockChamber, hlt]
    rw [← heq] at hk
    simp [splitBlockChamber] at hk
  · have hk : (⟨r₂.val, by omega⟩ : Fin (p + q + 1)) ∈ splitBlockChamber p q r₁ := by
      simp [splitBlockChamber, hgt]
    rw [heq] at hk
    simp [splitBlockChamber] at hk
private theorem eq_splitBlockChamber_of_mem {p q : ℕ} {S : Finset (Fin (p + q + 1))}
    (hS : S ∈ decomposableChambers p q) : ∃ r : Fin (p + 1), S = splitBlockChamber p q r := by
  rw [decomposableChambers, Finset.mem_filter, kgWeylChambers, Finset.mem_powersetCard] at hS
  rcases hS with ⟨⟨hSub, hcardS⟩, hunstrad⟩
  let C : Finset (Fin (p + q + 1)) := Finset.univ \ S
  have hpart : C.card + S.card = (Finset.univ : Finset (Fin (p + q + 1))).card :=
    Finset.card_sdiff_add_card_eq_card hSub
  rw [hcardS, Finset.card_fin] at hpart
  have hC_card : C.card = q + 1 := by omega
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  let b₀ := C.min' hCne
  let b₁ := C.max' hCne
  have hC_iff : ∀ k : Fin (p + q + 1), k ∈ C ↔ b₀.val ≤ k.val ∧ k.val ≤ b₁.val := fun k ↦ by
    refine ⟨fun hk ↦ ⟨Fin.le_def.mp (C.min'_le k hk), Fin.le_def.mp (C.le_max' k hk)⟩, ?_⟩
    rintro ⟨h0, h1⟩
    simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hkS
    have hb0_not : b₀ ∉ S := (Finset.mem_sdiff.mp (C.min'_mem hCne)).2
    have hb1_not : b₁ ∉ S := (Finset.mem_sdiff.mp (C.max'_mem hCne)).2
    exact (hunstrad k hkS).elim (fun h ↦ not_lt_of_ge h0 (Fin.lt_def.mp (h b₀ hb0_not)))
      (fun h ↦ not_lt_of_ge h1 (Fin.lt_def.mp (h b₁ hb1_not)))
  have hb0_add : b₀.val + q ≤ b₁.val := by
    by_contra hlt
    let f : C → Fin q := fun x ↦ ⟨x.1.val - b₀.val, by
      have hx := (hC_iff x.1).mp x.2
      omega⟩
    have hf_inj : Function.Injective f := fun x y hxy ↦ Subtype.ext (Fin.ext (by
      have hx := (hC_iff x.1).mp x.2
      have hy := (hC_iff y.1).mp y.2
      have hv := congr_arg Fin.val hxy
      dsimp [f] at hv
      omega))
    have hcard_le := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_coe, Fintype.card_fin, hC_card] at hcard_le
    omega
  have hb1_lt : b₁.val < p + q + 1 := b₁.isLt
  let r : Fin (p + 1) := ⟨b₀.val, by omega⟩
  let G : Finset (Fin (p + q + 1)) := Finset.univ \ splitBlockChamber p q r
  have hG_sub_C : G ⊆ C := fun k hk ↦ by
    simp only [G, Finset.mem_sdiff, splitBlockChamber, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or, not_lt] at hk
    refine (hC_iff k).mpr ⟨hk.1, ?_⟩
    dsimp [r] at hk
    omega
  have hpG : G.card + (splitBlockChamber p q r).card =
      (Finset.univ : Finset (Fin (p + q + 1))).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  rw [card_splitBlockChamber, Finset.card_fin] at hpG
  have hGC : G = C := Finset.eq_of_subset_of_card_le hG_sub_C (by omega)
  refine ⟨r, Finset.ext fun k ↦ ?_⟩
  have hk_iff := Finset.ext_iff.mp hGC k
  simp only [G, C, Finset.mem_sdiff, Finset.mem_univ, true_and] at hk_iff
  exact not_iff_not.mp hk_iff.symm

/-- Out of all $\binom{p + q + 1}{p}$ $K_G$-dominant Weyl chambers of $\mathrm{U}(p, q + 1)$,
exactly `p + 1` chambers are discretely decomposable on $\mathrm{U}(p, q)$. -/
theorem card_decomposableChambers (p q : ℕ) : (decomposableChambers p q).card = p + 1 := by
  have himg : decomposableChambers p q = Finset.univ.image (splitBlockChamber p q) := by
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hS ↦ (eq_splitBlockChamber_of_mem hS).imp fun _ h ↦ h.symm,
      fun ⟨r, hr⟩ ↦ hr ▸ splitBlockChamber_mem_decomp p q r⟩
  rw [himg, Finset.card_image_of_injective _ (splitBlockChamber_injective p q), Finset.card_fin]
private theorem lt_choose_add_two : ∀ p : ℕ, 1 ≤ p → p + 1 < Nat.choose (p + 2) p
  | 0, hp => by omega
  | 1, _ => by decide
  | p + 2, _ => by
      have ih : (p + 1) + 1 < Nat.choose (p + 3) (p + 1) :=
        lt_choose_add_two (p + 1) (by omega)
      rw [show p + 2 + 2 = p + 4 by omega, Nat.choose_succ_succ (p + 3) (p + 1),
        Nat.choose_succ_self_right (p + 2)]
      omega

/-- Whenever `1 ≤ p` and `1 ≤ q`, strictly fewer than all $K_G$-dominant Weyl chambers are
discretely decomposable on $\mathrm{U}(p, q)$: `p + 1 < (kgWeylChambers p q).card`. -/
theorem decomposable_lt_kgChambers {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    p + 1 < (kgWeylChambers p q).card := by
  rw [card_kgWeylChambers]
  exact lt_of_lt_of_le (lt_choose_add_two p hp) (Nat.choose_le_choose p (by omega))
end ChambersAndCounting

/-! ### Section 6: Blattner Multiplicity Finiteness, Zero Continuous Spectrum, and Chains -/

section BlattnerAndSpectrum

/-- Integral signed noncompact positive root generator in `(Fin p → ℤ) × (Fin (q + 1) → ℤ)`. -/
def intNoncompactRootGen {p q : ℕ} (wt : HarishChandraWeight p q) (i : Fin p)
    (j : Fin (q + 1)) : (Fin p → ℤ) × (Fin (q + 1) → ℤ) :=
  if wt.negWeight j < wt.posWeight i then
    (Pi.single i (1 : ℤ), -(Pi.single j (1 : ℤ) : Fin (q + 1) → ℤ))
  else
    (-(Pi.single i (1 : ℤ) : Fin p → ℤ), Pi.single j (1 : ℤ))

/-- Blattner shifted $K_G$-weight attached to `n : Fin p → Fin (q + 1) → ℕ`. -/
def blattnerShiftedWeight {p q : ℕ} (wt : HarishChandraWeight p q)
    (n : Fin p → Fin (q + 1) → ℕ) : (Fin p → ℤ) × (Fin (q + 1) → ℤ) :=
  (wt.posWeight, wt.negWeight) +
    ∑ i : Fin p, ∑ j : Fin (q + 1), (n i j : ℤ) • intNoncompactRootGen wt i j

/-- Fiber of nonnegative integer multiplicity matrices over $\mathrm{U}(p)$-weight `xi`. -/
def blattnerPosFiber {p q : ℕ} (wt : HarishChandraWeight p q) (xi : Fin p → ℤ) :
    Set (Fin p → Fin (q + 1) → ℕ) := {n | (blattnerShiftedWeight wt n).1 = xi}

/-- Full $K_H = \mathrm{U}(p) \times \mathrm{U}(q)$ Gelfand-Tsetlin branching fiber over
`(xi, eta)`. -/
def khBranchingFiber {p q : ℕ} (wt : HarishChandraWeight p q) (xi : Fin p → ℤ) (eta : Fin q → ℤ) :
    Set (Fin p → Fin (q + 1) → ℕ) :=
  {n | (blattnerShiftedWeight wt n).1 = xi ∧ ∀ r : Fin q,
    (blattnerShiftedWeight wt n).2 r.succ ≤ eta r ∧
      eta r ≤ (blattnerShiftedWeight wt n).2 r.castSucc}

/-- Row sign $\sigma_i \in \{+1, -1\} \subset \mathbb{Z}$ relative to `wt.negWeight 0`. -/
def rowSign {p q : ℕ} (wt : HarishChandraWeight p q) (i : Fin p) : ℤ :=
  if wt.negWeight 0 < wt.posWeight i then 1 else -1

/-- Evaluating `blattnerShiftedWeight` on a unit root-multiplicity matrix adds
`intNoncompactRootGen`. -/
theorem blattnerShifted_unit_eq {p q : ℕ} (wt : HarishChandraWeight p q) (i : Fin p)
    (j : Fin (q + 1)) :
    blattnerShiftedWeight wt (fun a b ↦ if a = i ∧ b = j then 1 else 0) =
      (wt.posWeight, wt.negWeight) + intNoncompactRootGen wt i j := by
  simp only [blattnerShiftedWeight]
  congr 1
  rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i))),
    Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
  simp
private theorem blattnerShifted_fst_apply {p q : ℕ} (wt : HarishChandraWeight p q)
    (n : Fin p → Fin (q + 1) → ℕ) (i : Fin p) : (blattnerShiftedWeight wt n).1 i =
      wt.posWeight i +
        ∑ j : Fin (q + 1), (n i j : ℤ) * if wt.negWeight j < wt.posWeight i then 1 else -1 := by
  rw [show (blattnerShiftedWeight wt n).1 i = wt.posWeight i +
      ∑ a : Fin p, ∑ j : Fin (q + 1), (n a j : ℤ) * (intNoncompactRootGen wt a j).1 i by
    simp [blattnerShiftedWeight, Prod.fst_sum, Finset.sum_apply]]
  congr 1
  rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun j _ ↦ by
      by_cases h : wt.negWeight j < wt.posWeight a
      · simp [intNoncompactRootGen, h, Pi.single_eq_of_ne' ha]
      · simp [intNoncompactRootGen, h, Pi.single_eq_of_ne' ha])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : wt.negWeight j < wt.posWeight i
  · simp [intNoncompactRootGen, h]
  · simp [intNoncompactRootGen, h]

/-- Exact total-degree formula $\sum_{i, j} n_{i, j} = \sum_i \sigma_i (\xi_i - \lambda_i)$ in
any uniform-sign chamber. -/
theorem sum_blattnerFiber_eq {p q : ℕ} {wt : HarishChandraWeight p q}
    (hunif : HasUniformRowSign wt) {xi : Fin p → ℤ} {n : Fin p → Fin (q + 1) → ℕ}
    (hn : n ∈ blattnerPosFiber wt xi) :
    ((∑ i : Fin p, ∑ j : Fin (q + 1), n i j : ℕ) : ℤ) =
      ∑ i : Fin p, rowSign wt i * (xi i - wt.posWeight i) := by
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hxi : (blattnerShiftedWeight wt n).1 i = xi i := congr_fun hn i
  rw [blattnerShifted_fst_apply] at hxi
  rcases hunif i with habove | hbelow
  · have h1 : wt.posWeight i + ∑ j : Fin (q + 1), (n i j : ℤ) = xi i := by simpa [habove] using hxi
    rw [show rowSign wt i = 1 by simp [rowSign, habove 0]]
    linarith
  · have hnot : ∀ j : Fin (q + 1), ¬ wt.negWeight j < wt.posWeight i :=
      fun j hj ↦ lt_asymm hj (hbelow j)
    have h1 : wt.posWeight i + ∑ j : Fin (q + 1), -((n i j : ℤ)) = xi i := by simpa [hnot] using hxi
    rw [Finset.sum_neg_distrib] at h1
    rw [show rowSign wt i = -1 by simp [rowSign, hnot 0]]
    linarith

/-- Explicit natural-number entrywise bound $\sum_i |\xi_i - \lambda_i|$ for the Blattner fiber. -/
def blattnerFiberBound {p q : ℕ} (wt : HarishChandraWeight p q) (xi : Fin p → ℤ) : ℕ :=
  ∑ i : Fin p, (xi i - wt.posWeight i).natAbs

/-- Under `HasUniformRowSign`, every entry `n i j` of `n ∈ blattnerPosFiber wt xi` is bounded
above by `blattnerFiberBound wt xi`. -/
theorem entry_le_blattnerFiberBound {p q : ℕ} {wt : HarishChandraWeight p q}
    (hunif : HasUniformRowSign wt) {xi : Fin p → ℤ} {n : Fin p → Fin (q + 1) → ℕ}
    (hn : n ∈ blattnerPosFiber wt xi) (i : Fin p) (j : Fin (q + 1)) :
    n i j ≤ blattnerFiberBound wt xi := by
  have hj_le := Finset.single_le_sum (f := fun b ↦ n i b) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)
  have hi_le := Finset.single_le_sum (f := fun a ↦ ∑ b : Fin (q + 1), n a b)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hsum_le :
      ((∑ a : Fin p, ∑ b : Fin (q + 1), n a b : ℕ) : ℤ) ≤ (blattnerFiberBound wt xi : ℤ) := by
    rw [sum_blattnerFiber_eq hunif hn]
    unfold blattnerFiberBound rowSign
    push_cast
    refine Finset.sum_le_sum fun a _ ↦ ?_
    split_ifs
    · simpa using le_abs_self (xi a - wt.posWeight a)
    · simpa using neg_le_abs (xi a - wt.posWeight a)
  exact le_trans (le_trans hj_le hi_le) (Int.ofNat_le.mp hsum_le)

/-- In any regular block-separated chamber, `blattnerPosFiber wt xi` is strictly finite. -/
theorem finite_posFiber_of_separated {p q : ℕ} {wt : HarishChandraWeight p q}
    (hreg : IsRegularHCWeight wt) (hsep : IsBlockSeparatedChamber wt) (xi : Fin p → ℤ) :
    (blattnerPosFiber wt xi).Finite :=
  Set.Finite.subset (Fintype.piFinset fun _ : Fin p ↦ Fintype.piFinset fun _ : Fin (q + 1) ↦
    Finset.Iic (blattnerFiberBound wt xi)).finite_toSet fun n hn ↦ by
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Iic]
    exact entry_le_blattnerFiberBound ((uniformRowSign_iff_separated hreg).mpr hsep) hn

/-- In any regular block-separated chamber, `khBranchingFiber wt xi eta` is strictly finite. -/
theorem finite_khFiber_of_separated {p q : ℕ} {wt : HarishChandraWeight p q}
    (hreg : IsRegularHCWeight wt) (hsep : IsBlockSeparatedChamber wt) (xi : Fin p → ℤ)
    (eta : Fin q → ℤ) : (khBranchingFiber wt xi eta).Finite :=
  (finite_posFiber_of_separated hreg hsep xi).subset fun _ hn ↦ hn.1

/-- Sharpness of Blattner finiteness: straddling forces `(blattnerPosFiber wt wt.posWeight)` to
be infinite (`Set.Infinite`). -/
theorem infinite_posFiber_of_straddle {p q : ℕ} {wt : HarishChandraWeight p q} {i : Fin p}
    {j₁ j₂ : Fin (q + 1)} (hj1 : wt.posWeight i < wt.negWeight j₁)
    (hj2 : wt.negWeight j₂ < wt.posWeight i) :
    (blattnerPosFiber wt wt.posWeight).Infinite := by
  have hne : j₁ ≠ j₂ := fun heq ↦ lt_asymm hj1 (heq ▸ hj2)
  let ray : ℕ → (Fin p → Fin (q + 1) → ℕ) :=
    fun k a b ↦ if a = i ∧ (b = j₁ ∨ b = j₂) then k else 0
  have hinj : Function.Injective ray := fun k₁ k₂ hk ↦ by
    simpa [ray] using congr_fun (congr_fun hk i) j₁
  refine Set.infinite_of_injective_forall_mem hinj fun k ↦ funext fun a ↦ ?_
  rw [blattnerShifted_fst_apply]
  by_cases ha : a = i
  · subst ha
    rw [sum_pair_subset hne _ fun j h1 h2 ↦ by simp [ray, h1, h2]]
    simp [ray, not_lt.mpr (le_of_lt hj1), hj2]
  · rw [Finset.sum_eq_zero fun j _ ↦ by simp [ray, ha], add_zero]

/-- Master admissibility equivalence for regular Harish-Chandra parameters. -/
theorem finite_fibers_iff_disjoint {p q : ℕ} {wt : HarishChandraWeight p q}
    (hreg : IsRegularHCWeight wt) :
    (∀ xi : Fin p → ℤ, (blattnerPosFiber wt xi).Finite) ↔ IsCoadjointSliceDisjoint wt := by
  rw [coadjointDisjoint_iff_sep hreg, blockSeparated_iff_no_straddle hreg]
  exact ⟨fun hfin ⟨i, j₁, j₂, hj1, hj2⟩ ↦ infinite_posFiber_of_straddle hj1 hj2 (hfin wt.posWeight),
    fun hno xi ↦ finite_posFiber_of_separated hreg
      ((blockSeparated_iff_no_straddle hreg).mpr hno) xi⟩

/-- Orthogonal continuous-spectrum complement $(\mathrm{span}_{\mathbb{C}} \bigcup_i W_i)^\perp$. -/
noncomputable def continuousSpectrumSubspace {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (W : ι → Submodule ℂ E) : Submodule ℂ E :=
  (Submodule.span ℂ (⋃ i : ι, (W i : Set E)))ᗮ

/-- Purely discrete Hilbert-space decomposition predicate. -/
def HasPurelyDiscreteSpectrum {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W : ι → Submodule ℂ E) : Prop :=
  (Submodule.span ℂ (⋃ i : ι, (W i : Set E))).topologicalClosure = ⊤

/-- On a complete complex Hilbert space, `HasPurelyDiscreteSpectrum W` holds iff
`continuousSpectrumSubspace W = ⊥`. -/
theorem purelyDiscrete_iff_zero_cont {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (W : ι → Submodule ℂ E) :
    HasPurelyDiscreteSpectrum W ↔ continuousSpectrumSubspace W = ⊥ :=
  Submodule.topologicalClosure_eq_top_iff

/-- Vanishing of `continuousSpectrumSubspace W` implies `HasPurelyDiscreteSpectrum W`. -/
theorem purelyDiscrete_of_zero_cont {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {W : ι → Submodule ℂ E}
    (hcont : continuousSpectrumSubspace W = ⊥) : HasPurelyDiscreteSpectrum W :=
  (purelyDiscrete_iff_zero_cont W).mpr hcont

/-- Transitivity of Hilbert discrete decomposability across subgroup chains $G \ge H_1 \ge H_2$. -/
theorem purelyDiscrete_trans_chain {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {κ : ι → Type*} {V : ι → Submodule ℂ E}
    {W : ∀ i : ι, κ i → Submodule ℂ E} (hV : HasPurelyDiscreteSpectrum V)
    (hVW : ∀ i : ι, V i ≤ (⨆ j : κ i, W i j).topologicalClosure) :
    HasPurelyDiscreteSpectrum (fun p : Σ i : ι, κ i ↦ W p.1 p.2) := by
  unfold HasPurelyDiscreteSpectrum at hV ⊢
  rw [← Submodule.iSup_eq_span] at hV ⊢
  have hle : ⨆ i : ι, V i ≤ (⨆ p : Σ i : ι, κ i, W p.1 p.2).topologicalClosure :=
    iSup_le fun i ↦ (hVW i).trans (Submodule.topologicalClosure_mono
      (iSup_le fun j ↦ le_iSup (fun p : Σ a : ι, κ a ↦ W p.1 p.2) ⟨i, j⟩))
  have hclos := Submodule.topologicalClosure_minimal (⨆ i : ι, V i) hle
    (Submodule.isClosed_topologicalClosure _)
  rw [hV] at hclos
  exact top_unique hclos

/-- Tower transitivity along $\mathrm{U}(p, q + 2) \downarrow \mathrm{U}(p, q + 1) \downarrow
\mathrm{U}(p, q)$: interlacing of `negWeight` preserves `IsBlockSeparatedChamber`. -/
theorem separated_of_interlacing_step {p q : ℕ} {wt : HarishChandraWeight p (q + 1)}
    {subWt : HarishChandraWeight p q} (hsep : IsBlockSeparatedChamber wt)
    (hpos : subWt.posWeight = wt.posWeight)
    (hinter : ∀ j : Fin (q + 1),
      wt.negWeight j.succ ≤ subWt.negWeight j ∧
        subWt.negWeight j ≤ wt.negWeight j.castSucc) :
    IsBlockSeparatedChamber subWt := fun i ↦ by
  rw [hpos]
  exact (hsep i).elim (fun h ↦ Or.inl (lt_of_le_of_lt (by simpa using (hinter 0).2) h))
    (fun h ↦ Or.inr (lt_of_lt_of_le h (by simpa [Fin.succ_last] using (hinter (Fin.last q)).1)))

/-- Tensor-product Blattner fiber over `xi` after tensoring with finite weight support `F`. -/
def tensorBlattnerFiber {p q : ℕ} (wt : HarishChandraWeight p q)
    (F : Finset (Fin p → ℤ)) (xi : Fin p → ℤ) :
    Set ((Fin p → Fin (q + 1) → ℕ) × ↥F) :=
  {m | (blattnerShiftedWeight wt m.1).1 + m.2.1 = xi}

/-- Preservation of finite $K_H$-multiplicities under tensoring with a finite-dimensional weight
module. -/
theorem finite_tensorBlattnerFiber {p q : ℕ} {wt : HarishChandraWeight p q}
    (hreg : IsRegularHCWeight wt) (hsep : IsBlockSeparatedChamber wt)
    (F : Finset (Fin p → ℤ)) (xi : Fin p → ℤ) :
    (tensorBlattnerFiber wt F xi).Finite := by
  refine (Set.finite_iUnion fun nu : ↥F ↦
    (finite_posFiber_of_separated hreg hsep (xi - nu.1)).image (fun n ↦ (n, nu))).subset ?_
  rintro ⟨n, nu⟩ hmem
  refine Set.mem_iUnion.mpr ⟨nu, n, funext fun i ↦ ?_, rfl⟩
  have hi := congr_fun hmem i
  simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
  linarith
end BlattnerAndSpectrum

/-! ### Section 7: Concrete Ground Realizations and Sharpness Counterexamples -/

section GroundRealizationsAndCounterexamples

/-- Concrete regular holomorphic discrete series parameter at $(p, q) = (2, 2)$. -/
def holomorphicRankTwoWeight : HarishChandraWeight 2 2 where
  posWeight := ![7, 5]
  negWeight := ![2, 0, -3]

/-- Concrete regular antiholomorphic discrete series parameter at $(p, q) = (2, 2)$ dual to
`holomorphicRankTwoWeight`. -/
def antiholomorphicRankTwoWeight : HarishChandraWeight 2 2 where
  posWeight := ![-5, -7]
  negWeight := ![3, 0, -2]

/-- Concrete regular non-holomorphic, non-antiholomorphic block-separated parameter at
$(p, q) = (3, 2)$. -/
def splitBlockRankThreeWeight : HarishChandraWeight 3 2 where
  posWeight := ![8, 6, -5]
  negWeight := ![3, 1, -2]

/-- Concrete regular straddled Harish-Chandra parameter at $(p, q) = (2, 2)$. -/
def straddledRankTwoWeight : HarishChandraWeight 2 2 where
  posWeight := ![6, 1]
  negWeight := ![4, 0, -3]

/-- Ground verification at $(p, q) = (2, 2)$ for `holomorphicRankTwoWeight`. -/
theorem holomorphicRankTwo_disjoint : IsRegularHCWeight holomorphicRankTwoWeight ∧
      IsHolomorphicChamber holomorphicRankTwoWeight ∧
      IsCoadjointSliceDisjoint holomorphicRankTwoWeight ∧
      (khBranchingFiber holomorphicRankTwoWeight ![9, 5] ![1, -1]).Finite := by
  have hreg : IsRegularHCWeight holomorphicRankTwoWeight := by decide
  have hhol : IsHolomorphicChamber holomorphicRankTwoWeight := by
    unfold IsHolomorphicChamber
    decide
  exact ⟨hreg, hhol, (holomorphic_imp_disjoint hhol).2.2.2,
    finite_khFiber_of_separated hreg (holomorphic_imp_separated hhol) ![9, 5] ![1, -1]⟩

/-- Ground contragredient verification at $(p, q) = (2, 2)$ for `antiholomorphicRankTwoWeight`. -/
theorem antiholomorphicRankTwo_dual :
    contragredientHCWeight holomorphicRankTwoWeight = antiholomorphicRankTwoWeight ∧
      IsRegularHCWeight antiholomorphicRankTwoWeight ∧
      IsAntiholomorphicChamber antiholomorphicRankTwoWeight ∧
      IsCoadjointSliceDisjoint antiholomorphicRankTwoWeight := by
  have hanti : IsAntiholomorphicChamber antiholomorphicRankTwoWeight := by
    unfold IsAntiholomorphicChamber
    decide
  exact ⟨by decide, by decide, hanti, antiholomorphic_imp_disjoint hanti⟩

/-- Ground non-holomorphic realization at $(p, q) = (3, 2)$ for `splitBlockRankThreeWeight`. -/
theorem splitBlockRankThree_disjoint : IsRegularHCWeight splitBlockRankThreeWeight ∧
      ¬ IsHolomorphicChamber splitBlockRankThreeWeight ∧
      ¬ IsAntiholomorphicChamber splitBlockRankThreeWeight ∧
      IsCoadjointSliceDisjoint splitBlockRankThreeWeight := by
  have hreg : IsRegularHCWeight splitBlockRankThreeWeight := by decide
  have hsep : IsBlockSeparatedChamber splitBlockRankThreeWeight := by decide
  exact ⟨hreg, fun hhol ↦ absurd (hhol 2 2) (by decide),
    fun hanti ↦ absurd (hanti 0 0) (by decide), (coadjointDisjoint_iff_sep hreg).mpr hsep⟩

/-- Exact ground chamber counts at $(p, q) = (3, 2)$: `20` total chambers, `4` decomposable. -/
theorem rankThreeTwo_chamber_counts :
    (kgWeylChambers 3 2).card = 20 ∧ (decomposableChambers 3 2).card = 4 := by
  rw [card_kgWeylChambers, card_decomposableChambers]
  decide

/-- Counterexample 1 (straddled middle chamber at $(p, q) = (2, 2)$): `straddledRankTwoWeight`
has infinite Blattner fiber over its own $\mathrm{U}(2)$-weight. -/
theorem straddledRankTwo_infinite : IsRegularHCWeight straddledRankTwoWeight ∧
      ¬ IsCoadjointSliceDisjoint straddledRankTwoWeight ∧
      (blattnerPosFiber straddledRankTwoWeight straddledRankTwoWeight.posWeight).Infinite := by
  have hreg : IsRegularHCWeight straddledRankTwoWeight := by decide
  have hnot_sep : ¬ IsBlockSeparatedChamber straddledRankTwoWeight := by decide
  exact ⟨hreg, fun h ↦ hnot_sep ((coadjointDisjoint_iff_sep hreg).mp h),
    infinite_posFiber_of_straddle (i := 1) (j₁ := 0) (j₂ := 2) (by decide) (by decide)⟩

/-- Counterexample 2 (rank-one compact subgroup $q = 0$, $\mathrm{U}(p, 1) \downarrow
\mathrm{U}(p, 0) = \mathrm{U}(p)$): every regular discrete series parameter is automatically
block-separated, coadjoint-slice disjoint, and $K_H$-admissible. -/
theorem rankOneCompact_all_disjoint {p : ℕ} {wt : HarishChandraWeight p 0}
    (hreg : IsRegularHCWeight wt) :
    IsBlockSeparatedChamber wt ∧ IsCoadjointSliceDisjoint wt ∧
      ∀ xi : Fin p → ℤ, (blattnerPosFiber wt xi).Finite := by
  have hsep : IsBlockSeparatedChamber wt := fun i ↦ (lt_or_gt_of_ne (hreg.2.2 i 0)).symm
  exact ⟨hsep, (coadjointDisjoint_iff_sep hreg).mpr hsep,
    fun xi ↦ finite_posFiber_of_separated hreg hsep xi⟩

/-- Skew-symmetry predicate `Zᵀ = -Z` identifying $\mathfrak{so}(n, \mathbb{C}) \subset
\mathfrak{gl}(n, \mathbb{C})$. -/
def IsRealSkewMatrix {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : Prop := Z.transpose = -Z

/-- Cartan slice of $(\mathfrak{so}(p) \oplus \mathfrak{so}(q + 1))^\perp \subset \mathfrak{t}_G^*$
for $\mathrm{SO}(p, q + 1) \le \mathrm{U}(p, q + 1)$. -/
def realFormPerpSlice (p q : ℕ) : Set ((Fin p → ℝ) × (Fin (q + 1) → ℝ)) :=
  {v | (∀ Z₁ : Matrix (Fin p) (Fin p) ℂ, IsRealSkewMatrix Z₁ →
        Matrix.trace (Matrix.diagonal (fun i ↦ (v.1 i : ℂ)) * Z₁) = 0) ∧
      (∀ Z₂ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ, IsRealSkewMatrix Z₂ →
        Matrix.trace (Matrix.diagonal (fun j ↦ (v.2 j : ℂ)) * Z₂) = 0)}
private theorem skew_diag_eq_zero {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : IsRealSkewMatrix Z) (i : Fin n) : Z i i = 0 := by
  have hself : Z i i = -Z i i := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hZ i) i
  have htwo : (2 : ℂ) * Z i i = 0 :=
    (two_mul (Z i i)).trans ((congrArg (· + Z i i) hself).trans (neg_add_cancel (Z i i)))
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Every real diagonal Cartan functional annihilates $\mathfrak{so}(p) \oplus
\mathfrak{so}(q + 1)$: `realFormPerpSlice p q = Set.univ`. -/
theorem realFormPerpSlice_eq_univ (p q : ℕ) : realFormPerpSlice p q = Set.univ := by
  ext v
  simp only [realFormPerpSlice, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨fun Z₁ hZ₁ ↦ Finset.sum_eq_zero fun i _ ↦ by
      simp [Matrix.diag_apply, Matrix.diagonal_mul, skew_diag_eq_zero hZ₁ i],
    fun Z₂ hZ₂ ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [Matrix.diag_apply, Matrix.diagonal_mul, skew_diag_eq_zero hZ₂ j]⟩

/-- Positive ground properties for `splitBlockRankThreeWeight`, `straddledRankTwoWeight`, and a
nonzero $2 \times 2$ complex skew-symmetric generator. -/
theorem groundWeights_and_skew_pos : IsBlockSeparatedChamber splitBlockRankThreeWeight ∧
      (blattnerPosFiber straddledRankTwoWeight straddledRankTwoWeight.posWeight).Infinite ∧
      IsRealSkewMatrix (Matrix.of fun i j : Fin 2 ↦
        if i = j then 0 else if i = 0 then 1 else -1) := by
  refine ⟨by decide, straddledRankTwo_infinite.2.2, Matrix.ext fun i j ↦ ?_⟩
  fin_cases i
  · fin_cases j
    all_goals simp
  · fin_cases j
    all_goals simp

/-- Counterexample 3 (noncompact real-form subgroup $\mathrm{SO}(2, 3) \le \mathrm{U}(2, 3)$):
even for `holomorphicRankTwoWeight`, the nonzero root generator lies in
`asymptoticSupportCone holomorphicRankTwoWeight ∩ realFormPerpSlice 2 2`. -/
theorem holomorphicRankTwo_realForm : noncompactRootGen holomorphicRankTwoWeight 0 0 ≠ 0 ∧
      noncompactRootGen holomorphicRankTwoWeight 0 0 ∈
        asymptoticSupportCone holomorphicRankTwoWeight ∧
      noncompactRootGen holomorphicRankTwoWeight 0 0 ∈ realFormPerpSlice 2 2 := by
  refine ⟨noncompactRootGen_ne_zero holomorphicRankTwoWeight 0 0,
    (noncompactRootGen_mem_cone holomorphicRankTwoWeight 0 0).2, ?_⟩
  rw [realFormPerpSlice_eq_univ]
  exact Set.mem_univ _
end GroundRealizationsAndCounterexamples
end RepresentationTheory.RealReductive.AsymptoticConeDisjoint
end
