module

public import PaperLib.Algebra.Lie.Sl2Deformation.Basic
public import PaperLib.RingTheory.FilteredAlgebra.GelfandKirillov
public import PaperLib.RingTheory.TwoSidedIdeal.Prime

/-!
# Degree Filtration, Gelfand–Kirillov Dimension, Matrix Representations, and Catoiu Ideals

Building on `PaperLib.Algebra.Lie.Sl2Deformation.Basic`, this module develops the PBW degree
filtration, exact Gelfand–Kirillov dimension, explicit `n`-dimensional matrix representations, and
Catoiu's prime/maximal quotient ideals for `LieAlgebra.DeformedSl2 R u`:

1. **PBW degree filtration and Gelfand–Kirillov dimension**: `degFiltration R u n`, its
   `SetLike.GradedMonoid`, `IsRingFiltration`, and `Algebra.Filtration.IsExhaustive` instances,
   degree-`1` generation (`degFiltration_one_pow`), finite-dimensionality and exact `finrank` over
   any field `k`, and `gkDim_eq_three : Algebra.gkDim k (DeformedSl2 k u) = 3` for all `u : k`.
2. **Explicit `n`-dimensional matrix representations**: `eMat`, `fMat`, `hMat`, and
   `matrixRep R u n : DeformedSl2 R u →ₐ[R] Matrix (Fin n) (Fin n) R` over any commutative ring `R`,
   Casimir scalar action, nilpotency (`e ^ n ↦ 0`, `f ^ n ↦ 0`), base-change compatibility
   (`mapRingHom_matrixRep`), scaled matrix-unit generation (`exists_matrixRep_eq_smul_single`),
   surjectivity over characteristic-zero fields for `u ≠ 0` (`matrixRep_surjective`), and primality
   of `TwoSidedIdeal.ker (matrixRep R u n)` over any characteristic-zero integral domain for `u ≠ 0`
   and `1 ≤ n` (`ker_matrixRep_isPrime_of_isDomain`).
3. **Catoiu's characterization of the representation kernel ideal (`catoiuIdeal`)**: the two-sided
   ideal `catoiuIdeal R u n = (e ^ n, casimir - u ^ 2 * (n ^ 2 - 1))`, equality with the
   representation kernel `catoiuIdeal_eq_ker_matrixRep` over characteristic-zero fields for `u ≠ 0`
   and `1 ≤ n`, the quotient equivalence `catoiuQuotientEquiv`, maximality
   (`catoiuIdeal_isMaximal`), and primality (`catoiuIdeal_isPrime`).

## Main declarations

* `PaperLib.LieAlgebra.DeformedSl2.degFiltration`, `degFiltration_def`, `degFiltration_mono`,
  `instGradedMonoidDegFiltration`, `instIsRingFiltrationDegFiltration`,
  `instIsExhaustiveDegFiltration`, `degFiltration_one_pow`, `degFiltration_finite`,
  `finrank_degFiltration`, `gkDim_eq_three`.
* `PaperLib.LieAlgebra.DeformedSl2.eMat`, `fMat`, `hMat`, `matrixRep`, `matrixRep_e`, `matrixRep_f`,
  `matrixRep_h`, `matrixRep_e_pow_eq_zero`, `matrixRep_f_pow_eq_zero`, `matrixRep_casimir`,
  `mapRingHom_matrixRep`, `exists_matrixRep_eq_smul_single`, `matrixRep_surjective`,
  `ker_matrixRep_isPrime_of_isDomain`.
* `PaperLib.LieAlgebra.DeformedSl2.catoiuIdeal`, `catoiuIdeal_def`, `catoiuIdeal_le_ker_matrixRep`,
  `catoiuIdeal_eq_ker_matrixRep`, `catoiuQuotientEquiv`, `catoiuQuotientEquiv_mk`,
  `catoiuIdeal_isMaximal`, `catoiuIdeal_isPrime`.
-/

noncomputable section

open Polynomial LieAlgebra LieAlgebra.DeformedSl2

namespace PaperLib.LieAlgebra.DeformedSl2

/-! ### 1. Degree filtration and Gelfand–Kirillov dimension -/

section DegreeFiltration

variable (R : Type*) [CommRing R] (u : R)

/-- The total-degree PBW filtration step `degFiltration R u n`, spanned over `R` by the ordered
PBW basis monomials `e ^ i * f ^ j * h ^ k` of total degree `i + j + k ≤ n`. -/
public def degFiltration (n : ℕ) : Submodule R (DeformedSl2 R u) :=
  Submodule.span R (pbwBasis R u '' {idx : ℕ × ℕ × ℕ | idx.1 + idx.2.1 + idx.2.2 ≤ n})

/-- Unfolding lemma for the PBW total-degree filtration step `degFiltration R u n`. -/
public theorem degFiltration_def (n : ℕ) :
    degFiltration R u n =
      Submodule.span R (pbwBasis R u '' {idx : ℕ × ℕ × ℕ | idx.1 + idx.2.1 + idx.2.2 ≤ n}) :=
  (rfl)

/-- Any ordered PBW monomial of total degree `≤ n` belongs to `degFiltration R u n`. -/
public theorem pbwBasis_mem_degFiltration {i j k n : ℕ} (h : i + j + k ≤ n) :
    pbwBasis R u (i, j, k) ∈ degFiltration R u n :=
  Submodule.subset_span ⟨(i, j, k), h, rfl⟩

/-- The PBW degree filtration is monotone in `n`. -/
public theorem degFiltration_mono : Monotone (degFiltration R u) :=
  fun _ _ hmn ↦ Submodule.span_mono (Set.image_mono fun _ h ↦ h.trans hmn)

/-- `1` lies in every step of `degFiltration R u`. -/
public theorem one_mem_degFiltration (n : ℕ) : (1 : DeformedSl2 R u) ∈ degFiltration R u n := by
  simpa using pbwBasis_mem_degFiltration R u (i := 0) (j := 0) (k := 0) (Nat.zero_le n)

/-- The generator `e` lies in `degFiltration R u 1`. -/
public theorem e_mem_degFiltration_one : e R u ∈ degFiltration R u 1 := by
  simpa using pbwBasis_mem_degFiltration R u (i := 1) (j := 0) (k := 0) le_rfl

/-- The generator `f` lies in `degFiltration R u 1`. -/
public theorem f_mem_degFiltration_one : f R u ∈ degFiltration R u 1 := by
  simpa using pbwBasis_mem_degFiltration R u (i := 0) (j := 1) (k := 0) le_rfl

/-- The generator `h` lies in `degFiltration R u 1`. -/
public theorem h_mem_degFiltration_one : h R u ∈ degFiltration R u 1 := by
  simpa using pbwBasis_mem_degFiltration R u (i := 0) (j := 0) (k := 1) le_rfl

private lemma mul_gen_mem_degFiltration {g : DeformedSl2 R u}
    (hg : ∀ i j k : ℕ, pbwBasis R u (i, j, k) * g ∈ degFiltration R u (i + j + k + 1))
    {n : ℕ} {x : DeformedSl2 R u} (hx : x ∈ degFiltration R u n) :
    x * g ∈ degFiltration R u (n + 1) := by
  refine Submodule.span_induction (p := fun y _ ↦ y * g ∈ degFiltration R u (n + 1))
    ?_ (by simp) (fun _ _ _ _ ha hb ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha) hx
  rintro _ ⟨⟨i, j, k⟩, hdeg, rfl⟩
  exact degFiltration_mono R u (Nat.add_le_add_right hdeg 1) (hg i j k)

private lemma mul_h_mem_degFiltration {n : ℕ} {x : DeformedSl2 R u}
    (hx : x ∈ degFiltration R u n) : x * h R u ∈ degFiltration R u (n + 1) :=
  mul_gen_mem_degFiltration R u (fun i j k ↦ by
    rw [pbwBasis_apply, mul_assoc, mul_assoc, ← pow_succ, ← mul_assoc, ← pbwBasis_apply]
    exact pbwBasis_mem_degFiltration R u (by omega)) hx

private lemma mul_f_mem_degFiltration {n : ℕ} {x : DeformedSl2 R u}
    (hx : x ∈ degFiltration R u n) : x * f R u ∈ degFiltration R u (n + 1) :=
  mul_gen_mem_degFiltration R u (fun i j k ↦ by
    induction k with
    | zero =>
      rw [pbwBasis_apply, pow_zero, mul_one, mul_assoc, ← pow_succ]
      simpa only [pbwBasis_apply, pow_zero, mul_one] using
        pbwBasis_mem_degFiltration R u (i := i) (j := j + 1) (k := 0) (n := i + j + 0 + 1)
          (by omega)
    | succ k ih =>
      have hsplit : pbwBasis R u (i, j, k + 1) * f R u =
          (pbwBasis R u (i, j, k) * f R u) * h R u -
            (2 * u) • (pbwBasis R u (i, j, k) * f R u) := by
        simp only [pbwBasis_apply, pow_succ, mul_assoc]
        rw [h_mul_f, mul_sub, mul_sub, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm]
      rw [hsplit]
      exact Submodule.sub_mem _ (mul_h_mem_degFiltration R u ih)
        (Submodule.smul_mem _ (2 * u) (degFiltration_mono R u (by omega) ih))) hx

private lemma mul_e_mem_degFiltration {n : ℕ} {x : DeformedSl2 R u}
    (hx : x ∈ degFiltration R u n) : x * e R u ∈ degFiltration R u (n + 1) :=
  mul_gen_mem_degFiltration R u (fun i j k ↦ by
    induction k with
    | zero =>
      induction j with
      | zero =>
        rw [pbwBasis_apply, pow_zero, mul_one, pow_zero, mul_one, ← pow_succ]
        simpa only [pbwBasis_apply, pow_zero, mul_one] using
          pbwBasis_mem_degFiltration R u (i := i + 1) (j := 0) (k := 0) (n := i + 0 + 0 + 1)
            (by omega)
      | succ j ihj =>
        have hsplit : pbwBasis R u (i, j + 1, 0) * e R u =
            (pbwBasis R u (i, j, 0) * e R u) * f R u - u • pbwBasis R u (i, j, 1) := by
          simp only [pbwBasis_apply, pow_zero, mul_one, pow_succ, mul_assoc]
          rw [f_mul_e, mul_sub, mul_sub, mul_smul_comm, mul_smul_comm, one_mul]
        rw [hsplit]
        exact Submodule.sub_mem _ (mul_f_mem_degFiltration R u ihj)
          (Submodule.smul_mem _ u (pbwBasis_mem_degFiltration R u (by omega)))
    | succ k ihk =>
      have hsplit : pbwBasis R u (i, j, k + 1) * e R u =
          (pbwBasis R u (i, j, k) * e R u) * h R u +
            (2 * u) • (pbwBasis R u (i, j, k) * e R u) := by
        simp only [pbwBasis_apply, pow_succ, mul_assoc]
        rw [h_mul_e, mul_add, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm]
      rw [hsplit]
      exact Submodule.add_mem _ (mul_h_mem_degFiltration R u ihk)
        (Submodule.smul_mem _ (2 * u) (degFiltration_mono R u (by omega) ihk))) hx

private lemma mul_pow_mem_degFiltration {m : ℕ} {x g : DeformedSl2 R u}
    (hg : ∀ {d : ℕ} {z : DeformedSl2 R u}, z ∈ degFiltration R u d →
      z * g ∈ degFiltration R u (d + 1))
    (hx : x ∈ degFiltration R u m) (r : ℕ) :
    x * g ^ r ∈ degFiltration R u (m + r) := by
  induction r with
  | zero => simpa using hx
  | succ r ih => rw [pow_succ, ← mul_assoc, ← Nat.add_assoc]; exact hg ih

/-- `degFiltration R u` is a graded monoid of `R`-submodules. -/
public instance instGradedMonoidDegFiltration : SetLike.GradedMonoid (degFiltration R u) where
  one_mem := one_mem_degFiltration R u 0
  mul_mem {m n x y} hx hy := by
    refine Submodule.span_induction (p := fun z _ ↦ x * z ∈ degFiltration R u (m + n))
      ?_ (by simp) (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
      (fun r _ _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha) hy
    rintro _ ⟨⟨i, j, k⟩, hdeg, rfl⟩
    have hdeg' : i + j + k ≤ n := hdeg
    rw [pbwBasis_apply, ← mul_assoc, ← mul_assoc]
    have h1 := mul_pow_mem_degFiltration R u (fun hz ↦ mul_e_mem_degFiltration R u hz) hx i
    have h2 := mul_pow_mem_degFiltration R u (fun hz ↦ mul_f_mem_degFiltration R u hz) h1 j
    have h3 := mul_pow_mem_degFiltration R u (fun hz ↦ mul_h_mem_degFiltration R u hz) h2 k
    exact degFiltration_mono R u (by omega) h3

/-- `degFiltration R u` is an `ℕ`-indexed ring filtration of `DeformedSl2 R u`. -/
public instance instIsRingFiltrationDegFiltration :
    IsRingFiltration (degFiltration R u) (Algebra.Filtration.prev (degFiltration R u)) :=
  Algebra.Filtration.isRingFiltration (degFiltration_mono R u)

/-- `degFiltration R u` is exhaustive. -/
public instance instIsExhaustiveDegFiltration :
    Algebra.Filtration.IsExhaustive (degFiltration R u) := by
  rw [Algebra.Filtration.isExhaustive_iff_forall_exists_mem (degFiltration_mono R u)]
  intro z
  refine ⟨((pbwBasis R u).repr z).support.sup fun idx ↦ idx.1 + idx.2.1 + idx.2.2, ?_⟩
  have hmem : Finsupp.linearCombination R (pbwBasis R u) ((pbwBasis R u).repr z) ∈
      degFiltration R u (((pbwBasis R u).repr z).support.sup fun idx ↦
        idx.1 + idx.2.1 + idx.2.2) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Submodule.sum_mem _ fun idx hidx ↦
      Submodule.smul_mem _ _ <| pbwBasis_mem_degFiltration R u <|
        Finset.le_sup (f := fun idx : ℕ × ℕ × ℕ ↦ idx.1 + idx.2.1 + idx.2.2) hidx
  rwa [(pbwBasis R u).linearCombination_repr] at hmem

/-- The degree filtration is generated in degree `1`:
`(degFiltration R u 1) ^ n = degFiltration R u n`. -/
public theorem degFiltration_one_pow (n : ℕ) :
    degFiltration R u 1 ^ n = degFiltration R u n := by
  refine le_antisymm (Algebra.Filtration.pow_one_le (degFiltration R u) n) ?_
  rw [degFiltration_def, Submodule.span_le]
  rintro _ ⟨⟨i, j, k⟩, hdeg, rfl⟩
  have h1 : (1 : Submodule R (DeformedSl2 R u)) ≤ degFiltration R u 1 :=
    Submodule.one_le.mpr (one_mem_degFiltration R u 1)
  have hprod : pbwBasis R u (i, j, k) ∈ degFiltration R u 1 ^ (i + j + k) := by
    rw [pbwBasis_apply, pow_add, pow_add]
    exact Submodule.mul_mem_mul
      (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (e_mem_degFiltration_one R u) i)
        (Submodule.pow_mem_pow _ (f_mem_degFiltration_one R u) j))
      (Submodule.pow_mem_pow _ (h_mem_degFiltration_one R u) k)
  exact pow_le_pow_right' h1 hdeg hprod

end DegreeFiltration

section GKDimension

variable (k : Type*) [Field k] (u : k)

private def degIdxFinset (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun idx ↦ (idx.1 : ℕ) + (idx.2.1 : ℕ) + (idx.2.2 : ℕ) ≤ n

private def degFiltrationBasis (n : ℕ) :
    Module.Basis (degIdxFinset n) k (degFiltration k u n) :=
  (Module.Basis.span
    ((pbwBasis k u).linearIndependent.comp
      (fun idx : degIdxFinset n ↦ ((idx.1.1 : ℕ), (idx.1.2.1 : ℕ), (idx.1.2.2 : ℕ)))
      (fun ⟨⟨a₁, a₂, a₃⟩, _⟩ ⟨⟨b₁, b₂, b₃⟩, _⟩ h ↦ Subtype.ext <| by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))))).map
    (LinearEquiv.ofEq _ _ <| by
      rw [degFiltration_def]; congr 1; ext x
      simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      constructor
      · rintro ⟨⟨a, b, c⟩, hm, rfl⟩
        exact ⟨((a : ℕ), (b : ℕ), (c : ℕ)), (Finset.mem_filter.mp hm).2, rfl⟩
      · rintro ⟨⟨i, j, l⟩, hdeg, rfl⟩
        have hdeg' : i + j + l ≤ n := hdeg
        exact ⟨(⟨i, by omega⟩, ⟨j, by omega⟩, ⟨l, by omega⟩), by simp [degIdxFinset, hdeg'], rfl⟩)

/-- Every filtration step `degFiltration k u n` over a field `k` is finite-dimensional. -/
public theorem degFiltration_finite (n : ℕ) : Module.Finite k (degFiltration k u n) :=
  Module.Finite.of_basis (degFiltrationBasis k u n)

/-- Exact dimension of `degFiltration k u n` over a field `k`, equal to the number of integer
lattice points `(i, j, l)` in the `3`-simplex `i + j + l ≤ n`. -/
public theorem finrank_degFiltration (n : ℕ) :
    Module.finrank k (degFiltration k u n) =
      Finset.card (Finset.univ.filter fun idx : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) ↦
        (idx.1 : ℕ) + (idx.2.1 : ℕ) + (idx.2.2 : ℕ) ≤ n) := by
  rw [Module.finrank_eq_card_basis (degFiltrationBasis k u n), Fintype.card_coe]; rfl

/-- **Gelfand–Kirillov dimension of `DeformedSl2 k u`**: over any field `k` and for every
deformation parameter `u : k` (including both `u = 0` and `u ≠ 0`), `DeformedSl2 k u` has
Gelfand–Kirillov dimension `3`. -/
public theorem gkDim_eq_three : Algebra.gkDim k (DeformedSl2 k u) = 3 := by
  have hF_fin : ∀ n : ℕ, Module.Finite k (degFiltration k u n) := degFiltration_finite k u
  have hfin1 : Module.Finite k (degFiltration k u 1) := hF_fin 1
  have hupper : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (Module.finrank k (degFiltration k u n) : ℝ) ≤ C * (n : ℝ) ^ (3 : ℝ) := by
    refine ⟨8, by norm_num, fun n hn ↦ ?_⟩
    have hcard_le : Module.finrank k (degFiltration k u n) ≤ (n + 1) ^ 3 := by
      rw [finrank_degFiltration]
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [pow_three])
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    calc (Module.finrank k (degFiltration k u n) : ℝ)
        ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hcard_le
      _ ≤ (2 * (n : ℝ)) ^ 3 := by gcongr; push_cast; linarith
      _ = 8 * (n : ℝ) ^ (3 : ℝ) := by
          rw [mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num, Real.rpow_ofNat]
  have hlower : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      C * (n : ℝ) ^ (3 : ℝ) ≤ (Module.finrank k ↑(degFiltration k u 1 ^ n) : ℝ) := by
    refine ⟨(1 : ℝ) / 27, by norm_num, fun n _ ↦ ?_⟩
    rw [degFiltration_one_pow, finrank_degFiltration]
    let g : Fin (n / 3 + 1) × Fin (n / 3 + 1) × Fin (n / 3 + 1) →
        Fin (n + 1) × Fin (n + 1) × Fin (n + 1) :=
      fun idx ↦ (⟨idx.1.1, by omega⟩, ⟨idx.2.1.1, by omega⟩, ⟨idx.2.2.1, by omega⟩)
    have hg_inj : Function.Injective g := fun ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ h ↦ by
      simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))
    have hcard_ge : (n / 3 + 1) ^ 3 ≤ (degIdxFinset n).card := by
      calc (n / 3 + 1) ^ 3
          = (Finset.univ.image g).card := by
            rw [Finset.card_image_of_injective _ hg_inj]; simp [pow_three]
        _ ≤ (degIdxFinset n).card := Finset.card_le_card fun x hx ↦ by
            rcases Finset.mem_image.mp hx with ⟨⟨a, b, c⟩, _, rfl⟩
            have ha := Nat.le_of_lt_succ a.isLt; have hb := Nat.le_of_lt_succ b.isLt
            have hc := Nat.le_of_lt_succ c.isLt
            simp only [degIdxFinset, g, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hreal : (n : ℝ) / 3 ≤ ((n / 3 + 1 : ℕ) : ℝ) := by
      have hreal' : (n : ℝ) < 3 * ((n / 3 + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_mul_div_succ n (by decide)
      linarith
    calc ((1 : ℝ) / 27) * (n : ℝ) ^ (3 : ℝ)
        = ((n : ℝ) / 3) ^ 3 := by rw [Real.rpow_ofNat, div_pow]; ring
      _ ≤ ((n / 3 + 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hreal 3
      _ ≤ ((degIdxFinset n).card : ℝ) := by exact_mod_cast hcard_ge
  exact (Algebra.gkDim_eq_of_filtration (degFiltration k u) hF_fin (degFiltration k u 1)
    (one_mem_degFiltration k u 1) (by norm_num : (0 : ℝ) ≤ 3) hupper hlower).trans (by norm_cast)

end GKDimension

/-! ### 2. Explicit `n`-dimensional matrix representations -/

section MatrixRep

variable (R : Type*) [CommRing R] (u : R) (n : ℕ)

/-- Raising matrix `E` of the `n`-dimensional deformed `𝔰𝔩₂` representation over `R`. -/
public def eMat : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 = j then ((j : ℕ) : R) * u else 0

/-- Lowering matrix `F` of the `n`-dimensional deformed `𝔰𝔩₂` representation over `R`. -/
public def fMat : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if (j : ℕ) + 1 = i then ((n - 1 - (j : ℕ) : ℕ) : R) * u else 0

/-- Diagonal Cartan matrix `H` of the `n`-dimensional deformed `𝔰𝔩₂` representation over `R`. -/
public def hMat : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = j then (((n - 1 : ℕ) : R) - 2 * ((i : ℕ) : R)) * u else 0

@[simp, grind =] public theorem eMat_apply (i j : Fin n) :
    eMat R u n i j = if (i : ℕ) + 1 = j then ((j : ℕ) : R) * u else 0 := (rfl)

@[simp, grind =] public theorem fMat_apply (i j : Fin n) :
    fMat R u n i j = if (j : ℕ) + 1 = i then ((n - 1 - (j : ℕ) : ℕ) : R) * u else 0 := (rfl)

@[simp, grind =] public theorem hMat_apply (i j : Fin n) :
    hMat R u n i j = if i = j then (((n - 1 : ℕ) : R) - 2 * ((i : ℕ) : R)) * u else 0 := (rfl)

private lemma eMat_mul_fMat_apply (i k : Fin n) :
    (eMat R u n * fMat R u n) i k =
      if i = k then (((i : ℕ) + 1 : ℕ) : R) * ((n - 1 - (i : ℕ) : ℕ) : R) * u ^ 2 else 0 := by
  rw [Matrix.mul_apply]
  by_cases hik : i = k
  · subst hik; rw [ite_eq_left rfl]
    by_cases hlt : (i : ℕ) + 1 < n
    · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
      · simp only [eMat_apply, fMat_apply, ↓reduceIte]; ring
      · intro j _ hj
        have hne : (i : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [eMat_apply, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [show n - 1 - (i : ℕ) = 0 by omega, Nat.cast_zero, mul_zero, zero_mul]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hne : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
        simp [eMat_apply, hne]
  · rw [ite_eq_right hik]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : (i : ℕ) + 1 = (j : ℕ)
    · have hkj : (k : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hik (Fin.ext (by omega))
      simp [fMat_apply, hkj]
    · simp [eMat_apply, hij]

private lemma fMat_mul_eMat_apply (i k : Fin n) :
    (fMat R u n * eMat R u n) i k =
      if i = k then ((n - (i : ℕ) : ℕ) : R) * ((i : ℕ) : R) * u ^ 2 else 0 := by
  rw [Matrix.mul_apply]
  by_cases hik : i = k
  · subst hik; rw [ite_eq_left rfl]
    by_cases hpos : 0 < (i : ℕ)
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · simp only [fMat_apply, eMat_apply, show (i : ℕ) - 1 + 1 = (i : ℕ) by omega, ↓reduceIte,
          show n - 1 - ((i : ℕ) - 1) = n - (i : ℕ) by omega]; ring
      · intro j _ hj
        have hne : (j : ℕ) + 1 ≠ (i : ℕ) := fun h ↦ hj (Fin.ext (by dsimp only; omega))
        simp [fMat_apply, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [show (i : ℕ) = 0 by omega, Nat.cast_zero, mul_zero, zero_mul]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hne : (j : ℕ) + 1 ≠ (i : ℕ) := by omega
        simp [fMat_apply, hne]
  · rw [ite_eq_right hik]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hji : (j : ℕ) + 1 = (i : ℕ)
    · have hjk : (j : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ hik (Fin.ext (by omega))
      simp [eMat_apply, hjk]
    · simp [fMat_apply, hji]

private lemma hMat_mul_left_apply (M : Matrix (Fin n) (Fin n) R) (i k : Fin n) :
    (hMat R u n * M) i k = ((((n - 1 : ℕ) : R) - 2 * ((i : ℕ) : R)) * u) * M i k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [hMat_apply]
  · intro j _ hji; simp [hMat_apply, hji.symm]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma mul_hMat_right_apply (M : Matrix (Fin n) (Fin n) R) (i k : Fin n) :
    (M * hMat R u n) i k = M i k * ((((n - 1 : ℕ) : R) - 2 * ((k : ℕ) : R)) * u) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp [hMat_apply]
  · intro j _ hjk; simp [hMat_apply, hjk]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Defining commutator `[eMat, fMat] = u • hMat`. -/
public theorem eMat_mul_fMat_sub_fMat_mul_eMat :
    eMat R u n * fMat R u n - fMat R u n * eMat R u n = u • hMat R u n := by
  ext i k
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, eMat_mul_fMat_apply,
    fMat_mul_eMat_apply, hMat_apply]
  split_ifs with hik
  · have hc1 : ((n - 1 : ℕ) : R) = (n : R) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hc2 : ((n - 1 - (i : ℕ) : ℕ) : R) = (n : R) - 1 - ((i : ℕ) : R) := by
      rw [Nat.cast_sub (by omega), hc1]
    rw [Nat.cast_add, Nat.cast_one, hc1, hc2, Nat.cast_sub (by omega : (i : ℕ) ≤ n)]; ring
  · ring

/-- Defining commutator `[hMat, eMat] = (2 * u) • eMat`. -/
public theorem hMat_mul_eMat_sub_eMat_mul_hMat :
    hMat R u n * eMat R u n - eMat R u n * hMat R u n = (2 * u) • eMat R u n := by
  ext i k
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hMat_mul_left_apply,
    mul_hMat_right_apply, eMat_apply]
  split_ifs with hik
  · rw [← hik, Nat.cast_add, Nat.cast_one]; ring
  · ring

/-- Defining commutator `[hMat, fMat] = -(2 * u) • fMat`. -/
public theorem hMat_mul_fMat_sub_fMat_mul_hMat :
    hMat R u n * fMat R u n - fMat R u n * hMat R u n = -(2 * u) • fMat R u n := by
  ext i k
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hMat_mul_left_apply,
    mul_hMat_right_apply, fMat_apply]
  split_ifs with hki
  · rw [← hki, Nat.cast_add, Nat.cast_one]; ring
  · ring

/-- Explicit entries of the `r`-th power `(eMat R u n) ^ r`. -/
public theorem eMat_pow_apply (r : ℕ) (i j : Fin n) :
    (eMat R u n ^ r) i j =
      if (i : ℕ) + r = j then
        ((∏ t ∈ Finset.range r, ((i : ℕ) + 1 + t) : ℕ) : R) * u ^ r
      else 0 := by
  induction r generalizing i j with
  | zero =>
    simp only [pow_zero, add_zero, Finset.prod_range_zero, Nat.cast_one, mul_one,
      Matrix.one_apply, Fin.ext_iff]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hij : (i : ℕ) + (r + 1) = (j : ℕ)
    · rw [ite_eq_left hij, Finset.sum_eq_single ⟨(i : ℕ) + r, by omega⟩]
      · simp only [ih, eMat_apply, ↓reduceIte, show (i : ℕ) + r + 1 = (j : ℕ) by omega,
          Finset.prod_range_succ, Nat.cast_mul, pow_succ, show (i : ℕ) + 1 + r = j by omega]; ring
      · intro k _ hk
        have hne : (i : ℕ) + r ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
        simp [ih, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : (i : ℕ) + r = (k : ℕ)
      · have hne : (k : ℕ) + 1 ≠ (j : ℕ) := by omega
        simp [eMat_apply, hne]
      · simp [ih, hik]

/-- Explicit entries of the `r`-th power `(fMat R u n) ^ r`. -/
public theorem fMat_pow_apply (r : ℕ) (i j : Fin n) :
    (fMat R u n ^ r) i j =
      if (j : ℕ) + r = i then
        ((∏ t ∈ Finset.range r, (n - 1 - ((j : ℕ) + t)) : ℕ) : R) * u ^ r
      else 0 := by
  induction r generalizing i j with
  | zero =>
    simp only [pow_zero, add_zero, Finset.prod_range_zero, Nat.cast_one, mul_one,
      Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hji : (j : ℕ) + (r + 1) = (i : ℕ)
    · rw [ite_eq_left hji, Finset.sum_eq_single ⟨(j : ℕ) + 1, by omega⟩]
      · have hprod :
            (∏ t ∈ Finset.range r, (n - 1 - ((j : ℕ) + 1 + t))) * (n - 1 - (j : ℕ)) =
              ∏ t ∈ Finset.range (r + 1), (n - 1 - ((j : ℕ) + t)) := by
          rw [Finset.prod_range_succ']; congr 1
          exact Finset.prod_congr rfl fun t _ ↦ by congr 1; omega
        simp only [ih, fMat_apply, ↓reduceIte, show (j : ℕ) + 1 + r = (i : ℕ) by omega, pow_succ]
        rw [← hprod, Nat.cast_mul]; ring
      · intro k _ hk
        have hne : (j : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
        simp [fMat_apply, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [ite_eq_right hji]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hjk : (j : ℕ) + 1 = (k : ℕ)
      · have hne : (k : ℕ) + r ≠ (i : ℕ) := by omega
        simp [ih, hne]
      · simp [fMat_apply, hjk]

/-- The raising matrix `eMat R u n` is nilpotent of index at most `n`: `eMat ^ n = 0`. -/
public theorem eMat_pow_eq_zero : eMat R u n ^ n = 0 := by
  ext i j; rw [eMat_pow_apply, Matrix.zero_apply, ite_eq_right (by omega)]

/-- The lowering matrix `fMat R u n` is nilpotent of index at most `n`: `fMat ^ n = 0`. -/
public theorem fMat_pow_eq_zero : fMat R u n ^ n = 0 := by
  ext i j; rw [fMat_pow_apply, Matrix.zero_apply, ite_eq_right (by omega)]

/-- The canonical `n`-dimensional matrix representation `DeformedSl2 R u →ₐ[R] M_n(R)` sending
`(e, f, h)` to `(eMat, fMat, hMat)`. -/
public def matrixRep : DeformedSl2 R u →ₐ[R] Matrix (Fin n) (Fin n) R :=
  liftAlgHom R u (eMat R u n) (fMat R u n) (hMat R u n)
    (eMat_mul_fMat_sub_fMat_mul_eMat R u n)
    (hMat_mul_eMat_sub_eMat_mul_hMat R u n)
    (hMat_mul_fMat_sub_fMat_mul_hMat R u n)

@[simp, grind =] public theorem matrixRep_e : matrixRep R u n (e R u) = eMat R u n :=
  liftAlgHom_e ..

@[simp, grind =] public theorem matrixRep_f : matrixRep R u n (f R u) = fMat R u n :=
  liftAlgHom_f ..

@[simp, grind =] public theorem matrixRep_h : matrixRep R u n (h R u) = hMat R u n :=
  liftAlgHom_h ..

@[simp] public theorem matrixRep_e_pow_eq_zero : matrixRep R u n (e R u ^ n) = 0 := by
  rw [map_pow, matrixRep_e, eMat_pow_eq_zero]

@[simp] public theorem matrixRep_f_pow_eq_zero : matrixRep R u n (f R u ^ n) = 0 := by
  rw [map_pow, matrixRep_f, fMat_pow_eq_zero]

/-- On the `n`-dimensional representation `matrixRep R u n`, the scaled Casimir element acts by
the scalar `u ^ 2 * (n ^ 2 - 1)`. -/
@[simp] public theorem matrixRep_casimir :
    matrixRep R u n (casimir R u) =
      (u ^ 2 * ((n : R) ^ 2 - 1)) • (1 : Matrix (Fin n) (Fin n) R) := by
  rw [casimir_def, map_sub, map_add, map_mul, map_mul, map_ofNat, map_pow, map_smul,
    matrixRep_e, matrixRep_f, matrixRep_h]
  ext i k
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    mul_assoc, sq, hMat_mul_left_apply, hMat_apply]
  have h4 : (((4 : Matrix (Fin n) (Fin n) R) * (eMat R u n * fMat R u n)) i k) =
      (4 : R) * (eMat R u n * fMat R u n) i k := by
    rw [show (4 : Matrix (Fin n) (Fin n) R) = (4 : R) • (1 : Matrix (Fin n) (Fin n) R) by
      rw [← Algebra.algebraMap_eq_smul_one, map_ofNat]]
    rw [Matrix.smul_mul, one_mul, Matrix.smul_apply, smul_eq_mul]
  rw [h4, eMat_mul_fMat_apply]
  split_ifs with hik
  · have hc1 : ((n - 1 : ℕ) : R) = (n : R) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hc2 : ((n - 1 - (i : ℕ) : ℕ) : R) = (n : R) - 1 - ((i : ℕ) : R) := by
      rw [Nat.cast_sub (by omega), hc1]
    rw [Nat.cast_add, Nat.cast_one, hc1, hc2]; ring
  · ring

/-- Base-change compatibility of `matrixRep`: entrywise application of `φ : R →+* S` intertwines
`matrixRep R u n` with `matrixRep S (φ u) n ∘ mapRingHom φ u`. -/
public theorem mapRingHom_matrixRep {S : Type*} [CommRing S] (φ : R →+* S) (x : DeformedSl2 R u) :
    (matrixRep R u n x).map φ = matrixRep S (φ u) n (mapRingHom φ u x) := by
  induction x using induction_generators R u with
  | he =>
    rw [matrixRep_e, mapRingHom_e, matrixRep_e]
    ext i j; simp only [Matrix.map_apply, eMat_apply]; split_ifs <;> simp
  | hf =>
    rw [matrixRep_f, mapRingHom_f, matrixRep_f]
    ext i j; simp only [Matrix.map_apply, fMat_apply]; split_ifs <;> simp
  | hh =>
    rw [matrixRep_h, mapRingHom_h, matrixRep_h]
    ext i j; simp only [Matrix.map_apply, hMat_apply]; split_ifs <;> simp [map_ofNat]
  | halg r =>
    rw [AlgHom.commutes, mapRingHom_algebraMap, AlgHom.commutes]
    ext i j; simp only [Matrix.map_apply, Matrix.algebraMap_matrix_apply]; split_ifs <;> simp
  | hadd x y hx hy => rw [map_add, map_add, map_add, ← hx, ← hy]; ext i j; simp
  | hmul x y hx hy => rw [map_mul, map_mul, map_mul, ← hx, ← hy]; ext i j; simp [Matrix.mul_apply]

private lemma aeval_hMat_apply (p : R[X]) (i j : Fin n) :
    Polynomial.aeval (hMat R u n) p i j =
      if i = j then p.eval ((((n - 1 : ℕ) : R) - 2 * ((i : ℕ) : R)) * u) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_apply, hp, hq, Polynomial.eval_add]; split_ifs <;> simp
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_apply, smul_eq_mul]
    have hpow : ∀ t : ℕ, (hMat R u n ^ t) i j =
        if i = j then ((((n - 1 : ℕ) : R) - 2 * ((i : ℕ) : R)) * u) ^ t else 0 := fun t ↦ by
      induction t with
      | zero => simp [Matrix.one_apply]
      | succ t iht => rw [pow_succ', hMat_mul_left_apply, iht]; split_ifs <;> simp [pow_succ']
    rw [hpow m]; split_ifs <;> simp

/-- **Scaled matrix-unit generation** over an arbitrary commutative ring `R`: for every
`i, j : Fin n`, the image of `matrixRep R u n` contains a nonzero integer times `u ^ m` multiple
of the elementary matrix unit `Matrix.single i j 1`. -/
public theorem exists_matrixRep_eq_smul_single (i j : Fin n) :
    ∃ (x : DeformedSl2 R u) (c : ℤ) (m : ℕ), c ≠ 0 ∧
      matrixRep R u n x = ((c : R) * u ^ m) • Matrix.single i j (1 : R) := by
  let d : Fin n → R := fun t ↦ (((n - 1 : ℕ) : R) - 2 * ((t : ℕ) : R)) * u
  let q : R[X] := ∏ t ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (d t))
  let cj : ℤ := ∏ t ∈ Finset.univ.erase j, (2 * ((t : ℤ) - (j : ℤ)))
  have hcj_ne : cj ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t ht ↦ by
    have hne : (t : ℤ) ≠ (j : ℤ) := fun h ↦ Finset.ne_of_mem_erase ht (Fin.ext (Int.ofNat.inj h))
    omega
  have hrep_q : matrixRep R u n (Polynomial.aeval (h R u) q) =
      ((cj : R) * u ^ (n - 1)) • Matrix.single j j (1 : R) := by
    rw [← Polynomial.aeval_algHom_apply, matrixRep_h]
    ext a b
    rw [aeval_hMat_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    by_cases hab : a = b
    · subst hab
      by_cases haj : a = j
      · subst haj
        simp only [and_self, ↓reduceIte, mul_one, q, Polynomial.eval_prod, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, cj, Int.cast_prod, Int.cast_mul, Int.cast_ofNat,
          Int.cast_sub, Int.cast_natCast]
        have hcard : u ^ (n - 1) = ∏ _t ∈ Finset.univ.erase a, u := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
        rw [hcard, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        dsimp only [d]; ring
      · simp only [Ne.symm haj, and_self, ↓reduceIte, mul_zero, q, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨haj, Finset.mem_univ a⟩) (sub_self _)
    · have hne : ¬ (j = a ∧ j = b) := fun h ↦ hab (h.1.symm.trans h.2)
      simp [hab, hne]
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · let r := (j : ℕ) - (i : ℕ)
    let ce : ℕ := ∏ t ∈ Finset.range r, ((i : ℕ) + 1 + t)
    refine ⟨e R u ^ r * Polynomial.aeval (h R u) q, (ce : ℤ) * cj, r + (n - 1),
      mul_ne_zero (Int.ofNat_ne_zero.mpr (Finset.prod_pos fun _ _ ↦ by omega).ne') hcj_ne, ?_⟩
    rw [map_mul, map_pow, matrixRep_e, hrep_q, Matrix.mul_smul]
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Int.cast_mul, Int.cast_natCast,
      pow_add]
    by_cases hbj : b = j
    · subst hbj
      rw [Matrix.mul_single_apply_same, mul_one, eMat_pow_apply]
      by_cases hai : i = a
      · subst hai; rw [ite_eq_left (by omega), ite_eq_left ⟨rfl, rfl⟩]; dsimp only [ce]; ring
      · rw [ite_eq_right (fun h : (a : ℕ) + r = b ↦ hai (Fin.ext (by omega))),
          ite_eq_right (fun h : i = a ∧ b = b ↦ hai h.1)]; ring
    · rw [Matrix.mul_single_apply_of_ne (1 : R) j j a b hbj _,
        ite_eq_right (fun h : i = a ∧ j = b ↦ hbj h.2.symm)]; ring
  · let r := (i : ℕ) - (j : ℕ)
    let cf : ℕ := ∏ t ∈ Finset.range r, (n - 1 - ((j : ℕ) + t))
    have hcf_pos : 0 < cf := Finset.prod_pos fun t ht ↦ by
      have := Finset.mem_range.mp ht; omega
    refine ⟨f R u ^ r * Polynomial.aeval (h R u) q, (cf : ℤ) * cj, r + (n - 1),
      mul_ne_zero (Int.ofNat_ne_zero.mpr hcf_pos.ne') hcj_ne, ?_⟩
    rw [map_mul, map_pow, matrixRep_f, hrep_q, Matrix.mul_smul]
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Int.cast_mul, Int.cast_natCast,
      pow_add]
    by_cases hbj : b = j
    · subst hbj
      rw [Matrix.mul_single_apply_same, mul_one, fMat_pow_apply]
      by_cases hai : i = a
      · subst hai; rw [ite_eq_left (by omega), ite_eq_left ⟨rfl, rfl⟩]; dsimp only [cf]; ring
      · rw [ite_eq_right (fun h : (b : ℕ) + r = a ↦ hai (Fin.ext (by omega))),
          ite_eq_right (fun h : i = a ∧ b = b ↦ hai h.1)]; ring
    · rw [Matrix.mul_single_apply_of_ne (1 : R) j j a b hbj _,
        ite_eq_right (fun h : i = a ∧ j = b ↦ hbj h.2.symm)]; ring

/-- Over a characteristic-zero field `k`, `matrixRep k u n` is surjective whenever `u ≠ 0`. -/
public theorem matrixRep_surjective (k : Type*) [Field k] [CharZero k] {u : k} (hu : u ≠ 0)
    (n : ℕ) :
    Function.Surjective (matrixRep k u n) := by
  intro M
  have hex : ∀ i j : Fin n, ∃ x : DeformedSl2 k u,
      matrixRep k u n x = Matrix.single i j (1 : k) := fun i j ↦ by
    obtain ⟨x, c, m, hc, hx⟩ := exists_matrixRep_eq_smul_single k u n i j
    have hcu : (c : k) * u ^ m ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hc) (pow_ne_zero m hu)
    exact ⟨((c : k) * u ^ m)⁻¹ • x, by rw [map_smul, hx, smul_smul, inv_mul_cancel₀ hcu, one_smul]⟩
  choose g hg using hex
  refine ⟨∑ i : Fin n, ∑ j : Fin n, M i j • g i j, ?_⟩
  simp only [map_sum, map_smul, hg, Matrix.smul_single, smul_eq_mul, mul_one]
  exact (Matrix.matrix_eq_sum_single M).symm

/-- Over any characteristic-zero integral domain `R`, for `u ≠ 0` and `1 ≤ n`, the two-sided kernel
of `matrixRep R u n` is a prime two-sided ideal of `DeformedSl2 R u`. -/
public theorem ker_matrixRep_isPrime_of_isDomain [IsDomain R] [CharZero R] {u : R} (hu : u ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    (TwoSidedIdeal.ker (matrixRep R u n)).IsPrime := by
  rw [TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem]
  refine ⟨?_, fun a b hab ↦ ?_⟩
  · intro htop
    have h1 : matrixRep R u n 1 = 0 :=
      (TwoSidedIdeal.mem_ker _).mp (htop ▸ TwoSidedIdeal.mem_top _)
    rw [map_one] at h1
    have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M ⟨0, hn⟩ ⟨0, hn⟩) h1
    simp only [Matrix.one_apply_eq, Matrix.zero_apply] at h0
    exact one_ne_zero h0
  · by_contra! hnot
    rcases hnot with ⟨ha, hb⟩
    rw [TwoSidedIdeal.mem_ker] at ha hb
    obtain ⟨i₀, j₀, hA⟩ : ∃ i₀ j₀ : Fin n, matrixRep R u n a i₀ j₀ ≠ 0 := by
      by_contra! hzero; exact ha (Matrix.ext hzero)
    obtain ⟨k₀, l₀, hB⟩ : ∃ k₀ l₀ : Fin n, matrixRep R u n b k₀ l₀ ≠ 0 := by
      by_contra! hzero; exact hb (Matrix.ext hzero)
    obtain ⟨x, c, m, hc, hx⟩ := exists_matrixRep_eq_smul_single R u n j₀ k₀
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M i₀ l₀)
      ((TwoSidedIdeal.mem_ker _).mp (hab x))
    rw [map_mul, map_mul, hx, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single j₀] at hentry
    · simp only [Matrix.single_mul_apply_same, one_mul] at hentry
      exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hc) (pow_ne_zero m hu))
        (mul_ne_zero hA hB) hentry
    · intro t _ htj; simp [Matrix.single_mul_apply_of_ne (1 : R) j₀ k₀ t l₀ htj _]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

end MatrixRep

/-! ### 3. Catoiu's representation kernel ideal (`catoiuIdeal`) -/

section CatoiuIdeal

variable (R : Type*) [CommRing R] (u : R) (n : ℕ)

/-- Catoiu's two-sided ideal `(e ^ n, casimir - u ^ 2 * (n ^ 2 - 1))` of `DeformedSl2 R u`. -/
public def catoiuIdeal : TwoSidedIdeal (DeformedSl2 R u) :=
  TwoSidedIdeal.span
    {e R u ^ n, casimir R u - algebraMap R (DeformedSl2 R u) (u ^ 2 * ((n : R) ^ 2 - 1))}

/-- Unfolding lemma for Catoiu's two-sided ideal `catoiuIdeal R u n`. -/
public theorem catoiuIdeal_def :
    catoiuIdeal R u n = TwoSidedIdeal.span
      {e R u ^ n, casimir R u - algebraMap R (DeformedSl2 R u) (u ^ 2 * ((n : R) ^ 2 - 1))} :=
  (rfl)

/-- `e ^ n` belongs to `catoiuIdeal R u n`. -/
public theorem e_pow_mem_catoiuIdeal : e R u ^ n ∈ catoiuIdeal R u n :=
  TwoSidedIdeal.subset_span (Set.mem_insert _ _)

/-- `casimir - u ^ 2 * (n ^ 2 - 1)` belongs to `catoiuIdeal R u n`. -/
public theorem casimir_sub_mem_catoiuIdeal :
    casimir R u - algebraMap R (DeformedSl2 R u) (u ^ 2 * ((n : R) ^ 2 - 1)) ∈
      catoiuIdeal R u n :=
  TwoSidedIdeal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Over any commutative ring `R`, `catoiuIdeal R u n` is contained in the kernel of
`matrixRep R u n`. -/
public theorem catoiuIdeal_le_ker_matrixRep :
    catoiuIdeal R u n ≤ TwoSidedIdeal.ker (matrixRep R u n) := by
  rw [catoiuIdeal_def, TwoSidedIdeal.span_le]
  rintro x (rfl | rfl)
  · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, matrixRep_e_pow_eq_zero]
  · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, map_sub, matrixRep_casimir, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, sub_self]

section CatoiuField

variable {k : Type*} [Field k]

private lemma aeval_mul_of_comm {Q : Type*} [Ring Q] [Algebra k Q]
    {H X : Q} {c : k} (hHX : H * X = X * (H + algebraMap k Q c)) (p : k[X]) :
    Polynomial.aeval H p * X = X * Polynomial.aeval H (p.comp (Polynomial.X + Polynomial.C c)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, hp, hq, Polynomial.add_comp, map_add, mul_add]
  | monomial m a =>
    have hpow : H ^ m * X = X * (H + algebraMap k Q c) ^ m := by
      induction m with
      | zero => simp
      | succ m ihm => rw [pow_succ, mul_assoc, hHX, ← mul_assoc, ihm, mul_assoc, ← pow_succ]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_add]
    rw [mul_assoc, hpow, ← mul_assoc, Algebra.commutes a X, mul_assoc]

private lemma aeval_mul_pow_of_comm {Q : Type*} [Ring Q] [Algebra k Q]
    {H X : Q} {c : k} (hHX : H * X = X * (H + algebraMap k Q c)) (r : ℕ) (p : k[X]) :
    Polynomial.aeval H p * X ^ r =
      X ^ r * Polynomial.aeval H (p.comp (Polynomial.X + Polynomial.C ((r : k) * c))) := by
  induction r generalizing p with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ← mul_assoc, aeval_mul_of_comm hHX, mul_assoc, ih, ← mul_assoc,
      Polynomial.comp_assoc]
    congr 3
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, map_add]; ring

private lemma aeval_mul_of_mul_eq_smul {Q : Type*} [Ring Q] [Algebra k Q]
    {H v : Q} {c : k} (hv : H * v = c • v) (p : k[X]) :
    Polynomial.aeval H p * v = p.eval c • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, hp, hq, Polynomial.eval_add, add_smul]
  | monomial m a =>
    have hpow : H ^ m * v = c ^ m • v := by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', mul_assoc, ihm, mul_smul_comm, hv, smul_smul, pow_succ', mul_comm]
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← Algebra.smul_def, smul_smul,
      smul_mul_assoc, hpow]

private lemma isCoprime_X_sub_C_of_ne {a b : k} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  refine ⟨Polynomial.C (b - a)⁻¹, Polynomial.C (-(b - a)⁻¹), ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
        Polynomial.C (-(b - a)⁻¹) * (Polynomial.X - Polynomial.C b)
      = Polynomial.C ((b - a)⁻¹ * (b - a)) := by simp only [map_neg, map_mul, map_sub]; ring
    _ = 1 := by rw [inv_mul_cancel₀ hba, map_one]

private lemma prod_X_sub_C_dvd_of_eval_eq_zero {n : ℕ} {w : Fin n → k}
    (hw : Function.Injective w) (s : Finset (Fin n)) {p : k[X]}
    (hp : ∀ r ∈ s, p.eval (w r) = 0) :
    (∏ r ∈ s, (Polynomial.X - Polynomial.C (w r))) ∣ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (IsCoprime.prod_right fun r hr ↦
        isCoprime_X_sub_C_of_ne fun h ↦ ha (by rw [hw h]; exact hr)).mul_dvd
      (Polynomial.dvd_iff_isRoot.mpr (hp a (Finset.mem_insert_self a s)))
      (ih fun r hr ↦ hp r (Finset.mem_insert_of_mem hr))

private lemma four_pow_mul_pow_eq_aeval {Q : Type*} [Ring Q] [Algebra k Q]
    {A B H : Q} {c : k} {p : k[X]}
    (hHB : H * B = B * (H + algebraMap k Q c)) (hAB : (4 : Q) * A * B = Polynomial.aeval H p)
    (r : ℕ) : (4 : Q) ^ r * A ^ r * B ^ r =
      Polynomial.aeval H
        (∏ j ∈ Finset.range r, p.comp (Polynomial.X + Polynomial.C ((j : k) * c))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hcomm4 : (4 : Q) * A ^ r = A ^ r * (4 : Q) := by
      rw [show (4 : Q) = algebraMap k Q 4 from (map_ofNat (algebraMap k Q) 4).symm]
      exact Algebra.commutes 4 _
    calc (4 : Q) ^ (r + 1) * A ^ (r + 1) * B ^ (r + 1)
        = (4 : Q) ^ r * A ^ r * ((4 : Q) * A * B) * B ^ r := by
          rw [pow_succ (4 : Q), pow_succ A, pow_succ' B]; simp only [mul_assoc]
          congr 1; rw [← mul_assoc (4 : Q) (A ^ r), hcomm4, mul_assoc (A ^ r)]
      _ = (4 : Q) ^ r * A ^ r * B ^ r *
            Polynomial.aeval H (p.comp (Polynomial.X + Polynomial.C ((r : k) * c))) := by
          rw [hAB, mul_assoc, aeval_mul_pow_of_comm hHB r p, ← mul_assoc]
      _ = Polynomial.aeval H (∏ j ∈ Finset.range (r + 1),
            p.comp (Polynomial.X + Polynomial.C ((j : k) * c))) := by
          rw [ih, ← map_mul, Finset.prod_range_succ]

private lemma aeval_QPoly_eq_zero [CharZero k] {Q : Type*} [Ring Q] [Algebra k Q]
    {E F H : Q} {n : ℕ} (hn : 1 ≤ n)
    (hHE : H * E = E * (H + algebraMap k Q 2)) (hHF : H * F = F * (H + algebraMap k Q (-2)))
    (hEn : E ^ n = 0)
    (h4EF : (4 : Q) * E * F = Polynomial.aeval H
      (-(Polynomial.X - Polynomial.C ((n : k) + 1)) * (Polynomial.X + Polynomial.C ((n : k) - 1))))
    (h4FE : (4 : Q) * F * E = Polynomial.aeval H
      (-(Polynomial.X + Polynomial.C ((n : k) + 1)) *
        (Polynomial.X - Polynomial.C ((n : k) - 1)))) :
    Polynomial.aeval H
      (∏ r : Fin n, (Polynomial.X - Polynomial.C ((n : k) - 1 - 2 * (r : k)))) = 0 := by
  let QPoly : k[X] := ∏ r : Fin n, (Polynomial.X - Polynomial.C ((n : k) - 1 - 2 * (r : k)))
  let P1 : k[X] := ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C ((n : k) + 1 + 2 * (j : k)))
  let P2 : k[X] :=
    ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (-((n : k) + 1 + 2 * (j : k))))
  have hQ_range : QPoly =
      ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C ((n : k) - 1 - 2 * (j : k))) :=
    Fin.prod_univ_eq_prod_range
      (fun j : ℕ ↦ (Polynomial.X : k[X]) - Polynomial.C ((n : k) - 1 - 2 * (j : k))) n
  have hQ_rev : QPoly =
      ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (-(n : k) + 1 + 2 * (j : k))) := by
    rw [hQ_range]
    refine Finset.prod_bij (fun j _ ↦ n - 1 - j) (fun j hj ↦ Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
      (fun j hj ↦ ⟨n - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩)
      (fun j hj ↦ by
        have := Finset.mem_range.mp hj; congr 2
        rw [Nat.cast_sub (by omega : j ≤ n - 1), Nat.cast_sub hn, Nat.cast_one]; ring)
  have hu : IsUnit ((-1 : Q) ^ n) := isUnit_one.neg.pow n
  have hP1Q : Polynomial.aeval H (P1 * QPoly) = 0 := by
    have hprod : ∏ j ∈ Finset.range n,
        (-(Polynomial.X - Polynomial.C ((n : k) + 1)) *
          (Polynomial.X + Polynomial.C ((n : k) - 1))).comp
          (Polynomial.X + Polynomial.C ((j : k) * (-2))) = (-1 : k[X]) ^ n * (P1 * QPoly) := by
      have hfac : ∀ j : ℕ,
          (-(Polynomial.X - Polynomial.C ((n : k) + 1)) *
            (Polynomial.X + Polynomial.C ((n : k) - 1))).comp
            (Polynomial.X + Polynomial.C ((j : k) * (-2))) =
          (-1 : k[X]) * ((Polynomial.X - Polynomial.C ((n : k) + 1 + 2 * (j : k))) *
            (Polynomial.X - Polynomial.C (-(n : k) + 1 + 2 * (j : k)))) := fun j ↦ by
        simp only [Polynomial.mul_comp, Polynomial.neg_comp, Polynomial.sub_comp,
          Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, map_add, map_sub,
          map_neg, map_mul, map_ofNat]; ring
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hQ_rev]; rfl
    have h0 := four_pow_mul_pow_eq_aeval hHF h4EF n
    rw [hEn, mul_zero, zero_mul, hprod, map_mul, map_pow, map_neg, map_one] at h0
    exact hu.mul_right_eq_zero.mp h0.symm
  have hP2Q : Polynomial.aeval H (P2 * QPoly) = 0 := by
    have hprod : ∏ j ∈ Finset.range n,
        (-(Polynomial.X + Polynomial.C ((n : k) + 1)) *
          (Polynomial.X - Polynomial.C ((n : k) - 1))).comp
          (Polynomial.X + Polynomial.C ((j : k) * 2)) = (-1 : k[X]) ^ n * (P2 * QPoly) := by
      have hfac : ∀ j : ℕ,
          (-(Polynomial.X + Polynomial.C ((n : k) + 1)) *
            (Polynomial.X - Polynomial.C ((n : k) - 1))).comp
            (Polynomial.X + Polynomial.C ((j : k) * 2)) =
          (-1 : k[X]) * ((Polynomial.X - Polynomial.C (-((n : k) + 1 + 2 * (j : k)))) *
            (Polynomial.X - Polynomial.C ((n : k) - 1 - 2 * (j : k)))) := fun j ↦ by
        simp only [Polynomial.mul_comp, Polynomial.neg_comp, Polynomial.sub_comp,
          Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, map_add, map_sub,
          map_neg, map_mul, map_ofNat]; ring
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hQ_range]; rfl
    have h0 := four_pow_mul_pow_eq_aeval hHE h4FE n
    rw [hEn, mul_zero, hprod, map_mul, map_pow, map_neg, map_one] at h0
    exact hu.mul_right_eq_zero.mp h0.symm
  have hcop : IsCoprime P1 P2 :=
    IsCoprime.prod_left fun j₁ _ ↦ IsCoprime.prod_right fun j₂ _ ↦
      isCoprime_X_sub_C_of_ne fun heq ↦
        (Nat.cast_ne_zero.mpr (by omega : 2 * n + 2 + 2 * j₁ + 2 * j₂ ≠ 0))
          (show ((2 * n + 2 + 2 * j₁ + 2 * j₂ : ℕ) : k) = 0 by push_cast; linear_combination heq)
  rcases hcop with ⟨A, B, hAB⟩
  have h1 := congrArg (fun p : k[X] ↦ Polynomial.aeval H (p * QPoly)) hAB
  simp only [one_mul, add_mul, mul_assoc, map_add, map_mul, hP1Q, hP2Q, mul_zero, add_zero] at h1
  exact h1.symm

private lemma span_catoiuQuotient_one [CharZero k] {Q : Type*} [Ring Q] [Algebra k Q]
    {E F H : Q} {n : ℕ} (hn : 1 ≤ n)
    (hHE : H * E = E * (H + algebraMap k Q 2)) (hHF : H * F = F * (H + algebraMap k Q (-2)))
    (h4EF : (4 : Q) * E * F = Polynomial.aeval H
      (-(Polynomial.X - Polynomial.C ((n : k) + 1)) * (Polynomial.X + Polynomial.C ((n : k) - 1))))
    (h4FE : (4 : Q) * F * E = Polynomial.aeval H
      (-(Polynomial.X + Polynomial.C ((n : k) + 1)) * (Polynomial.X - Polynomial.C ((n : k) - 1))))
    (hQ_zero : Polynomial.aeval H
      (∏ r : Fin n, (Polynomial.X - Polynomial.C ((n : k) - 1 - 2 * (r : k)))) = 0)
    (hgen : Algebra.adjoin k ({E, F, H} : Set Q) = ⊤) :
    ∃ b : Fin n × Fin n → Q, Submodule.span k (Set.range b) = ⊤ := by
  let qPoly : k[X] :=
    -(Polynomial.X - Polynomial.C ((n : k) + 1)) * (Polynomial.X + Polynomial.C ((n : k) - 1))
  let pPoly : k[X] :=
    -(Polynomial.X + Polynomial.C ((n : k) + 1)) * (Polynomial.X - Polynomial.C ((n : k) - 1))
  let w : Fin n → k := fun r ↦ (n : k) - 1 - 2 * (r : k)
  have hw_inj : Function.Injective w := fun r s hrs ↦ Fin.ext <|
    Nat.cast_injective <| mul_left_cancel₀ (by norm_num : (2 : k) ≠ 0)
      (show (2 : k) * (r : k) = (2 : k) * (s : k) by dsimp only [w] at hrs; linear_combination -hrs)
  let L : Fin n → k[X] := fun r ↦
    ∏ s ∈ Finset.univ.erase r, Polynomial.C (w r - w s)⁻¹ * (Polynomial.X - Polynomial.C (w s))
  have hL_eval : ∀ r s : Fin n, (L r).eval (w s) = if s = r then 1 else 0 := fun r s ↦ by
    dsimp only [L]; rw [Polynomial.eval_prod]
    by_cases hsr : s = r
    · subst hsr; rw [ite_eq_left rfl]
      exact Finset.prod_eq_one fun t ht ↦ by
        simp [inv_mul_cancel₀ (sub_ne_zero.mpr fun h ↦ (Finset.ne_of_mem_erase ht).symm (hw_inj h))]
    · rw [ite_eq_right hsr]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩) (by simp)
  let eId : Fin n → Q := fun r ↦ Polynomial.aeval H (L r)
  have haeval_eq : ∀ p q : k[X], (∀ r : Fin n, p.eval (w r) = q.eval (w r)) →
      Polynomial.aeval H p = Polynomial.aeval H q := fun p q hpq ↦ by
    rcases prod_X_sub_C_dvd_of_eval_eq_zero hw_inj Finset.univ (p := p - q)
      (fun r _ ↦ by rw [Polynomial.eval_sub, hpq r, sub_self]) with ⟨t, ht⟩
    have h0 : Polynomial.aeval H (p - q) = 0 := by rw [ht, map_mul, hQ_zero, zero_mul]
    rwa [map_sub, sub_eq_zero] at h0
  have heId_sum : ∑ r : Fin n, eId r = 1 := by
    rw [← map_sum, ← map_one (Polynomial.aeval (R := k) H)]
    refine haeval_eq _ _ fun s ↦ ?_
    change Polynomial.evalRingHom (w s) (∑ r : Fin n, L r) = Polynomial.evalRingHom (w s) 1
    rw [map_sum, map_one, Finset.sum_eq_single s]
    · exact (hL_eval s s).trans (ite_eq_left rfl)
    · intro r _ hrs; exact (hL_eval r s).trans (ite_eq_right hrs.symm)
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have heId_H : ∀ r : Fin n, H * eId r = w r • eId r := fun r ↦ by
    rw [show H * eId r = Polynomial.aeval H (Polynomial.X * L r) by simp [eId],
      show w r • eId r = Polynomial.aeval H (Polynomial.C (w r) * L r) by
        simp [eId, Algebra.smul_def]]
    refine haeval_eq _ _ fun s ↦ ?_
    by_cases hsr : s = r
    · subst hsr; simp [hL_eval]
    · simp [hL_eval, hsr]
  have hkill : ∀ {X : Q} {δ : k}, H * X = X * (H + algebraMap k Q δ) →
      ∀ s r : Fin n, w s ≠ w r + δ → eId s * X * eId r = 0 := fun {X δ} hHX s r hne ↦ by
    have h1 : H * (eId s * X * eId r) = w s • (eId s * X * eId r) := by
      rw [← mul_assoc, ← mul_assoc, heId_H, smul_mul_assoc, smul_mul_assoc]
    have hcomm : H * eId s = eId s * H := by
      rw [show H * eId s = Polynomial.aeval H (Polynomial.X * L s) by simp [eId],
        mul_comm Polynomial.X, map_mul, Polynomial.aeval_X]
    have h2 : H * (eId s * X * eId r) = (w r + δ) • (eId s * X * eId r) := by
      calc H * (eId s * X * eId r)
          = (H * eId s) * X * eId r := by simp only [mul_assoc]
        _ = eId s * (H * X) * eId r := by rw [hcomm]; simp only [mul_assoc]
        _ = eId s * X * (H * eId r + algebraMap k Q δ * eId r) := by
            rw [hHX]; simp only [mul_add, add_mul, mul_assoc]
        _ = (w r + δ) • (eId s * X * eId r) := by
            rw [heId_H, ← Algebra.smul_def, ← add_smul, mul_smul_comm]
    exact (smul_eq_zero.mp (by rw [sub_smul, ← h1, ← h2, sub_self])).resolve_left
      (sub_ne_zero.mpr hne)
  have heId_E_zero : ∀ s r : Fin n, (s : ℕ) + 1 ≠ (r : ℕ) → eId s * E * eId r = 0 :=
    fun s r hsr ↦ hkill hHE s r fun h0 ↦ hsr <| Nat.cast_injective <|
      mul_left_cancel₀ (by norm_num : (2 : k) ≠ 0)
        (show (2 : k) * (((s : ℕ) + 1 : ℕ) : k) = (2 : k) * (r : k) by
          dsimp only [w] at h0; push_cast; linear_combination -h0)
  have heId_F_zero : ∀ s r : Fin n, (r : ℕ) + 1 ≠ (s : ℕ) → eId s * F * eId r = 0 :=
    fun s r hrs ↦ hkill hHF s r fun h0 ↦ hrs <| Nat.cast_injective <|
      mul_left_cancel₀ (by norm_num : (2 : k) ≠ 0)
        (show (2 : k) * (((r : ℕ) + 1 : ℕ) : k) = (2 : k) * (s : k) by
          dsimp only [w] at h0; push_cast; linear_combination h0)
  have hshift_helper : ∀ (X : Q) (s₀ r₀ : Fin n),
      (∀ s ≠ s₀, eId s * X * eId r₀ = 0) → (∀ r ≠ r₀, eId s₀ * X * eId r = 0) →
      X * eId r₀ = eId s₀ * X := fun X s₀ r₀ hs hr ↦ by
    have h1 : X * eId r₀ = eId s₀ * X * eId r₀ := by
      calc X * eId r₀ = (∑ s : Fin n, eId s) * X * eId r₀ := by rw [heId_sum, one_mul]
        _ = ∑ s : Fin n, eId s * X * eId r₀ := by rw [Finset.sum_mul, Finset.sum_mul]
        _ = eId s₀ * X * eId r₀ :=
            Finset.sum_eq_single s₀ (fun s _ h ↦ hs s h) (fun h ↦ absurd (Finset.mem_univ _) h)
    have h2 : eId s₀ * X = eId s₀ * X * eId r₀ := by
      calc eId s₀ * X = eId s₀ * X * ∑ r : Fin n, eId r := by rw [heId_sum, mul_one]
        _ = ∑ r : Fin n, eId s₀ * X * eId r := by rw [Finset.mul_sum]
        _ = eId s₀ * X * eId r₀ :=
            Finset.sum_eq_single r₀ (fun r _ h ↦ hr r h) (fun h ↦ absurd (Finset.mem_univ _) h)
    exact h1.trans h2.symm
  have hE_eId_zero : E * eId ⟨0, hn⟩ = 0 := by
    calc E * eId ⟨0, hn⟩ = (∑ s : Fin n, eId s) * E * eId ⟨0, hn⟩ := by rw [heId_sum, one_mul]
      _ = ∑ s : Fin n, eId s * E * eId ⟨0, hn⟩ := by rw [Finset.sum_mul, Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun s _ ↦ heId_E_zero s ⟨0, hn⟩ (by simp)
  have hF_eId_last : F * eId ⟨n - 1, by omega⟩ = 0 := by
    calc F * eId ⟨n - 1, by omega⟩
        = (∑ s : Fin n, eId s) * F * eId ⟨n - 1, by omega⟩ := by rw [heId_sum, one_mul]
      _ = ∑ s : Fin n, eId s * F * eId ⟨n - 1, by omega⟩ := by rw [Finset.sum_mul, Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun s _ ↦ heId_F_zero s ⟨n - 1, by omega⟩ (by dsimp only; omega)
  have hE_shift : ∀ {r : ℕ} (hr : r + 1 < n), E * eId ⟨r + 1, hr⟩ = eId ⟨r, by omega⟩ * E :=
    fun {r} hr ↦ hshift_helper E ⟨r, by omega⟩ ⟨r + 1, hr⟩
      (fun s hs ↦ heId_E_zero s ⟨r + 1, hr⟩ fun h ↦ hs (Fin.ext (by dsimp only at h ⊢; omega)))
      (fun t ht ↦ heId_E_zero ⟨r, by omega⟩ t fun h ↦ ht (Fin.ext (by dsimp only at h ⊢; omega)))
  have hF_shift : ∀ {r : ℕ} (hr : r + 1 < n), F * eId ⟨r, by omega⟩ = eId ⟨r + 1, hr⟩ * F :=
    fun {r} hr ↦ hshift_helper F ⟨r + 1, hr⟩ ⟨r, by omega⟩
      (fun s hs ↦ heId_F_zero s ⟨r, by omega⟩ fun h ↦ hs (Fin.ext (by dsimp only at h ⊢; omega)))
      (fun t ht ↦ heId_F_zero ⟨r + 1, hr⟩ t fun h ↦ ht (Fin.ext (by dsimp only at h ⊢; omega)))
  have hE_pow_shift : ∀ (j : Fin n) (d : ℕ) (hd : d ≤ (j : ℕ)),
      E ^ d * eId j = eId ⟨(j : ℕ) - d, by omega⟩ * E ^ d := fun j d ↦ by
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      rw [pow_succ', mul_assoc, ih (by omega), ← mul_assoc,
        show (⟨(j : ℕ) - d, by omega⟩ : Fin n) = ⟨(j : ℕ) - (d + 1) + 1, by omega⟩ from
          Fin.ext (by dsimp only; omega), hE_shift (by omega), mul_assoc, ← pow_succ']
  have hF_pow_shift : ∀ (j : Fin n) (d : ℕ) (hd : (j : ℕ) + d < n),
      F ^ d * eId j = eId ⟨(j : ℕ) + d, hd⟩ * F ^ d := fun j d ↦ by
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      rw [pow_succ', mul_assoc, ih (by omega), ← mul_assoc, hF_shift (by omega), mul_assoc,
        ← pow_succ']
      rfl
  have hH_E_pow : ∀ (j : Fin n) (d : ℕ),
      H * (E ^ d * eId j) = (w j + 2 * (d : k)) • (E ^ d * eId j) := fun j d ↦ by
    induction d with
    | zero => simpa using heId_H j
    | succ d ih =>
      calc H * (E ^ (d + 1) * eId j)
          = (H * E) * (E ^ d * eId j) := by simp only [pow_succ', mul_assoc]
        _ = E * (H * (E ^ d * eId j) + algebraMap k Q 2 * (E ^ d * eId j)) := by
            rw [hHE, mul_assoc, add_mul]
        _ = (w j + 2 * ((d + 1 : ℕ) : k)) • (E ^ (d + 1) * eId j) := by
            rw [ih, ← Algebra.smul_def, ← add_smul, mul_smul_comm, pow_succ', mul_assoc]
            congr 1; push_cast; ring
  have hH_F_pow : ∀ (j : Fin n) (d : ℕ),
      H * (F ^ d * eId j) = (w j - 2 * (d : k)) • (F ^ d * eId j) := fun j d ↦ by
    induction d with
    | zero => simpa using heId_H j
    | succ d ih =>
      calc H * (F ^ (d + 1) * eId j)
          = (H * F) * (F ^ d * eId j) := by simp only [pow_succ', mul_assoc]
        _ = F * (H * (F ^ d * eId j) + algebraMap k Q (-2) * (F ^ d * eId j)) := by
            rw [hHF, mul_assoc, add_mul]
        _ = (w j - 2 * ((d + 1 : ℕ) : k)) • (F ^ (d + 1) * eId j) := by
            rw [ih, ← Algebra.smul_def, ← add_smul, mul_smul_comm, pow_succ', mul_assoc]
            congr 1; push_cast; ring
  let b : Fin n × Fin n → Q := fun p ↦
    if (p.1 : ℕ) ≤ (p.2 : ℕ) then E ^ ((p.2 : ℕ) - (p.1 : ℕ)) * eId p.2
    else F ^ ((p.1 : ℕ) - (p.2 : ℕ)) * eId p.2
  refine ⟨b, ?_⟩
  let S : Submodule k Q := Submodule.span k (Set.range b)
  have hb_mem : ∀ i j : Fin n, b (i, j) ∈ S := fun i j ↦ Submodule.subset_span ⟨(i, j), rfl⟩
  have hb_E : ∀ (j : Fin n) (d : ℕ) (hd : d ≤ (j : ℕ)), E ^ d * eId j ∈ S := fun j d hd ↦ by
    have hmem := hb_mem ⟨(j : ℕ) - d, by omega⟩ j
    have heq : b (⟨(j : ℕ) - d, by omega⟩, j) = E ^ d * eId j := by
      dsimp only [b]; rw [ite_eq_left (by omega), show (j : ℕ) - ((j : ℕ) - d) = d by omega]
    rwa [heq] at hmem
  have hb_F : ∀ (j : Fin n) (d : ℕ) (hd : (j : ℕ) + d < n), F ^ d * eId j ∈ S := fun j d hd ↦ by
    cases d with
    | zero => simpa using hb_E j 0 (Nat.zero_le _)
    | succ d =>
      have hmem := hb_mem ⟨(j : ℕ) + (d + 1), hd⟩ j
      have heq : b (⟨(j : ℕ) + (d + 1), hd⟩, j) = F ^ (d + 1) * eId j := by
        dsimp only [b]
        rw [ite_eq_right (by omega), show (j : ℕ) + (d + 1) - (j : ℕ) = d + 1 by omega]
      rwa [heq] at hmem
  have h1S : (1 : Q) ∈ S := by
    rw [← heId_sum]; exact Submodule.sum_mem S fun r _ ↦ by simpa using hb_E r 0 (Nat.zero_le _)
  have hmul_S : ∀ g : Q, (∀ i j : Fin n, g * b (i, j) ∈ S) → ∀ v ∈ S, g * v ∈ S :=
    fun g hg v hv ↦ Submodule.span_induction (p := fun y _ ↦ g * y ∈ S)
      (fun _ hx ↦ by rcases hx with ⟨⟨i, j⟩, rfl⟩; exact hg i j) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact S.add_mem ha hb)
      (fun r _ _ ha ↦ by rw [mul_smul_comm]; exact S.smul_mem r ha) hv
  have hHS : ∀ v ∈ S, H * v ∈ S := hmul_S H fun i j ↦ by
    dsimp only [b]; split_ifs with hij
    · rw [hH_E_pow]; exact S.smul_mem _ (hb_E j _ (Nat.sub_le _ _))
    · rw [hH_F_pow]; exact S.smul_mem _ (hb_F j _ (by omega))
  have h4inv_EF : E * F = ((4 : k)⁻¹ : k) • Polynomial.aeval H qPoly := by
    rw [← h4EF, show (4 : Q) * E * F = (4 : k) • (E * F) by
      rw [mul_assoc, Algebra.smul_def, map_ofNat], smul_smul,
      inv_mul_cancel₀ (by norm_num : (4 : k) ≠ 0), one_smul]
  have h4inv_FE : F * E = ((4 : k)⁻¹ : k) • Polynomial.aeval H pPoly := by
    rw [← h4FE, show (4 : Q) * F * E = (4 : k) • (F * E) by
      rw [mul_assoc, Algebra.smul_def, map_ofNat], smul_smul,
      inv_mul_cancel₀ (by norm_num : (4 : k) ≠ 0), one_smul]
  have hES : ∀ v ∈ S, E * v ∈ S := hmul_S E fun i j ↦ by
    dsimp only [b]; split_ifs with hij
    · by_cases hi0 : (i : ℕ) = 0
      · rw [hE_pow_shift j ((j : ℕ) - (i : ℕ)) (by omega),
          show (⟨(j : ℕ) - ((j : ℕ) - (i : ℕ)), by omega⟩ : Fin n) = ⟨0, hn⟩ from
            Fin.ext (by dsimp only; omega), ← mul_assoc, hE_eId_zero, zero_mul]; exact S.zero_mem
      · rw [← mul_assoc, ← pow_succ']; exact hb_E j ((j : ℕ) - (i : ℕ) + 1) (by omega)
    · let d := (i : ℕ) - (j : ℕ) - 1
      rw [show (i : ℕ) - (j : ℕ) = d + 1 by omega, pow_succ', ← mul_assoc E (F * F ^ d),
        ← mul_assoc E F, mul_assoc (E * F), h4inv_EF, smul_mul_assoc,
        aeval_mul_of_mul_eq_smul (hH_F_pow j d), smul_smul]
      exact S.smul_mem _ (hb_F j d (by omega))
  have hFS : ∀ v ∈ S, F * v ∈ S := hmul_S F fun i j ↦ by
    dsimp only [b]; split_ifs with hij
    · by_cases hlt : (i : ℕ) < (j : ℕ)
      · let d := (j : ℕ) - (i : ℕ) - 1
        rw [show (j : ℕ) - (i : ℕ) = d + 1 by omega, pow_succ', ← mul_assoc F (E * E ^ d),
          ← mul_assoc F E, mul_assoc (F * E), h4inv_FE, smul_mul_assoc,
          aeval_mul_of_mul_eq_smul (hH_E_pow j d), smul_smul]
        exact S.smul_mem _ (hb_E j d (by omega))
      · rw [show (i : ℕ) = (j : ℕ) by omega, Nat.sub_self, pow_zero, one_mul]
        by_cases hlast : (j : ℕ) + 1 = n
        · rw [show j = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp only; omega), hF_eId_last]
          exact S.zero_mem
        · simpa only [pow_one] using hb_F j 1 (by omega)
    · by_cases hlast : (i : ℕ) + 1 = n
      · rw [hF_pow_shift j ((i : ℕ) - (j : ℕ)) (by omega),
          show (⟨(j : ℕ) + ((i : ℕ) - (j : ℕ)), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from
            Fin.ext (by dsimp only; omega), ← mul_assoc, hF_eId_last, zero_mul]; exact S.zero_mem
      · rw [← mul_assoc, ← pow_succ']; exact hb_F j ((i : ℕ) - (j : ℕ) + 1) (by omega)
  refine eq_top_iff.mpr fun q hqtop ↦ ?_
  clear hqtop
  have hq : q ∈ Algebra.adjoin k ({E, F, H} : Set Q) := hgen ▸ Algebra.mem_top
  have hact : ∀ v ∈ S, q * v ∈ S := by
    induction hq using Algebra.adjoin_induction with
    | mem _ hx =>
      rcases hx with rfl | rfl | rfl
      · exact hES
      · exact hFS
      · exact hHS
    | algebraMap r => intro v hv; rw [← Algebra.smul_def]; exact S.smul_mem r hv
    | add _ _ _ _ hx hy => intro v hv; rw [add_mul]; exact S.add_mem (hx v hv) (hy v hv)
    | mul _ _ _ _ hx hy => intro v hv; rw [mul_assoc]; exact hx _ (hy v hv)
  simpa only [mul_one] using hact 1 h1S

private lemma catoiuIdeal_eq_ker_matrixRep_one [CharZero k] {n : ℕ} (hn : 1 ≤ n) :
    catoiuIdeal k 1 n = TwoSidedIdeal.ker (matrixRep k 1 n) := by
  refine le_antisymm (catoiuIdeal_le_ker_matrixRep k 1 n) ?_
  let I : TwoSidedIdeal (DeformedSl2 k 1) := catoiuIdeal k 1 n
  let Q := DeformedSl2 k 1 ⧸ I
  let π : DeformedSl2 k 1 →ₐ[k] Q := Ideal.Quotient.mkₐ k I.asIdeal
  have hπ_mk : ∀ x : DeformedSl2 k 1, π x = TwoSidedIdeal.Quotient.mk I x := fun x ↦
    TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk I x
  let E : Q := π (e k 1); let F : Q := π (f k 1); let H : Q := π (h k 1)
  have hEF : E * F - F * E = H := by
    simpa only [E, F, H, ← map_mul, ← map_sub, one_smul] using congrArg π (e_mul_f_sub_f_mul_e k 1)
  have hHE_nat : H * E - E * H = 2 • E := by
    have h1 := congrArg π (h_mul_e_sub_e_mul_h k 1)
    simp only [map_sub, map_mul, map_smul, mul_one] at h1
    simpa only [E, H, two_smul, two_mul, add_smul, one_smul] using h1
  have hHF_nat : H * F - F * H = -(2 • F) := by
    have h1 := congrArg π (h_mul_f_sub_f_mul_h k 1)
    simp only [map_sub, map_mul, map_smul, map_neg, mul_one, neg_smul] at h1
    simpa only [F, H, two_smul, two_mul, add_smul, one_smul] using h1
  have hHE_comm : H * E = E * (H + algebraMap k Q 2) := by
    rw [mul_add, ← Algebra.commutes (2 : k) E, ← Algebra.smul_def,
      show (2 : k) • E = 2 • E by rw [two_smul, two_smul], ← hHE_nat]; abel
  have hHF_comm : H * F = F * (H + algebraMap k Q (-2)) := by
    rw [mul_add, map_neg, mul_neg, ← Algebra.commutes (2 : k) F, ← Algebra.smul_def,
      show (2 : k) • F = 2 • F by rw [two_smul, two_smul], ← neg_neg (2 • F), ← hHF_nat]; abel
  have hEn : E ^ n = 0 := by
    rw [show E ^ n = π (e k 1 ^ n) from (map_pow π _ n).symm, hπ_mk,
      TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    exact e_pow_mem_catoiuIdeal k 1 n
  have hCas : (4 : Q) * E * F + H ^ 2 - (2 : Q) * H = algebraMap k Q ((n : k) ^ 2 - 1) := by
    have h0 : π (casimir k 1 - algebraMap k (DeformedSl2 k 1) (1 ^ 2 * ((n : k) ^ 2 - 1))) = 0 := by
      rw [hπ_mk, TwoSidedIdeal.Quotient.eq_zero_iff_mem]; exact casimir_sub_mem_catoiuIdeal k 1 n
    rw [map_sub, AlgHom.commutes, one_pow, one_mul, sub_eq_zero, casimir_def, map_sub, map_add,
      map_mul, map_mul, map_ofNat, map_pow, map_smul, mul_one, Algebra.smul_def, map_ofNat] at h0
    exact h0
  have h4EF : (4 : Q) * E * F = Polynomial.aeval H
      (-(Polynomial.X - Polynomial.C ((n : k) + 1)) *
        (Polynomial.X + Polynomial.C ((n : k) - 1))) := by
    have hq : -(Polynomial.X - Polynomial.C ((n : k) + 1)) *
          (Polynomial.X + Polynomial.C ((n : k) - 1)) =
        -Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C ((n : k) ^ 2 - 1) := by
      simp only [map_sub, map_add, map_pow, map_one, map_ofNat]; ring
    rw [hq, map_add, map_add, map_neg, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C, map_ofNat, ← hCas]; abel
  have h4FE : (4 : Q) * F * E = Polynomial.aeval H
      (-(Polynomial.X + Polynomial.C ((n : k) + 1)) *
        (Polynomial.X - Polynomial.C ((n : k) - 1))) := by
    have hp : -(Polynomial.X + Polynomial.C ((n : k) + 1)) *
          (Polynomial.X - Polynomial.C ((n : k) - 1)) =
        -Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + Polynomial.C ((n : k) ^ 2 - 1) := by
      simp only [map_sub, map_add, map_pow, map_one, map_ofNat]; ring
    have h4 : (4 : Q) * F * E = (4 : Q) * E * F - (4 : Q) * H := by
      have := congrArg (fun z : Q ↦ (4 : Q) * z) hEF
      rw [mul_sub, ← mul_assoc, ← mul_assoc] at this; rw [← this]; abel
    have h24 : (2 : Q) * H - (4 : Q) * H = -((2 : Q) * H) := by
      rw [show (4 : Q) = (2 : Q) + (2 : Q) by norm_num, add_mul]; abel
    rw [hp, map_add, map_sub, map_neg, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C, map_ofNat, h4, ← hCas]
    calc (4 : Q) * E * F - (4 : Q) * H
        = -H ^ 2 + ((2 : Q) * H - (4 : Q) * H) +
            ((4 : Q) * E * F + H ^ 2 - (2 : Q) * H) := by abel
      _ = -H ^ 2 - (2 : Q) * H + ((4 : Q) * E * F + H ^ 2 - (2 : Q) * H) := by rw [h24]; abel
  have hQ_zero := aeval_QPoly_eq_zero hn hHE_comm hHF_comm hEn h4EF h4FE
  have hgen : Algebra.adjoin k ({E, F, H} : Set Q) = ⊤ := by
    refine eq_top_iff.mpr fun q hqtop ↦ ?_
    clear hqtop
    obtain ⟨z, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
    rw [← hπ_mk]
    induction z using induction_generators k 1 with
    | he => exact Algebra.subset_adjoin (by simp [E])
    | hf => exact Algebra.subset_adjoin (by simp [F])
    | hh => exact Algebra.subset_adjoin (by simp [H])
    | halg r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | hadd _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | hmul _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  obtain ⟨b, hb_top⟩ := span_catoiuQuotient_one hn hHE_comm hHF_comm h4EF h4FE
    hQ_zero hgen
  let comb : (Fin n × Fin n → k) →ₗ[k] Q := Fintype.linearCombination k b
  have hcomb_surj : Function.Surjective comb := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]; exact hb_top
  have hfinQ : Module.Finite k Q := Module.Finite.of_surjective comb hcomb_surj
  have hfinrank_le : Module.finrank k Q ≤ n * n :=
    (LinearMap.finrank_le_finrank_of_surjective hcomb_surj).trans_eq
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin])
  let φRing : Q →ₙ+* Matrix (Fin n) (Fin n) k :=
    TwoSidedIdeal.Quotient.lift I (matrixRep k 1 n).toNonUnitalRingHom
      fun a ha ↦ (TwoSidedIdeal.mem_ker _).mp (catoiuIdeal_le_ker_matrixRep k 1 n ha)
  let φ : Q →ₗ[k] Matrix (Fin n) (Fin n) k :=
    { toFun := φRing
      map_add' := map_add φRing
      map_smul' := fun r q ↦ by
        obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
        rw [show r • TwoSidedIdeal.Quotient.mk I a = TwoSidedIdeal.Quotient.mk I (r • a) by
          rw [← hπ_mk, ← hπ_mk, map_smul], RingHom.id_apply]
        dsimp only [φRing]
        rw [TwoSidedIdeal.Quotient.lift_mk, TwoSidedIdeal.Quotient.lift_mk]
        exact map_smul (matrixRep k 1 n) r a }
  have hφ_surj : Function.Surjective φ :=
    TwoSidedIdeal.Quotient.lift_surjective_of_surjective _ (matrixRep_surjective k one_ne_zero n)
  have hker_zero : Module.finrank k (LinearMap.ker φ) = 0 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_matrix,
      Fintype.card_fin, Module.finrank_self, mul_one] at hrk
    omega
  have hφ_inj : Function.Injective φ :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker_zero)
  intro a ha
  refine TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp (hφ_inj ?_)
  rw [map_zero]
  change φRing (TwoSidedIdeal.Quotient.mk I a) = 0
  rw [TwoSidedIdeal.Quotient.lift_mk]
  exact (TwoSidedIdeal.mem_ker _).mp ha

end CatoiuField

/-- **Catoiu's characterization of the representation kernel ideal**: over any characteristic-zero
field `k`, for every `u ≠ 0` and `1 ≤ n`, `catoiuIdeal k u n` equals the kernel of the
`n`-dimensional matrix representation `matrixRep k u n`. -/
public theorem catoiuIdeal_eq_ker_matrixRep (k : Type*) [Field k] [CharZero k] {u : k}
    (hu : u ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    catoiuIdeal k u n = TwoSidedIdeal.ker (matrixRep k u n) := by
  have hu' : IsUnit u := isUnit_iff_ne_zero.mpr hu
  have hinv : ((hu'.unit⁻¹ : kˣ) : k) * u = 1 := hu'.unit.inv_mul
  let eEq : DeformedSl2 k 1 ≃ₐ[k] DeformedSl2 k u := rescaleEquiv k u hu'
  have hcomp : (matrixRep k u n).comp eEq.toAlgHom = matrixRep k 1 n := by
    refine algHom_ext k 1 ?_ ?_ ?_
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, eEq, rescaleEquiv_e, map_smul,
        matrixRep_e]
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, eMat_apply, mul_one]
      split_ifs
      · rw [mul_left_comm, hinv, mul_one]
      · rw [mul_zero]
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, eEq, rescaleEquiv_f, map_smul,
        matrixRep_f]
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, fMat_apply, mul_one]
      split_ifs
      · rw [mul_left_comm, hinv, mul_one]
      · rw [mul_zero]
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, eEq, rescaleEquiv_h, map_smul,
        matrixRep_h]
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, hMat_apply, mul_one]
      split_ifs
      · rw [mul_left_comm, hinv, mul_one]
      · rw [mul_zero]
  have hcas : eEq.symm (casimir k u) = u ^ 2 • casimir k 1 := by
    simp only [casimir_def, map_sub, map_add, map_mul, map_ofNat, map_pow, map_smul, eEq,
      rescaleEquiv_symm_e, rescaleEquiv_symm_f, rescaleEquiv_symm_h, _root_.smul_pow,
      mul_smul_comm, smul_mul_assoc, smul_smul, smul_sub, smul_add]
    congr 1
    · congr 1
      rw [show u * u = u ^ 2 by ring]
    · rw [show 2 * u * u = u ^ 2 * (2 * 1) by ring]
  have hsub1 : catoiuIdeal k 1 n ≤ (catoiuIdeal k u n).comap eEq.toRingHom := by
    rw [catoiuIdeal_def, TwoSidedIdeal.span_le]
    rintro y (rfl | rfl)
    · rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
      change eEq (e k 1 ^ n) ∈ catoiuIdeal k u n
      rw [map_pow, rescaleEquiv_e, _root_.smul_pow, Algebra.smul_def]
      exact (catoiuIdeal k u n).mul_mem_left _ _ (e_pow_mem_catoiuIdeal k u n)
    · rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
      have hcas' : eEq (casimir k 1 - algebraMap k _ (1 ^ 2 * ((n : k) ^ 2 - 1))) =
          algebraMap k _ (u⁻¹ ^ 2) *
            (casimir k u - algebraMap k _ (u ^ 2 * ((n : k) ^ 2 - 1))) := by
        apply eEq.symm.injective
        rw [AlgEquiv.symm_apply_apply, map_mul eEq.symm, map_sub eEq.symm,
          eEq.symm.commutes, eEq.symm.commutes, hcas, ← Algebra.smul_def, smul_sub,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul,
          one_pow, one_mul, show u⁻¹ ^ 2 * u ^ 2 = 1 by field_simp, one_smul,
          show u⁻¹ ^ 2 * (u ^ 2 * ((n : k) ^ 2 - 1)) = (n : k) ^ 2 - 1 by field_simp]
      change eEq _ ∈ catoiuIdeal k u n
      rw [hcas']; exact (catoiuIdeal k u n).mul_mem_left _ _ (casimir_sub_mem_catoiuIdeal k u n)
  have hsub2 : catoiuIdeal k u n ≤ (catoiuIdeal k 1 n).comap eEq.symm.toRingHom := by
    rw [catoiuIdeal_def, TwoSidedIdeal.span_le]
    rintro y (rfl | rfl)
    · rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
      change eEq.symm (e k u ^ n) ∈ catoiuIdeal k 1 n
      rw [map_pow, rescaleEquiv_symm_e, _root_.smul_pow, Algebra.smul_def]
      exact (catoiuIdeal k 1 n).mul_mem_left _ _ (e_pow_mem_catoiuIdeal k 1 n)
    · rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
      have hcas' : eEq.symm (casimir k u - algebraMap k _ (u ^ 2 * ((n : k) ^ 2 - 1))) =
          algebraMap k _ (u ^ 2) *
            (casimir k 1 - algebraMap k _ (1 ^ 2 * ((n : k) ^ 2 - 1))) := by
        rw [map_sub, hcas, AlgEquiv.commutes, ← Algebra.smul_def, smul_sub,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul, one_pow,
          one_mul]
      change eEq.symm _ ∈ catoiuIdeal k 1 n
      rw [hcas']; exact (catoiuIdeal k 1 n).mul_mem_left _ _ (casimir_sub_mem_catoiuIdeal k 1 n)
  ext x
  constructor
  · intro hx
    have h1 : eEq.symm x ∈ TwoSidedIdeal.ker (matrixRep k 1 n) := by
      rw [← catoiuIdeal_eq_ker_matrixRep_one hn]; exact (TwoSidedIdeal.mem_comap _).mp (hsub2 hx)
    rw [TwoSidedIdeal.mem_ker, ← hcomp, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      eEq.apply_symm_apply] at h1
    exact (TwoSidedIdeal.mem_ker _).mpr h1
  · intro hx
    have h1 : eEq.symm x ∈ catoiuIdeal k 1 n := by
      rw [catoiuIdeal_eq_ker_matrixRep_one hn, TwoSidedIdeal.mem_ker, ← hcomp, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, eEq.apply_symm_apply]
      exact (TwoSidedIdeal.mem_ker _).mp hx
    have h2 : eEq (eEq.symm x) ∈ catoiuIdeal k u n := (TwoSidedIdeal.mem_comap _).mp (hsub1 h1)
    rwa [AlgEquiv.apply_symm_apply] at h2

/-- Quotient `k`-algebra isomorphism `(DeformedSl2 k u ⧸ catoiuIdeal k u n) ≃ₐ[k] M_n(k)` for
every characteristic-zero field `k`, `u ≠ 0`, and `1 ≤ n`. -/
public def catoiuQuotientEquiv (k : Type*) [Field k] [CharZero k] {u : k} (hu : u ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) :
    (DeformedSl2 k u ⧸ catoiuIdeal k u n) ≃ₐ[k] Matrix (Fin n) (Fin n) k :=
  let hker : catoiuIdeal k u n = TwoSidedIdeal.ker (matrixRep k u n).toNonUnitalRingHom :=
    catoiuIdeal_eq_ker_matrixRep k hu hn
  let eRing : (DeformedSl2 k u ⧸ catoiuIdeal k u n) ≃+* Matrix (Fin n) (Fin n) k :=
    (TwoSidedIdeal.quotEquivOfEq hker).trans
      (TwoSidedIdeal.quotientKerEquivOfSurjective (matrixRep k u n).toNonUnitalRingHom
        (matrixRep_surjective k hu n))
  { eRing with
    commutes' := fun r ↦ by
      have halg : algebraMap k (DeformedSl2 k u ⧸ catoiuIdeal k u n) r =
          TwoSidedIdeal.Quotient.mk (catoiuIdeal k u n) (algebraMap k (DeformedSl2 k u) r) := by
        rw [← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]; rfl
      change eRing (algebraMap k _ r) = _
      rw [halg]
      dsimp only [eRing]
      rw [RingEquiv.trans_apply, TwoSidedIdeal.quotEquivOfEq_mk,
        TwoSidedIdeal.quotientKerEquivOfSurjective_mk]
      exact (matrixRep k u n).commutes r }

@[simp, grind =] public theorem catoiuQuotientEquiv_mk (k : Type*) [Field k] [CharZero k] {u : k}
    (hu : u ≠ 0) {n : ℕ} (hn : 1 ≤ n) (x : DeformedSl2 k u) :
    catoiuQuotientEquiv k hu hn (TwoSidedIdeal.Quotient.mk (catoiuIdeal k u n) x) =
      matrixRep k u n x := by
  let hker : catoiuIdeal k u n = TwoSidedIdeal.ker (matrixRep k u n).toNonUnitalRingHom :=
    catoiuIdeal_eq_ker_matrixRep k hu hn
  change ((TwoSidedIdeal.quotEquivOfEq hker).trans
    (TwoSidedIdeal.quotientKerEquivOfSurjective (matrixRep k u n).toNonUnitalRingHom
      (matrixRep_surjective k hu n))) (TwoSidedIdeal.Quotient.mk (catoiuIdeal k u n) x) = _
  rw [RingEquiv.trans_apply, TwoSidedIdeal.quotEquivOfEq_mk,
    TwoSidedIdeal.quotientKerEquivOfSurjective_mk]
  rfl

/-- Over a characteristic-zero field `k`, `catoiuIdeal k u n` is a maximal two-sided ideal for
every `u ≠ 0` and `1 ≤ n`. -/
public theorem catoiuIdeal_isMaximal (k : Type*) [Field k] [CharZero k] {u : k} (hu : u ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    (catoiuIdeal k u n).IsMaximal := by
  have _instNonempty : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hbot_max : (⊥ : TwoSidedIdeal (Matrix (Fin n) (Fin n) k)).IsMaximal := by
    rw [← TwoSidedIdeal.matrix_bot (Fin n), TwoSidedIdeal.matrix_isMaximal_iff,
      TwoSidedIdeal.isMaximal_bot_iff_isSimpleRing]
    exact DivisionRing.isSimpleRing k
  rw [TwoSidedIdeal.isMaximal_iff]
  have hker := catoiuIdeal_eq_ker_matrixRep k hu hn
  have hsurj := matrixRep_surjective k hu n
  have hne : catoiuIdeal k u n ≠ ⊤ := fun htop ↦ hbot_max.ne_top <| by
    have h1 : (TwoSidedIdeal.ker (matrixRep k u n)).map (matrixRep k u n) = ⊥ := by
      rw [← TwoSidedIdeal.comap_bot_eq_ker (matrixRep k u n),
        TwoSidedIdeal.map_comap_of_surjective (matrixRep k u n) hsurj]
    rw [← h1, ← hker, htop, TwoSidedIdeal.map_top_of_surjective (matrixRep k u n) hsurj]
  refine ⟨hne, fun J hJ ↦ ?_⟩
  have hkerJ : TwoSidedIdeal.ker (matrixRep k u n) ≤ J := hker.symm.trans_le hJ.le
  have hself := TwoSidedIdeal.comap_map_eq_self_of_ker_le (matrixRep k u n) hsurj hkerJ
  have hmap_ne_bot : J.map (matrixRep k u n) ≠ ⊥ := fun hbot ↦
    hJ.ne <| by rw [← hself, hbot, TwoSidedIdeal.comap_bot_eq_ker, ← hker]
  rw [← hself, hbot_max.out.2 _ (bot_lt_iff_ne_bot.mpr hmap_ne_bot), TwoSidedIdeal.comap_top]

/-- Over a characteristic-zero field `k`, `catoiuIdeal k u n` is a prime two-sided ideal for every
`u ≠ 0` and `1 ≤ n`. -/
public theorem catoiuIdeal_isPrime (k : Type*) [Field k] [CharZero k] {u : k} (hu : u ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) :
    (catoiuIdeal k u n).IsPrime :=
  (catoiuIdeal_isMaximal k hu hn).isPrime

example :
    (catoiuIdeal ℚ 1 2).IsMaximal ∧ (catoiuIdeal ℚ 1 2).IsPrime ∧
      Module.finrank ℚ (DeformedSl2 ℚ 1 ⧸ catoiuIdeal ℚ 1 2) = 4 := by
  refine ⟨catoiuIdeal_isMaximal ℚ one_ne_zero (by decide),
    catoiuIdeal_isPrime ℚ one_ne_zero (by decide), ?_⟩
  rw [(catoiuQuotientEquiv ℚ one_ne_zero (by decide : 1 ≤ 2)).toLinearEquiv.finrank_eq,
    Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]

end CatoiuIdeal

end PaperLib.LieAlgebra.DeformedSl2
