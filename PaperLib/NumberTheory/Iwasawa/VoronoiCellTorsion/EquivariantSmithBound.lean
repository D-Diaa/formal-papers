module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Gabber–Soulé Hadamard Determinant Bounds on Integer Boundary Cokernel Torsion

Following O. Gabber and C. Soulé (Soulé, *Perfect forms and the Vandiver conjecture*, Duke Math. J.
**97** (1999), no. 2, 205–230, §1.2, Lemma 1) and J.-M. Couveignes (*Enumerating number fields*,
Ann. of Math. **192** (2020), §3), this module develops the reusable linear-algebraic and
homological theory bounding the finite torsion subgroup of the cokernel (and cellular homology) of
an integer boundary operator $d_k : \mathbb{Z}^A \to \mathbb{Z}^B$ in terms of the Euclidean
$\ell^2$-norms of its columns.

## Mathematical Overview

1. **Euclidean Column Norms, Saturation Submodules, and Torsion Identification**:
   For an integer matrix $D \in M_{B \times A}(\mathbb{Z})$ defining $d_k = D.\mathrm{mulVecLin} :
   \mathbb{Z}^A \to \mathbb{Z}^B$, we define its image `bdryRange D`, its saturation submodule
   `satSubmod D` consisting of vectors $y \in \mathbb{Z}^B$ with $n y \in \mathrm{im}(D)$ for some
   $n \ge 1$, and establish a canonical $\mathbb{Z}$-linear isomorphism `torsionEquivSat D`
   identifying `Submodule.torsion ℤ ((Fin B → ℤ) ⧸ bdryRange D)` with the full-rank lattice
   quotient `satSubmod D ⧸ (bdryRange D).comap (satSubmod D).subtype`.
2. **Smith Invariant Factors and Gabber–Soulé Hadamard Torsion Inequality**:
   Combining Smith normal form over $\mathbb{Z}$ (`Submodule.smithNormalForm`) with positive
   integrality of unimodular sub-Gram determinants and Hadamard's Gram determinant inequality
   (`Matrix.re_det_gram_le_prod_norm_sq`), we prove unconditional finiteness of cokernel torsion
   together with the sharp column-product bound
   $$|\mathrm{tors}(\mathrm{coker}\,D)| \le \prod_{k = 0}^{r - 1} \|D e_{\sigma(k)}\|_2 \le M^r,
     \qquad r = \mathrm{rank}(D),$$
   and its logarithmic form $\log |\mathrm{tors}(\mathrm{coker}\,D)| \le r \log M \le B \log M$.
3. **Cellular Homology Torsion Identification and Exact-Sequence Subadditivity**:
   For composable boundary matrices `P : ChainStep A B C` satisfying $d_{\mathrm{out}} \circ
   d_{\mathrm{in}} = 0$ (`IsChainStep P`), torsion-freeness of $\mathbb{Z}^C$ forces
   `satSubmod P.inBdry ≤ cycleSubmod P`, yielding an exact $\mathbb{Z}$-linear isomorphism
   `homTorsEquiv` between cellular homology torsion and `Submodule.torsion ℤ (coker P.inBdry)`.
   We also establish exact-sequence and finite-filtration subadditivity of $\log |G|$ across
   abelian group extensions.
4. **Exponential Rank-Scaling Sharpness and Non-Vacuity Ground Realizations**:
   On the non-scalar upper-bidiagonal family `upperBidiag m r` ($m \ge 2$, $r \ge 2$) with diagonal
   entries $m$ and superdiagonal entries $1$, every column has $\ell^2$-norm at most
   $\sqrt{m^2 + 1}$ while $|\mathrm{tors}(\mathrm{coker}\,\mathrm{upperBidiag}(m, r))| = m^r$,
   demonstrating exponential growth in the rank $r$.
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.EquivariantSmithBound

open Finset Function Matrix Module Submodule
open scoped InnerProductSpace ComplexOrder nonZeroDivisors

/-! ### 1. Integer Boundary Operators, Euclidean Column Norms, and Saturation Submodules -/

/-- The $j$-th column of an integer boundary matrix $D \in M_{B \times A}(\mathbb{Z})$, viewed in
the real Euclidean space `EuclideanSpace ℝ (Fin B)`. -/
@[expose]
noncomputable def colVec {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) (j : Fin A) :
    EuclideanSpace ℝ (Fin B) :=
  WithLp.toLp 2 (fun i : Fin B ↦ (D i j : ℝ))

/-- Euclidean $\ell^2$-norm $\|D e_j\|_2 = \bigl(\sum_{i=0}^{B-1} D_{i,j}^2\bigr)^{1/2}$ of the
$j$-th column of $D \in M_{B \times A}(\mathbb{Z})$. -/
@[expose]
noncomputable def colNorm {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) (j : Fin A) : ℝ :=
  ‖colVec D j‖

/-- Predicate stating that $M \ge 0$ and every column of $D \in M_{B \times A}(\mathbb{Z})$ has
Euclidean $\ell^2$-norm at most $M$. -/
@[expose]
def IsColBounded {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ j : Fin A, colNorm D j ≤ M

/-- Image submodule $\mathrm{im}(D) = D(\mathbb{Z}^A) \le \mathbb{Z}^B$ of an integer boundary
matrix $D \in M_{B \times A}(\mathbb{Z})$. -/
@[expose]
def bdryRange {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) : Submodule ℤ (Fin B → ℤ) :=
  LinearMap.range D.mulVecLin

/-- Saturation submodule $\{y \in \mathbb{Z}^B \mid \exists n \ge 1,\; n y \in \mathrm{im}(D)\}$ of
`bdryRange D` inside $\mathbb{Z}^B$. -/
@[expose]
def satSubmod {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) : Submodule ℤ (Fin B → ℤ) where
  carrier := {y : Fin B → ℤ | ∃ n : ℕ, 1 ≤ n ∧ (n : ℤ) • y ∈ bdryRange D}
  zero_mem' := ⟨1, le_rfl, by simp⟩
  add_mem' := by
    rintro y₁ y₂ ⟨n₁, hn₁, h₁⟩ ⟨n₂, hn₂, h₂⟩
    refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_⟩
    have hmul : ((n₁ * n₂ : ℕ) : ℤ) • (y₁ + y₂) =
        (n₂ : ℤ) • ((n₁ : ℤ) • y₁) + (n₁ : ℤ) • ((n₂ : ℤ) • y₂) := by
      push_cast
      rw [smul_add, mul_comm (n₁ : ℤ) (n₂ : ℤ), mul_smul, mul_comm (n₂ : ℤ) (n₁ : ℤ), mul_smul]
    rw [hmul]
    exact (bdryRange D).add_mem ((bdryRange D).smul_mem _ h₁) ((bdryRange D).smul_mem _ h₂)
  smul_mem' := by
    rintro c y ⟨n, hn, hy⟩
    refine ⟨n, hn, ?_⟩
    rw [smul_comm]
    exact (bdryRange D).smul_mem c hy

/-- Cardinality $|\mathrm{tors}(\mathrm{coker}\,D)|$ of the $\mathbb{Z}$-torsion submodule of the
cokernel $\mathbb{Z}^B / \mathrm{im}(D)$. -/
@[expose]
noncomputable def cokerCard {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) : ℕ :=
  Nat.card (Submodule.torsion ℤ ((Fin B → ℤ) ⧸ bdryRange D))

/-- Logarithmic cokernel torsion $\log |\mathrm{tors}(\mathrm{coker}\,D)| \in \mathbb{R}$. -/
@[expose]
noncomputable def logTorsion {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) : ℝ :=
  Real.log (cokerCard D : ℝ)

/-- Predicate stating that the cokernel of $D$ carries nontrivial torsion
($|\mathrm{tors}(\mathrm{coker}\,D)| \ge 2$). -/
@[expose]
def HasNontrivTors {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) : Prop :=
  2 ≤ cokerCard D

theorem colNorm_nonneg {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) (j : Fin A) :
    0 ≤ colNorm D j :=
  norm_nonneg _

theorem colNorm_sq_eq {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) (j : Fin A) :
    colNorm D j ^ 2 = ∑ i : Fin B, (D i j : ℝ) ^ 2 := by
  rw [colNorm, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [colVec]

@[scoped simp]
theorem colNorm_zero {B A : ℕ} (j : Fin A) :
    colNorm (0 : Matrix (Fin B) (Fin A) ℤ) j = 0 := by
  have h0 : colVec (0 : Matrix (Fin B) (Fin A) ℤ) j = 0 := by
    ext i
    simp [colVec]
  rw [colNorm, h0, norm_zero]

theorem one_le_colNorm {B A : ℕ} {D : Matrix (Fin B) (Fin A) ℤ} {j : Fin A}
    (hj : D.col j ≠ 0) :
    1 ≤ colNorm D j := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hj
  have hi₀' : D i₀ j ≠ 0 := by simpa using hi₀
  have h1 : (1 : ℝ) ≤ colNorm D j ^ 2 := by
    rw [colNorm_sq_eq]
    have hi1 : (1 : ℝ) ≤ (D i₀ j : ℝ) ^ 2 := by
      have hz : 1 ≤ D i₀ j ^ 2 := by nlinarith [Int.one_le_abs hi₀', sq_abs (D i₀ j)]
      exact_mod_cast hz
    exact hi1.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg (D i j : ℝ)) (Finset.mem_univ i₀))
  nlinarith [colNorm_nonneg D j]

theorem isColBounded_iff {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) (M : ℝ) :
    IsColBounded D M ↔ 0 ≤ M ∧ ∀ j : Fin A, colNorm D j ≤ M :=
  Iff.rfl

theorem isColBounded_zero {B A : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    IsColBounded (0 : Matrix (Fin B) (Fin A) ℤ) M :=
  ⟨hM, fun j ↦ by simpa using hM⟩

theorem isColBounded_mono {B A : ℕ} {D : Matrix (Fin B) (Fin A) ℤ} {M₁ M₂ : ℝ}
    (h₁ : IsColBounded D M₁) (hle : M₁ ≤ M₂) :
    IsColBounded D M₂ :=
  ⟨h₁.1.trans hle, fun j ↦ (h₁.2 j).trans hle⟩

theorem mem_satSubmod_iff {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) (y : Fin B → ℤ) :
    y ∈ satSubmod D ↔ ∃ n : ℕ, 1 ≤ n ∧ (n : ℤ) • y ∈ bdryRange D :=
  Iff.rfl

theorem le_satSubmod {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) :
    bdryRange D ≤ satSubmod D :=
  fun _ hy ↦ ⟨1, le_rfl, by simpa using hy⟩

@[scoped simp]
theorem bdryRange_zero {B A : ℕ} :
    bdryRange (0 : Matrix (Fin B) (Fin A) ℤ) = ⊥ := by
  simp [bdryRange]

@[scoped simp]
theorem satSubmod_zero {B A : ℕ} :
    satSubmod (0 : Matrix (Fin B) (Fin A) ℤ) = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [mem_satSubmod_iff, bdryRange_zero] at hy
  obtain ⟨n, hn, hny⟩ := hy
  rw [Submodule.mem_bot] at hny ⊢
  ext i
  have hi := congrFun hny i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
  rcases hi with hn0 | hy0
  · exfalso
    exact (by omega : n ≠ 0) (Int.natCast_eq_zero.mp hn0)
  · exact hy0

/-- Canonical $\mathbb{Z}$-linear isomorphism identifying the torsion submodule of the cokernel
$\mathbb{Z}^B / \mathrm{im}(D)$ with the full-rank lattice quotient `satSubmod D ⧸ im(D)`. -/
@[expose]
noncomputable def torsionEquivSat {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) :
    Submodule.torsion ℤ ((Fin B → ℤ) ⧸ bdryRange D) ≃ₗ[ℤ]
      (satSubmod D ⧸ (bdryRange D).comap (satSubmod D).subtype) := by
  let R := bdryRange D
  let S := satSubmod D
  let φ : S →ₗ[ℤ] ((Fin B → ℤ) ⧸ R) := R.mkQ.comp S.subtype
  have hker : LinearMap.ker φ = R.comap S.subtype := by
    ext s
    simp [φ, R]
  have hrng : LinearMap.range φ = Submodule.torsion ℤ ((Fin B → ℤ) ⧸ R) := by
    ext q
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      obtain ⟨n, hn, hny⟩ := (mem_satSubmod_iff D y).mp hy
      have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero hn0⟩, ?_⟩
      change (n : ℤ) • R.mkQ y = 0
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hny
    · intro hq
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective R q
      obtain ⟨a, ha⟩ := hq
      have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.ne_zero a.2
      have hay : (a : ℤ) • y ∈ R := by
        have hmk : R.mkQ ((a : ℤ) • y) = 0 := by
          rw [map_smul]
          exact ha
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk
      let n : ℕ := (a : ℤ).natAbs
      have hn : 1 ≤ n := Int.natAbs_pos.mpr ha0
      have hny : (n : ℤ) • y ∈ R := by
        rcases Int.natAbs_eq (a : ℤ) with hpos | hneg
        · have heq : (n : ℤ) = (a : ℤ) := hpos.symm
          rwa [heq]
        · have heq : (n : ℤ) = -(a : ℤ) := by linarith
          rw [heq, neg_smul]
          exact R.neg_mem hay
      exact ⟨⟨y, ⟨n, hn, hny⟩⟩, rfl⟩
  exact ((Submodule.quotEquivOfEq _ _ hker).symm.trans
    (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrng))).symm

/-! ### 2. Smith Invariant Factors and Gabber–Soulé Hadamard Determinant Bounds -/

theorem rank_le_rows {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) :
    D.rank ≤ B := by
  have hle : Module.finrank ℤ (LinearMap.range D.mulVecLin) ≤ Module.finrank ℤ (Fin B → ℤ) :=
    Submodule.finrank_le _
  simpa [Matrix.rank] using hle

/-- Private Smith normal form saturation-basis construction: for any
$D \in M_{B \times A}(\mathbb{Z})$ and Smith normal form `snf` of `bdryRange D` in $\mathbb{Z}^B$,
the vectors `snf.bM (snf.f i)` form a $\mathbb{Z}$-basis of `satSubmod D`, proving finiteness and
the invariant-factor product formula for `cokerCard D`. -/
private theorem snf_sat_card_and_finite {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) :
    Finite (Submodule.torsion ℤ ((Fin B → ℤ) ⧸ bdryRange D)) ∧
      cokerCard D =
        ∏ i, (((bdryRange D).smithNormalForm (Pi.basisFun ℤ (Fin B))).2.a i).natAbs := by
  classical
  let N := bdryRange D
  let snfPkg := N.smithNormalForm (Pi.basisFun ℤ (Fin B))
  let r : ℕ := snfPkg.1
  let snf := snfPkg.2
  have ha_ne : ∀ i : Fin r, snf.a i ≠ 0 := by
    intro i h0
    apply snf.bN.ne_zero i
    apply Subtype.ext
    change (snf.bN i : Fin B → ℤ) = 0
    rw [snf.snf i, h0, zero_smul]
  have hmem_sat : ∀ y : Fin B → ℤ,
      y ∈ satSubmod D ↔ ∀ j : Fin B, j ∉ Set.range snf.f → snf.bM.repr y j = 0 := by
    intro y
    constructor
    · rintro ⟨n, hn, hny⟩ j hj
      have h0 := snf.repr_eq_zero_of_notMem_range ⟨(n : ℤ) • y, hny⟩ hj
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_eq_zero] at h0
      rcases h0 with hn0 | hy0
      · exfalso
        exact (by omega : n ≠ 0) (Int.natCast_eq_zero.mp hn0)
      · exact hy0
    · intro hvan
      let P : ℕ := ∏ i : Fin r, (snf.a i).natAbs
      have hP_pos : 1 ≤ P :=
        Finset.one_le_prod fun i _ ↦ Int.natAbs_pos.mpr (ha_ne i)
      refine ⟨P, hP_pos, ?_⟩
      have hsum_y : y = ∑ i : Fin r, snf.bM.repr y (snf.f i) • snf.bM (snf.f i) := by
        refine (snf.bM.sum_repr y).symm.trans ?_
        have hsub : Finset.univ.image snf.f ⊆ (Finset.univ : Finset (Fin B)) := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · exact Finset.sum_image fun _ _ _ _ h ↦ snf.f.injective h
        · intro j _ hj
          have hj_not : j ∉ Set.range snf.f := by
            intro ⟨i, hi⟩
            exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
          rw [hvan j hj_not, zero_smul]
      rw [hsum_y, Finset.smul_sum]
      refine N.sum_mem fun i _ ↦ ?_
      have hdvd_nat : (snf.a i).natAbs ∣ P :=
        Finset.dvd_prod_of_mem (fun k ↦ (snf.a k).natAbs) (Finset.mem_univ i)
      have hdvd_abs : ((snf.a i).natAbs : ℤ) ∣ (P : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_nat
      have hdvd_self : snf.a i ∣ ((snf.a i).natAbs : ℤ) := by
        rcases Int.natAbs_eq (snf.a i) with hpos | hneg
        · exact ⟨1, by linarith⟩
        · exact ⟨-1, by linarith⟩
      obtain ⟨q, hq⟩ := dvd_trans hdvd_self hdvd_abs
      have hterm : (P : ℤ) • (snf.bM.repr y (snf.f i) • snf.bM (snf.f i)) =
          (q * snf.bM.repr y (snf.f i)) • (snf.bN i : Fin B → ℤ) := by
        rw [snf.snf i, hq, smul_smul, smul_smul]
        congr 1
        ring
      rw [hterm]
      exact N.smul_mem _ (snf.bN i).2
  let u : Fin r → satSubmod D := fun i ↦
    ⟨snf.bM (snf.f i), (hmem_sat _).mpr fun j hj ↦ by
      have hne : snf.f i ≠ j := fun heq ↦ hj ⟨i, heq⟩
      rw [snf.bM.repr_self, Finsupp.single_eq_of_ne (Ne.symm hne)]⟩
  have hu_li : LinearIndependent ℤ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i₀
    have hcB : ∑ i : Fin r, c i • snf.bM (snf.f i) = 0 := by
      simpa [u] using congrArg Subtype.val hc
    have hcoord := congrArg (Finsupp.lapply (R := ℤ) (snf.f i₀)) (congrArg snf.bM.repr hcB)
    simp only [map_sum, map_smul, snf.bM.repr_self, Finsupp.lapply_apply, smul_eq_mul,
      map_zero] at hcoord
    have hsingle : (∑ i : Fin r, c i * (Finsupp.single (snf.f i) (1 : ℤ)) (snf.f i₀)) = c i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne
        have hne_f : snf.f i₀ ≠ snf.f i := fun h ↦ hne (snf.f.injective h.symm)
        simp [Finsupp.single_eq_of_ne hne_f]
      · simp
    rwa [hsingle] at hcoord
  have hu_span : ⊤ ≤ Submodule.span ℤ (Set.range u) := by
    rintro ⟨y, hy⟩ _
    have hvan := (hmem_sat y).mp hy
    have hsum_u : (⟨y, hy⟩ : satSubmod D) = ∑ i : Fin r, snf.bM.repr y (snf.f i) • u i := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, u]
      refine (snf.bM.sum_repr y).symm.trans ?_
      have hsub : Finset.univ.image snf.f ⊆ (Finset.univ : Finset (Fin B)) := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_image fun _ _ _ _ h ↦ snf.f.injective h
      · intro j _ hj
        have hj_not : j ∉ Set.range snf.f := fun ⟨i, hi⟩ ↦
          hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
        rw [hvan j hj_not, zero_smul]
    rw [hsum_u]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bSat : Module.Basis (Fin r) ℤ (satSubmod D) := Module.Basis.mk hu_li hu_span
  have hbSat_apply : ∀ i : Fin r, bSat i = u i := fun i ↦ by simp [bSat]
  let Nsub : Submodule ℤ (satSubmod D) := N.comap (satSubmod D).subtype
  let bN' : Module.Basis (Fin r) ℤ Nsub :=
    snf.bN.map (Submodule.comapSubtypeEquivOfLe (le_satSubmod D)).symm
  have : Module.Free ℤ (satSubmod D) := Module.Free.of_basis bSat
  have : Module.Finite ℤ (satSubmod D) := Module.Finite.of_basis bSat
  have hrank_eq : Module.finrank ℤ Nsub = Module.finrank ℤ (satSubmod D) := by
    rw [Module.finrank_eq_card_basis bN', Module.finrank_eq_card_basis bSat]
  have hfin_quot : Finite (satSubmod D ⧸ Nsub) :=
    Submodule.finiteQuotientOfFreeOfRankEq Nsub hrank_eq
  have hfin_tors : Finite (Submodule.torsion ℤ ((Fin B → ℤ) ⧸ N)) :=
    Finite.of_equiv _ (torsionEquivSat D).symm.toEquiv
  have hdet_mat : bSat.toMatrix ((↑) ∘ bN') = Matrix.diagonal snf.a := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    have hvec : (((↑) ∘ bN') j : satSubmod D) = snf.a j • bSat j := by
      apply Subtype.ext
      rw [hbSat_apply]
      change (snf.bN j : Fin B → ℤ) = snf.a j • snf.bM (snf.f j)
      exact snf.snf j
    rw [hvec, map_smul, bSat.repr_self, Finsupp.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [Matrix.diagonal_apply_ne _ hij, Finsupp.single_eq_of_ne hij, mul_zero]
  have hcard_quot : Nat.card (satSubmod D ⧸ Nsub) = ∏ i : Fin r, (snf.a i).natAbs := by
    rw [← Submodule.natAbs_det_basis_change bSat Nsub bN', Module.Basis.det_apply, hdet_mat,
      Matrix.det_diagonal]
    exact map_prod Int.natAbsHom snf.a Finset.univ
  have hcard_tors : cokerCard D = ∏ i : Fin r, (snf.a i).natAbs := by
    rw [cokerCard, Nat.card_congr (torsionEquivSat D).toEquiv, hcard_quot]
  exact ⟨hfin_tors, hcard_tors⟩

/-- For every integer matrix $D \in M_{B \times A}(\mathbb{Z})$, the torsion submodule of the
cokernel $\mathbb{Z}^B / \mathrm{im}(D)$ is finite. -/
theorem finite_cokerTorsion {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) :
    Finite (Submodule.torsion ℤ ((Fin B → ℤ) ⧸ bdryRange D)) :=
  (snf_sat_card_and_finite D).1

theorem one_le_cokerCard {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) :
    1 ≤ cokerCard D := by
  have : Finite (Submodule.torsion ℤ ((Fin B → ℤ) ⧸ bdryRange D)) := finite_cokerTorsion D
  exact Nat.card_pos

theorem logTorsion_nonneg {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) :
    0 ≤ logTorsion D :=
  Real.log_nonneg (by exact_mod_cast one_le_cokerCard D)

@[scoped simp]
theorem cokerCard_zero {B A : ℕ} :
    cokerCard (0 : Matrix (Fin B) (Fin A) ℤ) = 1 := by
  have hsub : Subsingleton (satSubmod (0 : Matrix (Fin B) (Fin A) ℤ) ⧸
      (bdryRange (0 : Matrix (Fin B) (Fin A) ℤ)).comap
        (satSubmod (0 : Matrix (Fin B) (Fin A) ℤ)).subtype) := by
    constructor
    intro x y
    obtain ⟨⟨vx, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨⟨vy, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [satSubmod_zero, Submodule.mem_bot] at hx hy
    subst hx hy
    rfl
  rw [cokerCard, Nat.card_congr (torsionEquivSat (0 : Matrix (Fin B) (Fin A) ℤ)).toEquiv]
  exact Nat.card_unique

@[scoped simp]
theorem logTorsion_zero {B A : ℕ} :
    logTorsion (0 : Matrix (Fin B) (Fin A) ℤ) = 0 := by
  simp [logTorsion]

@[scoped simp]
theorem hasNontrivTors_iff {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) :
    HasNontrivTors D ↔ 2 ≤ cokerCard D :=
  Iff.rfl

theorem logTorsion_pos {B A : ℕ} {D : Matrix (Fin B) (Fin A) ℤ} (hD : HasNontrivTors D) :
    0 < logTorsion D := by
  rw [logTorsion]
  apply Real.log_pos
  have h2 : (2 : ℝ) ≤ (cokerCard D : ℝ) := by exact_mod_cast hD
  linarith

private theorem det_map_intCast {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) := by
  have hmap : M.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix M :=
    Matrix.ext fun _ _ ↦ rfl
  rw [hmap, ← RingHom.map_det]
  rfl

private theorem gram_linComb_eq {B r : ℕ} (v : Fin r → EuclideanSpace ℝ (Fin B))
    (M : Matrix (Fin r) (Fin r) ℝ) :
    Matrix.gram ℝ (fun k : Fin r ↦ ∑ i : Fin r, M i k • v i) =
      Mᵀ * Matrix.gram ℝ v * M := by
  ext p q
  have hlhs : Matrix.gram ℝ (fun k : Fin r ↦ ∑ i : Fin r, M i k • v i) p q =
      ∑ i : Fin r, ∑ j : Fin r, M i p * ⟪v i, v j⟫_ℝ * M j q := by
    rw [Matrix.gram_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hrhs : (Mᵀ * Matrix.gram ℝ v * M) p q =
      ∑ i : Fin r, ∑ j : Fin r, M i p * ⟪v i, v j⟫_ℝ * M j q := by
    simp only [Matrix.mul_apply, transpose_apply, Matrix.gram_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
  exact hlhs.trans hrhs.symm

/-- **Gabber–Soulé Column-Product Hadamard Torsion Bound** (Soulé 1999, §1.2, Lemma 1): for every
integer boundary matrix $D \in M_{B \times A}(\mathbb{Z})$ of rank $r = \mathrm{rank}(D)$, there
exist $r$ distinct column indices $\sigma : \mathrm{Fin}\,r \hookrightarrow \mathrm{Fin}\,A$ such
that $|\mathrm{tors}(\mathrm{coker}\,D)| \le \prod_{k = 0}^{r - 1} \|D e_{\sigma(k)}\|_2$. -/
theorem cokerCard_le_colProd {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) :
    ∃ σ : Fin D.rank ↪ Fin A,
      (cokerCard D : ℝ) ≤ ∏ k : Fin D.rank, colNorm D (σ k) := by
  classical
  let N := bdryRange D
  let snfPkg := N.smithNormalForm (Pi.basisFun ℤ (Fin B))
  let r : ℕ := snfPkg.1
  let snf := snfPkg.2
  have hcard_eq : cokerCard D = ∏ i : Fin r, (snf.a i).natAbs :=
    (snf_sat_card_and_finite D).2
  have hr : D.rank = r := by
    change Module.finrank ℤ N = r
    rw [Module.finrank_eq_card_basis snf.bN, Fintype.card_fin]
  have hcol_mem : ∀ j : Fin A, D.col j ∈ N := fun j ↦
    ⟨Pi.single j 1, by
      ext i
      simp⟩
  let K : Matrix (Fin r) (Fin A) ℤ :=
    Matrix.of fun i j ↦ snf.bN.repr ⟨D.col j, hcol_mem j⟩ i
  have hD_col_eq : ∀ j : Fin A,
      D.col j = ∑ i : Fin r, (snf.a i * K i j) • snf.bM (snf.f i) := by
    intro j
    have hsum := (snf.bN.sum_repr ⟨D.col j, hcol_mem j⟩).symm
    have hval := congrArg Subtype.val hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
    rw [hval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [snf.snf i, smul_smul, mul_comm]
    rfl
  have hK_surj : ∀ c : Fin r → ℤ, ∃ x : Fin A → ℤ, K *ᵥ x = c := by
    intro c
    let y : N := ∑ i : Fin r, c i • snf.bN i
    obtain ⟨x, hx⟩ := y.2
    refine ⟨x, ?_⟩
    have hDx : D *ᵥ x = ∑ j : Fin A, x j • D.col j := by
      ext l
      simp [mulVec, dotProduct, mul_comm]
    have hy_sub : y = ∑ j : Fin A, x j • ⟨D.col j, hcol_mem j⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      rw [← hDx]
      exact hx.symm
    ext i
    have hrepr := congrArg (Finsupp.lapply (R := ℤ) i) (congrArg snf.bN.repr hy_sub)
    simp only [y, map_sum, map_smul, snf.bN.repr_self, Finsupp.lapply_apply,
      smul_eq_mul] at hrepr
    have hci : (∑ k : Fin r, c k * (Finsupp.single k (1 : ℤ)) i) = c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hne
        simp [Finsupp.single_eq_of_ne (Ne.symm hne)]
      · simp
    rw [hci] at hrepr
    simpa [K, mulVec, dotProduct, mul_comm] using hrepr.symm
  let KR : Matrix (Fin r) (Fin A) ℝ := K.map (Int.cast : ℤ → ℝ)
  have hKR_span : Submodule.span ℝ (Set.range KR.col) = ⊤ := by
    rw [eq_top_iff']
    intro v
    have hv : v = ∑ i : Fin r, v i • Pi.single i (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) ?_
    obtain ⟨x, hx⟩ := hK_surj (Pi.single i 1)
    have hlin : ∑ j : Fin A, (x j : ℝ) • KR.col j = Pi.single i (1 : ℝ) := by
      ext l
      have hxl := congrFun hx l
      simp only [mulVec, dotProduct] at hxl
      have hxlR : (∑ j : Fin A, (K l j : ℝ) * (x j : ℝ)) =
          (((Pi.single i (1 : ℤ) : Fin r → ℤ) l : ℤ) : ℝ) := by
        exact_mod_cast hxl
      have hsingleR : (((Pi.single i (1 : ℤ) : Fin r → ℤ) l : ℤ) : ℝ) =
          (Pi.single i (1 : ℝ) : Fin r → ℝ) l := by
        by_cases hli : l = i
        · subst hli
          simp
        · simp [Pi.single_eq_of_ne hli]
      simpa [KR, Finset.sum_apply, mul_comm] using hxlR.trans hsingleR
    rw [← hlin]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨κ, α, hα_inj, hα_span, hα_li⟩ := exists_linearIndependent' (K := ℝ) KR.col
  have : Finite κ := Finite.of_injective α hα_inj
  let _ : Fintype κ := Fintype.ofFinite κ
  let bκ : Module.Basis κ ℝ (Fin r → ℝ) :=
    Module.Basis.mk hα_li (by rw [hα_span, hKR_span])
  have hcard_κ : Fintype.card κ = r := by
    have hf := Module.finrank_eq_card_basis bκ
    simpa using hf.symm
  let eκ : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard_κ).symm
  let σ₀ : Fin r ↪ Fin A := ⟨α ∘ eκ, hα_inj.comp eκ.injective⟩
  let C : Matrix (Fin r) (Fin r) ℤ := K.submatrix id σ₀
  have hC_det_ne : C.det ≠ 0 := by
    let bσ : Module.Basis (Fin r) ℝ (Fin r → ℝ) := bκ.reindex eκ.symm
    have hbσ_apply : ∀ k : Fin r, bσ k = (C.map (Int.cast : ℤ → ℝ)).col k := by
      intro k
      ext i
      simp [bσ, bκ, C, KR, σ₀]
    have hmat : (Pi.basisFun ℝ (Fin r)).toMatrix bσ = C.map (Int.cast : ℤ → ℝ) := by
      ext i k
      rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr, hbσ_apply, col_apply]
    have hCR_ne : (C.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      rw [← hmat]
      have hmul_id := (Pi.basisFun ℝ (Fin r)).toMatrix_mul_toMatrix_flip bσ
      have hdet_mul := congrArg Matrix.det hmul_id
      rw [det_mul, det_one] at hdet_mul
      exact left_ne_zero_of_mul_eq_one hdet_mul
    rw [det_map_intCast] at hCR_ne
    exact fun h0 ↦ hCR_ne (by simp [h0])
  let bMf : Fin r → (Fin B → ℤ) := fun i ↦ snf.bM (snf.f i)
  let vM : Fin r → EuclideanSpace ℝ (Fin B) := fun i ↦
    WithLp.toLp 2 (fun l : Fin B ↦ (bMf i l : ℝ))
  have hvM_li : LinearIndependent ℝ vM := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i₀
    have hc_coord : ∀ l : Fin B, (∑ i : Fin r, c i * (bMf i l : ℝ)) = 0 := by
      intro l
      have hl := congrFun (congrArg WithLp.ofLp hc) l
      simpa [vM, Finset.sum_apply] using hl
    let μZ : Fin B → ℤ := fun l ↦ snf.bM.repr (Pi.single l 1) (snf.f i₀)
    let μ : Fin B → ℝ := fun l ↦ (μZ l : ℝ)
    have hpair : ∀ i : Fin r,
        (∑ l : Fin B, μ l * (bMf i l : ℝ)) = if i = i₀ then 1 else 0 := by
      intro i
      have hexp : snf.bM (snf.f i) = ∑ l : Fin B, bMf i l • Pi.single l (1 : ℤ) := by
        ext l
        simp [bMf, Finset.sum_apply, Pi.single_apply]
      have hrepr := congrArg (Finsupp.lapply (R := ℤ) (snf.f i₀)) (congrArg snf.bM.repr hexp)
      simp only [snf.bM.repr_self, map_sum, map_smul, Finsupp.lapply_apply,
        smul_eq_mul] at hrepr
      have hZ : (∑ l : Fin B, μZ l * bMf i l) = if i = i₀ then 1 else 0 := by
        calc (∑ l : Fin B, μZ l * bMf i l)
            = ∑ l : Fin B, bMf i l * snf.bM.repr (Pi.single l 1) (snf.f i₀) :=
              Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ = (Finsupp.single (snf.f i) (1 : ℤ)) (snf.f i₀) := hrepr.symm
          _ = if i = i₀ then 1 else 0 := by
              split_ifs with hii
              · subst hii
                simp
              · have hne_f : snf.f i₀ ≠ snf.f i := fun h ↦ hii (snf.f.injective h.symm)
                exact Finsupp.single_eq_of_ne hne_f
      have hR : (∑ l : Fin B, μ l * (bMf i l : ℝ)) =
          ((if i = i₀ then (1 : ℤ) else 0 : ℤ) : ℝ) := by
        dsimp only [μ]
        exact_mod_cast hZ
      by_cases hii : i = i₀
      · subst hii
        simpa using hR
      · simpa [hii] using hR
    have hzero : (∑ l : Fin B, μ l * ∑ i : Fin r, c i * (bMf i l : ℝ)) = 0 := by
      simp [hc_coord]
    have hswap : (∑ l : Fin B, μ l * ∑ i : Fin r, c i * (bMf i l : ℝ)) = c i₀ := by
      calc (∑ l : Fin B, μ l * ∑ i : Fin r, c i * (bMf i l : ℝ))
          = ∑ l : Fin B, ∑ i : Fin r, c i * (μ l * (bMf i l : ℝ)) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin r, c i * ∑ l : Fin B, μ l * (bMf i l : ℝ) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ i : Fin r, c i * (if i = i₀ then 1 else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hpair i]
        _ = c i₀ := by simp
    linarith
  have hgram_vM_one : 1 ≤ (Matrix.gram ℝ vM).det := by
    let GZ : Matrix (Fin r) (Fin r) ℤ :=
      Matrix.of fun i j ↦ bMf i ⬝ᵥ bMf j
    have hgram_eq : Matrix.gram ℝ vM = GZ.map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp [Matrix.gram_apply, vM, GZ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        mul_comm]
    have hne0 : (Matrix.gram ℝ vM).det ≠ 0 :=
      (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)).mpr hvM_li
    have hnn : 0 ≤ (Matrix.gram ℝ vM).det := by
      simpa using Matrix.re_det_gram_nonneg (𝕜 := ℝ) vM
    have hpos : 0 < (Matrix.gram ℝ vM).det := lt_of_le_of_ne hnn hne0.symm
    rw [hgram_eq, det_map_intCast] at hpos ⊢
    have hposZ : 0 < GZ.det := by exact_mod_cast hpos
    have h1Z : 1 ≤ GZ.det := by omega
    exact_mod_cast h1Z
  let T : Matrix (Fin r) (Fin r) ℤ := Matrix.diagonal snf.a * C
  let TR : Matrix (Fin r) (Fin r) ℝ := T.map (Int.cast : ℤ → ℝ)
  let w : Fin r → EuclideanSpace ℝ (Fin B) := fun k ↦ colVec D (σ₀ k)
  have hTR_entry : ∀ i k : Fin r, TR i k = ((snf.a i * K i (σ₀ k) : ℤ) : ℝ) := fun i k ↦ by
    change (T i k : ℝ) = _
    rw [show T i k = snf.a i * K i (σ₀ k) from by simp [T, C, Matrix.diagonal_mul]]
  have hw_eq : ∀ k : Fin r, w k = ∑ i : Fin r, TR i k • vM i := by
    intro k
    apply WithLp.ofLp_injective
    ext l
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hcol := congrFun (hD_col_eq (σ₀ k)) l
    change D l (σ₀ k) = (∑ i : Fin r, (snf.a i * K i (σ₀ k)) • bMf i) l at hcol
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcol
    have hcolR : (D l (σ₀ k) : ℝ) =
        ∑ i : Fin r, ((snf.a i * K i (σ₀ k) : ℤ) : ℝ) * (bMf i l : ℝ) := by
      exact_mod_cast hcol
    change (D l (σ₀ k) : ℝ) = ∑ i : Fin r, TR i k * (bMf i l : ℝ)
    rw [hcolR]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hTR_entry]
  have hw_fun : w = fun k : Fin r ↦ ∑ i : Fin r, TR i k • vM i := funext hw_eq
  have hgram_w : Matrix.gram ℝ w = TRᵀ * Matrix.gram ℝ vM * TR := by
    rw [hw_fun]
    exact gram_linComb_eq vM TR
  have hdet_gram_w : (Matrix.gram ℝ w).det = (T.det : ℝ) ^ 2 * (Matrix.gram ℝ vM).det := by
    rw [hgram_w, det_mul, det_mul, det_transpose, det_map_intCast]
    ring
  have hcard_sq_le_T : (cokerCard D : ℝ) ^ 2 ≤ (T.det : ℝ) ^ 2 := by
    have hT_det : T.det = (∏ i : Fin r, snf.a i) * C.det := by
      rw [det_mul, det_diagonal]
    have hC_sq : 1 ≤ (C.det : ℝ) ^ 2 := by
      have h1Z : 1 ≤ C.det ^ 2 := by nlinarith [Int.one_le_abs hC_det_ne, sq_abs C.det]
      exact_mod_cast h1Z
    have hcard_sq : (cokerCard D : ℝ) ^ 2 = ((∏ i : Fin r, snf.a i : ℤ) : ℝ) ^ 2 := by
      rw [hcard_eq]
      push_cast
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rcases Int.natAbs_eq (snf.a i) with hpos | hneg
      · conv_rhs => rw [hpos, Int.cast_natCast]
      · conv_rhs => rw [hneg, Int.cast_neg, Int.cast_natCast, neg_sq]
    rw [hcard_sq, hT_det, Int.cast_mul, mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg _) hC_sq
  have hhad : (Matrix.gram ℝ w).det ≤ (∏ k : Fin r, colNorm D (σ₀ k)) ^ 2 := by
    have hre := Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℝ) w
    simpa [w, colNorm, Finset.prod_pow] using hre
  have hsq_le : (cokerCard D : ℝ) ^ 2 ≤ (∏ k : Fin r, colNorm D (σ₀ k)) ^ 2 := by
    calc (cokerCard D : ℝ) ^ 2
        ≤ (T.det : ℝ) ^ 2 := hcard_sq_le_T
      _ ≤ (T.det : ℝ) ^ 2 * (Matrix.gram ℝ vM).det :=
          le_mul_of_one_le_right (sq_nonneg _) hgram_vM_one
      _ = (Matrix.gram ℝ w).det := hdet_gram_w.symm
      _ ≤ (∏ k : Fin r, colNorm D (σ₀ k)) ^ 2 := hhad
  have hprod_nn : 0 ≤ ∏ k : Fin r, colNorm D (σ₀ k) :=
    Finset.prod_nonneg fun k _ ↦ colNorm_nonneg D (σ₀ k)
  have hle_r : (cokerCard D : ℝ) ≤ ∏ k : Fin r, colNorm D (σ₀ k) := by
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_sq hprod_nn] at hsqrt
  let eRank : Fin D.rank ≃ Fin r := finCongr hr
  refine ⟨eRank.toEmbedding.trans σ₀, ?_⟩
  calc (cokerCard D : ℝ)
      ≤ ∏ k : Fin r, colNorm D (σ₀ k) := hle_r
    _ = ∏ k : Fin D.rank, colNorm D ((eRank.toEmbedding.trans σ₀) k) :=
        (Equiv.prod_comp eRank fun k ↦ colNorm D (σ₀ k)).symm

/-- **Uniform Hadamard Cokernel Torsion Bound**: if every column of
$D \in M_{B \times A}(\mathbb{Z})$ has Euclidean norm at most $M$, then
$|\mathrm{tors}(\mathrm{coker}\,D)| \le M^{\mathrm{rank}(D)}$. -/
theorem cokerCard_le_pow {B A : ℕ} {D : Matrix (Fin B) (Fin A) ℤ} {M : ℝ}
    (hD : IsColBounded D M) :
    (cokerCard D : ℝ) ≤ M ^ D.rank := by
  obtain ⟨σ, hσ⟩ := cokerCard_le_colProd D
  refine hσ.trans ?_
  have hprod : (∏ k : Fin D.rank, colNorm D (σ k)) ≤ ∏ _ : Fin D.rank, M := by
    gcongr with k
    · intro i _
      exact colNorm_nonneg D (σ i)
    · exact hD.2 (σ k)
  simpa using hprod

/-- Logarithmic column-sum Hadamard bound: for $D \in M_{B \times A}(\mathbb{Z})$, there exists
$\sigma : \mathrm{Fin}(\mathrm{rank}\,D) \hookrightarrow \mathrm{Fin}\,A$ with
$\log |\mathrm{tors}(\mathrm{coker}\,D)| \le \sum_{k} \log \max(1, \|D e_{\sigma(k)}\|_2)$. -/
theorem logTorsion_le_sum {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) :
    ∃ σ : Fin D.rank ↪ Fin A,
      logTorsion D ≤ ∑ k : Fin D.rank, Real.log (max 1 (colNorm D (σ k))) := by
  obtain ⟨σ, hσ⟩ := cokerCard_le_colProd D
  refine ⟨σ, ?_⟩
  have hcard_pos : (0 : ℝ) < (cokerCard D : ℝ) := by exact_mod_cast one_le_cokerCard D
  have hprod_le : (∏ k : Fin D.rank, colNorm D (σ k)) ≤
      ∏ k : Fin D.rank, max 1 (colNorm D (σ k)) := by
    gcongr with k
    · intro i _
      exact colNorm_nonneg D (σ i)
    · exact le_max_right 1 _
  have hmax_ne : ∀ k ∈ (Finset.univ : Finset (Fin D.rank)), max 1 (colNorm D (σ k)) ≠ 0 :=
    fun k _ ↦ (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne'
  rw [logTorsion, ← Real.log_prod hmax_ne]
  exact Real.log_le_log hcard_pos (hσ.trans hprod_le)

/-- **Gabber–Soulé Logarithmic Torsion Bound**: if `IsColBounded D M` holds, then
$\log |\mathrm{tors}(\mathrm{coker}\,D)| \le \mathrm{rank}(D) \cdot \log M$. -/
theorem logTorsion_le_rank {B A : ℕ} {D : Matrix (Fin B) (Fin A) ℤ} {M : ℝ}
    (hD : IsColBounded D M) :
    logTorsion D ≤ (D.rank : ℝ) * Real.log M := by
  have hcard_pos : (0 : ℝ) < (cokerCard D : ℝ) := by exact_mod_cast one_le_cokerCard D
  have hle := Real.log_le_log hcard_pos (cokerCard_le_pow hD)
  rwa [Real.log_pow] at hle

/-- Dimension-level logarithmic torsion bound $\log |\mathrm{tors}(\mathrm{coker}\,D)| \le
B \log M$ in terms of the target free-module rank $B$ whenever $1 \le M$. -/
theorem logTorsion_le_rows {B A : ℕ} {D : Matrix (Fin B) (Fin A) ℤ} {M : ℝ}
    (hD : IsColBounded D M) (hM : 1 ≤ M) :
    logTorsion D ≤ (B : ℝ) * Real.log M := by
  refine (logTorsion_le_rank hD).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast rank_le_rows D) (Real.log_nonneg hM)

/-! ### 3. Cellular Homology Torsion Isomorphism and Exact-Sequence Subadditivity -/

/-- Pure-data two-step integer chain-complex carrier $\mathbb{Z}^A \xrightarrow{\mathrm{inBdry}}
\mathbb{Z}^B \xrightarrow{\mathrm{outBdry}} \mathbb{Z}^C$. -/
structure ChainStep (A B C : ℕ) where
  /-- Incoming integer boundary matrix $d_{k+1} : \mathbb{Z}^A \to \mathbb{Z}^B$. -/
  inBdry : Matrix (Fin B) (Fin A) ℤ
  /-- Outgoing integer boundary matrix $d_k : \mathbb{Z}^B \to \mathbb{Z}^C$. -/
  outBdry : Matrix (Fin C) (Fin B) ℤ

@[scoped ext]
theorem ChainStep.ext {A B C : ℕ} {P₁ P₂ : ChainStep A B C}
    (hin : P₁.inBdry = P₂.inBdry) (hout : P₁.outBdry = P₂.outBdry) :
    P₁ = P₂ := by
  cases P₁
  cases P₂
  congr

/-- Chain-complex boundary condition $d_k \circ d_{k+1} = 0$ (`P.outBdry * P.inBdry = 0`). -/
@[expose]
def IsChainStep {A B C : ℕ} (P : ChainStep A B C) : Prop :=
  P.outBdry * P.inBdry = 0

/-- Cycle submodule $Z_k = \ker(d_k) \le \mathbb{Z}^B$ of `P : ChainStep A B C`. -/
@[expose]
def cycleSubmod {A B C : ℕ} (P : ChainStep A B C) : Submodule ℤ (Fin B → ℤ) :=
  LinearMap.ker P.outBdry.mulVecLin

/-- Cardinality $|\mathrm{tors}(H_k(P))|$ of the $\mathbb{Z}$-torsion submodule of the cellular
homology group $H_k(P) = Z_k / (B_k \cap Z_k)$. -/
@[expose]
noncomputable def homTorsCard {A B C : ℕ} (P : ChainStep A B C) : ℕ :=
  Nat.card (Submodule.torsion ℤ
    (cycleSubmod P ⧸ (bdryRange P.inBdry).comap (cycleSubmod P).subtype))

/-- Logarithmic cellular homology torsion $\log |\mathrm{tors}(H_k(P))| \in \mathbb{R}$. -/
@[expose]
noncomputable def homLogTors {A B C : ℕ} (P : ChainStep A B C) : ℝ :=
  Real.log (homTorsCard P : ℝ)

@[scoped simp]
theorem isChainStep_iff {A B C : ℕ} (P : ChainStep A B C) :
    IsChainStep P ↔ P.outBdry * P.inBdry = 0 :=
  Iff.rfl

theorem bdryRange_le_cycles {A B C : ℕ} {P : ChainStep A B C} (hP : IsChainStep P) :
    bdryRange P.inBdry ≤ cycleSubmod P := by
  rintro y ⟨x, rfl⟩
  change P.outBdry.mulVecLin (P.inBdry.mulVecLin x) = 0
  rw [← LinearMap.comp_apply, ← mulVecLin_mul, hP, mulVecLin_zero, LinearMap.zero_apply]

/-- Because $\mathbb{Z}^C$ is torsion-free, the entire saturation `satSubmod P.inBdry` lies inside
the cycle submodule `cycleSubmod P` whenever `IsChainStep P` holds. -/
theorem satSubmod_le_cycles {A B C : ℕ} {P : ChainStep A B C} (hP : IsChainStep P) :
    satSubmod P.inBdry ≤ cycleSubmod P := by
  rintro y ⟨n, hn, hny⟩
  have hker : (n : ℤ) • y ∈ cycleSubmod P := bdryRange_le_cycles hP hny
  change P.outBdry.mulVecLin y = 0
  have hsmul : (n : ℤ) • P.outBdry.mulVecLin y = 0 := by
    rw [← map_smul]
    exact hker
  ext i
  have hi := congrFun hsmul i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
  rcases hi with hn0 | hy0
  · exfalso
    exact (by omega : n ≠ 0) (Int.natCast_eq_zero.mp hn0)
  · exact hy0

/-- **Soulé's Cellular Homology Torsion Identification** (Soulé 1999, §1.2): for any chain step
$d_k \circ d_{k+1} = 0$ between free finite $\mathbb{Z}$-modules, the inclusion of cycles into
chains induces a $\mathbb{Z}$-linear isomorphism between the torsion submodule of cellular homology
$Z_k / B_k$ and the torsion submodule of $\mathrm{coker}(d_{k+1})$. -/
@[expose]
noncomputable def homTorsEquiv {A B C : ℕ} {P : ChainStep A B C} (hP : IsChainStep P) :
    Submodule.torsion ℤ (cycleSubmod P ⧸ (bdryRange P.inBdry).comap (cycleSubmod P).subtype) ≃ₗ[ℤ]
      Submodule.torsion ℤ ((Fin B → ℤ) ⧸ bdryRange P.inBdry) := by
  let Z := cycleSubmod P
  let R := bdryRange P.inBdry
  let R_Z := R.comap Z.subtype
  let ι : (Z ⧸ R_Z) →ₗ[ℤ] ((Fin B → ℤ) ⧸ R) :=
    Submodule.mapQ R_Z R Z.subtype (le_rfl)
  have hι_inj : Function.Injective ι := by
    intro z₁ z₂ h
    obtain ⟨⟨y₁, hy₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective R_Z z₁
    obtain ⟨⟨y₂, hy₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective R_Z z₂
    change Submodule.Quotient.mk y₁ = Submodule.Quotient.mk y₂ at h
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero] at h ⊢
    exact h
  let f : Submodule.torsion ℤ (Z ⧸ R_Z) →ₗ[ℤ] Submodule.torsion ℤ ((Fin B → ℤ) ⧸ R) :=
    (ι.comp (Submodule.torsion ℤ (Z ⧸ R_Z)).subtype).codRestrict
      (Submodule.torsion ℤ ((Fin B → ℤ) ⧸ R)) fun x ↦ by
        obtain ⟨a, ha⟩ := x.2
        have ha' : (a : ℤ) • x.1 = 0 := ha
        refine ⟨a, ?_⟩
        change (a : ℤ) • ι x.1 = 0
        rw [← map_smul, ha', map_zero]
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ h
    apply Subtype.ext
    exact hι_inj (congrArg Subtype.val h)
  have hf_surj : Function.Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective R q
    obtain ⟨a, ha⟩ := hq
    have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.ne_zero a.2
    have hay : (a : ℤ) • y ∈ R := by
      have hmk : R.mkQ ((a : ℤ) • y) = 0 := by
        rw [map_smul]
        exact ha
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk
    let n : ℕ := (a : ℤ).natAbs
    have hn : 1 ≤ n := Int.natAbs_pos.mpr ha0
    have hny : (n : ℤ) • y ∈ R := by
      rcases Int.natAbs_eq (a : ℤ) with hpos | hneg
      · rwa [← hpos]
      · have heq : (n : ℤ) = -(a : ℤ) := by linarith
        rw [heq, neg_smul]
        exact R.neg_mem hay
    have hyZ : y ∈ Z := satSubmod_le_cycles hP ⟨n, hn, hny⟩
    let qZ : Z ⧸ R_Z := R_Z.mkQ ⟨y, hyZ⟩
    have hqZ_tors : qZ ∈ Submodule.torsion ℤ (Z ⧸ R_Z) := by
      refine ⟨a, ?_⟩
      change (a : ℤ) • R_Z.mkQ ⟨y, hyZ⟩ = 0
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hay
    refine ⟨⟨qZ, hqZ_tors⟩, ?_⟩
    apply Subtype.ext
    rfl
  exact LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩

theorem finite_homTorsion {A B C : ℕ} {P : ChainStep A B C} (hP : IsChainStep P) :
    Finite (Submodule.torsion ℤ (cycleSubmod P ⧸
      (bdryRange P.inBdry).comap (cycleSubmod P).subtype)) := by
  have : Finite (Submodule.torsion ℤ ((Fin B → ℤ) ⧸ bdryRange P.inBdry)) :=
    finite_cokerTorsion P.inBdry
  exact Finite.of_equiv _ (homTorsEquiv hP).symm.toEquiv

theorem homTorsCard_eq {A B C : ℕ} {P : ChainStep A B C} (hP : IsChainStep P) :
    homTorsCard P = cokerCard P.inBdry :=
  Nat.card_congr (homTorsEquiv hP).toEquiv

theorem homLogTors_eq {A B C : ℕ} {P : ChainStep A B C} (hP : IsChainStep P) :
    homLogTors P = logTorsion P.inBdry := by
  rw [homLogTors, homTorsCard_eq hP, logTorsion]

/-- **Gabber–Soulé Cellular Homology Torsion Bound**: for any chain step $d_k \circ d_{k+1} = 0$
whose incoming boundary matrix $d_{k+1}$ has column norms bounded by $M$,
$\log |\mathrm{tors}(H_k(P))| \le \mathrm{rank}(d_{k+1}) \cdot \log M$. -/
theorem homLogTors_le_rank {A B C : ℕ} {P : ChainStep A B C} (hP : IsChainStep P)
    {M : ℝ} (hBnd : IsColBounded P.inBdry M) :
    homLogTors P ≤ (P.inBdry.rank : ℝ) * Real.log M := by
  rw [homLogTors_eq hP]
  exact logTorsion_le_rank hBnd

/-- Finiteness propagation across an exact sequence $G_1 \xrightarrow{f} G_2 \xrightarrow{g} G_3$
of additive commutative groups (`g.ker ≤ f.range`). -/
theorem finite_of_exact {G₁ G₂ G₃ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G₃]
    [Finite G₁] [Finite G₃] (f : G₁ →+ G₂) (g : G₂ →+ G₃) (hexact : g.ker ≤ f.range) :
    Finite G₂ := by
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have : Finite g.ker :=
    Finite.of_injective (AddSubgroup.inclusion hexact) (AddSubgroup.inclusion_injective hexact)
  have : Finite (G₂ ⧸ g.ker) :=
    Finite.of_injective (QuotientAddGroup.kerLift g) (QuotientAddGroup.kerLift_injective g)
  let sec : (G₂ ⧸ g.ker) → G₂ := Function.surjInv (QuotientAddGroup.mk'_surjective g.ker)
  have hsurj : Function.Surjective (fun p : (G₂ ⧸ g.ker) × g.ker ↦ sec p.1 + p.2.1) := by
    intro x
    let q : G₂ ⧸ g.ker := QuotientAddGroup.mk' g.ker x
    have hsec : QuotientAddGroup.mk' g.ker (sec q) = q :=
      Function.surjInv_eq (QuotientAddGroup.mk'_surjective g.ker) q
    have hmem : -sec q + x ∈ g.ker :=
      (QuotientAddGroup.eq.mp hsec)
    exact ⟨(q, ⟨-sec q + x, hmem⟩), add_neg_cancel_left (sec q) x⟩
  exact Finite.of_surjective _ hsurj

/-- Multiplicative cardinality submultiplicativity $|G_2| \le |G_1| \cdot |G_3|$ for an exact
sequence $G_1 \xrightarrow{f} G_2 \xrightarrow{g} G_3$ of finite additive groups
(`g.ker ≤ f.range`). -/
theorem card_le_mul_exact {G₁ G₂ G₃ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G₃]
    [Finite G₁] [Finite G₃] (f : G₁ →+ G₂) (g : G₂ →+ G₃) (hexact : g.ker ≤ f.range) :
    Nat.card G₂ ≤ Nat.card G₁ * Nat.card G₃ := by
  have : Finite G₂ := finite_of_exact f g hexact
  have hker_le_rng : Nat.card g.ker ≤ Nat.card f.range :=
    Nat.card_le_card_of_injective (AddSubgroup.inclusion hexact)
      (AddSubgroup.inclusion_injective hexact)
  have hrng_le : Nat.card f.range ≤ Nat.card G₁ :=
    Nat.card_le_card_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hquot_le : g.ker.index ≤ Nat.card G₃ := by
    rw [AddSubgroup.index_eq_card]
    exact Nat.card_le_card_of_injective (QuotientAddGroup.kerLift g)
      (QuotientAddGroup.kerLift_injective g)
  calc Nat.card G₂
      = g.ker.index * Nat.card g.ker := g.ker.index_mul_card.symm
    _ = Nat.card g.ker * g.ker.index := mul_comm _ _
    _ ≤ Nat.card G₁ * Nat.card G₃ := Nat.mul_le_mul (hker_le_rng.trans hrng_le) hquot_le

/-- **Logarithmic Torsion Subadditivity under Extensions**: for any exact sequence
$G_1 \xrightarrow{f} G_2 \xrightarrow{g} G_3$ of finite additive groups (`g.ker ≤ f.range`),
$\log |G_2| \le \log |G_1| + \log |G_3|$. -/
theorem log_card_le_exact {G₁ G₂ G₃ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G₃]
    [Finite G₁] [Finite G₃] (f : G₁ →+ G₂) (g : G₂ →+ G₃) (hexact : g.ker ≤ f.range) :
    Real.log (Nat.card G₂ : ℝ) ≤ Real.log (Nat.card G₁ : ℝ) + Real.log (Nat.card G₃ : ℝ) := by
  have : Finite G₂ := finite_of_exact f g hexact
  have h1 : (0 : ℝ) < (Nat.card G₁ : ℝ) := by exact_mod_cast Nat.card_pos
  have h2 : (0 : ℝ) < (Nat.card G₂ : ℝ) := by exact_mod_cast Nat.card_pos
  have h3 : (0 : ℝ) < (Nat.card G₃ : ℝ) := by exact_mod_cast Nat.card_pos
  rw [← Real.log_mul h1.ne' h3.ne']
  exact Real.log_le_log h2 (by exact_mod_cast card_le_mul_exact f g hexact)

/-- Multiplicative telescoping along a finite subgroup filtration
$\bot = F_0 \le F_1 \le \dots \le F_m = \top$ of a finite additive group $G$:
$|G| \le \prod_{k = 0}^{m - 1} [F_{k+1} : F_k]$. -/
theorem card_le_prod_filt {G : Type*} [AddCommGroup G] [Finite G]
    (F : ℕ → AddSubgroup G) {m : ℕ} (hbot : F 0 = ⊥) (htop : F m = ⊤) :
    Nat.card G ≤ ∏ k ∈ Finset.range m, (F k).relIndex (F (k + 1)) := by
  have hstep : ∀ k : ℕ, Nat.card (F (k + 1)) ≤ (F k).relIndex (F (k + 1)) * Nat.card (F k) := by
    intro k
    have heq := (F k).relIndex_mul_card (F (k + 1))
    rw [← heq]
    refine Nat.mul_le_mul_left _ ?_
    exact Nat.card_le_card_of_injective
      (AddSubgroup.inclusion inf_le_left) (AddSubgroup.inclusion_injective inf_le_left)
  have hind : ∀ n : ℕ, Nat.card (F n) ≤
      (∏ k ∈ Finset.range n, (F k).relIndex (F (k + 1))) * Nat.card (F 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.prod_range_succ, mul_right_comm, mul_comm _ ((F n).relIndex (F (n + 1)))]
        exact (hstep n).trans (Nat.mul_le_mul_left _ ih)
  have hcard_top : Nat.card G = Nat.card (F m) := by
    rw [htop]
    exact (Nat.card_congr AddSubgroup.topEquiv.toEquiv).symm
  have hcard_bot : Nat.card (F 0) = 1 := by
    rw [hbot]
    exact Nat.card_unique
  have hm := hind m
  rwa [← hcard_top, hcard_bot, mul_one] at hm

/-- **Logarithmic Filtration Subadditivity**: along any finite filtration
$\bot = F_0 \le \dots \le F_m = \top$ of a finite additive group $G$,
$\log |G| \le \sum_{k = 0}^{m - 1} \log [F_{k+1} : F_k]$. -/
theorem log_card_le_filt {G : Type*} [AddCommGroup G] [Finite G]
    (F : ℕ → AddSubgroup G) {m : ℕ} (hbot : F 0 = ⊥) (htop : F m = ⊤) :
    Real.log (Nat.card G : ℝ) ≤
      ∑ k ∈ Finset.range m, Real.log ((F k).relIndex (F (k + 1)) : ℝ) := by
  have hrel_pos : ∀ k : ℕ, 1 ≤ (F k).relIndex (F (k + 1)) := by
    intro k
    rw [AddSubgroup.relIndex]
    exact Nat.card_pos
  have hG_pos : (0 : ℝ) < (Nat.card G : ℝ) := by exact_mod_cast Nat.card_pos
  have hne : ∀ k ∈ Finset.range m, ((F k).relIndex (F (k + 1)) : ℝ) ≠ 0 := by
    intro k _
    have hk := hrel_pos k
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.log_prod hne]
  exact Real.log_le_log hG_pos (by exact_mod_cast card_le_prod_filt F hbot htop)

/-! ### 4. Exponential Rank-Scaling Sharpness and Non-Vacuity Ground Realizations -/

/-- Non-scalar $r \times r$ integer upper-bidiagonal matrix with $m$ on the main diagonal and $1$
on the first superdiagonal, realizing $|\mathrm{tors}(\mathrm{coker})| = |m|^r$ with uniformly
bounded column norms $\le \sqrt{m^2 + 1}$. -/
@[expose]
def upperBidiag (m : ℤ) (r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j : Fin r ↦ if i.1 = j.1 then m else if i.1 + 1 = j.1 then 1 else 0

/-- Non-scalar unimodular $2 \times 2$ upper-unitriangular shear matrix of determinant $1$. -/
@[expose]
def uniShear : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![1, 2], ![0, 1]]

/-- Closed general-rank (`2, 3, 2`) ground producer #1 for `ChainStep`, with nontrivial cellular
homology torsion of order $6$. -/
@[expose]
def bidiagStep : ChainStep 2 3 2 where
  inBdry := ![![2, 1], ![-4, -2], ![0, 3]]
  outBdry := ![![2, 1, 0], ![4, 2, 0]]

/-- Closed general-rank (`2, 3, 3`) ground producer #2 for `ChainStep`. -/
@[expose]
def skewStep : ChainStep 2 3 3 where
  inBdry := ![![3, 1], ![0, 2], ![-3, -1]]
  outBdry := ![![1, 0, 1], ![2, 0, 2], ![-1, 0, -1]]

/-- Closed general-rank (`2, 2, 2`) ground producer #3 for `ChainStep`, violating `d_out * d_in = 0`
to witness non-triviality of `IsChainStep`. -/
@[expose]
def brokenStep : ChainStep 2 2 2 where
  inBdry := ![![2, 1], ![1, 3]]
  outBdry := ![![1, 2], ![3, 1]]

@[scoped simp]
theorem det_upperBidiag (m : ℤ) (r : ℕ) :
    (upperBidiag m r).det = m ^ r := by
  have htri : Matrix.BlockTriangular (upperBidiag m r) id := by
    intro i j hij
    have hij_val : j.1 < i.1 := hij
    simp only [upperBidiag, of_apply]
    split_ifs with h1 h2
    · omega
    · omega
    · rfl
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag : ∀ i : Fin r, upperBidiag m r i i = m := fun i ↦ by simp [upperBidiag]
  simp [hdiag]

theorem rank_upperBidiag {m : ℤ} (hm : m ≠ 0) (r : ℕ) :
    (upperBidiag m r).rank = r := by
  have hdet : (upperBidiag m r).det ≠ 0 := by
    rw [det_upperBidiag]
    exact pow_ne_zero r hm
  simpa using Matrix.rank_of_det_ne_zero hdet

theorem colNorm_upperBidiag (m : ℤ) {r : ℕ} (j : Fin r) :
    colNorm (upperBidiag m r) j ≤ Real.sqrt ((m : ℝ) ^ 2 + 1) := by
  rw [← Real.sqrt_sq (colNorm_nonneg _ _)]
  apply Real.sqrt_le_sqrt
  rw [colNorm_sq_eq]
  by_cases hj0 : j.1 = 0
  · have hsum : (∑ i : Fin r, (upperBidiag m r i j : ℝ) ^ 2) = (m : ℝ) ^ 2 := by
      rw [Finset.sum_eq_single j]
      · simp [upperBidiag]
      · intro i _ hij
        have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        have hne1 : i.1 + 1 ≠ j.1 := by omega
        simp [upperBidiag, hne, hne1]
      · simp
    linarith
  · let jprev : Fin r := ⟨j.1 - 1, by omega⟩
    have hj_ne : jprev ≠ j := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [jprev] at hv
      omega
    have hsum : (∑ i : Fin r, (upperBidiag m r i j : ℝ) ^ 2) = (m : ℝ) ^ 2 + 1 := by
      have hsub : ({j, jprev} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hj_ne.symm]
        have h1 : upperBidiag m r j j = m := by simp [upperBidiag]
        have h2 : upperBidiag m r jprev j = 1 := by
          have hne_val : jprev.1 ≠ j.1 := by
            dsimp [jprev]
            omega
          have hsucc : jprev.1 + 1 = j.1 := by
            dsimp [jprev]
            omega
          simp [upperBidiag, hne_val, hsucc]
        rw [h1, h2]
        ring
      · intro i _ hi
        rw [Finset.mem_insert, Finset.mem_singleton] at hi
        push Not at hi
        have hne1 : i.1 ≠ j.1 := fun h ↦ hi.1 (Fin.ext h)
        have hne2 : i.1 + 1 ≠ j.1 := fun h ↦ hi.2 (Fin.ext (by
          dsimp [jprev]
          omega))
        simp [upperBidiag, hne1, hne2]
    linarith

/-- Private helper computing `cokerCard A = A.det.natAbs` for any nonsingular square integer
matrix $A \in M_r(\mathbb{Z})$ (`A.det ≠ 0`). -/
private theorem cokerCard_eq_natAbs_det_of_ne_zero {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hdet : A.det ≠ 0) :
    cokerCard A = A.det.natAbs := by
  let N := bdryRange A
  have hli : LinearIndependent ℤ A.col :=
    Matrix.linearIndependent_cols_of_det_ne_zero hdet
  have hspan : Submodule.span ℤ (Set.range A.col) = N := by
    ext y
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x, ?_⟩
      ext i
      simp [mulVec, dotProduct, mul_comm]
    · rintro ⟨x, rfl⟩
      refine ⟨x, ?_⟩
      ext i
      simp [mulVec, dotProduct, mul_comm]
  let bN : Module.Basis (Fin r) ℤ N :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)
  have hbN_coe : ∀ j : Fin r, (bN j : Fin r → ℤ) = A.col j := by
    intro j
    simp [bN]
  let bM : Module.Basis (Fin r) ℤ (Fin r → ℤ) := Pi.basisFun ℤ (Fin r)
  have hmat : bM.toMatrix ((↑) ∘ bN) = A := by
    ext i j
    rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr, Function.comp_apply, hbN_coe, col_apply]
  have hrank : Module.finrank ℤ N = Module.finrank ℤ (Fin r → ℤ) := by
    rw [Module.finrank_eq_card_basis bN, Module.finrank_eq_card_basis bM]
  have hfin : Finite ((Fin r → ℤ) ⧸ N) := Submodule.finiteQuotientOfFreeOfRankEq N hrank
  have hsat_top : satSubmod A = ⊤ := by
    let _ : Fintype ((Fin r → ℤ) ⧸ N) := Fintype.ofFinite _
    rw [eq_top_iff']
    intro y
    let q : (Fin r → ℤ) ⧸ N := N.mkQ y
    let m : ℕ := Fintype.card ((Fin r → ℤ) ⧸ N)
    have hm_pos : 1 ≤ m := Fintype.card_pos
    have hmq : (m : ℤ) • q = 0 := by
      simp [m]
    refine ⟨m, hm_pos, ?_⟩
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_smul]
    exact hmq
  have heq_card : cokerCard A = Nat.card ((Fin r → ℤ) ⧸ N) := by
    rw [cokerCard, Nat.card_congr (torsionEquivSat A).toEquiv]
    let eTop : satSubmod A ≃ₗ[ℤ] (Fin r → ℤ) :=
      (LinearEquiv.ofEq _ _ hsat_top).trans Submodule.topEquiv
    have hmap_N : Submodule.map (eTop : satSubmod A →ₗ[ℤ] (Fin r → ℤ))
        (N.comap (satSubmod A).subtype) = N := by
      ext y
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
      constructor
      · rintro ⟨⟨z, hz⟩, hzN, rfl⟩
        exact hzN
      · intro hyN
        have hy_sat : y ∈ satSubmod A := by
          rw [hsat_top]
          trivial
        exact ⟨⟨y, hy_sat⟩, hyN, rfl⟩
    exact Nat.card_congr (Submodule.Quotient.equiv _ _ eTop hmap_N).toEquiv
  rw [heq_card, ← Submodule.natAbs_det_basis_change bM N bN, Module.Basis.det_apply, hmat]

/-- **Exponential Rank-Scaling Sharpness**: for every integer $m \ne 0$ and every rank
$r \in \mathbb{N}$, $|\mathrm{tors}(\mathrm{coker}\,\mathrm{upperBidiag}(m, r))| = |m|^r$. -/
theorem cokerCard_bidiag {m : ℤ} (hm : m ≠ 0) (r : ℕ) :
    cokerCard (upperBidiag m r) = m.natAbs ^ r := by
  have hdet : (upperBidiag m r).det ≠ 0 := by
    rw [det_upperBidiag]
    exact pow_ne_zero r hm
  rw [cokerCard_eq_natAbs_det_of_ne_zero hdet, det_upperBidiag, Int.natAbs_pow]

/-- Exact linear-in-rank logarithmic torsion
$\log |\mathrm{tors}(\mathrm{coker}\,\mathrm{upperBidiag}(m, r))| = r \log m$ for $m \ge 1$. -/
theorem logTorsion_bidiag {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    logTorsion (upperBidiag (m : ℤ) r) = (r : ℝ) * Real.log (m : ℝ) := by
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [logTorsion, cokerCard_bidiag hm0 r, Int.natAbs_natCast]
  push_cast
  rw [Real.log_pow]

@[scoped simp]
theorem det_uniShear : uniShear.det = 1 := by
  rw [Matrix.det_fin_two]
  norm_num [uniShear]

@[scoped simp]
theorem cokerCard_uniShear : cokerCard uniShear = 1 := by
  have hdet : uniShear.det ≠ 0 := by simp
  rw [cokerCard_eq_natAbs_det_of_ne_zero hdet, det_uniShear]
  rfl

/-- Closed `0`-binder positive witness for `IsColBounded`. -/
theorem isColBounded_bidiag : IsColBounded (upperBidiag 2 2) 3 := by
  refine ⟨by norm_num, fun j ↦ ?_⟩
  refine (colNorm_upperBidiag 2 j).trans ?_
  have h3 : (3 : ℝ) = Real.sqrt 9 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h3]
  apply Real.sqrt_le_sqrt
  norm_num

/-- Closed `0`-binder negative witness for `IsColBounded`. -/
theorem not_isColBounded : ¬ IsColBounded (upperBidiag 3 2) 2 := by
  intro h
  have h0 := h.2 0
  have hsq : colNorm (upperBidiag 3 2) 0 ^ 2 = 9 := by
    rw [colNorm_sq_eq, Fin.sum_univ_two]
    norm_num [upperBidiag]
  nlinarith [colNorm_nonneg (upperBidiag 3 2) 0]

/-- Closed `0`-binder positive witness for `HasNontrivTors`. -/
theorem hasNontrivTors_bidiag : HasNontrivTors (upperBidiag 2 2) := by
  rw [hasNontrivTors_iff, cokerCard_bidiag (by decide : (2 : ℤ) ≠ 0) 2]
  decide

/-- Closed `0`-binder negative witness for `HasNontrivTors` on the non-scalar unimodular shear
`uniShear`. -/
theorem not_hasNontrivTors : ¬ HasNontrivTors uniShear := by
  rw [hasNontrivTors_iff, cokerCard_uniShear]
  omega

/-- Closed `0`-binder positive witness #1 for `IsChainStep` on `bidiagStep`. -/
theorem isChainStep_bidiag : IsChainStep bidiagStep := by
  rw [isChainStep_iff]
  decide

/-- Closed `0`-binder positive witness #2 for `IsChainStep` on `skewStep`. -/
theorem isChainStep_skew : IsChainStep skewStep := by
  rw [isChainStep_iff]
  decide

/-- Closed `0`-binder negative witness for `IsChainStep` on `brokenStep`. -/
theorem not_isChainStep : ¬ IsChainStep brokenStep := by
  rw [isChainStep_iff]
  decide

/-- Ground evaluation on `bidiagStep`: its cellular homology torsion has exact order $6$. -/
theorem homTorsCard_bidiag : homTorsCard bidiagStep = 6 := by
  rw [homTorsCard_eq isChainStep_bidiag]
  let U : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![0, 0, 1], ![2, 1, 0]]
  let Uinv : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![-2, 0, 1], ![0, 1, 0]]
  let B₀ : Matrix (Fin 3) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 then ![2, 1] j else if i = 1 then ![0, 3] j else 0
  have hUU : U * Uinv = 1 := by decide
  have hUinvU : Uinv * U = 1 := by decide
  have hmul : U * bidiagStep.inBdry = B₀ := by decide
  let eU : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ) :=
    LinearEquiv.ofLinearMap U.mulVecLin Uinv.mulVecLin
      (by rw [← mulVecLin_mul, hUU, mulVecLin_one])
      (by rw [← mulVecLin_mul, hUinvU, mulVecLin_one])
  have hmap_rng : Submodule.map (eU : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 3 → ℤ))
      (bdryRange bidiagStep.inBdry) = bdryRange B₀ := by
    ext z
    simp only [Submodule.mem_map, bdryRange, LinearMap.mem_range, mulVecLin_apply]
    constructor
    · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
      refine ⟨x, ?_⟩
      change B₀ *ᵥ x = U *ᵥ (bidiagStep.inBdry *ᵥ x)
      rw [mulVec_mulVec, hmul]
    · rintro ⟨x, rfl⟩
      refine ⟨bidiagStep.inBdry *ᵥ x, ⟨x, rfl⟩, ?_⟩
      change U *ᵥ (bidiagStep.inBdry *ᵥ x) = B₀ *ᵥ x
      rw [mulVec_mulVec, hmul]
  let eQuot : ((Fin 3 → ℤ) ⧸ bdryRange bidiagStep.inBdry) ≃ₗ[ℤ] ((Fin 3 → ℤ) ⧸ bdryRange B₀) :=
    Submodule.Quotient.equiv _ _ eU hmap_rng
  let eTors : Submodule.torsion ℤ ((Fin 3 → ℤ) ⧸ bdryRange bidiagStep.inBdry) ≃ₗ[ℤ]
      Submodule.torsion ℤ ((Fin 3 → ℤ) ⧸ bdryRange B₀) :=
    LinearEquiv.ofBijective
      ((eQuot.toLinearMap.comp (Submodule.torsion ℤ _).subtype).codRestrict
        (Submodule.torsion ℤ _) fun x ↦ by
          obtain ⟨a, ha⟩ := x.2
          have ha' : (a : ℤ) • x.1 = 0 := ha
          refine ⟨a, ?_⟩
          change (a : ℤ) • eQuot x.1 = 0
          rw [← map_smul, ha', map_zero])
      ⟨fun x₁ x₂ h ↦ Subtype.ext (eQuot.injective (congrArg Subtype.val h)),
       fun ⟨q, hq⟩ ↦ ⟨⟨eQuot.symm q, by
          obtain ⟨a, ha⟩ := hq
          have ha' : (a : ℤ) • q = 0 := ha
          refine ⟨a, ?_⟩
          change (a : ℤ) • eQuot.symm q = 0
          rw [← map_smul, ha', map_zero]⟩,
        Subtype.ext (eQuot.apply_symm_apply q)⟩⟩
  rw [cokerCard, Nat.card_congr eTors.toEquiv, Nat.card_congr (torsionEquivSat B₀).toEquiv]
  have hsat_B₀ : ∀ y : Fin 3 → ℤ, y ∈ satSubmod B₀ ↔ y 2 = 0 := by
    intro y
    constructor
    · rintro ⟨n, hn, x, hx⟩
      have h2 := congrFun hx 2
      have hB02 : (B₀.mulVecLin x) 2 = 0 := by
        simp [B₀, mulVec, dotProduct]
      change (B₀.mulVecLin x) 2 = (n : ℤ) * y 2 at h2
      rw [hB02] at h2
      rcases mul_eq_zero.mp h2.symm with hn0 | hy2
      · exfalso
        exact (by omega : n ≠ 0) (Int.natCast_eq_zero.mp hn0)
      · exact hy2
    · intro hy2
      refine ⟨6, by omega, ![3 * y 0 - y 1, 2 * y 1], ?_⟩
      ext i
      fin_cases i
      · change (B₀ *ᵥ ![3 * y 0 - y 1, 2 * y 1]) 0 = 6 * y 0
        simp only [B₀, of_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          cons_val_zero, cons_val_one, ite_true]
        ring
      · change (B₀ *ᵥ ![3 * y 0 - y 1, 2 * y 1]) 1 = 6 * y 1
        simp only [B₀, of_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          cons_val_zero, cons_val_one]
        norm_num
        ring
      · change (B₀ *ᵥ ![3 * y 0 - y 1, 2 * y 1]) 2 = 6 * y 2
        simp [B₀, mulVec, dotProduct, hy2]
  let proj2 : satSubmod B₀ ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun s i ↦ s.1 (Fin.castLE (by omega) i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦ ⟨![v 0, v 1, 0], (hsat_B₀ _).mpr rfl⟩
      left_inv := fun ⟨y, hy⟩ ↦ by
        apply Subtype.ext
        have hy2 := (hsat_B₀ y).mp hy
        ext i
        fin_cases i
        · rfl
        · rfl
        · exact hy2.symm
      right_inv := fun v ↦ by
        ext i
        fin_cases i
        · rfl
        · rfl }
  let C₂ : Matrix (Fin 2) (Fin 2) ℤ := ![![2, 1], ![0, 3]]
  have hmap_C₂ : Submodule.map (proj2 : satSubmod B₀ →ₗ[ℤ] (Fin 2 → ℤ))
      ((bdryRange B₀).comap (satSubmod B₀).subtype) = bdryRange C₂ := by
    ext w
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply, bdryRange,
      LinearMap.mem_range, mulVecLin_apply]
    constructor
    · rintro ⟨⟨y, hy⟩, ⟨x, rfl⟩, rfl⟩
      refine ⟨x, ?_⟩
      ext i
      fin_cases i
      · simp [B₀, C₂, proj2, mulVec, dotProduct, Fin.sum_univ_two]
      · simp [B₀, C₂, proj2, mulVec, dotProduct, Fin.sum_univ_two]
    · rintro ⟨x, rfl⟩
      refine ⟨⟨B₀ *ᵥ x, le_satSubmod B₀ ⟨x, rfl⟩⟩, ⟨x, rfl⟩, ?_⟩
      ext i
      fin_cases i
      · simp [B₀, C₂, proj2, mulVec, dotProduct, Fin.sum_univ_two]
      · simp [B₀, C₂, proj2, mulVec, dotProduct, Fin.sum_univ_two]
  rw [Nat.card_congr (Submodule.Quotient.equiv _ _ proj2 hmap_C₂).toEquiv]
  have hC₂_det : C₂.det = 6 := by
    rw [Matrix.det_fin_two]
    norm_num [C₂]
  have hC₂_ne : C₂.det ≠ 0 := by omega
  have hsat_C₂ : satSubmod C₂ = ⊤ := by
    rw [eq_top_iff']
    intro w
    refine ⟨6, by omega, ![3 * w 0 - w 1, 2 * w 1], ?_⟩
    ext i
    fin_cases i
    · change (C₂ *ᵥ ![3 * w 0 - w 1, 2 * w 1]) 0 = 6 * w 0
      simp only [C₂, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, cons_val_zero, cons_val_one]
      ring
    · change (C₂ *ᵥ ![3 * w 0 - w 1, 2 * w 1]) 1 = 6 * w 1
      simp only [C₂, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, cons_val_zero, cons_val_one]
      ring
  have hcard_C₂ := cokerCard_eq_natAbs_det_of_ne_zero hC₂_ne
  rw [hC₂_det] at hcard_C₂
  let eTop2 : satSubmod C₂ ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    (LinearEquiv.ofEq _ _ hsat_C₂).trans Submodule.topEquiv
  have hmap2 : Submodule.map (eTop2 : satSubmod C₂ →ₗ[ℤ] (Fin 2 → ℤ))
      ((bdryRange C₂).comap (satSubmod C₂).subtype) = bdryRange C₂ := by
    ext w
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · rintro ⟨⟨z, _⟩, hz, rfl⟩
      exact hz
    · intro hw
      refine ⟨⟨w, ?_⟩, hw, rfl⟩
      rw [hsat_C₂]
      trivial
  have heq2 : Nat.card ((Fin 2 → ℤ) ⧸ bdryRange C₂) = cokerCard C₂ := by
    rw [cokerCard, Nat.card_congr (torsionEquivSat C₂).toEquiv,
      Nat.card_congr (Submodule.Quotient.equiv _ _ eTop2 hmap2).toEquiv]
  rw [heq2, hcard_C₂]
  rfl

end PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.EquivariantSmithBound

end
