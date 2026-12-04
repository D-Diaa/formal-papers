module

public import PaperLib.Algebra.Tropical.Hypersurface.Configuration
public import PaperLib.Algebra.Tropical.Hypersurface.Defs
public import PaperLib.Algebra.Tropical.Hypersurface.EdgeHyperplane
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Ordered Matrix Column Submatrices, Signed Minor Circuits, and Row-Kernel Duality

This module introduces ordered column submatrices, signed $(d - 1)$-column maximal-minor circuit
vectors, matrix rowspan submodules, Laplace cofactor membership, and row-kernel dot-orthogonal
duality over arbitrary fields:

1. **Ordered Column Submatrices** (`Matrix.orderedColSubmatrix`):
   given $M \in R^{d \times \iota}$ and a finite subset $J \subseteq \iota$ with strictly
   increasing enumeration $j_0 < \dots < j_{|J| - 1}$, the ordered column submatrix
   $M_J \in R^{d \times |J|}$ together with column-insertion identities for `insert k J`.
2. **Signed Minor Circuit Vectors and Laplace Cofactor Membership**
   (`Matrix.orderedMaxMinorDet`, `Matrix.minorCircuitVec`, `Matrix.rowspanSubmodule`,
   `Matrix.minorCircuitVec_mem_rowspanSubmodule`):
   signed $(d - 1)$-column maximal minors $r_J : \iota \to R$ and the proof via Laplace cofactor
   expansion along column $0$ that $r_J \in \mathrm{rowspan}(M)$.
3. **Row-Kernel Dot-Orthogonal Duality** (`Matrix.ker_mulVecLin_eq_dotOrthogonal_rowspan`,
   `Matrix.dotOrthogonal_ker_mulVecLin`):
   over any field $K$ and finite column index set $\iota$,
   $\ker(M) = \mathrm{rowspan}(M)^\perp$ and $(\ker M)^\perp = \mathrm{rowspan}(M)$.

## Main declarations

* `Matrix.orderedColSubmatrix`, `Matrix.orderedMaxMinorDet`, `Matrix.minorCircuitVec`,
  `Matrix.rowspanSubmodule`: ordered column submatrices, maximal minor determinants, signed
  $(d - 1)$-column minor circuit vectors, and rowspans.
* `Matrix.orderedColSubmatrix_insert_col_self`, `Matrix.orderedColSubmatrix_insert_col_succAbove`:
  column-insertion identities for `Matrix.orderedColSubmatrix (insert k J)`.
* `Matrix.minorCircuitVec_mem_rowspanSubmodule`: Laplace cofactor membership of
  `M.minorCircuitVec J hJ` in `M.rowspanSubmodule`.
* `Matrix.ker_mulVecLin_eq_dotOrthogonal_rowspan`, `Matrix.dotOrthogonal_ker_mulVecLin`:
  row-kernel dot-orthogonal duality.
-/

@[expose] public section

namespace Matrix

section OrderedSubmatrix

variable {R : Type*} {ι : Type*} [LinearOrder ι] {d : ℕ}

/-- Given $M \in R^{d \times \iota}$ and a finite subset $J \subseteq \iota$ with strictly
increasing enumeration $j_0 < \dots < j_{|J| - 1}$, the ordered column submatrix
$M_J \in R^{d \times |J|}$ with entries $(M_J)_{a, b} = M_{a, j_b}$. -/
def orderedColSubmatrix (M : Matrix (Fin d) ι R) (J : Finset ι) :
    Matrix (Fin d) (Fin J.card) R :=
  Matrix.of fun a b ↦ M a (J.orderEmbOfFin rfl b)

/-- Defining formula for `Matrix.orderedColSubmatrix`. -/
lemma orderedColSubmatrix_def (M : Matrix (Fin d) ι R) (J : Finset ι) :
    M.orderedColSubmatrix J = Matrix.of fun a b ↦ M a (J.orderEmbOfFin rfl b) := rfl

/-- Entry formula for `Matrix.orderedColSubmatrix`. -/
@[simp, grind =]
lemma orderedColSubmatrix_apply (M : Matrix (Fin d) ι R) (J : Finset ι)
    (a : Fin d) (b : Fin J.card) :
    M.orderedColSubmatrix J a b = M a (J.orderEmbOfFin rfl b) := rfl

/-- Reindexing an ordered column submatrix along `hJ : J.card = m` evaluates at
`J.orderEmbOfFin hJ`. -/
lemma orderedColSubmatrix_apply_finCongr (M : Matrix (Fin d) ι R) {J : Finset ι} {m : ℕ}
    (hJ : J.card = m) (a : Fin d) (b : Fin m) :
    M.orderedColSubmatrix J a (finCongr hJ.symm b) = M a (J.orderEmbOfFin hJ b) := by
  subst hJ
  rfl

private lemma insert_orderEmb_at_filter_card (J : Finset ι) {k : ι} (hk : k ∉ J) :
    let hcard : (insert k J).card = J.card + 1 := Finset.card_insert_of_notMem hk
    let p : Fin (J.card + 1) :=
      ⟨(J.filter (· < k)).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
    ((insert k J).orderEmbOfFin hcard p = k) ∧
    (∀ b : Fin J.card,
      (insert k J).orderEmbOfFin hcard (p.succAbove b) = J.orderEmbOfFin rfl b) := by
  intro hcard p
  let eIns := (insert k J).orderEmbOfFin hcard
  let eJ := J.orderEmbOfFin rfl
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Fin (J.card + 1), eIns p₀ = k := by
    have hk_mem : k ∈ Set.range eIns := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_insert_self k J)
    exact hk_mem
  have hcomp_eq : eIns ∘ p₀.succAbove = eJ := by
    refine Finset.orderEmbOfFin_unique rfl (fun b ↦ ?_)
      (eIns.strictMono.comp (Fin.succAboveOrderEmb p₀).strictMono)
    have hmem : eIns (p₀.succAbove b) ∈ insert k J := Finset.orderEmbOfFin_mem _ _ _
    rcases Finset.mem_insert.mp hmem with heq | hj
    · exfalso
      exact Fin.succAbove_ne p₀ b (eIns.injective (heq.trans hp₀.symm))
    · exact hj
  have hp₀_val : p₀.1 = (J.filter (· < k)).card := by
    have hbij : (Finset.univ.filter (fun b : Fin J.card ↦ eJ b < k)).card =
        (J.filter (· < k)).card := by
      refine Finset.card_bij (fun b _ ↦ eJ b) (fun b hb ↦ ?_) (fun b₁ _ b₂ _ h ↦ eJ.injective h)
        (fun j hj ↦ ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem _ _ _, (Finset.mem_filter.mp hb).2⟩
      · rcases Finset.mem_filter.mp hj with ⟨hjJ, hjk⟩
        have hj_range : j ∈ Set.range eJ := by
          rw [Finset.range_orderEmbOfFin]
          exact hjJ
        rcases hj_range with ⟨b, rfl⟩
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hjk⟩, rfl⟩
    rw [← hbij]
    have hfilter_eq : Finset.univ.filter (fun b : Fin J.card ↦ eJ b < k) =
        Finset.univ.filter (fun b : Fin J.card ↦ p₀.succAbove b < p₀) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have heb : eJ b = eIns (p₀.succAbove b) := (congr_fun hcomp_eq b).symm
      rw [heb, ← hp₀, eIns.lt_iff_lt]
    rw [hfilter_eq]
    have hcard_lt : (Finset.univ.filter (fun b : Fin J.card ↦ p₀.succAbove b < p₀)).card =
        (Finset.univ.filter (fun i : Fin (J.card + 1) ↦ i < p₀)).card := by
      refine Finset.card_bij (fun b _ ↦ p₀.succAbove b)
        (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
        (fun b₁ _ b₂ _ h ↦ Fin.succAbove_right_injective h)
        (fun i hi ↦ ?_)
      have hip : i < p₀ := (Finset.mem_filter.mp hi).2
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hip.ne
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hip⟩, rfl⟩
    rw [hcard_lt]
    have hIio : Finset.univ.filter (fun i : Fin (J.card + 1) ↦ i < p₀) = Finset.Iio p₀ := by
      ext i
      simp
    rw [hIio, Fin.card_Iio]
  have hp₀_eq : p₀ = p := Fin.ext hp₀_val
  subst hp₀_eq
  exact ⟨hp₀, fun b ↦ congr_fun hcomp_eq b⟩

/-- Inserting a column index $k \notin J$ places column $M_{\bullet, k}$ at position
$|\{j \in J \mid j < k\}|$ in `M.orderedColSubmatrix (insert k J)`. -/
lemma orderedColSubmatrix_insert_col_self (M : Matrix (Fin d) ι R) (J : Finset ι) {k : ι}
    (hk : k ∉ J) :
    (M.orderedColSubmatrix (insert k J)).col
        (finCongr (Finset.card_insert_of_notMem hk).symm
          ⟨(J.filter (· < k)).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩) =
      M.col k := by
  ext a
  rw [Matrix.col_apply, M.orderedColSubmatrix_apply_finCongr (Finset.card_insert_of_notMem hk),
    (insert_orderEmb_at_filter_card J hk).1, Matrix.col_apply]

/-- After inserting $k \notin J$ at position $p = |\{j \in J \mid j < k\}|$, the remaining columns
`p.succAbove b` of `M.orderedColSubmatrix (insert k J)` agree with the columns of
`M.orderedColSubmatrix J`. -/
lemma orderedColSubmatrix_insert_col_succAbove (M : Matrix (Fin d) ι R) (J : Finset ι) {k : ι}
    (hk : k ∉ J) (b : Fin J.card) :
    (M.orderedColSubmatrix (insert k J)).col
        (finCongr (Finset.card_insert_of_notMem hk).symm
          ((⟨(J.filter (· < k)).card,
              Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩ : Fin (J.card + 1)).succAbove b)) =
      (M.orderedColSubmatrix J).col b := by
  ext a
  rw [Matrix.col_apply, M.orderedColSubmatrix_apply_finCongr (Finset.card_insert_of_notMem hk),
    (insert_orderEmb_at_filter_card J hk).2 b, Matrix.col_apply, orderedColSubmatrix_apply]

end OrderedSubmatrix

section OrderedMinorsAndCofactors

variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] {d : ℕ}

/-- Determinant $\det(M_S)$ of the ordered $d \times d$ column submatrix associated to a
$d$-element subset $S \subseteq \iota$. -/
def orderedMaxMinorDet (M : Matrix (Fin d) ι R) (S : Finset ι) (hS : S.card = d) : R :=
  ((M.orderedColSubmatrix S).submatrix id (finCongr hS.symm)).det

/-- Defining formula for `Matrix.orderedMaxMinorDet`. -/
lemma orderedMaxMinorDet_def (M : Matrix (Fin d) ι R) (S : Finset ι) (hS : S.card = d) :
    M.orderedMaxMinorDet S hS =
      ((M.orderedColSubmatrix S).submatrix id (finCongr hS.symm)).det := rfl

/-- Given $M \in R^{d \times \iota}$ and $J \subseteq \iota$ with $|J| + 1 = d$, the signed
$(d - 1)$-column minor circuit vector $r_J : \iota \to R$ sending $k \in J$ to $0$ and $k \notin J$
to $(-1)^{|\{j \in J \mid j < k\}|} \det(M_{J \cup \{k\}})$. -/
def minorCircuitVec (M : Matrix (Fin d) ι R) (J : Finset ι) (hJ : J.card + 1 = d) : ι → R :=
  fun k ↦
    if hk : k ∈ J then 0
    else (-1 : R) ^ (J.filter (· < k)).card *
      M.orderedMaxMinorDet (insert k J) ((Finset.card_insert_of_notMem hk).trans hJ)

/-- Defining formula for `Matrix.minorCircuitVec`. -/
lemma minorCircuitVec_def (M : Matrix (Fin d) ι R) (J : Finset ι) (hJ : J.card + 1 = d) :
    M.minorCircuitVec J hJ = fun k ↦
      if hk : k ∈ J then 0
      else (-1 : R) ^ (J.filter (· < k)).card *
        M.orderedMaxMinorDet (insert k J) ((Finset.card_insert_of_notMem hk).trans hJ) := rfl

/-- Every coordinate $k \in J$ of `M.minorCircuitVec J hJ` vanishes. -/
@[simp, grind =]
lemma minorCircuitVec_apply_of_mem (M : Matrix (Fin d) ι R) (J : Finset ι) (hJ : J.card + 1 = d)
    {k : ι} (hk : k ∈ J) :
    M.minorCircuitVec J hJ k = 0 := by
  simp [minorCircuitVec, hk]

/-- For $k \notin J$, the $k$-th entry of `M.minorCircuitVec J hJ` is the signed maximal minor
$(-1)^{|\{j \in J \mid j < k\}|} \det(M_{J \cup \{k\}})$. -/
lemma minorCircuitVec_apply_of_notMem (M : Matrix (Fin d) ι R) (J : Finset ι)
    (hJ : J.card + 1 = d) {k : ι} (hk : k ∉ J) :
    M.minorCircuitVec J hJ k =
      (-1 : R) ^ (J.filter (· < k)).card *
        M.orderedMaxMinorDet (insert k J) ((Finset.card_insert_of_notMem hk).trans hJ) := by
  simp [minorCircuitVec, hk]

/-- The rowspan submodule $\mathrm{rowspan}(M) = \mathrm{span}_R \{ M_{a, \bullet} \mid a \in m \}
\le R^n$ generated by the rows of $M$. -/
def rowspanSubmodule {m n : Type*} (M : Matrix m n R) : Submodule R (n → R) :=
  Submodule.span R (Set.range M.row)

/-- Defining formula for `Matrix.rowspanSubmodule`. -/
lemma rowspanSubmodule_def {m n : Type*} (M : Matrix m n R) :
    M.rowspanSubmodule = Submodule.span R (Set.range M.row) := rfl

/-- Every row $M_a$ of $M$ belongs to `M.rowspanSubmodule`. -/
lemma row_mem_rowspanSubmodule {m n : Type*} (M : Matrix m n R) (a : m) :
    M a ∈ M.rowspanSubmodule :=
  Submodule.subset_span ⟨a, rfl⟩

/-- When the row index type $m$ is finite, `M.rowspanSubmodule` equals the range of
`M.vecMulLinear`. -/
lemma rowspanSubmodule_eq_range_vecMulLinear {m n : Type*} [Fintype m] (M : Matrix m n R) :
    M.rowspanSubmodule = LinearMap.range M.vecMulLinear := by
  classical
  ext u
  rw [rowspanSubmodule_def, LinearMap.mem_range]
  constructor
  · intro hu
    refine Submodule.span_induction ?_ ⟨0, by simp⟩
      (fun a b _ _ ⟨ya, hya⟩ ⟨yb, hyb⟩ ↦ ⟨ya + yb, by rw [map_add, hya, hyb]⟩)
      (fun c a _ ⟨ya, hya⟩ ↦ ⟨c • ya, by rw [map_smul, hya]⟩) hu
    rintro _ ⟨a, rfl⟩
    refine ⟨Pi.single a 1, ?_⟩
    ext j
    change ∑ x : m, (Pi.single a (1 : R) : m → R) x * M x j = M a j
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa
      rw [Pi.single_eq_of_ne hxa, zero_mul]
    · intro ha
      exact (ha (Finset.mem_univ a)).elim
  · rintro ⟨y, rfl⟩
    have heq : M.vecMulLinear y = ∑ a : m, y a • M a := by
      ext j
      simp [Matrix.vecMul, dotProduct]
    rw [heq]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- **Laplace Cofactor Rowspan Membership**: for every $M \in R^{d \times \iota}$ and
$J \subseteq \iota$ with $|J| + 1 = d$, the signed minor circuit vector `M.minorCircuitVec J hJ`
lies in `M.rowspanSubmodule`. -/
theorem minorCircuitVec_mem_rowspanSubmodule (M : Matrix (Fin d) ι R) (J : Finset ι)
    (hJ : J.card + 1 = d) :
    M.minorCircuitVec J hJ ∈ M.rowspanSubmodule := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨J.card, hJ.symm⟩
  have hm : J.card = m := Nat.succ.inj hJ
  let cof : Fin (m + 1) → R := fun a ↦
    (-1 : R) ^ (a : ℕ) * ((M.orderedColSubmatrix J).submatrix a.succAbove (finCongr hm.symm)).det
  suffices h_eq : M.minorCircuitVec J hJ = ∑ a : Fin (m + 1), cof a • M a by
    rw [h_eq]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (M.row_mem_rowspanSubmodule a)
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hk : k ∈ J
  · rw [M.minorCircuitVec_apply_of_mem J hJ hk]
    have hk_range : k ∈ Set.range (J.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hk
    rcases hk_range with ⟨b₀, hb₀⟩
    let j₀ : Fin (m + 1) := Fin.succ (finCongr hm b₀)
    let A : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      Matrix.of fun a j ↦
        Fin.cases (M a k) (fun b ↦ M.orderedColSubmatrix J a (finCongr hm.symm b)) j
    have hcol_eq : ∀ a : Fin (m + 1), A a 0 = A a j₀ := fun a ↦ by
      simp [A, j₀, ← hb₀]
    have hdet0 : A.det = 0 :=
      Matrix.det_zero_of_column_eq (Fin.succ_ne_zero _).symm hcol_eq
    rw [Matrix.det_succ_column A 0] at hdet0
    rw [← hdet0]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsub : A.submatrix a.succAbove (0 : Fin (m + 1)).succAbove =
        (M.orderedColSubmatrix J).submatrix a.succAbove (finCongr hm.symm) := by
      ext r c
      simp [A]
    rw [hsub]
    simp only [cof, A, Matrix.of_apply, Fin.val_zero, add_zero, Fin.cases_zero]
    ring
  · rw [M.minorCircuitVec_apply_of_notMem J hJ hk, orderedMaxMinorDet_def]
    have hcard_ins : (insert k J).card = J.card + 1 := Finset.card_insert_of_notMem hk
    let pJ : Fin (J.card + 1) :=
      ⟨(J.filter (· < k)).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
    let p : Fin (m + 1) := finCongr hJ pJ
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      (M.orderedColSubmatrix (insert k J)).submatrix id
        (finCongr (hcard_ins.trans hJ).symm)
    change (-1 : R) ^ (p : ℕ) * B.det = _
    rw [Matrix.det_succ_column B p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hBp : B a p = M a k := by
      change M.orderedColSubmatrix (insert k J) a (finCongr (hcard_ins.trans hJ).symm p) = M a k
      have hfc : finCongr (hcard_ins.trans hJ).symm p = finCongr hcard_ins.symm pJ := by
        ext; rfl
      rw [hfc]
      exact congr_fun (M.orderedColSubmatrix_insert_col_self J hk) a
    have hBsub : B.submatrix a.succAbove p.succAbove =
        (M.orderedColSubmatrix J).submatrix a.succAbove (finCongr hm.symm) := by
      ext r c
      change M.orderedColSubmatrix (insert k J) (a.succAbove r)
          (finCongr (hcard_ins.trans hJ).symm (p.succAbove c)) =
        M.orderedColSubmatrix J (a.succAbove r) (finCongr hm.symm c)
      have hfc : finCongr (hcard_ins.trans hJ).symm (p.succAbove c) =
          finCongr hcard_ins.symm (pJ.succAbove (finCongr hm.symm c)) := by
        ext
        simp only [finCongr_apply, Fin.succAbove, Fin.lt_def, Fin.val_cast]
        by_cases hlt : (c : ℕ) < (pJ : ℕ)
        · have h1 : (c : ℕ) < (p : ℕ) := hlt
          simp [hlt, h1]
        · have h1 : ¬ ((c : ℕ) < (p : ℕ)) := hlt
          simp [hlt, h1]
      rw [hfc]
      exact congr_fun (M.orderedColSubmatrix_insert_col_succAbove J hk (finCongr hm.symm c))
        (a.succAbove r)
    rw [hBp, hBsub]
    dsimp [cof]
    have hsign : (-1 : R) ^ (p : ℕ) * (-1 : R) ^ ((a : ℕ) + (p : ℕ)) = (-1 : R) ^ (a : ℕ) := by
      rw [pow_add, mul_left_comm, ← pow_add, ← two_mul, pow_mul]
      norm_num
    calc (-1 : R) ^ (p : ℕ) * ((-1 : R) ^ ((a : ℕ) + (p : ℕ)) * M a k *
          ((M.orderedColSubmatrix J).submatrix a.succAbove (finCongr hm.symm)).det)
      _ = ((-1 : R) ^ (p : ℕ) * (-1 : R) ^ ((a : ℕ) + (p : ℕ))) *
            ((M.orderedColSubmatrix J).submatrix a.succAbove (finCongr hm.symm)).det * M a k := by
          ring
      _ = (-1 : R) ^ (a : ℕ) *
            ((M.orderedColSubmatrix J).submatrix a.succAbove (finCongr hm.symm)).det * M a k := by
          rw [hsign]

end OrderedMinorsAndCofactors

section KernelDuality

variable {K : Type*} [Field K] {m ι : Type*} [Fintype ι]

/-- The kernel of `M.mulVecLin` is the dot-product orthogonal complement of `M.rowspanSubmodule`. -/
theorem ker_mulVecLin_eq_dotOrthogonal_rowspan (M : Matrix m ι K) :
    LinearMap.ker M.mulVecLin = M.rowspanSubmodule.dotOrthogonal := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_dotOrthogonal_iff, rowspanSubmodule_def]
  constructor
  · intro hx r hr
    refine Submodule.span_induction ?_ (zero_dotProduct x)
      (fun u w _ _ hu hw ↦ by rw [add_dotProduct, hu, hw, add_zero])
      (fun c u _ hu ↦ by rw [smul_dotProduct, hu, smul_zero]) hr
    rintro _ ⟨a, rfl⟩
    exact congr_fun hx a
  · intro hx
    ext a
    exact hx (M.row a) (Submodule.subset_span ⟨a, rfl⟩)

/-- Double-orthogonal duality: `(LinearMap.ker M.mulVecLin).dotOrthogonal = M.rowspanSubmodule`. -/
@[simp, grind =]
theorem dotOrthogonal_ker_mulVecLin (M : Matrix m ι K) :
    (LinearMap.ker M.mulVecLin).dotOrthogonal = M.rowspanSubmodule := by
  rw [ker_mulVecLin_eq_dotOrthogonal_rowspan, Submodule.dotOrthogonal_dotOrthogonal]

end KernelDuality

end Matrix
