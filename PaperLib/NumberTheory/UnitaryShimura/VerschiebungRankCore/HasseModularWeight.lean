module

public import PaperLib.NumberTheory.UnitaryShimura.VerschiebungRankCore.LegendreWitness
public import PaperLib.NumberTheory.UnitaryShimura.VerschiebungRankCore.OrdinaryReducedness
public import PaperLib.NumberTheory.UnitaryShimura.VerschiebungRankCore.SemilinearMatrix
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Katz Determinant-Weight Forms, Unitary Signature Decomposition, and Artinian Lifting

Graded determinant-weight Verschiebung invariants, unitary PEL signature-$(r, s)$ partial Hasse
factorization, contragredient conjugate symmetry, and modulo-$p^k$ Artinian invertibility lifting
(Igusa 1958, *Proc. Nat. Acad. Sci. U.S.A.* 44, Katz 1973, Springer LNM 350, Goldring--Koskivirta
2019, *Invent. Math.* 217):

1. **Graded ring of Katz determinant-weight-$k$ Verschiebung forms and Tate normalization**
   (`IsVerschiebungWeightForm`, `isVerschiebungWeightForm_det`,
   `isVerschiebungWeightForm_iterHasseDet`, `det_tateIdentityMatrix`,
   `fq9_det_not_isVerschiebungWeightForm_zero`):
   predicate `F (verschiebungConj p g A) = g.val.det ^ k * F A`, graded ring closure (zero,
   weight-$0$ constants, addition, negation, subtraction, scalar multiples, multiplication in
   weight $k + l$, $m$-th powers in weight $m \cdot k$, and $p$-th power Frobenius twist in weight
   $p \cdot k$), gauge invariance of unit values and zero loci, weight-$(p - 1)$ and
   weight-$(p^m - 1)$ Hasse determinant producers, Tate-boundary normalization $\det(I_n) = 1$, and
   non-trivial weight separation over $\mathbb{F}_9$.
2. **Unitary PEL signature-$(r, s)$ partial Hasse invariants and contragredient symmetry**
   (`unitarySplitMatrix`, `plusHasseInv`, `minusHasseInv`, `unitaryTotalHasseInv`,
   `unitaryTotalHasseInv_eq_mul`, `isUnit_unitaryTotalHasseInv_iff`,
   `unitaryTotalHasseInv_iterFrob_transpose`, `isUnit_unitaryTotalHasse_conj_iff`):
   factorization $h_{\mathrm{tot}}(A_+, A_-) = h_+(A_+) \cdot h_-(A_-)$ on block-diagonal
   signature-$(r, s)$ Verschiebung matrices, Levi $\mathrm{GL}_r(R) \times \mathrm{GL}_s(R)$
   bidegree $((p - 1), (p - 1))$ equivariance, equivalence of total ordinariness with simultaneous
   $\tau_+$- and $\tau_-$-ordinariness, affine ordinary localization factorization, and
   contragredient polarization symmetry $A_- = (A_+^T)^{(p^f)}$ reducing total ordinariness to the
   single partial Hasse factor $h_+(A_+)$ with inert unitary norm exponent $p + 1$ at $f = 1$.
3. **Katz modulo-$p^k$ Artinian invertibility lifting criterion**
   (`isUnit_iff_of_surjective_of_isNilpotent_ker`, `isNilpotent_iff_of_isNilpotent_ker`,
   `isUnit_map_det_iff_of_nilpotent_ker`, `zmodPrimePowToPrimeHom`,
   `isUnit_zmodPrimePowToPrimeHom_iff`, `isUnit_map_zmodPrimePowToPrimeHom_det_iff`,
   `map_zmodPrimePowToPrimeHom_det_ne_zero_iff_isUnit`, `zmodPrimePowTowerHom`):
   for any surjective ring homomorphism $\pi \colon \tilde{R} \to+* R$ with nilpotent kernel,
   $\pi(u) \in R^\times \iff u \in \tilde{R}^\times$ and
   $\det(\tilde{A}.\mathrm{map}\,\pi) \in R^\times \iff \det \tilde{A} \in \tilde{R}^\times$,
   instantiated concretely on the tower $\mathbb{Z}/p^\ell\mathbb{Z} \to \mathbb{Z}/p^k\mathbb{Z}
   \to \mathbb{Z}/p\mathbb{Z}$ ($1 \le k \le \ell$).
4. **Concrete $\mathbb{Z}/9\mathbb{Z}$ and $\mathbb{Z}/25\mathbb{Z}$ witnesses and
   $\mathbb{Z}/6\mathbb{Z}$ non-nilpotent kernel sharpness**
   (`zmod9OrdLiftMatrix`, `zmod9_hasse_lifting_witnesses`, `zmod25OrdLiftMatrix`,
   `zmod25_hasse_lifting_witnesses`, `zmod6ToZMod3Hom`, `zmod6_lifting_sharpness_counterexample`):
   explicit $2 \times 2$ ordinary and singular lifts modulo $9$ and $25$, together with the
   surjective non-nilpotent-kernel counterexample $\mathbb{Z}/6\mathbb{Z} \to
   \mathbb{Z}/3\mathbb{Z}$ where $2 \bmod 3 \in (\mathbb{Z}/3\mathbb{Z})^\times$ fails to lift to
   a unit of $\mathbb{Z}/6\mathbb{Z}$.
5. **Parabolic strata Hasse invariants and Legendre unitary $(1, 1)$ instantiations**
   (`strataUpperHasseInv`, `strataUpperHasseInv_fromBlocksUpperGL`,
   `isVerschiebungWeightForm_strataUpper_levi`, `isVerschiebungWeightForm_unitaryTotal_inert`,
   `unitaryTotalHasseInv_legendre`, `legendreFive_inert_unitary_hasse`):
   parabolic unipotent-radical invariance of partial-rank strata Hasse invariants
   (Goldring--Koskivirta 2019), inert unitary norm weight $p^2 - 1$, and explicit Legendre
   signature-$(1, 1)$ evaluations.

## Main declarations

* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.IsVerschiebungWeightForm`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.isVerschiebungWeightForm_det`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.isVerschiebungWeightForm_iterHasseDet`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.det_tateIdentityMatrix`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.fq9_det_not_isVerschiebungWeightForm_zero`
* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.unitarySplitMatrix`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.plusHasseInv`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.minusHasseInv`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.unitaryTotalHasseInv`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.isUnit_unitaryTotalHasseInv_iff`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.isUnit_unitaryTotalHasse_conj_iff`
* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.isUnit_iff_of_surjective_of_isNilpotent_ker`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.isUnit_map_det_iff_of_nilpotent_ker`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.zmodPrimePowToPrimeHom`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.isUnit_map_zmodPrimePowToPrimeHom_det_iff`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.zmodPrimePowTowerHom`
* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.zmod9_hasse_lifting_witnesses`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.zmod25_hasse_lifting_witnesses`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.zmod6_lifting_sharpness_counterexample`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.strataUpperHasseInv_fromBlocksUpperGL`
-/

@[expose] public section

namespace NumberTheory.UnitaryShimura.VerschiebungRankLocus

open Finset Matrix

/-! ### Part 1: Katz Determinant-Weight Verschiebung Forms and Tate Normalization -/

section KatzWeightForms

/-- A scalar invariant $F \colon M_n(R) \to R$ is a determinant-weight-$k$ Verschiebung form if
under every basis change $g \in \mathrm{GL}_n(R)$ and $A \in M_n(R)$,
$F(g \cdot_V A) = (\det g)^k F(A)$. -/
def IsVerschiebungWeightForm (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (k : ℕ) (F : Matrix n n R → R) : Prop :=
  ∀ (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R),
    F (verschiebungConj p g A) = g.val.det ^ k * F A

/-- Definitional unfolding of `IsVerschiebungWeightForm`. -/
theorem isVerschiebungWeightForm_def (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (k : ℕ) (F : Matrix n n R → R) :
    IsVerschiebungWeightForm p k F ↔
      ∀ (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R),
        F (verschiebungConj p g A) = g.val.det ^ k * F A := Iff.rfl

/-- Producer 1: The identically zero function is a Verschiebung weight-$k$ form for every
$k \in \mathbb{N}$. -/
@[scoped simp]
theorem isVerschiebungWeightForm_zero (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (k : ℕ) :
    IsVerschiebungWeightForm p k (fun _ : Matrix n n R ↦ (0 : R)) := by
  intro g _
  rw [mul_zero]

/-- Producer 2: Every constant function $A \mapsto c$ ($c \in R$) is a weight-$0$ Verschiebung
form. -/
@[scoped simp]
theorem isVerschiebungWeightForm_const (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (c : R) :
    IsVerschiebungWeightForm p 0 (fun _ : Matrix n n R ↦ c) := by
  intro g _
  rw [pow_zero, one_mul]

/-- Pointwise sum of two weight-$k$ Verschiebung forms has weight $k$. -/
theorem IsVerschiebungWeightForm.add {p : ℕ} {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] {k : ℕ} {F G : Matrix n n R → R}
    (hF : IsVerschiebungWeightForm p k F) (hG : IsVerschiebungWeightForm p k G) :
    IsVerschiebungWeightForm p k (fun A ↦ F A + G A) := by
  intro g A
  dsimp only
  rw [hF g A, hG g A, mul_add]

/-- Negation of a weight-$k$ Verschiebung form has weight $k$. -/
theorem IsVerschiebungWeightForm.neg {p : ℕ} {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] {k : ℕ} {F : Matrix n n R → R}
    (hF : IsVerschiebungWeightForm p k F) :
    IsVerschiebungWeightForm p k (fun A ↦ -F A) := by
  intro g A
  dsimp only
  rw [hF g A, mul_neg]

/-- Difference of two weight-$k$ Verschiebung forms has weight $k$. -/
theorem IsVerschiebungWeightForm.sub {p : ℕ} {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] {k : ℕ} {F G : Matrix n n R → R}
    (hF : IsVerschiebungWeightForm p k F) (hG : IsVerschiebungWeightForm p k G) :
    IsVerschiebungWeightForm p k (fun A ↦ F A - G A) := by
  intro g A
  dsimp only
  rw [hF g A, hG g A, mul_sub]

/-- Scalar multiple $c \cdot F$ of a weight-$k$ Verschiebung form has weight $k$. -/
theorem IsVerschiebungWeightForm.smul {p : ℕ} {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] {k : ℕ} (c : R) {F : Matrix n n R → R}
    (hF : IsVerschiebungWeightForm p k F) :
    IsVerschiebungWeightForm p k (fun A ↦ c * F A) := by
  intro g A
  dsimp only
  rw [hF g A]
  ring

/-- **Graded Ring Multiplication**: the pointwise product of a weight-$k$ form and a weight-$l$
form is a weight-$(k + l)$ Verschiebung form. -/
theorem IsVerschiebungWeightForm.mul {p : ℕ} {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] {k l : ℕ} {F G : Matrix n n R → R}
    (hF : IsVerschiebungWeightForm p k F) (hG : IsVerschiebungWeightForm p l G) :
    IsVerschiebungWeightForm p (k + l) (fun A ↦ F A * G A) := by
  intro g A
  dsimp only
  rw [hF g A, hG g A, pow_add]
  ring

/-- Raising a weight-$k$ Verschiebung form to the $m$-th power produces a weight-$(m \cdot k)$
form. -/
theorem IsVerschiebungWeightForm.pow {p : ℕ} {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] {k : ℕ} (m : ℕ) {F : Matrix n n R → R}
    (hF : IsVerschiebungWeightForm p k F) :
    IsVerschiebungWeightForm p (m * k) (fun A ↦ F A ^ m) := by
  intro g A
  dsimp only
  rw [hF g A, mul_pow, ← pow_mul, mul_comm k m]

/-- Finite product closure: if each $F_i$ ($i \in s$) is a weight-$w_i$ Verschiebung form, then
$A \mapsto \prod_{i \in s} F_i(A)$ has weight $\sum_{i \in s} w_i$. -/
theorem isVerschiebungWeightForm_finset_prod {p : ℕ} {ι n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (s : Finset ι) (w : ι → ℕ)
    (F : ι → Matrix n n R → R)
    (hF : ∀ i ∈ s, IsVerschiebungWeightForm p (w i) (F i)) :
    IsVerschiebungWeightForm p (∑ i ∈ s, w i) (fun A ↦ ∏ i ∈ s, F i A) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hhead : IsVerschiebungWeightForm p (w a) (F a) :=
      hF a (Finset.mem_insert_self a s)
    have htail : IsVerschiebungWeightForm p (∑ i ∈ s, w i) (fun A ↦ ∏ i ∈ s, F i A) :=
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    intro g A
    dsimp only
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hhead.mul htail) g A

/-- Composing a weight-$k$ Verschiebung form with the $p$-th power Frobenius endomorphism yields a
weight-$(p \cdot k)$ form. -/
theorem IsVerschiebungWeightForm.frobenius_comp {p : ℕ} {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] {k : ℕ} {F : Matrix n n R → R}
    (hF : IsVerschiebungWeightForm p k F) :
    IsVerschiebungWeightForm p (p * k) (fun A ↦ frobenius R p (F A)) :=
  hF.pow p

/-- Consumer 1 (Gauge Invariance of Nonvanishing Units): for any weight-$k$ Verschiebung form $F$,
$F(g \cdot_V A) \in R^\times \iff F(A) \in R^\times$. -/
theorem IsVerschiebungWeightForm.isUnit_verschiebungConj_iff {p : ℕ} {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [Fact p.Prime] {k : ℕ}
    {F : Matrix n n R → R} (hF : IsVerschiebungWeightForm p k F)
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    IsUnit (F (verschiebungConj p g A)) ↔ IsUnit (F A) := by
  have hgu : IsUnit (g.val.det ^ k) :=
    IsUnit.pow k ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit)
  rw [hF g A, IsUnit.mul_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hgu, h⟩⟩

/-- Consumer 2 (Gauge Invariance of Zero Locus): for any weight-$k$ Verschiebung form $F$,
$F(g \cdot_V A) = 0 \iff F(A) = 0$ unconditionally over any commutative ring $R$. -/
theorem IsVerschiebungWeightForm.eq_zero_verschiebungConj_iff {p : ℕ} {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [Fact p.Prime] {k : ℕ}
    {F : Matrix n n R → R} (hF : IsVerschiebungWeightForm p k F)
    (g : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    F (verschiebungConj p g A) = 0 ↔ F A = 0 := by
  have hgu : IsUnit (g.val.det ^ k) :=
    IsUnit.pow k ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit)
  rw [hF g A]
  exact hgu.mul_right_eq_zero

/-- Consumer 3 (Scalar Gauge Law): under a scalar basis change $u I_n \in \mathrm{GL}_n(R)$
($u \in R^\times$), a weight-$k$ form scales by $u^{|n| k}$. -/
theorem IsVerschiebungWeightForm.scalar_apply {p : ℕ} {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [Fact p.Prime] {k : ℕ}
    {F : Matrix n n R → R} (hF : IsVerschiebungWeightForm p k F) (u : Rˣ) (A : Matrix n n R) :
    F (verschiebungConj p (Matrix.GeneralLinearGroup.scalar n u) A) =
      u.val ^ (Fintype.card n * k) * F A := by
  rw [hF (Matrix.GeneralLinearGroup.scalar n u) A]
  have hdet : (Matrix.GeneralLinearGroup.scalar n u).val.det = u.val ^ Fintype.card n := by
    change (Matrix.scalar n u.val).det = u.val ^ Fintype.card n
    simp
  rw [hdet, ← pow_mul]

/-- Consumer 4 (Weight Separation / Rigidity): if $F$ transforms simultaneously in weights $k_1$
and $k_2$, and $(\det g)^{k_1} - (\det g)^{k_2} \in R^\times$, then $F(A) = 0$. -/
theorem IsVerschiebungWeightForm.eq_zero_of_two_weights {p : ℕ} {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] [CharP R p] [Fact p.Prime] {k₁ k₂ : ℕ}
    {F : Matrix n n R → R} (h₁ : IsVerschiebungWeightForm p k₁ F)
    (h₂ : IsVerschiebungWeightForm p k₂ F) {g : Matrix.GeneralLinearGroup n R}
    (hdiff : IsUnit (g.val.det ^ k₁ - g.val.det ^ k₂)) (A : Matrix n n R) :
    F A = 0 := by
  have heq : g.val.det ^ k₁ * F A = g.val.det ^ k₂ * F A := by
    rw [← h₁ g A, ← h₂ g A]
  have hsub : (g.val.det ^ k₁ - g.val.det ^ k₂) * F A = 0 := by
    rw [sub_mul, heq, sub_self]
  exact hdiff.mul_right_eq_zero.mp hsub

/-- **Producer 3 (Katz's Weight-$(p - 1)$ Classical Hasse Determinant Form)** (Katz 1973, LNM 350,
\S 2.1): $A \mapsto \det A$ is a weight-$(p - 1)$ Verschiebung form over every characteristic-$p$
commutative ring $R$. -/
theorem isVerschiebungWeightForm_det (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] :
    IsVerschiebungWeightForm p (p - 1) (fun A : Matrix n n R ↦ A.det) :=
  fun g A ↦ verschiebungConj_det p g A

/-- Raising the classical Hasse determinant to the $m$-th power yields a weight-$m(p - 1)$ form. -/
theorem isVerschiebungWeightForm_det_pow (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (m : ℕ) :
    IsVerschiebungWeightForm p (m * (p - 1)) (fun A : Matrix n n R ↦ A.det ^ m) :=
  (isVerschiebungWeightForm_det p).pow m

/-- **Producer 4 (Iterated Weight-$(p^m - 1)$ Hasse--Witt Determinant Form)**:
for every $m \in \mathbb{N}$, $A \mapsto \det(A^{[m]})$ is a weight-$(p^m - 1)$ Verschiebung
form. -/
theorem isVerschiebungWeightForm_iterHasseDet (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (m : ℕ) :
    IsVerschiebungWeightForm p (p ^ m - 1)
      (fun A : Matrix n n R ↦ (iterHasseMatrix p m A).det) :=
  fun g A ↦ iterHasseMatrix_verschiebungConj_det p m g A

/-- **Producer 5 (Universal Polynomial Specialization Weight-$(p - 1)$ Form)**:
evaluating `universalHasseDet r (ZMod p)` along `evalMatrixHom` defines a weight-$(p - 1)$
Verschiebung form on $M_r(R)$ for any characteristic-$p$ $(\mathbb{Z}/p\mathbb{Z})$-algebra $R$. -/
theorem isVerschiebungWeightForm_evalUniversalHasseDet (p : ℕ) [Fact p.Prime] (r : ℕ)
    {R : Type*} [CommRing R] [CharP R p] [Algebra (ZMod p) R] :
    IsVerschiebungWeightForm p (p - 1)
      (fun A : Matrix (Fin r) (Fin r) R ↦
        evalMatrixHom (k := ZMod p) A (universalHasseDet r (ZMod p))) := by
  intro g A
  dsimp only
  rw [evalMatrixHom_universalHasseDet, evalMatrixHom_universalHasseDet]
  exact verschiebungConj_det p g A

/-- **Tate-Boundary $q$-Expansion Normalization** (Katz 1973, LNM 350, \S 2.1):
at the canonical multiplicative-torus / Tate boundary matrix $I_n \in M_n(R)$, the Hasse
determinant takes the normalized unit value $1$. -/
theorem det_tateIdentityMatrix {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] :
    (1 : Matrix n n R).det = 1 :=
  Matrix.det_one

/-- Iterated Hasse--Witt Tate-boundary normalization $\det(I_n^{[m]}) = 1$, together with exact
weight-$(p - 1)$ gauge evaluation $\det(g \cdot_V I_n) = (\det g)^{p - 1}$. -/
theorem tateBoundary_normalization_and_gauge (p : ℕ) {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CharP R p] [Fact p.Prime] (m : ℕ) (g : Matrix.GeneralLinearGroup n R) :
    (1 : Matrix n n R).det = 1 ∧
      IsUnit (1 : Matrix n n R).det ∧
      (iterHasseMatrix p m (1 : Matrix n n R)).det = 1 ∧
      (verschiebungConj p g (1 : Matrix n n R)).det = g.val.det ^ (p - 1) := by
  refine ⟨Matrix.det_one, ?_, ?_, ?_⟩
  · rw [Matrix.det_one]
    exact isUnit_one
  · rw [iterHasseMatrix_one_matrix, Matrix.det_one]
  · rw [verschiebungConj_det, Matrix.det_one, mul_one]

private theorem charP_quadraticAlgebra_hmw {p : ℕ} {R : Type*} [CommRing R] [CharP R p]
    (a b : R) : CharP (QuadraticAlgebra R a b) p := by
  refine ⟨fun n ↦ ?_⟩
  have hcast : (n : QuadraticAlgebra R a b) = QuadraticAlgebra.C (n : R) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Nat.cast_succ, ih, Nat.cast_succ]
      ext
      · rfl
      · exact add_zero 0
  rw [hcast, QuadraticAlgebra.C_eq_zero_iff]
  exact CharP.cast_eq_zero_iff R p n

local instance instFactPrimeThreeKatz : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instCharPFq9Katz : CharP Fq9Carrier 3 := charP_quadraticAlgebra_hmw 2 0

local instance instFactPrimeFiveKatz : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instCharPFq25Katz : CharP Fq25Carrier 5 := charP_quadraticAlgebra_hmw 2 0

/-- **Strict Weight Separation over $\mathbb{F}_9$**:
over `Fq9Carrier` ($\mathbb{F}_9$, $p = 3$), $A \mapsto \det A$ on $M_1(\mathbb{F}_9)$ is a
weight-$2$ Verschiebung form (`3 - 1 = 2`) and is **not** a weight-$0$ Verschiebung form. -/
theorem fq9_det_not_isVerschiebungWeightForm_zero :
    IsVerschiebungWeightForm 3 2 (fun A : Matrix (Fin 1) (Fin 1) Fq9Carrier ↦ A.det) ∧
      ¬ IsVerschiebungWeightForm 3 0 (fun A : Matrix (Fin 1) (Fin 1) Fq9Carrier ↦ A.det) := by
  refine ⟨isVerschiebungWeightForm_det 3, ?_⟩
  intro hw0
  have hval := hw0 fq9ScalarGL (1 : Matrix (Fin 1) (Fin 1) Fq9Carrier)
  dsimp only at hval
  rw [pow_zero, one_mul, Matrix.det_one] at hval
  have hvers := fq9_verschiebungConj_det_ne_linearConj_det.2.1
  rw [hvers] at hval
  have him : (⟨0, 2⟩ : Fq9Carrier).im = (1 : Fq9Carrier).im := congrArg QuadraticAlgebra.im hval
  exact absurd him (by decide)

/-- Unit $u = \sqrt{2} \in \mathbb{F}_{25}^\times$ with inverse $3\sqrt{2}$ and non-trivial
weight-$4$ factor $u^{5 - 1} = u^4 = 4 \ne 1$. -/
def fq25NonTrivialWeightUnit : Fq25Carrierˣ where
  val := ⟨0, 1⟩
  inv := ⟨0, 3⟩
  val_inv := by
    ext
    · decide
    · decide
  inv_val := by
    ext
    · decide
    · decide

/-- Scalar gauge element $\mathrm{diag}(\sqrt{2}) \in \mathrm{GL}_1(\mathbb{F}_{25})$. -/
def fq25ScalarGL : Matrix.GeneralLinearGroup (Fin 1) Fq25Carrier :=
  Matrix.GeneralLinearGroup.scalar (Fin 1) fq25NonTrivialWeightUnit

/-- **Strict Weight Separation over $\mathbb{F}_{25}$**:
over `Fq25Carrier` ($\mathbb{F}_{25}$, $p = 5$), $A \mapsto \det A$ on $M_1(\mathbb{F}_{25})$ is a
weight-$4$ Verschiebung form (`5 - 1 = 4`) and is **not** a weight-$0$ Verschiebung form. -/
theorem fq25_det_not_isVerschiebungWeightForm_zero :
    IsVerschiebungWeightForm 5 4 (fun A : Matrix (Fin 1) (Fin 1) Fq25Carrier ↦ A.det) ∧
      ¬ IsVerschiebungWeightForm 5 0 (fun A : Matrix (Fin 1) (Fin 1) Fq25Carrier ↦ A.det) := by
  refine ⟨isVerschiebungWeightForm_det 5, ?_⟩
  intro hw0
  have hval := hw0 fq25ScalarGL (1 : Matrix (Fin 1) (Fin 1) Fq25Carrier)
  dsimp only at hval
  rw [pow_zero, one_mul, Matrix.det_one, verschiebungConj_det, Matrix.det_one, mul_one] at hval
  have hdet : fq25ScalarGL.val.det = (⟨0, 1⟩ : Fq25Carrier) := by
    simp [fq25ScalarGL, fq25NonTrivialWeightUnit]
  rw [hdet] at hval
  have hpow : (⟨0, 1⟩ : Fq25Carrier) ^ (5 - 1) = ⟨4, 0⟩ := by
    ext
    · decide
    · decide
  rw [hpow] at hval
  have hre : (⟨4, 0⟩ : Fq25Carrier).re = (1 : Fq25Carrier).re := congrArg QuadraticAlgebra.re hval
  exact absurd hre (by decide)

end KatzWeightForms

/-! ### Part 2: Unitary Signature $(r, s)$ Partial Hasse Decomposition & Conjugate Symmetry -/

section UnitarySignatureDecomposition

/-- Block-diagonal signature-$(r, s)$ Verschiebung matrix $\mathrm{diag}(A_+, A_-) \in
M_{\mathrm{Fin}\,r \oplus \mathrm{Fin}\,s}(R)$ modeling the CM-eigenspace decomposition of a
unitary PEL Barsotti--Tate group at a split prime (Goldring--Koskivirta 2019). -/
def unitarySplitMatrix {r s : ℕ} {R : Type*} [Zero R]
    (Aplus : Matrix (Fin r) (Fin r) R) (Aminus : Matrix (Fin s) (Fin s) R) :
    Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R :=
  Matrix.fromBlocks Aplus 0 0 Aminus

theorem unitarySplitMatrix_def {r s : ℕ} {R : Type*} [Zero R]
    (Aplus : Matrix (Fin r) (Fin r) R) (Aminus : Matrix (Fin s) (Fin s) R) :
    unitarySplitMatrix Aplus Aminus = Matrix.fromBlocks Aplus 0 0 Aminus := rfl

@[scoped simp] theorem unitarySplitMatrix_one (r s : ℕ) {R : Type*} [Zero R] [One R] :
    unitarySplitMatrix (1 : Matrix (Fin r) (Fin r) R) (1 : Matrix (Fin s) (Fin s) R) = 1 :=
  Matrix.fromBlocks_one

/-- Positive-signature partial Hasse invariant $h_+(A_+) := \det A_+$ on $M_r(R)$. -/
def plusHasseInv {r : ℕ} {R : Type*} [CommRing R] (Aplus : Matrix (Fin r) (Fin r) R) : R :=
  Aplus.det

/-- Conjugate-signature partial Hasse invariant $h_-(A_-) := \det A_-$ on $M_s(R)$. -/
def minusHasseInv {s : ℕ} {R : Type*} [CommRing R] (Aminus : Matrix (Fin s) (Fin s) R) : R :=
  Aminus.det

/-- Total unitary Hasse invariant $h_{\mathrm{tot}}(A_+, A_-) := \det(\mathrm{diag}(A_+, A_-))$ of
a signature-$(r, s)$ split Verschiebung pair. -/
def unitaryTotalHasseInv {r s : ℕ} {R : Type*} [CommRing R]
    (Aplus : Matrix (Fin r) (Fin r) R) (Aminus : Matrix (Fin s) (Fin s) R) : R :=
  (unitarySplitMatrix Aplus Aminus).det

@[scoped simp] theorem plusHasseInv_def {r : ℕ} {R : Type*} [CommRing R]
    (Aplus : Matrix (Fin r) (Fin r) R) :
    plusHasseInv Aplus = Aplus.det := rfl

@[scoped simp] theorem minusHasseInv_def {s : ℕ} {R : Type*} [CommRing R]
    (Aminus : Matrix (Fin s) (Fin s) R) :
    minusHasseInv Aminus = Aminus.det := rfl

theorem unitaryTotalHasseInv_def {r s : ℕ} {R : Type*} [CommRing R]
    (Aplus : Matrix (Fin r) (Fin r) R) (Aminus : Matrix (Fin s) (Fin s) R) :
    unitaryTotalHasseInv Aplus Aminus = (unitarySplitMatrix Aplus Aminus).det := rfl

/-- **Partial Hasse Multiplicativity**:
$h_{\mathrm{tot}}(A_+, A_-) = h_+(A_+) \cdot h_-(A_-)$ over any commutative ring $R$. -/
@[scoped simp] theorem unitaryTotalHasseInv_eq_mul {r s : ℕ} {R : Type*} [CommRing R]
    (Aplus : Matrix (Fin r) (Fin r) R) (Aminus : Matrix (Fin s) (Fin s) R) :
    unitaryTotalHasseInv Aplus Aminus = plusHasseInv Aplus * minusHasseInv Aminus := by
  rw [unitaryTotalHasseInv, unitarySplitMatrix, Matrix.det_fromBlocks_zero₂₁, plusHasseInv,
    minusHasseInv]

/-- Agreement with `finBlockDiag`: reindexing `unitarySplitMatrix Aplus Aminus` to
`Matrix (Fin (r + s)) (Fin (r + s)) R` preserves `unitaryTotalHasseInv`. -/
theorem finBlockDiag_det_eq_unitaryTotalHasseInv {r s : ℕ} {R : Type*} [CommRing R]
    (Aplus : Matrix (Fin r) (Fin r) R) (Aminus : Matrix (Fin s) (Fin s) R) :
    (finBlockDiag Aplus Aminus).det = unitaryTotalHasseInv Aplus Aminus := by
  rw [finBlockDiag_det, unitaryTotalHasseInv_eq_mul, plusHasseInv_def, minusHasseInv_def]

/-- Tate-boundary normalization $h_+(I_r) = 1$, $h_-(I_s) = 1$, and
$h_{\mathrm{tot}}(I_r, I_s) = 1$. -/
theorem unitaryHasseInv_tate_one (r s : ℕ) {R : Type*} [CommRing R] :
    plusHasseInv (1 : Matrix (Fin r) (Fin r) R) = 1 ∧
      minusHasseInv (1 : Matrix (Fin s) (Fin s) R) = 1 ∧
      unitaryTotalHasseInv (1 : Matrix (Fin r) (Fin r) R) (1 : Matrix (Fin s) (Fin s) R) = 1 := by
  simp

/-- Both `plusHasseInv` and `minusHasseInv` are Katz weight-$(p - 1)$ Verschiebung forms on their
respective Levi blocks. -/
theorem isVerschiebungWeightForm_partialHasse (p : ℕ) [Fact p.Prime] (r s : ℕ)
    {R : Type*} [CommRing R] [CharP R p] :
    IsVerschiebungWeightForm p (p - 1) (plusHasseInv (r := r) (R := R)) ∧
      IsVerschiebungWeightForm p (p - 1) (minusHasseInv (s := s) (R := R)) :=
  ⟨isVerschiebungWeightForm_det p, isVerschiebungWeightForm_det p⟩

/-- **Levi $\mathrm{GL}_r(R) \times \mathrm{GL}_s(R)$ Bidegree $((p - 1), (p - 1))$ Equivariance**
(Goldring--Koskivirta 2019): under product Levi gauge $(g_+, g_-) \in \mathrm{GL}_r(R) \times
\mathrm{GL}_s(R)$, the total unitary Hasse invariant transforms by
$(\det g_+)^{p - 1} (\det g_-)^{p - 1}$. -/
theorem unitaryTotalHasseInv_verschiebungConj (p : ℕ) [Fact p.Prime] {r s : ℕ}
    {R : Type*} [CommRing R] [CharP R p]
    (gplus : Matrix.GeneralLinearGroup (Fin r) R)
    (gminus : Matrix.GeneralLinearGroup (Fin s) R)
    (Aplus : Matrix (Fin r) (Fin r) R) (Aminus : Matrix (Fin s) (Fin s) R) :
    unitaryTotalHasseInv (verschiebungConj p gplus Aplus) (verschiebungConj p gminus Aminus) =
      gplus.val.det ^ (p - 1) * gminus.val.det ^ (p - 1) *
        unitaryTotalHasseInv Aplus Aminus := by
  simp only [unitaryTotalHasseInv_eq_mul, plusHasseInv_def, minusHasseInv_def,
    verschiebungConj_det]
  ring

/-- Block-embedded Levi gauge law via `fromBlocksGL`:
$\det((g_+ \oplus g_-) \cdot_V \mathrm{diag}(A_+, A_-)) =
(\det g_+)^{p - 1} (\det g_-)^{p - 1} h_{\mathrm{tot}}(A_+, A_-)$. -/
theorem verschiebungConj_unitarySplitMatrix_det (p : ℕ) [Fact p.Prime] {r s : ℕ}
    {R : Type*} [CommRing R] [CharP R p]
    (gplus : Matrix.GeneralLinearGroup (Fin r) R)
    (gminus : Matrix.GeneralLinearGroup (Fin s) R)
    (Aplus : Matrix (Fin r) (Fin r) R) (Aminus : Matrix (Fin s) (Fin s) R) :
    (verschiebungConj p (fromBlocksGL gplus gminus) (unitarySplitMatrix Aplus Aminus)).det =
      gplus.val.det ^ (p - 1) * gminus.val.det ^ (p - 1) *
        unitaryTotalHasseInv Aplus Aminus := by
  rw [unitarySplitMatrix_def, verschiebungConj_fromBlocks_diag, ← unitarySplitMatrix_def,
    ← unitaryTotalHasseInv_def]
  exact unitaryTotalHasseInv_verschiebungConj p gplus gminus Aplus Aminus

/-- Iterated $m$-step Hasse--Witt determinant decomposition on `unitarySplitMatrix`. -/
theorem iterHasseMatrix_unitarySplitMatrix_det (p : ℕ) [Fact p.Prime] {r s : ℕ}
    {R : Type*} [CommRing R] [CharP R p] (m : ℕ)
    (Aplus : Matrix (Fin r) (Fin r) R) (Aminus : Matrix (Fin s) (Fin s) R) :
    (iterHasseMatrix p m (unitarySplitMatrix Aplus Aminus)).det =
      plusHasseInv Aplus ^ ((p ^ m - 1) / (p - 1)) *
        minusHasseInv Aminus ^ ((p ^ m - 1) / (p - 1)) := by
  rw [unitarySplitMatrix_def, iterHasseMatrix_fromBlocks_diag, Matrix.det_fromBlocks_zero₂₁,
    iterHasseMatrix_det, iterHasseMatrix_det, plusHasseInv_def, minusHasseInv_def]

/-- **Unitary Ordinary Locus Intersection Theorem**:
over any commutative ring $R$, the total unitary Hasse invariant $h_{\mathrm{tot}}(A_+, A_-)$ is a
unit in $R^\times$ if and only if *both* partial Hasse invariants $h_+(A_+)$ and $h_-(A_-)$ are
units in $R^\times$. -/
theorem isUnit_unitaryTotalHasseInv_iff {r s : ℕ} {R : Type*} [CommRing R]
    (Aplus : Matrix (Fin r) (Fin r) R) (Aminus : Matrix (Fin s) (Fin s) R) :
    IsUnit (unitaryTotalHasseInv Aplus Aminus) ↔
      IsUnit (plusHasseInv Aplus) ∧ IsUnit (minusHasseInv Aminus) := by
  rw [unitaryTotalHasseInv_eq_mul, IsUnit.mul_iff]

/-- Over an integral domain $R$, the unitary non-ordinary divisor is the union of the two partial
Hasse divisors: $h_{\mathrm{tot}}(A_+, A_-) = 0 \iff h_+(A_+) = 0 \lor h_-(A_-) = 0$. -/
theorem unitaryTotalHasseInv_eq_zero_iff {r s : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (Aplus : Matrix (Fin r) (Fin r) R) (Aminus : Matrix (Fin s) (Fin s) R) :
    unitaryTotalHasseInv Aplus Aminus = 0 ↔
      plusHasseInv Aplus = 0 ∨ minusHasseInv Aminus = 0 := by
  rw [unitaryTotalHasseInv_eq_mul, mul_eq_zero]

/-- Bridge to `OrdinaryLocusRing`: a ring homomorphism $\varphi \colon R \to+* P$ factors through
the ordinary localization `OrdinaryLocusRing (finBlockDiag Aplus Aminus)` iff both
$\varphi(h_+(A_+)) \in P^\times$ and $\varphi(h_-(A_-)) \in P^\times$. -/
theorem exists_ordinaryLift_finBlockDiag_iff {r s : ℕ} {R P : Type*} [CommRing R] [CommRing P]
    (Aplus : Matrix (Fin r) (Fin r) R) (Aminus : Matrix (Fin s) (Fin s) R) (φ : R →+* P) :
    (∃ ψ : OrdinaryLocusRing (finBlockDiag Aplus Aminus) →+* P,
      ψ.comp (algebraMap R (OrdinaryLocusRing (finBlockDiag Aplus Aminus))) = φ) ↔
      IsUnit (φ (plusHasseInv Aplus)) ∧ IsUnit (φ (minusHasseInv Aminus)) := by
  rw [exists_ordinaryLift_iff_isUnit_det, finBlockDiag_det_eq_unitaryTotalHasseInv,
    unitaryTotalHasseInv_eq_mul, map_mul, IsUnit.mul_iff]

/-- **Contragredient Conjugate Symmetry of Partial Hasse Factors**:
when polarization / Rosati duality identifies $A_- = (A_+^T)^{(p^f)}$ in equal signature $(r, r)$,
one has $h_-\bigl((A_+^T)^{(p^f)}\bigr) = h_+(A_+)^{p^f}$. -/
theorem minusHasseInv_iterFrob_transpose (p : ℕ) [Fact p.Prime] {r : ℕ} {R : Type*}
    [CommRing R] [CharP R p] (f : ℕ) (Aplus : Matrix (Fin r) (Fin r) R) :
    minusHasseInv (iterFrobMatrix p f Aplusᵀ) = plusHasseInv Aplus ^ p ^ f := by
  rw [minusHasseInv_def, det_iterFrobMatrix, Matrix.det_transpose, plusHasseInv_def]

/-- Total unitary Hasse power law under contragredient Frobenius pairing $A_- = (A_+^T)^{(p^f)}$:
$h_{\mathrm{tot}}\bigl(A_+, (A_+^T)^{(p^f)}\bigr) = h_+(A_+)^{p^f + 1}$. -/
theorem unitaryTotalHasseInv_iterFrob_transpose (p : ℕ) [Fact p.Prime] {r : ℕ} {R : Type*}
    [CommRing R] [CharP R p] (f : ℕ) (Aplus : Matrix (Fin r) (Fin r) R) :
    unitaryTotalHasseInv Aplus (iterFrobMatrix p f Aplusᵀ) =
      plusHasseInv Aplus ^ (p ^ f + 1) := by
  rw [unitaryTotalHasseInv_eq_mul, minusHasseInv_iterFrob_transpose, pow_add, pow_one, mul_comm]

/-- Inert quadratic Frobenius specialization ($f = 1$, $A_- = (A_+^T)^{(p)}$):
$h_{\mathrm{tot}}\bigl(A_+, (A_+^T)^{(p)}\bigr) = h_+(A_+)^{p + 1}$ (recovering the $(p + 1)$ norm
exponent of Goldring--Koskivirta 2019). -/
theorem unitaryTotalHasseInv_frob_transpose (p : ℕ) [Fact p.Prime] {r : ℕ} {R : Type*}
    [CommRing R] [CharP R p] (Aplus : Matrix (Fin r) (Fin r) R) :
    unitaryTotalHasseInv Aplus (frobMatrix p Aplusᵀ) = plusHasseInv Aplus ^ (p + 1) := by
  simpa [iterFrobMatrix_one, pow_one] using unitaryTotalHasseInv_iterFrob_transpose p 1 Aplus

/-- Split contragredient specialization ($f = 0$, $A_- = A_+^T$):
$h_{\mathrm{tot}}(A_+, A_+^T) = h_+(A_+)^2$. -/
theorem unitaryTotalHasseInv_transpose {r : ℕ} {R : Type*} [CommRing R]
    (Aplus : Matrix (Fin r) (Fin r) R) :
    unitaryTotalHasseInv Aplus Aplusᵀ = plusHasseInv Aplus ^ 2 := by
  rw [unitaryTotalHasseInv_eq_mul, minusHasseInv_def, Matrix.det_transpose, plusHasseInv_def, sq]

/-- **Single-Factor Control under Contragredient Conjugate Symmetry**:
when $A_- = (A_+^T)^{(p^f)}$, invertibility of the single partial Hasse invariant $h_+(A_+)$
completely controls invertibility of the total unitary Hasse invariant. -/
theorem isUnit_unitaryTotalHasse_conj_iff (p : ℕ) [Fact p.Prime] {r : ℕ}
    {R : Type*} [CommRing R] [CharP R p] (f : ℕ) (Aplus : Matrix (Fin r) (Fin r) R) :
    IsUnit (unitaryTotalHasseInv Aplus (iterFrobMatrix p f Aplusᵀ)) ↔
      IsUnit (plusHasseInv Aplus) := by
  rw [unitaryTotalHasseInv_iterFrob_transpose]
  exact isUnit_pow_iff (Nat.succ_ne_zero (p ^ f))

/-- Diagonal torus evaluation of partial and total unitary Hasse invariants:
$h_+(\mathrm{diag}(d_+)) = \prod_i d_{+, i}$, $h_-(\mathrm{diag}(d_-)) = \prod_j d_{-, j}$, and
$h_{\mathrm{tot}}(\mathrm{diag}(d_+), \mathrm{diag}(d_-)) =
\bigl(\prod_i d_{+, i}\bigr)\bigl(\prod_j d_{-, j}\bigr)$. -/
theorem unitaryTotalHasseInv_diagonal {r s : ℕ} {R : Type*} [CommRing R]
    (dplus : Fin r → R) (dminus : Fin s → R) :
    plusHasseInv (Matrix.diagonal dplus) = (∏ i : Fin r, dplus i) ∧
      minusHasseInv (Matrix.diagonal dminus) = (∏ j : Fin s, dminus j) ∧
      unitaryTotalHasseInv (Matrix.diagonal dplus) (Matrix.diagonal dminus) =
        (∏ i : Fin r, dplus i) * (∏ j : Fin s, dminus j) := by
  rw [unitaryTotalHasseInv_eq_mul, plusHasseInv_def, minusHasseInv_def,
    Matrix.det_diagonal, Matrix.det_diagonal]
  exact ⟨rfl, rfl, rfl⟩

/-- Iterated $m$-step Hasse--Witt determinant under contragredient Frobenius pairing
$A_- = (A_+^T)^{(p^f)}$:
$\det\bigl(\mathrm{diag}(A_+, (A_+^T)^{(p^f)})^{[m]}\bigr) =
h_+(A_+)^{(p^f + 1)((p^m - 1)/(p - 1))}$. -/
theorem iterHasseMatrix_unitarySplit_conj_det (p : ℕ) [Fact p.Prime] {r : ℕ}
    {R : Type*} [CommRing R] [CharP R p] (m f : ℕ) (Aplus : Matrix (Fin r) (Fin r) R) :
    (iterHasseMatrix p m (unitarySplitMatrix Aplus (iterFrobMatrix p f Aplusᵀ))).det =
      plusHasseInv Aplus ^ ((p ^ f + 1) * ((p ^ m - 1) / (p - 1))) := by
  rw [iterHasseMatrix_unitarySplitMatrix_det, minusHasseInv_iterFrob_transpose, ← pow_mul,
    ← pow_add]
  congr 1
  ring

end UnitarySignatureDecomposition

/-! ### Part 3: Katz Modulo-$p^k$ Artinian Lifting Criterion for Invertibility -/

section ArtinianModPrimePowLifting

/-- **Nilpotent-Kernel Unit Lifting Criterion**:
if $\pi \colon \tilde{R} \to+* R$ is a surjective ring homomorphism between commutative rings whose
kernel consists of nilpotent elements (`∀ x, π x = 0 → IsNilpotent x`), then for every
$u \in \tilde{R}$, $\pi(u) \in R^\times \iff u \in \tilde{R}^\times$. -/
theorem isUnit_iff_of_surjective_of_isNilpotent_ker {Rtilde R : Type*}
    [CommRing Rtilde] [CommRing R] {π : Rtilde →+* R} (hsurj : Function.Surjective π)
    (hnil : ∀ x : Rtilde, π x = 0 → IsNilpotent x) (u : Rtilde) :
    IsUnit (π u) ↔ IsUnit u := by
  constructor
  · intro hπu
    obtain ⟨vbar, hvbar⟩ := hπu
    obtain ⟨v, hv⟩ := hsurj vbar.inv
    have hker : π (1 - u * v) = 0 := by
      rw [map_sub, map_one, map_mul, ← hvbar, hv, vbar.val_inv, sub_self]
    have hunit_prod : IsUnit (u * v) := by
      have h1sub : IsUnit (1 - (1 - u * v)) := (hnil (1 - u * v) hker).isUnit_one_sub
      have heq : 1 - (1 - u * v) = u * v := sub_sub_cancel 1 (u * v)
      rw [heq] at h1sub
      exact h1sub
    exact isUnit_of_mul_isUnit_left hunit_prod
  · exact fun hu ↦ hu.map π

/-- Nilpotence reflection and preservation along a ring homomorphism with nilpotent kernel. -/
theorem isNilpotent_iff_of_isNilpotent_ker {Rtilde R : Type*}
    [CommRing Rtilde] [CommRing R] {π : Rtilde →+* R}
    (hnil : ∀ x : Rtilde, π x = 0 → IsNilpotent x) (a : Rtilde) :
    IsNilpotent (π a) ↔ IsNilpotent a := by
  constructor
  · rintro ⟨m, hm⟩
    rw [← map_pow] at hm
    obtain ⟨k, hk⟩ := hnil (a ^ m) hm
    exact ⟨m * k, by rw [pow_mul, hk]⟩
  · exact fun ha ↦ ha.map π

/-- **Matrix Determinant Lifting Criterion along Nilpotent-Kernel Surjections**:
for any surjective ring homomorphism $\pi \colon \tilde{R} \to+* R$ with nilpotent kernel and any
square matrix $\tilde{A} \in M_n(\tilde{R})$,
$\det(\tilde{A}.\mathrm{map}\,\pi) \in R^\times \iff \det \tilde{A} \in \tilde{R}^\times$. -/
theorem isUnit_map_det_iff_of_nilpotent_ker {n Rtilde R : Type*}
    [Fintype n] [DecidableEq n] [CommRing Rtilde] [CommRing R] {π : Rtilde →+* R}
    (hsurj : Function.Surjective π) (hnil : ∀ x : Rtilde, π x = 0 → IsNilpotent x)
    (Atilde : Matrix n n Rtilde) :
    IsUnit (Atilde.map π).det ↔ IsUnit Atilde.det := by
  have hdet : (Atilde.map π).det = π Atilde.det := (π.map_det Atilde).symm
  rw [hdet]
  exact isUnit_iff_of_surjective_of_isNilpotent_ker hsurj hnil Atilde.det

/-- Matrix `GL_n`-invertibility lifting along surjective nilpotent-kernel ring homomorphisms. -/
theorem isUnit_map_matrix_iff_of_nilpotent_ker {n Rtilde R : Type*}
    [Fintype n] [DecidableEq n] [CommRing Rtilde] [CommRing R] {π : Rtilde →+* R}
    (hsurj : Function.Surjective π) (hnil : ∀ x : Rtilde, π x = 0 → IsNilpotent x)
    (Atilde : Matrix n n Rtilde) :
    IsUnit (Atilde.map π) ↔ IsUnit Atilde := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  exact isUnit_map_det_iff_of_nilpotent_ker hsurj hnil Atilde

/-- Ordinary affine open locus non-emptiness is invariant under nilpotent-kernel thickenings:
`OrdinaryLocusRing (Atilde.map π)` is a subsingleton iff `OrdinaryLocusRing Atilde` is. -/
theorem subsingleton_ordinaryLocus_map_iff {r : ℕ} {Rtilde R : Type*}
    [CommRing Rtilde] [CommRing R] {π : Rtilde →+* R}
    (hnil : ∀ x : Rtilde, π x = 0 → IsNilpotent x) (Atilde : Matrix (Fin r) (Fin r) Rtilde) :
    Subsingleton (OrdinaryLocusRing (Atilde.map π)) ↔ Subsingleton (OrdinaryLocusRing Atilde) := by
  rw [subsingleton_localizationAway_det_iff, subsingleton_localizationAway_det_iff,
    mem_nilradical, mem_nilradical]
  have hdet : (Atilde.map π).det = π Atilde.det := (π.map_det Atilde).symm
  rw [hdet]
  exact isNilpotent_iff_of_isNilpotent_ker hnil Atilde.det

/-- Canonical reduction homomorphism $\pi_{p^k, p} \colon \mathbb{Z}/p^k\mathbb{Z} \to+*
\mathbb{Z}/p\mathbb{Z}$ for $k \ge 1$. -/
def zmodPrimePowToPrimeHom (p : ℕ) {k : ℕ} (hk : 1 ≤ k) : ZMod (p ^ k) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p)

/-- `zmodPrimePowToPrimeHom p hk` preserves natural-number casts. -/
theorem zmodPrimePowToPrimeHom_natCast (p : ℕ) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    zmodPrimePowToPrimeHom p hk (m : ZMod (p ^ k)) = (m : ZMod p) :=
  map_natCast (zmodPrimePowToPrimeHom p hk) m

/-- `zmodPrimePowToPrimeHom p hk` is surjective for every $p \in \mathbb{N}$ and $k \ge 1$. -/
theorem surjective_zmodPrimePowToPrimeHom (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Function.Surjective (zmodPrimePowToPrimeHom p hk) :=
  ZMod.castHom_surjective (dvd_pow_self p (Nat.ne_of_gt hk))

/-- Every element in the kernel of $\mathbb{Z}/p^k\mathbb{Z} \to \mathbb{Z}/p\mathbb{Z}$ ($p$
prime, $k \ge 1$) satisfies $x^k = 0$ in $\mathbb{Z}/p^k\mathbb{Z}$. -/
theorem pow_eq_zero_of_zmodPrimePowToPrimeHom_eq_zero (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    {x : ZMod (p ^ k)} (hx : zmodPrimePowToPrimeHom p hk x = 0) :
    x ^ k = 0 := by
  let _ : NeZero (p ^ k) := ⟨(Nat.pow_pos (Fact.out : p.Prime).pos).ne'⟩
  have hval : x = (x.val : ZMod (p ^ k)) := (ZMod.natCast_zmod_val x).symm
  have hcast0 : (x.val : ZMod p) = 0 := by
    rw [← zmodPrimePowToPrimeHom_natCast p hk x.val, ← hval]
    exact hx
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff x.val p).mp hcast0
  calc x ^ k = ((x.val : ZMod (p ^ k))) ^ k := by rw [← hval]
    _ = ((x.val ^ k : ℕ) : ZMod (p ^ k)) := (Nat.cast_pow x.val k).symm
    _ = (((p * q) ^ k : ℕ) : ZMod (p ^ k)) := by rw [hq]
    _ = ((p ^ k * q ^ k : ℕ) : ZMod (p ^ k)) := by rw [mul_pow]
    _ = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right (p ^ k) (q ^ k))

/-- Every element in the kernel of `zmodPrimePowToPrimeHom p hk` is nilpotent in
$\mathbb{Z}/p^k\mathbb{Z}$. -/
theorem isNilpotent_of_zmodPrimePowToPrimeHom_eq_zero (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    {x : ZMod (p ^ k)} (hx : zmodPrimePowToPrimeHom p hk x = 0) :
    IsNilpotent x :=
  ⟨k, pow_eq_zero_of_zmodPrimePowToPrimeHom_eq_zero p hk hx⟩

/-- **Modulo-$p^k$ Unit Lifting Criterion**:
for any prime $p$, $k \ge 1$, and $u \in \mathbb{Z}/p^k\mathbb{Z}$,
`IsUnit (zmodPrimePowToPrimeHom p hk u) ↔ IsUnit u`. -/
theorem isUnit_zmodPrimePowToPrimeHom_iff (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    (u : ZMod (p ^ k)) :
    IsUnit (zmodPrimePowToPrimeHom p hk u) ↔ IsUnit u :=
  isUnit_iff_of_surjective_of_isNilpotent_ker (surjective_zmodPrimePowToPrimeHom p hk)
    (fun _ hx ↦ isNilpotent_of_zmodPrimePowToPrimeHom_eq_zero p hk hx) u

/-- Nonvanishing mod-$p$ characterization of units in $\mathbb{Z}/p^k\mathbb{Z}$. -/
theorem zmodPrimePowToPrimeHom_ne_zero_iff_isUnit (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    (u : ZMod (p ^ k)) :
    zmodPrimePowToPrimeHom p hk u ≠ 0 ↔ IsUnit u := by
  rw [← isUnit_iff_ne_zero, isUnit_zmodPrimePowToPrimeHom_iff]

/-- **Katz Modulo-$p^k$ Hasse--Witt Invertibility Lifting Criterion** (Katz 1973, LNM 350):
for any prime $p$, $k \ge 1$, and any lifted matrix $\tilde{A} \in M_n(\mathbb{Z}/p^k\mathbb{Z})$,
$\det \tilde{A}$ is a unit in $(\mathbb{Z}/p^k\mathbb{Z})^\times$ if and only if the mod-$p$ Hasse
determinant $\det(\tilde{A} \bmod p)$ is a unit in $(\mathbb{Z}/p\mathbb{Z})^\times$. -/
theorem isUnit_map_zmodPrimePowToPrimeHom_det_iff (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    {n : Type*} [Fintype n] [DecidableEq n] (Atilde : Matrix n n (ZMod (p ^ k))) :
    IsUnit (Atilde.map (zmodPrimePowToPrimeHom p hk)).det ↔ IsUnit Atilde.det :=
  isUnit_map_det_iff_of_nilpotent_ker (surjective_zmodPrimePowToPrimeHom p hk)
    (fun _ hx ↦ isNilpotent_of_zmodPrimePowToPrimeHom_eq_zero p hk hx) Atilde

/-- Field-nonvanishing form of Katz's modulo-$p^k$ matrix lifting criterion:
$\tilde{A} \in M_n(\mathbb{Z}/p^k\mathbb{Z})$ is invertible in
$\mathrm{GL}_n(\mathbb{Z}/p^k\mathbb{Z})$ if and only if its mod-$p$ Hasse invariant
$\det(\tilde{A} \bmod p) \in \mathbb{Z}/p\mathbb{Z}$ is nonzero. -/
theorem map_zmodPrimePowToPrimeHom_det_ne_zero_iff_isUnit (p : ℕ) [Fact p.Prime] {k : ℕ}
    (hk : 1 ≤ k) {n : Type*} [Fintype n] [DecidableEq n] (Atilde : Matrix n n (ZMod (p ^ k))) :
    (Atilde.map (zmodPrimePowToPrimeHom p hk)).det ≠ 0 ↔ IsUnit Atilde := by
  rw [← isUnit_iff_ne_zero, Matrix.isUnit_iff_isUnit_det,
    isUnit_map_zmodPrimePowToPrimeHom_det_iff]

/-- Transition homomorphism $\mathbb{Z}/p^\ell\mathbb{Z} \to+* \mathbb{Z}/p^k\mathbb{Z}$ in the
$p$-adic Artinian tower ($k \le \ell$). -/
def zmodPrimePowTowerHom (p : ℕ) {k l : ℕ} (hkl : k ≤ l) : ZMod (p ^ l) →+* ZMod (p ^ k) :=
  ZMod.castHom (Nat.pow_dvd_pow p hkl) (ZMod (p ^ k))

/-- Compatibility of `zmodPrimePowToPrimeHom` across Artinian tower transitions
$\mathbb{Z}/p^\ell\mathbb{Z} \to \mathbb{Z}/p^k\mathbb{Z} \to \mathbb{Z}/p\mathbb{Z}$. -/
theorem zmodPrimePowToPrimeHom_comp_tower (p : ℕ) {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) :
    (zmodPrimePowToPrimeHom p hk).comp (zmodPrimePowTowerHom p hkl) =
      zmodPrimePowToPrimeHom p (le_trans hk hkl) :=
  ZMod.castHom_comp (dvd_pow_self p (Nat.ne_of_gt hk)) (Nat.pow_dvd_pow p hkl)

/-- **Tower Invertibility Equivalence**: for $1 \le k \le \ell$, a matrix
$\tilde{A} \in M_n(\mathbb{Z}/p^\ell\mathbb{Z})$ is invertible modulo $p^\ell$ if and only if its
intermediate reduction is invertible modulo $p^k$. -/
theorem isUnit_map_zmodPrimePowTowerHom_iff (p : ℕ) [Fact p.Prime] {k l : ℕ} (hk : 1 ≤ k)
    (hkl : k ≤ l) {n : Type*} [Fintype n] [DecidableEq n]
    (Atilde : Matrix n n (ZMod (p ^ l))) :
    IsUnit (Atilde.map (zmodPrimePowTowerHom p hkl)) ↔ IsUnit Atilde := by
  rw [← map_zmodPrimePowToPrimeHom_det_ne_zero_iff_isUnit p hk,
    ← map_zmodPrimePowToPrimeHom_det_ne_zero_iff_isUnit p (le_trans hk hkl)]
  have hmap : (Atilde.map (zmodPrimePowTowerHom p hkl)).map (zmodPrimePowToPrimeHom p hk) =
      Atilde.map (zmodPrimePowToPrimeHom p (le_trans hk hkl)) := by
    rw [Matrix.map_map, ← RingHom.coe_comp, zmodPrimePowToPrimeHom_comp_tower]
  rw [hmap]

/-- Unitary signature-$(r, s)$ synthesis: a lifted block pair
$(\tilde{A}_+, \tilde{A}_-) \in M_r(\mathbb{Z}/p^k\mathbb{Z}) \times
M_s(\mathbb{Z}/p^k\mathbb{Z})$ has invertible total Verschiebung matrix over
$\mathbb{Z}/p^k\mathbb{Z}$ if and only if *both* mod-$p$ partial Hasse invariants are nonzero in
$\mathbb{Z}/p\mathbb{Z}$. -/
theorem unitarySplit_zmodPrimePow_isUnit_iff (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    {r s : ℕ} (Aplus : Matrix (Fin r) (Fin r) (ZMod (p ^ k)))
    (Aminus : Matrix (Fin s) (Fin s) (ZMod (p ^ k))) :
    IsUnit (unitarySplitMatrix Aplus Aminus) ↔
      plusHasseInv (Aplus.map (zmodPrimePowToPrimeHom p hk)) ≠ 0 ∧
        minusHasseInv (Aminus.map (zmodPrimePowToPrimeHom p hk)) ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, ← unitaryTotalHasseInv_def, isUnit_unitaryTotalHasseInv_iff,
    plusHasseInv_def, minusHasseInv_def, ← isUnit_map_zmodPrimePowToPrimeHom_det_iff p hk Aplus,
    ← isUnit_map_zmodPrimePowToPrimeHom_det_iff p hk Aminus, isUnit_iff_ne_zero,
    isUnit_iff_ne_zero, plusHasseInv_def, minusHasseInv_def]

/-- Reduction homomorphism $\mathrm{GL}_n(\mathbb{Z}/p^k\mathbb{Z}) \to*
\mathrm{GL}_n(\mathbb{Z}/p\mathbb{Z})$ induced by `zmodPrimePowToPrimeHom p hk`. -/
def zmodPrimePowGLHom (p : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.GeneralLinearGroup n (ZMod (p ^ k)) →* Matrix.GeneralLinearGroup n (ZMod p) :=
  Units.map (zmodPrimePowToPrimeHom p hk).mapMatrix.toMonoidHom

@[scoped simp] theorem zmodPrimePowGLHom_val (p : ℕ) {k : ℕ} (hk : 1 ≤ k) {n : Type*}
    [Fintype n] [DecidableEq n] (gtilde : Matrix.GeneralLinearGroup n (ZMod (p ^ k))) :
    (zmodPrimePowGLHom p hk n gtilde).val =
      gtilde.val.map (zmodPrimePowToPrimeHom p hk) := rfl

/-- Modulo-$p^k$ basis-change compatibility with Katz's mod-$p$ weight-$(p - 1)$ Verschiebung law:
conjugating $\tilde{A} \in M_n(\mathbb{Z}/p^k\mathbb{Z})$ by any lifted frame
$\tilde{g} \in \mathrm{GL}_n(\mathbb{Z}/p^k\mathbb{Z})$ preserves mod-$p^k$ invertibility and
intertwines mod-$p$ Verschiebung conjugation. -/
theorem zmodPrimePow_gauge_verschiebung_lifting (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    {n : Type*} [Fintype n] [DecidableEq n]
    (gtilde : Matrix.GeneralLinearGroup n (ZMod (p ^ k)))
    (Atilde : Matrix n n (ZMod (p ^ k))) :
    (verschiebungConj p (zmodPrimePowGLHom p hk n gtilde)
        (Atilde.map (zmodPrimePowToPrimeHom p hk))).det =
      zmodPrimePowToPrimeHom p hk gtilde.val.det ^ (p - 1) *
        (Atilde.map (zmodPrimePowToPrimeHom p hk)).det ∧
      (IsUnit (gtilde.val * Atilde * gtilde.inv) ↔
        (Atilde.map (zmodPrimePowToPrimeHom p hk)).det ≠ 0) := by
  refine ⟨?_, ?_⟩
  · rw [verschiebungConj_det, zmodPrimePowGLHom_val]
    have hdet : (gtilde.val.map (zmodPrimePowToPrimeHom p hk)).det =
        zmodPrimePowToPrimeHom p hk gtilde.val.det :=
      ((zmodPrimePowToPrimeHom p hk).map_det gtilde.val).symm
    rw [hdet]
  · have hlin : gtilde.val * Atilde * gtilde.inv = linearConj gtilde Atilde := rfl
    rw [hlin, Matrix.isUnit_iff_isUnit_det, linearConj_det gtilde Atilde,
      ← isUnit_map_zmodPrimePowToPrimeHom_det_iff p hk Atilde, isUnit_iff_ne_zero]

end ArtinianModPrimePowLifting

/-! ### Part 4: Concrete $\mathbb{Z}/9\mathbb{Z}$, $\mathbb{Z}/25\mathbb{Z}$ Witnesses and
$\mathbb{Z}/6\mathbb{Z}$ Sharpness -/

section ModPrimePowWitnesses

local instance instFactPrimeThreeMod : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instFactPrimeFiveMod : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Explicit $2 \times 2$ ordinary lift over $\mathbb{Z}/9\mathbb{Z}$ reducing modulo $3$ to
$\mathrm{diag}(1, 2)$. -/
def zmod9OrdLiftMatrix : Matrix (Fin 2) (Fin 2) (ZMod 9) :=
  Matrix.of ![![4, 3], ![6, 5]]

/-- Explicit $2 \times 2$ non-ordinary lift over $\mathbb{Z}/9\mathbb{Z}$ with nilpotent
determinant $6 \in \mathbb{Z}/9\mathbb{Z}$ ($6^2 \equiv 0 \pmod 9$). -/
def zmod9SingLiftMatrix : Matrix (Fin 2) (Fin 2) (ZMod 9) :=
  Matrix.of ![![3, 1], ![0, 2]]

/-- Verification of modulo-$9$ ordinary and singular Hasse lifting witnesses along
$\mathbb{Z}/9\mathbb{Z} \to \mathbb{Z}/3\mathbb{Z}$. -/
theorem zmod9_hasse_lifting_witnesses :
    (zmod9OrdLiftMatrix.map (zmodPrimePowToPrimeHom 3 (k := 2) (by decide))).det = 2 ∧
      IsUnit zmod9OrdLiftMatrix ∧
      IsUnit zmod9OrdLiftMatrix.det ∧
      (zmod9SingLiftMatrix.map (zmodPrimePowToPrimeHom 3 (k := 2) (by decide))).det = 0 ∧
      zmod9SingLiftMatrix.det = 6 ∧
      zmod9SingLiftMatrix.det ≠ 0 ∧
      ¬ IsUnit zmod9SingLiftMatrix := by
  have hord_mod3 :
      (zmod9OrdLiftMatrix.map (zmodPrimePowToPrimeHom 3 (k := 2) (by decide))).det = 2 := by
    rw [Matrix.det_fin_two]
    decide
  have hord_unit : IsUnit zmod9OrdLiftMatrix := by
    rw [← map_zmodPrimePowToPrimeHom_det_ne_zero_iff_isUnit 3 (k := 2) (by decide), hord_mod3]
    decide
  have hsing_mod3 :
      (zmod9SingLiftMatrix.map (zmodPrimePowToPrimeHom 3 (k := 2) (by decide))).det = 0 := by
    rw [Matrix.det_fin_two]
    decide
  refine ⟨hord_mod3, hord_unit, (Matrix.isUnit_iff_isUnit_det _).mp hord_unit, hsing_mod3, ?_,
    ?_, ?_⟩
  · rw [zmod9SingLiftMatrix, Matrix.det_fin_two_of]
    decide
  · rw [zmod9SingLiftMatrix, Matrix.det_fin_two_of]
    decide
  · rw [← map_zmodPrimePowToPrimeHom_det_ne_zero_iff_isUnit 3 (k := 2) (by decide), hsing_mod3]
    exact not_not.mpr rfl

/-- Explicit $2 \times 2$ ordinary lift over $\mathbb{Z}/25\mathbb{Z}$ reducing modulo $5$ to
$\begin{pmatrix} 2 & 1 \\ 0 & 2 \end{pmatrix}$ of determinant
$4 \in (\mathbb{Z}/5\mathbb{Z})^\times$. -/
def zmod25OrdLiftMatrix : Matrix (Fin 2) (Fin 2) (ZMod 25) :=
  Matrix.of ![![7, 6], ![5, 12]]

/-- Verification of modulo-$25$ ordinary Hasse--Witt lifting along
$\mathbb{Z}/25\mathbb{Z} \to \mathbb{Z}/5\mathbb{Z}$. -/
theorem zmod25_hasse_lifting_witnesses :
    (zmod25OrdLiftMatrix.map (zmodPrimePowToPrimeHom 5 (k := 2) (by decide))).det = 4 ∧
      zmod25OrdLiftMatrix.det = 4 ∧
      IsUnit zmod25OrdLiftMatrix ∧
      IsUnit zmod25OrdLiftMatrix.det := by
  have hmod5 :
      (zmod25OrdLiftMatrix.map (zmodPrimePowToPrimeHom 5 (k := 2) (by decide))).det = 4 := by
    rw [Matrix.det_fin_two]
    decide
  have hunit : IsUnit zmod25OrdLiftMatrix := by
    rw [← map_zmodPrimePowToPrimeHom_det_ne_zero_iff_isUnit 5 (k := 2) (by decide), hmod5]
    decide
  refine ⟨hmod5, ?_, hunit, (Matrix.isUnit_iff_isUnit_det _).mp hunit⟩
  rw [zmod25OrdLiftMatrix, Matrix.det_fin_two_of]
  decide

/-- Surjective ring homomorphism $\pi_{6, 3} \colon \mathbb{Z}/6\mathbb{Z} \to+*
\mathbb{Z}/3\mathbb{Z}$ whose kernel $\{0, 3\}$ is **not** nilpotent. -/
def zmod6ToZMod3Hom : ZMod 6 →+* ZMod 3 :=
  ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)

/-- $1 \times 1$ counterexample matrix $(2) \in M_1(\mathbb{Z}/6\mathbb{Z})$ whose mod-$3$ image is
invertible despite $(2)$ being a zero-divisor in $M_1(\mathbb{Z}/6\mathbb{Z})$. -/
def zmod6CounterexampleMatrix : Matrix (Fin 1) (Fin 1) (ZMod 6) :=
  Matrix.of ![![2]]

/-- **Sharpness Theorem (Necessity of Nilpotent Kernel in Artinian Unit Lifting)**:
the reduction $\pi_{6, 3} \colon \mathbb{Z}/6\mathbb{Z} \to \mathbb{Z}/3\mathbb{Z}$ is surjective,
its kernel contains the non-nilpotent idempotent $3 \in \mathbb{Z}/6\mathbb{Z}$ ($3^m = 3 \ne 0$
for all $m \ge 1$), and `zmod6CounterexampleMatrix` has unit mod-$3$ determinant $2 \in
(\mathbb{Z}/3\mathbb{Z})^\times$ while failing to be invertible over $\mathbb{Z}/6\mathbb{Z}$. -/
theorem zmod6_lifting_sharpness_counterexample :
    Function.Surjective zmod6ToZMod3Hom ∧
      zmod6ToZMod3Hom 3 = 0 ∧
      ¬ IsNilpotent (3 : ZMod 6) ∧
      IsUnit (zmod6CounterexampleMatrix.map zmod6ToZMod3Hom).det ∧
      ¬ IsUnit zmod6CounterexampleMatrix.det ∧
      ¬ IsUnit zmod6CounterexampleMatrix := by
  have h3pow : ∀ n : ℕ, 1 ≤ n → (3 : ZMod 6) ^ n = 3 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Nat.succ_add, pow_succ', ih (Nat.le_add_left 1 m)]
      decide
  refine ⟨ZMod.castHom_surjective (by decide : 3 ∣ 6), by decide, ?_, ?_, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [pow_zero] at hn
      exact absurd hn (by decide)
    · rw [h3pow n hpos] at hn
      exact absurd hn (by decide)
  · have hdet3 : (zmod6CounterexampleMatrix.map zmod6ToZMod3Hom).det = 2 := by
      rw [Matrix.det_fin_one]
      decide
    rw [hdet3]
    exact ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
  · have hdet6 : zmod6CounterexampleMatrix.det = 2 := by
      rw [zmod6CounterexampleMatrix, Matrix.det_fin_one]
      rfl
    rw [hdet6]
    rintro ⟨u, hu⟩
    have hmul : (u.val * 3 : ZMod 6) = 0 := by
      rw [hu]
      decide
    have h3 : (3 : ZMod 6) = 0 := by
      calc (3 : ZMod 6) = (u.inv * u.val) * 3 := by rw [u.inv_val, one_mul]
        _ = u.inv * (u.val * 3) := by ring
        _ = 0 := by rw [hmul, mul_zero]
    exact absurd h3 (by decide)
  · rw [Matrix.isUnit_iff_isUnit_det]
    have hdet6 : zmod6CounterexampleMatrix.det = 2 := by
      rw [zmod6CounterexampleMatrix, Matrix.det_fin_one]
      rfl
    rw [hdet6]
    rintro ⟨u, hu⟩
    have hmul : (u.val * 3 : ZMod 6) = 0 := by
      rw [hu]
      decide
    have h3 : (3 : ZMod 6) = 0 := by
      calc (3 : ZMod 6) = (u.inv * u.val) * 3 := by rw [u.inv_val, one_mul]
        _ = u.inv * (u.val * 3) := by ring
        _ = 0 := by rw [hmul, mul_zero]
    exact absurd h3 (by decide)

end ModPrimePowWitnesses

/-! ### Part 5: Parabolic Strata Hasse Invariants and Legendre Unitary $(1, 1)$ Instantiations -/

section ParabolicStrataAndLegendre

/-- Upper-left partial Hasse invariant $h_{\mathrm{par}}(M) := \det(M_{1, 1})$ on block matrices
$M \in M_{m_1 \oplus m_2}(R)$ modeling Goldring--Koskivirta's strata Hasse section along a
lower-row-vanishing partial-rank stratum. -/
def strataUpperHasseInv {m₁ m₂ R : Type*} [Fintype m₁] [DecidableEq m₁] [CommRing R]
    (M : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R) : R :=
  M.toBlocks₁₁.det

@[scoped simp] theorem strataUpperHasseInv_fromBlocks {m₁ m₂ R : Type*}
    [Fintype m₁] [DecidableEq m₁] [CommRing R]
    (A₁ : Matrix m₁ m₁ R) (B : Matrix m₁ m₂ R) (C : Matrix m₂ m₁ R) (D : Matrix m₂ m₂ R) :
    strataUpperHasseInv (Matrix.fromBlocks A₁ B C D) = A₁.det := rfl

/-- **Parabolic Unipotent-Radical Invariance of Strata Hasse Invariants**
(Goldring--Koskivirta 2019, *Invent. Math.* 217): along the partial-rank locus
$\bigl(\begin{smallmatrix} A_1 & B \\ 0 & 0 \end{smallmatrix}\bigr)$, parabolic Verschiebung gauge
`fromBlocksUpperGL g₁ N g₂` scales `strataUpperHasseInv` purely by $(\det g_1)^{p - 1}$,
independent of the unipotent block $N$ and extension block $B$. -/
theorem strataUpperHasseInv_fromBlocksUpperGL (p : ℕ) [Fact p.Prime] {m₁ m₂ R : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [CommRing R] [CharP R p]
    (g₁ : Matrix.GeneralLinearGroup m₁ R) (N : Matrix m₁ m₂ R)
    (g₂ : Matrix.GeneralLinearGroup m₂ R) (A₁ : Matrix m₁ m₁ R) (B : Matrix m₁ m₂ R) :
    strataUpperHasseInv (verschiebungConj p (fromBlocksUpperGL g₁ N g₂)
      (Matrix.fromBlocks A₁ B (0 : Matrix m₂ m₁ R) (0 : Matrix m₂ m₂ R))) =
      g₁.val.det ^ (p - 1) * A₁.det := by
  rw [strataUpperHasseInv, verschiebungConj_fromBlocksUpperGL_toBlocks₁₁, verschiebungConj_det]

/-- Strict nonvanishing of `strataUpperHasseInv` inside the non-ordinary locus: when $s \ge 1$,
$\bigl(\begin{smallmatrix} I_r & B \\ 0 & 0 \end{smallmatrix}\bigr)$ has vanishing total Hasse
determinant $0$, yet `strataUpperHasseInv = 1` and transforms by $(\det g_1)^{p - 1}$ across the
entire parabolic orbit. -/
theorem strataUpperHasseInv_nonordinary_open_stratum (p : ℕ) [Fact p.Prime] (r s : ℕ)
    {R : Type*} [CommRing R] [CharP R p]
    (g₁ : Matrix.GeneralLinearGroup (Fin r) R) (N : Matrix (Fin r) (Fin (s + 1)) R)
    (g₂ : Matrix.GeneralLinearGroup (Fin (s + 1)) R) (B : Matrix (Fin r) (Fin (s + 1)) R) :
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) R) B 0
        (0 : Matrix (Fin (s + 1)) (Fin (s + 1)) R)).det = 0 ∧
      strataUpperHasseInv (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) R) B 0
        (0 : Matrix (Fin (s + 1)) (Fin (s + 1)) R)) = 1 ∧
      IsUnit (strataUpperHasseInv (verschiebungConj p (fromBlocksUpperGL g₁ N g₂)
        (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) R) B 0
          (0 : Matrix (Fin (s + 1)) (Fin (s + 1)) R)))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_zero, mul_zero]
  · rw [strataUpperHasseInv_fromBlocks, Matrix.det_one]
  · rw [strataUpperHasseInv_fromBlocksUpperGL, Matrix.det_one, mul_one]
    exact IsUnit.pow (p - 1) ((Matrix.isUnit_iff_isUnit_det g₁.val).mp g₁.isUnit)

/-- Signature-$(1, 1)$ Legendre unitary partial and total Hasse evaluation:
$h_+(\mathbf{A}_p(\lambda_1)) = H_p(\lambda_1)$, $h_-(\mathbf{A}_p(\lambda_2)) = H_p(\lambda_2)$,
and $h_{\mathrm{tot}}(\mathbf{A}_p(\lambda_1), \mathbf{A}_p(\lambda_2)) =
H_p(\lambda_1) H_p(\lambda_2)$. -/
theorem unitaryTotalHasseInv_legendre (p : ℕ) {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (lam₁ lam₂ : R) :
    plusHasseInv (legendreHasseMatrix p lam₁) =
        Polynomial.aeval lam₁ (legendreHassePoly p) ∧
      minusHasseInv (legendreHasseMatrix p lam₂) =
        Polynomial.aeval lam₂ (legendreHassePoly p) ∧
      unitaryTotalHasseInv (legendreHasseMatrix p lam₁) (legendreHasseMatrix p lam₂) =
        Polynomial.aeval lam₁ (legendreHassePoly p) *
          Polynomial.aeval lam₂ (legendreHassePoly p) := by
  rw [unitaryTotalHasseInv_eq_mul, plusHasseInv_def, minusHasseInv_def,
    legendreHasseMatrix_det, legendreHasseMatrix_det]
  exact ⟨rfl, rfl, rfl⟩

/-- Inert unitary norm-exponent $(p + 1)$ specialization on `legendreHasseMatrix p lam`:
pairing $\mathbf{A}_p(\lambda)$ with its Frobenius-conjugate transpose yields
$H_p(\lambda)^{p + 1}$. -/
theorem unitaryTotalHasseInv_legendre_inert (p : ℕ) [Fact p.Prime] {R : Type*}
    [CommRing R] [CharP R p] [Algebra (ZMod p) R] (lam : R) :
    unitaryTotalHasseInv (legendreHasseMatrix p lam)
        (frobMatrix p (legendreHasseMatrix p lam)ᵀ) =
      (Polynomial.aeval lam (legendreHassePoly p)) ^ (p + 1) := by
  rw [unitaryTotalHasseInv_frob_transpose, plusHasseInv_def, legendreHasseMatrix_det]

local instance instFactPrimeFiveStrata : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instCharPFq25Strata : CharP Fq25Carrier 5 := by
  refine ⟨fun n ↦ ?_⟩
  have hcast : (n : Fq25Carrier) = QuadraticAlgebra.C (n : ZMod 5) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Nat.cast_succ, ih, Nat.cast_succ]
      ext
      · rfl
      · exact add_zero 0
  rw [hcast, QuadraticAlgebra.C_eq_zero_iff]
  exact CharP.cast_eq_zero_iff (ZMod 5) 5 n

/-- Concrete characteristic-$5$ inert unitary Hasse witnesses ($p + 1 = 6$):
over $\mathbb{Z}/5\mathbb{Z}$ at $\lambda = 2$, the inert unitary Hasse invariant equals
$3^6 \equiv 4 \in (\mathbb{Z}/5\mathbb{Z})^\times$, while over $\mathbb{F}_{25}$ at the
supersingular parameter `fq25SupersingularPlus` it vanishes. -/
theorem legendreFive_inert_unitary_hasse :
    unitaryTotalHasseInv (legendreHasseMatrix 5 (2 : ZMod 5))
        (frobMatrix 5 (legendreHasseMatrix 5 (2 : ZMod 5))ᵀ) = 4 ∧
      IsUnit (unitaryTotalHasseInv (legendreHasseMatrix 5 (2 : ZMod 5))
        (frobMatrix 5 (legendreHasseMatrix 5 (2 : ZMod 5))ᵀ)) ∧
      unitaryTotalHasseInv (legendreHasseMatrix 5 fq25SupersingularPlus)
        (frobMatrix 5 (legendreHasseMatrix 5 fq25SupersingularPlus)ᵀ) = 0 := by
  have h2 : Polynomial.aeval (2 : ZMod 5) (legendreHassePoly 5) = 3 :=
    legendreHassePoly_five_ordinary_witnesses.2.1
  have hval2 : unitaryTotalHasseInv (legendreHasseMatrix 5 (2 : ZMod 5))
      (frobMatrix 5 (legendreHasseMatrix 5 (2 : ZMod 5))ᵀ) = 4 := by
    rw [unitaryTotalHasseInv_legendre_inert, h2]
    decide
  refine ⟨hval2, ?_, ?_⟩
  · rw [hval2]
    exact ⟨⟨4, 4, by decide, by decide⟩, rfl⟩
  · rw [unitaryTotalHasseInv_legendre_inert,
      fq25_supersingular_roots_legendreHassePoly_five.1, zero_pow (by decide)]

/-- Viewing `strataUpperHasseInv` as a function of the upper-left $m_1 \times m_1$ Levi block,
it defines a genuine Katz weight-$(p - 1)$ Verschiebung form on $M_{m_1}(R)$. -/
theorem isVerschiebungWeightForm_strataUpper_levi (p : ℕ) [Fact p.Prime]
    {m₁ m₂ R : Type*} [Fintype m₁] [DecidableEq m₁] [CommRing R] [CharP R p]
    (B : Matrix m₁ m₂ R) :
    IsVerschiebungWeightForm p (p - 1) (fun A₁ : Matrix m₁ m₁ R ↦
      strataUpperHasseInv (Matrix.fromBlocks A₁ B (0 : Matrix m₂ m₁ R) (0 : Matrix m₂ m₂ R))) := by
  intro g₁ A₁
  dsimp only
  rw [strataUpperHasseInv_fromBlocks, strataUpperHasseInv_fromBlocks]
  exact verschiebungConj_det p g₁ A₁

/-- Under contragredient Frobenius pairing $A_- = (A_+^T)^{(p^f)}$, the total unitary Hasse
invariant $A_+ \mapsto h_{\mathrm{tot}}(A_+, (A_+^T)^{(p^f)})$ defines a Katz determinant-weight
$((p^f + 1)(p - 1))$ Verschiebung form on $M_r(R)$. -/
theorem isVerschiebungWeightForm_unitaryTotal_iterFrob_transpose (p : ℕ) [Fact p.Prime]
    (r f : ℕ) {R : Type*} [CommRing R] [CharP R p] :
    IsVerschiebungWeightForm p ((p ^ f + 1) * (p - 1))
      (fun Aplus : Matrix (Fin r) (Fin r) R ↦
        unitaryTotalHasseInv Aplus (iterFrobMatrix p f Aplusᵀ)) := by
  intro g Aplus
  dsimp only
  rw [unitaryTotalHasseInv_iterFrob_transpose, unitaryTotalHasseInv_iterFrob_transpose,
    plusHasseInv_def, plusHasseInv_def, verschiebungConj_det, mul_pow, ← pow_mul,
    Nat.mul_comm (p - 1) (p ^ f + 1)]

/-- **Inert Unitary Norm Weight $(p^2 - 1)$**: at $f = 1$ ($A_- = (A_+^T)^{(p)}$), the inert
unitary total Hasse invariant $A_+ \mapsto h_{\mathrm{tot}}(A_+, (A_+^T)^{(p)})$ defines a Katz
determinant-weight-$(p^2 - 1)$ Verschiebung form on $M_r(R)$. -/
theorem isVerschiebungWeightForm_unitaryTotal_inert (p : ℕ) [Fact p.Prime]
    (r : ℕ) {R : Type*} [CommRing R] [CharP R p] :
    IsVerschiebungWeightForm p (p ^ 2 - 1)
      (fun Aplus : Matrix (Fin r) (Fin r) R ↦
        unitaryTotalHasseInv Aplus (frobMatrix p Aplusᵀ)) := by
  have hw := isVerschiebungWeightForm_unitaryTotal_iterFrob_transpose p r 1 (R := R)
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (Fact.out : p.Prime).pos
  have hexp : (p ^ 1 + 1) * (p - 1) = p ^ 2 - 1 := by
    zify [hp, hp2]
    ring
  intro g Aplus
  dsimp only
  have hg := hw g Aplus
  dsimp only at hg
  rwa [iterFrobMatrix_one, iterFrobMatrix_one, hexp] at hg

local instance instFactPrimeSevenStrata : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete characteristic-$7$ signature-$(1, 1)$ split and inert unitary Legendre Hasse
witnesses: at $(\lambda_1, \lambda_2) = (3, 5)$ one has $h_{\mathrm{tot}} = 3 \cdot 4 \equiv 5 \in
(\mathbb{Z}/7\mathbb{Z})^\times$, at $\lambda = 3$ the inert pairing has exponent $7 + 1 = 8$ and
value $3^8 \equiv 2 \in (\mathbb{Z}/7\mathbb{Z})^\times$, while at $(3, 6)$ one partial factor
vanishes so $h_{\mathrm{tot}} = 0$. -/
theorem legendreSeven_unitary_signature_hasse :
    unitaryTotalHasseInv (legendreHasseMatrix 7 (3 : ZMod 7))
        (legendreHasseMatrix 7 (5 : ZMod 7)) = 5 ∧
      IsUnit (unitaryTotalHasseInv (legendreHasseMatrix 7 (3 : ZMod 7))
        (legendreHasseMatrix 7 (5 : ZMod 7))) ∧
      unitaryTotalHasseInv (legendreHasseMatrix 7 (3 : ZMod 7))
        (frobMatrix 7 (legendreHasseMatrix 7 (3 : ZMod 7))ᵀ) = 2 ∧
      plusHasseInv (legendreHasseMatrix 7 (3 : ZMod 7)) ≠ 0 ∧
      minusHasseInv (legendreHasseMatrix 7 (6 : ZMod 7)) = 0 ∧
      unitaryTotalHasseInv (legendreHasseMatrix 7 (3 : ZMod 7))
        (legendreHasseMatrix 7 (6 : ZMod 7)) = 0 := by
  have h3 : Polynomial.aeval (3 : ZMod 7) (legendreHassePoly 7) = 3 :=
    legendreHassePoly_seven_ordinary_witnesses.1
  have h5 : Polynomial.aeval (5 : ZMod 7) (legendreHassePoly 7) = 4 :=
    legendreHassePoly_seven_ordinary_witnesses.2.1
  have h6 : Polynomial.aeval (6 : ZMod 7) (legendreHassePoly 7) = 0 :=
    legendreHassePoly_seven_supersingular_witnesses.1
  have htot35 : unitaryTotalHasseInv (legendreHasseMatrix 7 (3 : ZMod 7))
      (legendreHasseMatrix 7 (5 : ZMod 7)) = 5 := by
    rw [(unitaryTotalHasseInv_legendre 7 (3 : ZMod 7) 5).2.2, h3, h5]
    decide
  refine ⟨htot35, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htot35]
    exact ⟨⟨5, 3, by decide, by decide⟩, rfl⟩
  · rw [unitaryTotalHasseInv_legendre_inert, h3]
    decide
  · rw [(unitaryTotalHasseInv_legendre 7 (3 : ZMod 7) 6).1, h3]
    decide
  · rw [(unitaryTotalHasseInv_legendre 7 (3 : ZMod 7) 6).2.1, h6]
  · rw [(unitaryTotalHasseInv_legendre 7 (3 : ZMod 7) 6).2.2, h6, mul_zero]

end ParabolicStrataAndLegendre

end NumberTheory.UnitaryShimura.VerschiebungRankLocus
