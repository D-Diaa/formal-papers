module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Harish-Chandra Formal-Degree Products and Square-Integrable Schur Orthogonality

This module develops Harish-Chandra's positive-root formal-degree product formula and the
$L^2(G)$ Schur orthogonality, convolution reproducibility, and Plancherel projection norm
identities for square-integrable unitary representations, following Harish-Chandra (1966),
*Discrete series for semisimple Lie groups II*, Acta Math. 116, 1–111 (Theorem 13 and Corollary 1
to Lemma 83), and M. Atiyah and W. Schmid (1977), *A geometric construction of the discrete series
for semisimple Lie groups*, Invent. Math. 42, 1–62 (Theorem 9.3).
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.FormalDegreeProduct

open MeasureTheory
open scoped BigOperators

section AbstractRootFormalDegree

variable (ι : Type*) [Fintype ι] (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unsigned positive-root pairing product $\prod_{i \in \iota} |\langle \mu, \alpha_i \rangle|$. -/
noncomputable def rootAbsProd (α : ι → E) (μ : E) : ℝ := ∏ i : ι, |inner ℝ μ (α i)|
/-- Abstract Harish-Chandra formal-degree ratio normalized by `cG` and Weyl vector `ρ`. -/
noncomputable def rootFormalDegree (cG : ℝ) (α : ι → E) (ρ μ : E) : ℝ :=
  cG * (rootAbsProd ι E α μ / rootAbsProd ι E α ρ)
/-- Regularity predicate asserting nonzero real inner product against every root `α i`. -/
def IsRegularRootWeight (α : ι → E) (μ : E) : Prop := ∀ i : ι, inner ℝ μ (α i) ≠ 0
/-- Contragredient invariance of `rootAbsProd` under $\mu \mapsto -\mu$. -/
@[scoped simp] lemma rootAbsProd_neg (α : ι → E) (μ : E) :
    rootAbsProd ι E α (-μ) = rootAbsProd ι E α μ := by simp [rootAbsProd, inner_neg_left]
/-- Strict positivity characterization `0 < rootAbsProd ι E α μ ↔ IsRegularRootWeight ι E α μ`. -/
theorem rootAbsProd_pos_iff (α : ι → E) (μ : E) :
    0 < rootAbsProd ι E α μ ↔ IsRegularRootWeight ι E α μ := by
  refine ⟨fun hpos i hzero => ?_, fun hreg => Finset.prod_pos fun i _ => abs_pos.mpr (hreg i)⟩
  have hz : rootAbsProd ι E α μ = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (abs_eq_zero.mpr hzero)
  linarith
/-- Strict positivity of `rootFormalDegree` under explicit positivity and regularity guards. -/
theorem rootFormalDegree_pos {cG : ℝ} {α : ι → E} {ρ μ : E}
    (hc : 0 < cG) (hρ : IsRegularRootWeight ι E α ρ) (hμ : IsRegularRootWeight ι E α μ) :
    0 < rootFormalDegree ι E cG α ρ μ :=
  mul_pos hc (div_pos ((rootAbsProd_pos_iff ι E α μ).mpr hμ) ((rootAbsProd_pos_iff ι E α ρ).mpr hρ))
/-- Specialization `rootFormalDegree ι E cG α ρ ρ = cG` at a regular Weyl vector `ρ`. -/
theorem rootFormalDegree_self (cG : ℝ) {α : ι → E} {ρ : E} (hρ : IsRegularRootWeight ι E α ρ) :
    rootFormalDegree ι E cG α ρ ρ = cG := by
  simp [rootFormalDegree, div_self (ne_of_gt ((rootAbsProd_pos_iff ι E α ρ).mpr hρ))]
/-- Contragredient invariance of `rootFormalDegree` under $\mu \mapsto -\mu$ for regular `ρ`. -/
theorem rootFormalDegree_neg (cG : ℝ) {α : ι → E} {ρ : E} (hρ : IsRegularRootWeight ι E α ρ)
    (μ : E) : rootFormalDegree ι E cG α ρ (-μ) = rootFormalDegree ι E cG α ρ μ := by
  have hρ_ne : rootAbsProd ι E α ρ ≠ 0 := ne_of_gt ((rootAbsProd_pos_iff ι E α ρ).mpr hρ)
  unfold rootFormalDegree
  congr 1
  rw [div_eq_div_iff hρ_ne hρ_ne, rootAbsProd_neg]
/-- Positive homogeneous scaling of degree $|\iota|$ for $t > 0$ and regular `ρ`. -/
theorem rootFormalDegree_smul_pos (cG : ℝ) {t : ℝ} (ht : 0 < t) {α : ι → E} {ρ : E}
    (hρ : IsRegularRootWeight ι E α ρ) (μ : E) :
    rootFormalDegree ι E cG α ρ (t • μ) = t ^ Fintype.card ι * rootFormalDegree ι E cG α ρ μ := by
  have hρ_ne : rootAbsProd ι E α ρ ≠ 0 := ne_of_gt ((rootAbsProd_pos_iff ι E α ρ).mpr hρ)
  have hprod : rootAbsProd ι E α (t • μ) = t ^ Fintype.card ι * rootAbsProd ι E α μ := by
    simp only [rootAbsProd, inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_pos ht,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  unfold rootFormalDegree
  field_simp [hρ_ne]
  rw [hprod]
  ring
/-- Weyl-isometry invariance of `rootFormalDegree` under signed positive-root permutations. -/
theorem rootFormalDegree_isometry_perm (cG : ℝ) {α : ι → E} {ρ : E}
    (hρ : IsRegularRootWeight ι E α ρ) (μ : E) (w : E ≃ₗᵢ[ℝ] E)
    (σ : Equiv.Perm ι) (ε : ι → ℝ) (hε : ∀ i : ι, |ε i| = 1)
    (hw : ∀ i : ι, w.symm (α i) = ε i • α (σ i)) :
    rootFormalDegree ι E cG α ρ (w μ) = rootFormalDegree ι E cG α ρ μ := by
  have hρ_ne : rootAbsProd ι E α ρ ≠ 0 := ne_of_gt ((rootAbsProd_pos_iff ι E α ρ).mpr hρ)
  have hprod : rootAbsProd ι E α (w μ) = rootAbsProd ι E α μ := by
    unfold rootAbsProd
    have hterm : ∀ i : ι, |inner ℝ (w μ) (α i)| = |inner ℝ μ (α (σ i))| := fun i => by
      have hmap := w.inner_map_map μ (w.symm (α i))
      rw [w.apply_symm_apply] at hmap
      rw [hmap, hw i, inner_smul_right, abs_mul, hε i, one_mul]
    simp_rw [hterm]
    exact Equiv.prod_comp σ fun i => |inner ℝ μ (α i)|
  unfold rootFormalDegree
  congr 1
  rw [div_eq_div_iff hρ_ne hρ_ne, hprod]
/-- Exact vanishing of `rootFormalDegree` when `μ` lies on a singular root wall and `ρ` is regular.
-/
theorem rootFormalDegree_eq_zero_of_wall (cG : ℝ) {α : ι → E} {ρ : E}
    (hρ : IsRegularRootWeight ι E α ρ) {μ : E} (hwall : ∃ i : ι, inner ℝ μ (α i) = 0) :
    rootFormalDegree ι E cG α ρ μ = 0 := by
  have hρ_ne : rootAbsProd ι E α ρ ≠ 0 := ne_of_gt ((rootAbsProd_pos_iff ι E α ρ).mpr hρ)
  rcases hwall with ⟨i, hi⟩
  have hz : rootAbsProd ι E α μ = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (abs_eq_zero.mpr hi)
  unfold rootFormalDegree
  field_simp [hρ_ne]
  rw [hz]
  ring

end AbstractRootFormalDegree

section UpqRootCombinatorics

/-- Signature and Haar-normalization parameters $(p, q, c_G)$ of $U(p, q)$. -/
structure IndefiniteSignature where
  /-- Positive-definite Hermitian rank `p`. -/
  posRank : ℕ
  /-- Negative-definite Hermitian rank `q`. -/
  negRank : ℕ
  /-- Haar-measure normalization constant $c_G \in \mathbb{R}$. -/
  haarConst : ℝ
/-- Extensionality for `IndefiniteSignature`. -/
@[scoped ext] theorem IndefiniteSignature.ext {S₁ S₂ : IndefiniteSignature}
    (hp : S₁.posRank = S₂.posRank) (hq : S₁.negRank = S₂.negRank)
    (hc : S₁.haarConst = S₂.haarConst) : S₁ = S₂ := by
  rcases S₁ with ⟨_, _, _⟩
  rcases S₂ with ⟨_, _, _⟩
  congr
/-- Canonical rank-3 signature $(2, 1)$ for $U(2, 1)$ with unit Haar constant. -/
noncomputable def u21Signature : IndefiniteSignature := ⟨2, 1, 1⟩
/-- Canonical rank-5 signature $(3, 2)$ for $U(3, 2)$ with Haar constant $1/4$. -/
noncomputable def u32Signature : IndefiniteSignature := ⟨3, 2, 1 / 4⟩
/-- Canonical rank-7 signature $(4, 3)$ for $U(4, 3)$ with Haar constant $1/8$. -/
noncomputable def u43Signature : IndefiniteSignature := ⟨4, 3, 1 / 8⟩
/-- Total Cartan rank $n = p + q$ of $U(p, q)$. -/
def IndefiniteSignature.totalRank (S : IndefiniteSignature) : ℕ := S.posRank + S.negRank
/-- Simp evaluation of `IndefiniteSignature.totalRank`. -/
@[scoped simp] lemma IndefiniteSignature.totalRank_mk (p q : ℕ) (c : ℝ) :
    (IndefiniteSignature.mk p q c).totalRank = p + q := rfl
/-- Number $|\Phi^+| = \binom{p+q}{2}$ of positive roots of $U(p, q)$. -/
def IndefiniteSignature.posRootCard (S : IndefiniteSignature) : ℕ := S.totalRank.choose 2
/-- Discrete-series $L$-packet cardinality $\binom{p+q}{p}$ of $U(p, q)$. -/
def IndefiniteSignature.packetCard (S : IndefiniteSignature) : ℕ := S.totalRank.choose S.posRank
/-- Admissibility predicate requiring $p + q \ge 2$ and $c_G > 0$. -/
def IsAdmissibleSignature (S : IndefiniteSignature) : Prop :=
  2 ≤ S.totalRank ∧ 0 < S.haarConst
/-- Closed rank-3 admissibility of `u21Signature`. -/
theorem isAdmissibleSignature_u21 : IsAdmissibleSignature u21Signature :=
  ⟨by decide, by norm_num [u21Signature]⟩
/-- Closed rank-5 admissibility, root count $\binom{5}{2} = 10$, and packet size $\binom{5}{3} = 10$
of `u32Signature`. -/
theorem isAdmissibleSignature_u32 :
    IsAdmissibleSignature u32Signature ∧
      u32Signature.posRootCard = 10 ∧ u32Signature.packetCard = 10 :=
  ⟨⟨by decide, by norm_num [u32Signature]⟩, by decide, by decide⟩
/-- Closed rank-7 admissibility, root count $\binom{7}{2} = 21$, and packet size $\binom{7}{4} = 35$
of `u43Signature`. -/
theorem isAdmissibleSignature_u43 :
    IsAdmissibleSignature u43Signature ∧
      u43Signature.posRootCard = 21 ∧ u43Signature.packetCard = 35 :=
  ⟨⟨by decide, by norm_num [u43Signature]⟩, by decide, by decide⟩
/-- Positive-root set $\Phi^+ = \{(j, k) \in \mathrm{Fin}\,n \times \mathrm{Fin}\,n : j < k\}$. -/
def posRoots (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
/-- Membership characterization for `posRoots`. -/
@[scoped simp] lemma mem_posRoots {n : ℕ} {p : Fin n × Fin n} : p ∈ posRoots n ↔ p.1 < p.2 := by
  simp [posRoots]
/-- Cardinality $|\Phi^+| = \binom{n}{2}$ of `posRoots n`. -/
theorem card_posRoots (n : ℕ) : (posRoots n).card = n.choose 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev : (posRoots n).card = ∑ a : Fin n, ∑ b : Fin n, if a < b then 1 else 0 := by
      rw [posRoots, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    rw [posRoots, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type,
      Fin.sum_univ_castSucc]
    simp only [not_lt_of_ge (Fin.le_last _), ↓reduceIte, Finset.sum_const_zero, add_zero]
    simp_rw [Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last]
    simp only [↓reduceIte]
    rw [Finset.sum_add_distrib, ← hprev, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
/-- Nonemptiness of `posRoots n` for $n \ge 2$. -/
theorem posRoots_nonempty {n : ℕ} (hn : 2 ≤ n) : (posRoots n).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [posRoots]⟩
/-- Doubled Weyl vector $2\rho_G(j) = (n + 1) - 2(j + 1) \in \mathbb{Z}$ on `Fin n`. -/
def twoRhoInt (n : ℕ) (j : Fin n) : ℤ := (n : ℤ) + 1 - 2 * ((j : ℕ) + 1 : ℤ)
/-- Algebraic simplification $2\rho_G(j) = n - 1 - 2j$. -/
@[scoped simp] lemma twoRhoInt_apply (n : ℕ) (j : Fin n) :
    twoRhoInt n j = (n : ℤ) - 1 - 2 * (j : ℤ) := by
  unfold twoRhoInt
  ring
/-- Strict decreasing property of `twoRhoInt n`. -/
theorem twoRhoInt_strictAnti (n : ℕ) : StrictAnti (twoRhoInt n) := fun j k hjk => by
  simp only [twoRhoInt_apply]
  have hlt : (j : ℤ) < (k : ℤ) := Nat.cast_lt.mpr hjk
  linarith
/-- Difference identity $\langle 2\rho_G, e_j - e_k \rangle = 2(k - j)$ in $\mathbb{Z}$. -/
theorem twoRhoInt_sub_eq (n : ℕ) (j k : Fin n) :
    twoRhoInt n j - twoRhoInt n k = 2 * ((k : ℤ) - (j : ℤ)) := by
  simp only [twoRhoInt_apply]
  ring
/-- Positivity $\langle 2\rho_G, e_j - e_k \rangle > 0$ for $j < k$. -/
theorem twoRhoInt_sub_pos {n : ℕ} {j k : Fin n} (hjk : j < k) :
    0 < twoRhoInt n j - twoRhoInt n k := by
  rw [twoRhoInt_sub_eq]
  have hlt : (j : ℤ) < (k : ℤ) := Nat.cast_lt.mpr hjk
  linarith
/-- Real Weyl half-sum $\rho_G(j) = \frac{1}{2}(2\rho_G(j)) \in \mathbb{R}$. -/
noncomputable def rhoVec (n : ℕ) (j : Fin n) : ℝ := (twoRhoInt n j : ℝ) / 2
/-- Difference identity $\langle \rho_G, e_j - e_k \rangle = k - j$ in $\mathbb{R}$. -/
theorem rhoVec_sub_eq (n : ℕ) (j k : Fin n) : rhoVec n j - rhoVec n k = (k : ℝ) - (j : ℝ) := by
  unfold rhoVec
  have hint : (twoRhoInt n j : ℝ) - (twoRhoInt n k : ℝ) = 2 * ((k : ℝ) - (j : ℝ)) := by
    exact_mod_cast twoRhoInt_sub_eq n j k
  linarith
/-- Superfactorial $\prod_{m=1}^{n-1} m!$ indexed over `Finset.Ico 1 n`. -/
def superfactorial (n : ℕ) : ℕ := ∏ m ∈ Finset.Ico 1 n, m.factorial
/-- Evaluation `superfactorial 0 = 1`. -/
@[scoped simp] lemma superfactorial_zero : superfactorial 0 = 1 := rfl
/-- Evaluation `superfactorial 1 = 1`. -/
@[scoped simp] lemma superfactorial_one : superfactorial 1 = 1 := rfl
/-- Recurrence `superfactorial (n + 1) = superfactorial n * n!` for $n \ge 1$. -/
theorem superfactorial_succ {n : ℕ} (hn : 1 ≤ n) :
    superfactorial (n + 1) = superfactorial n * n.factorial := by
  have hico : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [superfactorial, superfactorial, hico, Finset.prod_insert (by simp), mul_comm]
/-- Positivity `0 < superfactorial n` for every $n \in \mathbb{N}$. -/
theorem superfactorial_pos (n : ℕ) : 0 < superfactorial n :=
  Finset.prod_pos fun m _ => Nat.factorial_pos m

private lemma prod_fin_sub_eq_factorial (n : ℕ) :
    (∏ j : Fin n, ((n : ℤ) - (j : ℤ))) = (n.factorial : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hsub : ∀ i : Fin n, ((n : ℤ) + 1 - ((i : ℤ) + 1)) = (n : ℤ) - (i : ℤ) := fun _ => by ring
    simp only [hsub, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
/-- Vandermonde positive-root product $\prod_{(j, k) \in \Phi^+} (k - j) = \prod_{m=1}^{n-1} m!$. -/
theorem vandermonde_posRoots_int (n : ℕ) :
    (∏ α ∈ posRoots n, ((α.2 : ℤ) - (α.1 : ℤ))) = (superfactorial n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev : (∏ α ∈ posRoots n, ((α.2 : ℤ) - (α.1 : ℤ))) =
        ∏ a : Fin n, ∏ b : Fin n, if a < b then ((b : ℤ) - (a : ℤ)) else 1 := by
      rw [posRoots, Finset.prod_filter, Fintype.prod_prod_type]
    rw [posRoots, Finset.prod_filter, Fintype.prod_prod_type, Fin.prod_univ_castSucc]
    simp only [not_lt_of_ge (Fin.le_last _), ↓reduceIte, Finset.prod_const_one, mul_one]
    simp_rw [Fin.prod_univ_castSucc, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last]
    simp only [↓reduceIte, Fin.val_castSucc, Fin.val_last]
    rw [Finset.prod_mul_distrib, ← hprev, ih, prod_fin_sub_eq_factorial]
    cases n with
    | zero => simp [superfactorial]
    | succ m => rw [superfactorial_succ (Nat.succ_le_succ (Nat.zero_le m)), Nat.cast_mul]
/-- Doubled Weyl denominator $\prod_{\alpha \in \Phi^+} \langle 2\rho_G, \alpha \rangle$. -/
theorem twoRhoInt_posRoots_prod (n : ℕ) :
    (∏ α ∈ posRoots n, (twoRhoInt n α.1 - twoRhoInt n α.2)) =
      2 ^ n.choose 2 * (superfactorial n : ℤ) := by
  simp_rw [twoRhoInt_sub_eq]
  rw [Finset.prod_mul_distrib, Finset.prod_const, card_posRoots, vandermonde_posRoots_int]

end UpqRootCombinatorics

section UpqFormalDegreeAndWeylPacket

/-- Harish-Chandra parameter $\lambda \in \mathbb{R}^n$ paired with Haar scale $c_G$. -/
structure HarishChandraParam (n : ℕ) where
  /-- Cartan coordinate vector $\lambda \in \mathbb{R}^n$. -/
  weight : Fin n → ℝ
  /-- Haar-measure normalization constant $c_G \in \mathbb{R}$. -/
  haarConst : ℝ
/-- Extensionality for `HarishChandraParam`. -/
@[scoped ext] theorem HarishChandraParam.ext {n : ℕ} {P₁ P₂ : HarishChandraParam n}
    (hw : P₁.weight = P₂.weight) (hc : P₁.haarConst = P₂.haarConst) : P₁ = P₂ := by
  cases P₁
  cases P₂
  congr
/-- Canonical regular integral parameter $\lambda = (4, 1, -2)$ for $U(2, 1)$ with $c_G = 1$. -/
noncomputable def u21RegularParam : HarishChandraParam 3 := ⟨![4, 1, -2], 1⟩
/-- Second regular integral parameter $\mu = (3, 0, -1)$ for $U(2, 1)$ with $c_G = 3 / 2$. -/
noncomputable def u21SecondParam : HarishChandraParam 3 := ⟨![3, 0, -1], 3 / 2⟩
/-- Canonical regular half-integral parameter $(7/2, 3/2, -1/2, -5/2)$ for $U(2, 2)$, $c_G = 1/2$.
-/
noncomputable def u22RegularParam : HarishChandraParam 4 := ⟨![7 / 2, 3 / 2, -1 / 2, -5 / 2], 1 / 2⟩
/-- Second regular half-integral parameter $(9/2, 5/2, 1/2, -1/2)$ for $U(2, 2)$, $c_G = 3/4$. -/
noncomputable def u22SecondParam : HarishChandraParam 4 := ⟨![9 / 2, 5 / 2, 1 / 2, -1 / 2], 3 / 4⟩
/-- Coordinate root pairing $\langle \lambda, e_j - e_k \rangle = \lambda_j - \lambda_k$. -/
def rootPair {n : ℕ} (lam : Fin n → ℝ) (α : Fin n × Fin n) : ℝ := lam α.1 - lam α.2
/-- Simp unfolding of `rootPair`. -/
@[scoped simp] lemma rootPair_apply {n : ℕ} (lam : Fin n → ℝ) (α : Fin n × Fin n) :
    rootPair lam α = lam α.1 - lam α.2 := rfl
/-- Unsigned positive-root product $\prod_{\alpha \in \Phi^+} |\langle \lambda, \alpha \rangle|$. -/
noncomputable def absRootProd {n : ℕ} (lam : Fin n → ℝ) : ℝ := ∏ α ∈ posRoots n, |rootPair lam α|
/-- Signed positive-root product $\prod_{\alpha \in \Phi^+} \langle \lambda, \alpha \rangle$. -/
noncomputable def signedRootProd {n : ℕ} (lam : Fin n → ℝ) : ℝ := ∏ α ∈ posRoots n, rootPair lam α
/-- Signed Weyl denominator evaluation `signedRootProd (rhoVec n) = superfactorial n`. -/
theorem signedRootProd_rhoVec (n : ℕ) : signedRootProd (rhoVec n) = (superfactorial n : ℝ) := by
  unfold signedRootProd
  have hsub : ∀ α ∈ posRoots n, rootPair (rhoVec n) α = ((α.2 : ℤ) - (α.1 : ℤ) : ℝ) :=
    fun α _ => by simpa [rootPair] using rhoVec_sub_eq n α.1 α.2
  rw [Finset.prod_congr rfl hsub]
  exact_mod_cast vandermonde_posRoots_int n
/-- Unsigned Weyl denominator evaluation `absRootProd (rhoVec n) = superfactorial n`. -/
theorem absRootProd_rhoVec (n : ℕ) : absRootProd (rhoVec n) = (superfactorial n : ℝ) := by
  unfold absRootProd
  have hpos : ∀ α ∈ posRoots n, |rootPair (rhoVec n) α| = rootPair (rhoVec n) α := fun α hα => by
    have hlt : (α.1 : ℝ) < (α.2 : ℝ) := Nat.cast_lt.mpr (mem_posRoots.mp hα)
    have hgt : 0 < rootPair (rhoVec n) α := by
      rw [rootPair_apply, rhoVec_sub_eq]
      linarith
    exact abs_of_pos hgt
  rw [Finset.prod_congr rfl hpos]
  exact signedRootProd_rhoVec n
/-- Strict positivity `0 < absRootProd (rhoVec n)` for every rank `n`. -/
theorem absRootProd_rhoVec_pos (n : ℕ) : 0 < absRootProd (rhoVec n) := by
  rw [absRootProd_rhoVec]
  exact Nat.cast_pos.mpr (superfactorial_pos n)
/-- Harish-Chandra formal-degree product $d(\pi_\lambda)$ on $U(p, q)$ of rank $n = p + q$. -/
noncomputable def upqFormalDegree (n : ℕ) (cG : ℝ) (lam : Fin n → ℝ) : ℝ :=
  cG * (absRootProd lam / absRootProd (rhoVec n))
/-- Formal degree of a bundled `HarishChandraParam`. -/
noncomputable def HarishChandraParam.formalDegree {n : ℕ} (P : HarishChandraParam n) : ℝ :=
  upqFormalDegree n P.haarConst P.weight
/-- Simp evaluation of `HarishChandraParam.formalDegree`. -/
@[scoped simp] lemma HarishChandraParam.formalDegree_mk {n : ℕ} (lam : Fin n → ℝ) (cG : ℝ) :
    (HarishChandraParam.mk lam cG).formalDegree = upqFormalDegree n cG lam := rfl
/-- Euclidean positive-root vector $e_j - e_k$ in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def posRootEuclidean {n : ℕ} (α : {p : Fin n × Fin n // p ∈ posRoots n}) :
    EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single α.1.1 (1 : ℝ) - EuclideanSpace.single α.1.2 (1 : ℝ)
/-- Identification of `upqFormalDegree` with the abstract Euclidean `rootFormalDegree`. -/
theorem upqFormalDegree_eq_rootFormalDegree (n : ℕ) (cG : ℝ) (lam : Fin n → ℝ) :
    upqFormalDegree n cG lam =
      rootFormalDegree {p : Fin n × Fin n // p ∈ posRoots n} (EuclideanSpace ℝ (Fin n))
        cG posRootEuclidean (WithLp.toLp 2 (rhoVec n)) (WithLp.toLp 2 lam) := by
  have hpair : ∀ (v : Fin n → ℝ) (α : {p : Fin n × Fin n // p ∈ posRoots n}),
      inner ℝ (WithLp.toLp 2 v) (posRootEuclidean α) = rootPair v α.1 := fun v α => by
    simp [posRootEuclidean, inner_sub_right, EuclideanSpace.inner_single_right, rootPair]
  have hprod : ∀ v : Fin n → ℝ,
      rootAbsProd {p : Fin n × Fin n // p ∈ posRoots n} (EuclideanSpace ℝ (Fin n))
        posRootEuclidean (WithLp.toLp 2 v) = absRootProd v := fun v => by
    unfold rootAbsProd absRootProd
    simp_rw [hpair v]
    exact Finset.prod_coe_sort (posRoots n) fun α => |rootPair v α|
  simp [upqFormalDegree, rootFormalDegree, hprod]
/-- Coordinate regularity predicate asserting $\lambda_j - \lambda_k \neq 0$ on $\Phi^+$. -/
def IsRegularWeight {n : ℕ} (lam : Fin n → ℝ) : Prop := ∀ α ∈ posRoots n, rootPair lam α ≠ 0
/-- Singular root-wall predicate asserting $\lambda_j - \lambda_k = 0$ on some positive root. -/
def IsSingularWeight {n : ℕ} (lam : Fin n → ℝ) : Prop := ∃ α ∈ posRoots n, rootPair lam α = 0
/-- Strict Weyl dominance $\lambda_j > \lambda_k$ for all $j < k$. -/
def IsStrictlyDominant {n : ℕ} (lam : Fin n → ℝ) : Prop := ∀ i j : Fin n, i < j → lam j < lam i
/-- Regularity on $\Phi^+$ is equivalent to injectivity of `lam`. -/
theorem isRegularWeight_iff_injective {n : ℕ} (lam : Fin n → ℝ) :
    IsRegularWeight lam ↔ Function.Injective lam := by
  refine ⟨fun hreg i j hij => ?_, fun hinj α hα hzero => ?_⟩
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (hreg (i, j) (mem_posRoots.mpr hlt) (sub_eq_zero.mpr hij))
    · rfl
    · exact False.elim (hreg (j, i) (mem_posRoots.mpr hgt) (sub_eq_zero.mpr hij.symm))
  · exact (ne_of_lt (mem_posRoots.mp hα)) (hinj (sub_eq_zero.mp hzero))
/-- Every strictly dominant weight is regular on all positive roots. -/
theorem IsStrictlyDominant.isRegularWeight {n : ℕ} {lam : Fin n → ℝ}
    (hdom : IsStrictlyDominant lam) : IsRegularWeight lam :=
  fun α hα => sub_ne_zero.mpr (ne_of_gt (hdom α.1 α.2 (mem_posRoots.mp hα)))
/-- Strict dominance of $\rho_G$ in every rank `n`. -/
theorem isStrictlyDominant_rhoVec (n : ℕ) : IsStrictlyDominant (rhoVec n) := fun i j hij => by
  have hdiff := rhoVec_sub_eq n i j
  have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  linarith
/-- Regularity of $\rho_G$ on $\Phi^+$ in every rank `n`. -/
theorem isRegularWeight_rhoVec (n : ℕ) : IsRegularWeight (rhoVec n) :=
  (isStrictlyDominant_rhoVec n).isRegularWeight
/-- Closed rank-3 Euclidean regularity of `rhoVec 3` against `posRootEuclidean`. -/
theorem isRegularRootWeight_rhoVec3 :
    IsRegularRootWeight {p : Fin 3 × Fin 3 // p ∈ posRoots 3} (EuclideanSpace ℝ (Fin 3))
      posRootEuclidean (WithLp.toLp 2 (rhoVec 3)) := fun α => by
  have hp : inner ℝ (WithLp.toLp 2 (rhoVec 3)) (posRootEuclidean α) = rootPair (rhoVec 3) α.1 := by
    simp [posRootEuclidean, inner_sub_right, EuclideanSpace.inner_single_right, rootPair]
  rw [hp]
  exact isRegularWeight_rhoVec 3 α.1 α.2
/-- Strict positivity $d(\pi_\lambda) > 0$ for $c_G > 0$ and regular `lam`. -/
theorem upqFormalDegree_pos {n : ℕ} {cG : ℝ} {lam : Fin n → ℝ}
    (hc : 0 < cG) (hreg : IsRegularWeight lam) : 0 < upqFormalDegree n cG lam :=
  mul_pos hc (div_pos (Finset.prod_pos fun α hα => abs_pos.mpr (hreg α hα))
    (absRootProd_rhoVec_pos n))
/-- Normalization $d(\pi_{\rho_G}) = c_G$ at $\lambda = \rho_G$. -/
theorem upqFormalDegree_rhoVec (n : ℕ) (cG : ℝ) : upqFormalDegree n cG (rhoVec n) = cG := by
  simp [upqFormalDegree, div_self (ne_of_gt (absRootProd_rhoVec_pos n))]
/-- Exact vanishing $d_{\mathrm{raw}}(\lambda) = 0$ on any singular root wall. -/
theorem upqFormalDegree_eq_zero_of_singular {n : ℕ} (cG : ℝ) {lam : Fin n → ℝ}
    (hsing : IsSingularWeight lam) : upqFormalDegree n cG lam = 0 := by
  rcases hsing with ⟨α, hα, hzero⟩
  have hprod : absRootProd lam = 0 := Finset.prod_eq_zero hα (abs_eq_zero.mpr hzero)
  simp [upqFormalDegree, hprod]
/-- Left action $(w \cdot \lambda)_i = \lambda(w^{-1}(i))$ of the complex Weyl group $S_n$. -/
def weylAct {n : ℕ} (w : Equiv.Perm (Fin n)) (lam : Fin n → ℝ) : Fin n → ℝ := fun i => lam (w⁻¹ i)
/-- Identity permutation acts trivially on Cartan weights. -/
@[scoped simp] lemma weylAct_one {n : ℕ} (lam : Fin n → ℝ) : weylAct 1 lam = lam := rfl
/-- Group action law `weylAct (w₁ * w₂) lam = weylAct w₁ (weylAct w₂ lam)`. -/
@[scoped simp] lemma weylAct_mul {n : ℕ} (w₁ w₂ : Equiv.Perm (Fin n)) (lam : Fin n → ℝ) :
    weylAct (w₁ * w₂) lam = weylAct w₁ (weylAct w₂ lam) := by
  ext i
  simp [weylAct, mul_inv_rev]
/-- Regularity invariance under the full complex Weyl group $S_n$. -/
theorem isRegularWeight_weylAct_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (lam : Fin n → ℝ) :
    IsRegularWeight (weylAct w lam) ↔ IsRegularWeight lam := by
  rw [isRegularWeight_iff_injective, isRegularWeight_iff_injective]
  refine ⟨fun hinj i j hij => ?_, fun hinj i j hij => w⁻¹.injective (hinj hij)⟩
  have hw : weylAct w lam (w i) = weylAct w lam (w j) := by simpa [weylAct] using hij
  simpa using congrArg (fun x => w⁻¹ x) (hinj hw)

private def orderedPermPair {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    Fin n × Fin n := if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
private lemma orderedPermPair_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) {p : Fin n × Fin n}
    (hp : p ∈ posRoots n) : orderedPermPair σ p ∈ posRoots n := by
  have hne : σ p.1 ≠ σ p.2 := fun heq => (ne_of_lt (mem_posRoots.mp hp)) (σ.injective heq)
  unfold orderedPermPair
  split_ifs with hlt
  · exact mem_posRoots.mpr hlt
  · exact mem_posRoots.mpr (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
private lemma orderedPermPair_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) {p : Fin n × Fin n}
    (hp : p ∈ posRoots n) : orderedPermPair σ⁻¹ (orderedPermPair σ p) = p := by
  have hlt_p : p.1 < p.2 := mem_posRoots.mp hp
  unfold orderedPermPair
  split_ifs with h₁ h₂ h₃
  · exact Prod.ext (by simp) (by simp)
  · exact False.elim (h₂ (by simpa using hlt_p))
  · exact False.elim (lt_asymm hlt_p (by simpa using h₃))
  · exact Prod.ext (by simp) (by simp)
/-- Full complex Weyl invariance `absRootProd (weylAct w lam) = absRootProd lam` under $S_n$. -/
theorem absRootProd_weylAct {n : ℕ} (w : Equiv.Perm (Fin n)) (lam : Fin n → ℝ) :
    absRootProd (weylAct w lam) = absRootProd lam := by
  unfold absRootProd
  refine Finset.prod_bij (fun p _ => orderedPermPair w⁻¹ p)
    (fun p hp => orderedPermPair_mem w⁻¹ hp) ?_ ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    have h := congrArg (orderedPermPair w) heq
    have h₁ : orderedPermPair w (orderedPermPair w⁻¹ p₁) = p₁ := by
      simpa using orderedPermPair_inv w⁻¹ hp₁
    have h₂ : orderedPermPair w (orderedPermPair w⁻¹ p₂) = p₂ := by
      simpa using orderedPermPair_inv w⁻¹ hp₂
    rwa [h₁, h₂] at h
  · intro q hq
    exact ⟨orderedPermPair w q, orderedPermPair_mem w hq, by simpa using orderedPermPair_inv w hq⟩
  · intro p _
    unfold orderedPermPair weylAct rootPair
    split_ifs
    · rfl
    · exact abs_sub_comm (lam (w⁻¹ p.1)) (lam (w⁻¹ p.2))
/-- Harish-Chandra formal-degree invariance $d(\pi_{w\lambda}) = d(\pi_\lambda)$ under $S_n$. -/
theorem upqFormalDegree_weylAct (n : ℕ) (cG : ℝ) (w : Equiv.Perm (Fin n)) (lam : Fin n → ℝ) :
    upqFormalDegree n cG (weylAct w lam) = upqFormalDegree n cG lam := by
  simp [upqFormalDegree, absRootProd_weylAct]
/-- Contragredient invariance $d(\pi_{-\lambda}) = d(\pi_\lambda)$. -/
@[scoped simp] lemma upqFormalDegree_neg (n : ℕ) (cG : ℝ) (lam : Fin n → ℝ) :
    upqFormalDegree n cG (-lam) = upqFormalDegree n cG lam := by
  have hneg : absRootProd (-lam) = absRootProd lam :=
    Finset.prod_congr rfl fun α _ => by
      have hsub : -lam α.1 - -lam α.2 = -(lam α.1 - lam α.2) := by ring
      dsimp [rootPair]
      rw [hsub, abs_neg]
  simp [upqFormalDegree, hneg]
/-- Central shift $\lambda \mapsto \lambda + c\mathbf{1}$ for determinant twists on $U(p, q)$. -/
def centralTwist {n : ℕ} (c : ℝ) (lam : Fin n → ℝ) : Fin n → ℝ := fun i => lam i + c
/-- Central-twist invariance $d(\pi_{\lambda + c\mathbf{1}}) = d(\pi_\lambda)$. -/
@[scoped simp] lemma upqFormalDegree_centralTwist (n : ℕ) (cG c : ℝ) (lam : Fin n → ℝ) :
    upqFormalDegree n cG (centralTwist c lam) = upqFormalDegree n cG lam := by
  have htwist : absRootProd (centralTwist c lam) = absRootProd lam :=
    Finset.prod_congr rfl fun α _ => by
      dsimp [rootPair, centralTwist]
      congr 1
      ring
  simp [upqFormalDegree, htwist]
/-- Homogeneous scaling of degree $|\Phi^+| = \binom{n}{2}$ for $t > 0$. -/
theorem upqFormalDegree_smul_pos (n : ℕ) (cG : ℝ) {t : ℝ} (ht : 0 < t) (lam : Fin n → ℝ) :
    upqFormalDegree n cG (t • lam) = t ^ n.choose 2 * upqFormalDegree n cG lam := by
  have hprod : absRootProd (t • lam) = t ^ n.choose 2 * absRootProd lam := by
    unfold absRootProd rootPair
    have hterm : ∀ α ∈ posRoots n,
        |(t • lam) α.1 - (t • lam) α.2| = t * |lam α.1 - lam α.2| := fun α _ => by
      have hlin : (t • lam) α.1 - (t • lam) α.2 = t * (lam α.1 - lam α.2) := by
        simp [Pi.smul_apply, mul_sub]
      rw [hlin, abs_mul, abs_of_pos ht]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, card_posRoots]
  simp only [upqFormalDegree, hprod]
  ring
/-- Signed Weyl dimension ratio `signedRootProd lam / signedRootProd (rhoVec n)`. -/
noncomputable def weylDimRatio {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  signedRootProd lam / signedRootProd (rhoVec n)
/-- Compact Weyl dimension specialization for strictly dominant `lam` and $c_G > 0$. -/
theorem upqFormalDegree_div_rho_eq_weylDim {n : ℕ} {cG : ℝ} {lam : Fin n → ℝ}
    (hc : 0 < cG) (hdom : IsStrictlyDominant lam) :
    upqFormalDegree n cG lam / upqFormalDegree n cG (rhoVec n) = weylDimRatio lam := by
  have habs : absRootProd lam = signedRootProd lam :=
    Finset.prod_congr rfl fun α hα => abs_of_pos (sub_pos.mpr (hdom α.1 α.2 (mem_posRoots.mp hα)))
  rw [upqFormalDegree_rhoVec, upqFormalDegree, mul_div_cancel_left₀ _ (ne_of_gt hc), habs,
    absRootProd_rhoVec, weylDimRatio, signedRootProd_rhoVec]
/-- Compact Weyl subgroup $W(K, T) \simeq S_p \times S_q \le S_{p+q}$ preserving $\{i : i < p\}$. -/
def compactWeylSubgroup (p q : ℕ) : Subgroup (Equiv.Perm (Fin (p + q))) where
  carrier := {w | ∀ i : Fin (p + q), (w i).1 < p ↔ i.1 < p}
  one_mem' _ := Iff.rfl
  mul_mem' {_ b} ha hb i := (ha (b i)).trans (hb i)
  inv_mem' {a} ha i := by
    have hinv := ha (a⁻¹ i)
    simp at hinv
    exact hinv.symm
/-- Simp characterization of membership in `compactWeylSubgroup p q`. -/
@[scoped simp] lemma mem_compactWeylSubgroup {p q : ℕ} {w : Equiv.Perm (Fin (p + q))} :
    w ∈ compactWeylSubgroup p q ↔ ∀ i : Fin (p + q), (w i).1 < p ↔ i.1 < p := Iff.rfl
/-- Decidable membership predicate for `compactWeylSubgroup p q`. -/
scoped instance instDecidableMemCompactWeylSubgroup (p q : ℕ) :
    DecidablePred (· ∈ compactWeylSubgroup p q) :=
  fun w => decidable_of_iff (∀ i : Fin (p + q), (w i).1 < p ↔ i.1 < p) mem_compactWeylSubgroup.symm

private noncomputable def leftBlockEquiv (p q : ℕ) : Fin p ≃ {i : Fin (p + q) // i.1 < p} :=
  Equiv.ofBijective (fun a => ⟨Fin.castAdd q a, a.2⟩)
    ⟨fun _ _ h => Fin.ext (congrArg (fun x => x.1.1) h),
     fun x => ⟨⟨x.1.1, x.2⟩, Subtype.ext (Fin.ext rfl)⟩⟩
private noncomputable def rightBlockEquiv (p q : ℕ) : Fin q ≃ {i : Fin (p + q) // ¬ i.1 < p} :=
  Equiv.ofBijective (fun b => ⟨Fin.natAdd p b, by simp⟩)
    ⟨fun _ _ h => Fin.natAdd_injective q p (congrArg Subtype.val h), fun x => by
      obtain ⟨s, hs⟩ := finSumFinEquiv.surjective x.1
      cases s with
      | inl a =>
        rw [finSumFinEquiv_apply_left] at hs
        exact False.elim (x.2 (hs ▸ a.2))
      | inr b =>
        rw [finSumFinEquiv_apply_right] at hs
        exact ⟨b, Subtype.ext hs⟩⟩
private noncomputable def compactWeylEquivSubtypeProd (p q : ℕ) :
    Equiv.Perm {i : Fin (p + q) // i.1 < p} ×
      Equiv.Perm {i : Fin (p + q) // ¬ i.1 < p} ≃ compactWeylSubgroup p q where
  toFun fg := ⟨Equiv.Perm.subtypeCongr fg.1 fg.2, mem_compactWeylSubgroup.mpr fun i => by
    by_cases hi : i.1 < p
    · rw [Equiv.Perm.subtypeCongr.left_apply fg.1 fg.2 hi]
      exact ⟨fun _ => hi, fun _ => (fg.1 ⟨i, hi⟩).2⟩
    · rw [Equiv.Perm.subtypeCongr.right_apply fg.1 fg.2 hi]
      exact ⟨fun h => False.elim ((fg.2 ⟨i, hi⟩).2 h), fun h => False.elim (hi h)⟩⟩
  invFun w :=
    let hw := mem_compactWeylSubgroup.mp w.2
    let hwi := mem_compactWeylSubgroup.mp (Subgroup.inv_mem _ w.2)
    (⟨fun x => ⟨w.1 x.1, (hw x.1).mpr x.2⟩, fun x => ⟨w.1⁻¹ x.1, (hwi x.1).mpr x.2⟩,
        fun _ => Subtype.ext (by simp), fun _ => Subtype.ext (by simp)⟩,
     ⟨fun x => ⟨w.1 x.1, fun h => x.2 ((hw x.1).mp h)⟩,
        fun x => ⟨w.1⁻¹ x.1, fun h => x.2 ((hwi x.1).mp h)⟩,
        fun _ => Subtype.ext (by simp), fun _ => Subtype.ext (by simp)⟩)
  left_inv fg := by
    ext x
    · simp
    · simp
  right_inv w := Subtype.ext (Equiv.Perm.ext fun i => by
    dsimp
    by_cases hi : i.1 < p
    · simp [Equiv.Perm.subtypeCongr.left_apply, hi]
    · simp [Equiv.Perm.subtypeCongr.right_apply, hi])
/-- Cardinality $|W(K, T)| = p!\,q!$ of the compact Weyl subgroup. -/
theorem card_compactWeylSubgroup (p q : ℕ) :
    Fintype.card (compactWeylSubgroup p q) = p.factorial * q.factorial := by
  rw [← Fintype.card_congr (compactWeylEquivSubtypeProd p q), Fintype.card_prod,
    ← Fintype.card_congr (Equiv.permCongr (leftBlockEquiv p q)),
    ← Fintype.card_congr (Equiv.permCongr (rightBlockEquiv p q)),
    Fintype.card_perm, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]
/-- Exact coset cardinality $|W(G_{\mathbb{C}}, T_{\mathbb{C}}) / W(K, T)| = \binom{p+q}{p}$. -/
theorem card_blattnerCosets (p q : ℕ) :
    Fintype.card (Equiv.Perm (Fin (p + q)) ⧸ compactWeylSubgroup p q) = (p + q).choose p := by
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (compactWeylSubgroup p q)
  simp only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
    card_compactWeylSubgroup] at hlag
  have hchoose := Nat.add_choose_mul_factorial_mul_factorial q p
  rw [add_comm q p] at hchoose
  refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos p) (Nat.factorial_pos q)) ?_
  calc
    Fintype.card (Equiv.Perm (Fin (p + q)) ⧸ compactWeylSubgroup p q) *
        (p.factorial * q.factorial) = (p + q).factorial := hlag.symm
    _ = (p + q).choose p * q.factorial * p.factorial := hchoose.symm
    _ = (p + q).choose p * (p.factorial * q.factorial) := by ring
/-- Formal degree descended to $W(G_{\mathbb{C}}, T_{\mathbb{C}}) / W(K, T)$. -/
noncomputable def chamberFormalDegree (p q : ℕ) (cG : ℝ) (lam : Fin (p + q) → ℝ)
    (c : Equiv.Perm (Fin (p + q)) ⧸ compactWeylSubgroup p q) : ℝ :=
  Quotient.liftOn' c (fun w => upqFormalDegree (p + q) cG (weylAct w lam)) fun _ _ _ => by
    rw [upqFormalDegree_weylAct, upqFormalDegree_weylAct]
/-- Simp evaluation of `chamberFormalDegree` on a Weyl coset representative. -/
@[scoped simp] lemma chamberFormalDegree_mk (p q : ℕ) (cG : ℝ) (lam : Fin (p + q) → ℝ)
    (w : Equiv.Perm (Fin (p + q))) :
    chamberFormalDegree p q cG lam (QuotientGroup.mk w) = upqFormalDegree (p + q) cG lam :=
  upqFormalDegree_weylAct (p + q) cG w lam
/-- Constancy of `chamberFormalDegree` across every Blattner chamber coset in an $L$-packet. -/
theorem chamberFormalDegree_const (p q : ℕ) (cG : ℝ) (lam : Fin (p + q) → ℝ)
    (c : Equiv.Perm (Fin (p + q)) ⧸ compactWeylSubgroup p q) :
    chamberFormalDegree p q cG lam c = upqFormalDegree (p + q) cG lam :=
  Quotient.inductionOn' c fun w => chamberFormalDegree_mk p q cG lam w
/-- Positivity of `chamberFormalDegree` across every Blattner chamber of a regular $L$-packet. -/
theorem chamberFormalDegree_pos {p q : ℕ} {cG : ℝ} {lam : Fin (p + q) → ℝ}
    (hc : 0 < cG) (hreg : IsRegularWeight lam)
    (c : Equiv.Perm (Fin (p + q)) ⧸ compactWeylSubgroup p q) :
    0 < chamberFormalDegree p q cG lam c := by
  rw [chamberFormalDegree_const]
  exact upqFormalDegree_pos hc hreg
/-- Exact $L$-packet formal-degree sum across $W(G_{\mathbb{C}}, T_{\mathbb{C}})/W(K, T)$. -/
theorem lpacket_formalDegree_sum (p q : ℕ) (cG : ℝ) (lam : Fin (p + q) → ℝ) :
    (∑ c : Equiv.Perm (Fin (p + q)) ⧸ compactWeylSubgroup p q,
      chamberFormalDegree p q cG lam c) =
      ((p + q).choose p : ℝ) * upqFormalDegree (p + q) cG lam := by
  simp_rw [chamberFormalDegree_const]
  rw [Finset.sum_const, Finset.card_univ, card_blattnerCosets, nsmul_eq_mul]
/-- $K$-dominant regular Blattner chamber predicate for $U(p, q)$. -/
def IsBlattnerDominant (p q : ℕ) (lam : Fin (p + q) → ℝ) : Prop :=
  (∀ i j : Fin (p + q), i < j → j.1 < p → lam j < lam i) ∧
    (∀ i j : Fin (p + q), p ≤ i.1 → i < j → lam j < lam i) ∧
    IsRegularWeight lam

end UpqFormalDegreeAndWeylPacket

section SchurOrthogonalityAndPlancherel

private lemma complex_ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rfl
private lemma bochner_finset_sum {G : Type*} [MeasurableSpace G] (μ : Measure G)
    {α : Type*} (s : Finset α) (F : α → G → ℂ) (hF : ∀ a ∈ s, Integrable (F a) μ) :
    Integrable (fun x => ∑ a ∈ s, F a x) μ ∧
      (∫ x, ∑ a ∈ s, F a x ∂μ) = ∑ a ∈ s, ∫ x, F a x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hFs : ∀ b ∈ s, Integrable (F b) μ := fun b hb => hF b (Finset.mem_insert_of_mem hb)
    have hFa : Integrable (F a) μ := hF a (Finset.mem_insert_self a s)
    obtain ⟨hsum_int, hsum_eq⟩ := ih hFs
    simp_rw [Finset.sum_insert ha]
    exact ⟨hFa.add hsum_int, by rw [integral_add hFa hsum_int, hsum_eq]⟩
private lemma polar_combo_integrable {G : Type*} [MeasurableSpace G] (μ : Measure G)
    (f₁ f₂ f₃ f₄ : G → ℂ) (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    Integrable (fun g => (f₁ g - f₂ g + Complex.I * (f₃ g - f₄ g)) / 4) μ ∧
      (∫ g, (f₁ g - f₂ g + Complex.I * (f₃ g - f₄ g)) / 4 ∂μ) =
        (∫ g, f₁ g ∂μ - ∫ g, f₂ g ∂μ + Complex.I * (∫ g, f₃ g ∂μ - ∫ g, f₄ g ∂μ)) / 4 := by
  have h12 : Integrable (fun g => f₁ g - f₂ g) μ := h₁.sub h₂
  have hI34 : Integrable (fun g => Complex.I * (f₃ g - f₄ g)) μ := (h₃.sub h₄).const_mul Complex.I
  exact ⟨(h12.add hI34).div_const 4, by
    rw [integral_div, integral_add h12 hI34, integral_sub h₁ h₂, integral_const_mul,
      integral_sub h₃ h₄]⟩

section SchurSingleRep

variable (G : Type*) [Group G] (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Matrix coefficient $c_{u, v}(g) = \langle \pi(g) u, v \rangle_{\mathbb{C}}$ on `V`. -/
noncomputable def matrixCoeff (π : G →* (V ≃ₗᵢ[ℂ] V)) (u v : V) (g : G) : ℂ :=
  inner ℂ (π g u) v
/-- Identity evaluation `matrixCoeff G V π u v 1 = inner ℂ u v`. -/
@[scoped simp] lemma matrixCoeff_one (π : G →* (V ≃ₗᵢ[ℂ] V)) (u v : V) :
    matrixCoeff G V π u v 1 = inner ℂ u v := by simp [matrixCoeff]

private lemma inner_rep_inv_right (π : G →* (V ≃ₗᵢ[ℂ] V)) (g : G) (u v : V) :
    inner ℂ (π g u) v = inner ℂ u (π g⁻¹ v) := by
  have hiso := ((π g⁻¹).inner_map_map (π g u) v).symm
  have hcan : π g⁻¹ (π g u) = u := by
    change ((π g⁻¹ * π g) u) = u
    rw [← map_mul, inv_mul_cancel, map_one, LinearIsometryEquiv.coe_one, id_eq]
  rwa [hcan] at hiso
/-- Unitary inversion law $c_{u, v}(g^{-1}) = \overline{c_{v, u}(g)}$. -/
theorem matrixCoeff_inv (π : G →* (V ≃ₗᵢ[ℂ] V)) (u v : V) (g : G) :
    matrixCoeff G V π u v g⁻¹ = star (matrixCoeff G V π v u g) := by
  rw [matrixCoeff, inner_rep_inv_right G V π g⁻¹, inv_inv, ← inner_conj_symm, matrixCoeff,
    Complex.star_def]
/-- Shift-inversion identity $c_{u, v}(x g^{-1}) = \overline{c_{\pi(x^{-1}) v, u}(g)}$. -/
theorem matrixCoeff_mul_inv (π : G →* (V ≃ₗᵢ[ℂ] V)) (u v : V) (x g : G) :
    matrixCoeff G V π u v (x * g⁻¹) = star (matrixCoeff G V π (π x⁻¹ v) u g) := by
  rw [matrixCoeff, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
    inner_rep_inv_right G V π x]
  exact matrixCoeff_inv G V π u (π x⁻¹ v) g
/-- Cauchy-Schwarz bound `‖matrixCoeff G V π u v g‖ ≤ ‖u‖ * ‖v‖`. -/
theorem norm_matrixCoeff_le (π : G →* (V ≃ₗᵢ[ℂ] V)) (u v : V) (g : G) :
    ‖matrixCoeff G V π u v g‖ ≤ ‖u‖ * ‖v‖ :=
  (norm_inner_le_norm (π g u) v).trans_eq (by rw [(π g).norm_map])

private lemma matrixCoeff_polar_u (π : G →* (V ≃ₗᵢ[ℂ] V)) (u₁ u₂ v : V) (g : G) :
    matrixCoeff G V π u₁ v g * star (matrixCoeff G V π u₂ v g) =
      (((‖matrixCoeff G V π (u₁ + u₂) v g‖ ^ 2 : ℝ) : ℂ) -
        ((‖matrixCoeff G V π (u₁ - u₂) v g‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * (((‖matrixCoeff G V π (u₁ - Complex.I • u₂) v g‖ ^ 2 : ℝ) : ℂ) -
          ((‖matrixCoeff G V π (u₁ + Complex.I • u₂) v g‖ ^ 2 : ℝ) : ℂ))) / 4 := by
  simp only [complex_ofReal_norm_sq, matrixCoeff, map_add, map_sub, map_smul,
    inner_add_left, inner_sub_left, inner_smul_left, star_add, star_sub, star_mul,
    Complex.star_def, Complex.conj_I]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im]
    ring
  · simp [Complex.mul_re, Complex.mul_im]
    ring
private lemma matrixCoeff_polar_v (π : G →* (V ≃ₗᵢ[ℂ] V)) (u₁ u₂ v₁ v₂ : V) (g : G) :
    matrixCoeff G V π u₁ v₁ g * star (matrixCoeff G V π u₂ v₂ g) =
      (matrixCoeff G V π u₁ (v₁ + v₂) g * star (matrixCoeff G V π u₂ (v₁ + v₂) g) -
        matrixCoeff G V π u₁ (v₁ - v₂) g * star (matrixCoeff G V π u₂ (v₁ - v₂) g) +
        Complex.I * (matrixCoeff G V π u₁ (v₁ + Complex.I • v₂) g *
            star (matrixCoeff G V π u₂ (v₁ + Complex.I • v₂) g) -
          matrixCoeff G V π u₁ (v₁ - Complex.I • v₂) g *
            star (matrixCoeff G V π u₂ (v₁ - Complex.I • v₂) g))) / 4 := by
  simp only [matrixCoeff, inner_add_right, inner_sub_right, inner_smul_right,
    star_add, star_sub, star_mul, Complex.star_def, Complex.conj_I]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im]
    ring
  · simp [Complex.mul_re, Complex.mul_im]
    ring
private lemma inner_polar_complex (x y : V) :
    (((‖x + y‖ ^ 2 : ℝ) : ℂ) - ((‖x - y‖ ^ 2 : ℝ) : ℂ) +
      Complex.I * (((‖x - Complex.I • y‖ ^ 2 : ℝ) : ℂ) - ((‖x + Complex.I • y‖ ^ 2 : ℝ) : ℂ))) /
      4 = inner ℂ x y := by
  have hpol := @inner_eq_sum_norm_sq_div_four ℂ V _ _ _ x y
  simp only [RCLike.I_to_complex, RCLike.ofReal_eq_complex_ofReal] at hpol
  push_cast
  rw [hpol]
  ring
private lemma norm_add_I_smul (x y : V) : ‖x + Complex.I • y‖ = ‖y - Complex.I • x‖ := by
  have heq : x + Complex.I • y = Complex.I • (y - Complex.I • x) := by
    rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
  rw [heq, norm_smul, Complex.norm_I, one_mul]

variable [MeasurableSpace G] (μ : Measure G)

/-- Square-integrability of a unitary representation $(\pi, V)$ with formal degree $d > 0$. -/
def IsSquareIntegrableRep (π : G →* (V ≃ₗᵢ[ℂ] V)) (d : ℝ) : Prop :=
  0 < d ∧ (∀ u v : V, Integrable (fun g => ‖matrixCoeff G V π u v g‖ ^ 2) μ) ∧
    ∀ u v : V, ∫ g, ‖matrixCoeff G V π u v g‖ ^ 2 ∂μ = d⁻¹ * (‖u‖ ^ 2 * ‖v‖ ^ 2)
/-- Uniqueness of the formal degree $d(\pi)$ on any nontrivial inner-product space `V`. -/
theorem isSquareIntegrableRep_unique [Nontrivial V] {π : G →* (V ≃ₗᵢ[ℂ] V)} {d₁ d₂ : ℝ}
    (h₁ : IsSquareIntegrableRep G V μ π d₁) (h₂ : IsSquareIntegrableRep G V μ π d₂) :
    d₁ = d₂ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hpos : 0 < ‖u‖ ^ 2 * ‖u‖ ^ 2 := by positivity
  exact inv_injective (mul_right_cancel₀ (ne_of_gt hpos) ((h₁.2.2 u u).symm.trans (h₂.2.2 u u)))

/-- Four-vector sesquilinear matrix-coefficient integrability via double complex polarization. -/
theorem integrable_matrixCoeff_mul_star {π : G →* (V ≃ₗᵢ[ℂ] V)} {d : ℝ}
    (hπ : IsSquareIntegrableRep G V μ π d) (u₁ v₁ u₂ v₂ : V) :
    Integrable (fun g => matrixCoeff G V π u₁ v₁ g * star (matrixCoeff G V π u₂ v₂ g)) μ := by
  have hu : ∀ w : V,
      Integrable (fun g => matrixCoeff G V π u₁ w g * star (matrixCoeff G V π u₂ w g)) μ :=
    fun w => by
      rw [funext (matrixCoeff_polar_u G V π u₁ u₂ w)]
      exact (polar_combo_integrable μ _ _ _ _ (hπ.2.1 (u₁ + u₂) w).ofReal
        (hπ.2.1 (u₁ - u₂) w).ofReal (hπ.2.1 (u₁ - Complex.I • u₂) w).ofReal
        (hπ.2.1 (u₁ + Complex.I • u₂) w).ofReal).1
  rw [funext (matrixCoeff_polar_v G V π u₁ u₂ v₁ v₂)]
  exact (polar_combo_integrable μ _ _ _ _ (hu (v₁ + v₂)) (hu (v₁ - v₂))
    (hu (v₁ + Complex.I • v₂)) (hu (v₁ - Complex.I • v₂))).1
/-- Polarized four-vector $L^2(G, \mu)$ Schur orthogonality identity over `ℂ`. -/
theorem schur_orthogonality_polarized {π : G →* (V ≃ₗᵢ[ℂ] V)} {d : ℝ}
    (hπ : IsSquareIntegrableRep G V μ π d) (u₁ v₁ u₂ v₂ : V) :
    (∫ g, matrixCoeff G V π u₁ v₁ g * star (matrixCoeff G V π u₂ v₂ g) ∂μ) =
      (d : ℂ)⁻¹ * inner ℂ u₁ u₂ * star (inner ℂ v₁ v₂) := by
  have hstep_u : ∀ w : V,
      (∫ g, matrixCoeff G V π u₁ w g * star (matrixCoeff G V π u₂ w g) ∂μ) =
        (d : ℂ)⁻¹ * inner ℂ u₁ u₂ * ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w => by
    have hp := (polar_combo_integrable μ
      (fun g => ((‖matrixCoeff G V π (u₁ + u₂) w g‖ ^ 2 : ℝ) : ℂ))
      (fun g => ((‖matrixCoeff G V π (u₁ - u₂) w g‖ ^ 2 : ℝ) : ℂ))
      (fun g => ((‖matrixCoeff G V π (u₁ - Complex.I • u₂) w g‖ ^ 2 : ℝ) : ℂ))
      (fun g => ((‖matrixCoeff G V π (u₁ + Complex.I • u₂) w g‖ ^ 2 : ℝ) : ℂ))
      (hπ.2.1 (u₁ + u₂) w).ofReal (hπ.2.1 (u₁ - u₂) w).ofReal
      (hπ.2.1 (u₁ - Complex.I • u₂) w).ofReal (hπ.2.1 (u₁ + Complex.I • u₂) w).ofReal).2
    simp_rw [matrixCoeff_polar_u G V π u₁ u₂ w]
    rw [hp]
    simp only [integral_complex_ofReal, hπ.2.2]
    rw [← inner_polar_complex V u₁ u₂]
    push_cast
    ring
  have hpv := (polar_combo_integrable μ _ _ _ _
    (integrable_matrixCoeff_mul_star G V μ hπ u₁ (v₁ + v₂) u₂ (v₁ + v₂))
    (integrable_matrixCoeff_mul_star G V μ hπ u₁ (v₁ - v₂) u₂ (v₁ - v₂))
    (integrable_matrixCoeff_mul_star G V μ hπ u₁ (v₁ + Complex.I • v₂) u₂ (v₁ + Complex.I • v₂))
    (integrable_matrixCoeff_mul_star G V μ hπ u₁ (v₁ - Complex.I • v₂) u₂ (v₁ - Complex.I • v₂))).2
  simp_rw [matrixCoeff_polar_v G V π u₁ u₂ v₁ v₂]
  rw [hpv, hstep_u (v₁ + v₂), hstep_u (v₁ - v₂), hstep_u (v₁ + Complex.I • v₂),
    hstep_u (v₁ - Complex.I • v₂), add_comm v₁ v₂, norm_sub_rev v₁ v₂,
    norm_add_I_smul V v₁ v₂, ← norm_add_I_smul V v₂ v₁, Complex.star_def, inner_conj_symm v₂ v₁,
    ← inner_polar_complex V v₂ v₁]
  push_cast
  ring
/-- Orthogonality in $L^2(G, \mu)$ of matrix coefficients when $\langle u_1, u_2 \rangle = 0$. -/
theorem schur_orthogonality_orthogonal_left {π : G →* (V ≃ₗᵢ[ℂ] V)} {d : ℝ}
    (hπ : IsSquareIntegrableRep G V μ π d) {u₁ u₂ : V} (horth : inner ℂ u₁ u₂ = 0) (v₁ v₂ : V) :
    (∫ g, matrixCoeff G V π u₁ v₁ g * star (matrixCoeff G V π u₂ v₂ g) ∂μ) = 0 := by
  rw [schur_orthogonality_polarized G V μ hπ u₁ v₁ u₂ v₂, horth, mul_zero, zero_mul]
/-- Group convolution $(f_1 * f_2)(x) = \int_G f_1(x g^{-1}) f_2(g)\,d\mu(g)$. -/
noncomputable def groupConv (f₁ f₂ : G → ℂ) (x : G) : ℂ := ∫ g, f₁ (x * g⁻¹) * f₂ g ∂μ
/-- Reproducibility convolution $(c_{u_1, v_1} * c_{u_2, v_2})(x) = d^{-1}\langle u_1, v_2 \rangle
c_{u_2, v_1}(x)$. -/
theorem matrixCoeff_reproducibility_conv {π : G →* (V ≃ₗᵢ[ℂ] V)} {d : ℝ}
    (hπ : IsSquareIntegrableRep G V μ π d) (u₁ v₁ u₂ v₂ : V) (x : G) :
    groupConv G μ (matrixCoeff G V π u₁ v₁) (matrixCoeff G V π u₂ v₂) x =
      (d : ℂ)⁻¹ * inner ℂ u₁ v₂ * matrixCoeff G V π u₂ v₁ x := by
  unfold groupConv
  have hshift : ∀ g : G,
      matrixCoeff G V π u₁ v₁ (x * g⁻¹) * matrixCoeff G V π u₂ v₂ g =
        matrixCoeff G V π u₂ v₂ g * star (matrixCoeff G V π (π x⁻¹ v₁) u₁ g) := fun g => by
    rw [matrixCoeff_mul_inv, mul_comm]
  simp_rw [hshift]
  rw [schur_orthogonality_polarized G V μ hπ u₂ v₂ (π x⁻¹ v₁) u₁,
    ← inner_rep_inv_right G V π x u₂ v₁, Complex.star_def, inner_conj_symm u₁ v₂, matrixCoeff]
  ring
/-- Idempotence $(e_u * e_u)(x) = e_u(x)$ for $e_u = d(\pi)\,c_{u, u}$ when $\|u\| = 1$. -/
theorem diagonal_matrixCoeff_idempotent {π : G →* (V ≃ₗᵢ[ℂ] V)} {d : ℝ}
    (hπ : IsSquareIntegrableRep G V μ π d) {u : V} (hu : ‖u‖ = 1) (x : G) :
    groupConv G μ (fun g => (d : ℂ) * matrixCoeff G V π u u g)
        (fun g => (d : ℂ) * matrixCoeff G V π u u g) x =
      (d : ℂ) * matrixCoeff G V π u u x := by
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hπ.1)
  have hinner : inner ℂ u u = 1 := by simp [inner_self_eq_norm_sq_to_K, hu]
  have hpull :
      groupConv G μ (fun g => (d : ℂ) * matrixCoeff G V π u u g)
          (fun g => (d : ℂ) * matrixCoeff G V π u u g) x =
        ((d : ℂ) * (d : ℂ)) * groupConv G μ (matrixCoeff G V π u u) (matrixCoeff G V π u u) x := by
    simp only [groupConv, mul_mul_mul_comm (d : ℂ) _ (d : ℂ) _, integral_const_mul]
  rw [hpull, matrixCoeff_reproducibility_conv G V μ hπ u u u u x, hinner]
  field_simp [hd_ne]
/-- Scalar $L^2(G, \mu)$ Fourier entry $\widehat{f}_\pi(u, v) = \int_G \overline{c_{u, v}} f$. -/
noncomputable def fourierEntry (π : G →* (V ≃ₗᵢ[ℂ] V)) (u v : V) (f : G → ℂ) : ℂ :=
  ∫ g, star (matrixCoeff G V π u v g) * f g ∂μ
/-- Finite-frame Plancherel discrete-series wave-packet projection $P_{\pi, e} f$. -/
noncomputable def plancherelProj (ι : Type*) [Fintype ι]
    (π : G →* (V ≃ₗᵢ[ℂ] V)) (d : ℝ) (e : ι → V) (f : G → ℂ) (x : G) : ℂ :=
  (d : ℂ) * ∑ i : ι, ∑ j : ι,
    fourierEntry G V μ π (e i) (e j) f * matrixCoeff G V π (e i) (e j) x
/-- Plancherel Hilbert-Schmidt norm identity $\|P_{\pi, e} f\|_{L^2}^2 = d(\pi) \sum_{i,j}
|\widehat{f}_\pi(e_i, e_j)|^2$ for any orthonormal family `e`. -/
theorem plancherelProj_norm_sq (ι : Type*) [Fintype ι]
    {π : G →* (V ≃ₗᵢ[ℂ] V)} {d : ℝ} (hπ : IsSquareIntegrableRep G V μ π d)
    {e : ι → V} (he : Orthonormal ℂ e) (f : G → ℂ) :
    (∫ x, ‖plancherelProj G V μ ι π d e f x‖ ^ 2 ∂μ) =
      d * ∑ i : ι, ∑ j : ι, ‖fourierEntry G V μ π (e i) (e j) f‖ ^ 2 := by
  classical
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hπ.1)
  let a : ι × ι → ℂ := fun p => fourierEntry G V μ π (e p.1) (e p.2) f
  let c : ι × ι → G → ℂ := fun p x => matrixCoeff G V π (e p.1) (e p.2) x
  have hite : ∀ i j : ι, inner ℂ (e i) (e j) = if i = j then 1 else 0 := orthonormal_iff_ite.mp he
  have hcast_eq :
      ((∫ x, ‖plancherelProj G V μ ι π d e f x‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ((d * ∑ i : ι, ∑ j : ι, ‖fourierEntry G V μ π (e i) (e j) f‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [complex_ofReal_norm_sq]
    have hsum_P : ∀ x : G, plancherelProj G V μ ι π d e f x = (d : ℂ) * ∑ p : ι × ι, a p * c p x :=
      fun x => by
        unfold plancherelProj
        rw [Fintype.sum_prod_type]
    have hexp : ∀ x : G,
        plancherelProj G V μ ι π d e f x * star (plancherelProj G V μ ι π d e f x) =
          ∑ p₁ : ι × ι, ∑ p₂ : ι × ι,
            ((d : ℂ) * (d : ℂ) * a p₁ * star (a p₂)) * (c p₁ x * star (c p₂ x)) := fun x => by
      rw [hsum_P x, star_mul, star_sum, Complex.star_def,
        Complex.conj_ofReal, ← Complex.star_def, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [star_mul]
      ring
    simp_rw [hexp]
    have hint_row : ∀ p₁ p₂ : ι × ι, Integrable (fun x =>
        ((d : ℂ) * (d : ℂ) * a p₁ * star (a p₂)) * (c p₁ x * star (c p₂ x))) μ :=
      fun p₁ p₂ => (integrable_matrixCoeff_mul_star G V μ hπ
        (e p₁.1) (e p₁.2) (e p₂.1) (e p₂.2)).const_mul _
    rw [(bochner_finset_sum μ Finset.univ _ fun p₁ _ =>
      (bochner_finset_sum μ Finset.univ _ fun p₂ _ => hint_row p₁ p₂).1).2]
    have hdiag : ∀ p₁ : ι × ι,
        (∫ x, ∑ p₂ : ι × ι, ((d : ℂ) * (d : ℂ) * a p₁ * star (a p₂)) * (c p₁ x * star (c p₂ x))
          ∂μ) = (d : ℂ) * ((‖a p₁‖ ^ 2 : ℝ) : ℂ) := fun p₁ => by
      rw [(bochner_finset_sum μ Finset.univ _ fun p₂ _ => hint_row p₁ p₂).2,
        Finset.sum_eq_single p₁]
      · rw [integral_const_mul,
          schur_orthogonality_polarized G V μ hπ (e p₁.1) (e p₁.2) (e p₁.1) (e p₁.2), hite, hite]
        simp only [↓reduceIte, star_one, mul_one, complex_ofReal_norm_sq]
        field_simp [hd_ne]
      · intro p₂ _ hp₂
        rw [integral_const_mul,
          schur_orthogonality_polarized G V μ hπ (e p₁.1) (e p₁.2) (e p₂.1) (e p₂.2), hite, hite]
        by_cases h1 : p₁.1 = p₂.1
        · have h2 : p₁.2 ≠ p₂.2 := fun h2eq => hp₂ (Prod.ext h1 h2eq).symm
          simp [h1, h2]
        · simp [h1]
      · exact fun hmem => False.elim (hmem (Finset.mem_univ p₁))
    simp_rw [hdiag]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    push_cast
    rfl
  exact Complex.ofReal_injective hcast_eq

end SchurSingleRep

/-- Mutual $L^2(G, \mu)$ matrix-coefficient orthogonality between inequivalent representations. -/
def AreOrthogonalReps (G : Type*) [Group G] [MeasurableSpace G] (μ : Measure G)
    (V₁ : Type*) [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    (V₂ : Type*) [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (π₁ : G →* (V₁ ≃ₗᵢ[ℂ] V₁)) (π₂ : G →* (V₂ ≃ₗᵢ[ℂ] V₂)) : Prop :=
  (∀ u₁ v₁ u₂ v₂,
    Integrable (fun g => matrixCoeff G V₁ π₁ u₁ v₁ g * star (matrixCoeff G V₂ π₂ u₂ v₂ g)) μ) ∧
    ∀ u₁ v₁ u₂ v₂,
      (∫ g, matrixCoeff G V₁ π₁ u₁ v₁ g * star (matrixCoeff G V₂ π₂ u₂ v₂ g) ∂μ) = 0
/-- Vanishing convolution $(c^{(1)}_{u_1, v_1} * c^{(2)}_{u_2, v_2})(x) = 0$ for orthogonal reps. -/
theorem conv_eq_zero_of_areOrthogonalReps (G : Type*) [Group G] [MeasurableSpace G]
    (μ : Measure G) (V₁ : Type*) [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    (V₂ : Type*) [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    {π₁ : G →* (V₁ ≃ₗᵢ[ℂ] V₁)} {π₂ : G →* (V₂ ≃ₗᵢ[ℂ] V₂)}
    (horth : AreOrthogonalReps G μ V₁ V₂ π₁ π₂) (u₁ v₁ : V₁) (u₂ v₂ : V₂) (x : G) :
    groupConv G μ (matrixCoeff G V₁ π₁ u₁ v₁) (matrixCoeff G V₂ π₂ u₂ v₂) x = 0 := by
  unfold groupConv
  have hshift : ∀ g : G,
      matrixCoeff G V₁ π₁ u₁ v₁ (x * g⁻¹) * matrixCoeff G V₂ π₂ u₂ v₂ g =
        (starRingEnd ℂ)
          (matrixCoeff G V₁ π₁ (π₁ x⁻¹ v₁) u₁ g * star (matrixCoeff G V₂ π₂ u₂ v₂ g)) := fun g => by
    rw [matrixCoeff_mul_inv, ← Complex.star_def, star_mul, star_star, mul_comm]
  simp_rw [hshift]
  rw [integral_conj, horth.2 (π₁ x⁻¹ v₁) u₁ u₂ v₂, map_zero]

end SchurOrthogonalityAndPlancherel

section HigherRankMonomialRealization

/-- Monomial-shift group $(\mathbb{Z}/2\mathbb{Z})^{m+1} \rtimes \mathbb{Z}/(m+1)\mathbb{Z}$. -/
structure MonomialShiftSucc (m : ℕ) where
  /-- Coordinate sign flips in $\mathbb{Z}/2\mathbb{Z}$ on $\mathbb{Z}/(m + 1)\mathbb{Z}$. -/
  signs : ZMod (m + 1) → ZMod 2
  /-- Cyclic coordinate shift in $\mathbb{Z}/(m + 1)\mathbb{Z}$. -/
  shift : ZMod (m + 1)
/-- Extensionality for `MonomialShiftSucc`. -/
@[scoped ext] theorem MonomialShiftSucc.ext {m : ℕ} {g₁ g₂ : MonomialShiftSucc m}
    (hs : g₁.signs = g₂.signs) (ht : g₁.shift = g₂.shift) : g₁ = g₂ := by
  cases g₁
  cases g₂
  congr
/-- Closed rank-3 ($m = 2$) generator with coordinate-0 sign flip and shift $1$. -/
def u21MonomialGen : MonomialShiftSucc 2 := ⟨fun i => if i = 0 then 1 else 0, 1⟩
/-- Closed rank-3 ($m = 2$) complement-sign generator with shift $2$. -/
def u21AltMonomialGen : MonomialShiftSucc 2 := ⟨fun i => if i ≠ 0 then 1 else 0, 2⟩
/-- Closed rank-5 ($m = 4$) odd-index generator with shift $3$. -/
def u32MonomialGen : MonomialShiftSucc 4 := ⟨fun i => if i = 1 ∨ i = 3 then 1 else 0, 3⟩
/-- Closed rank-5 ($m = 4$) even-index generator with shift $4$. -/
def u32AltMonomialGen : MonomialShiftSucc 4 := ⟨fun i => if i ≠ 1 ∧ i ≠ 3 then 1 else 0, 4⟩
/-- Semidirect-product group structure on `MonomialShiftSucc m`. -/
scoped instance instGroupMonomialShiftSucc (m : ℕ) : Group (MonomialShiftSucc m) where
  one := ⟨0, 0⟩
  mul g₁ g₂ := ⟨fun i => g₁.signs i + g₂.signs (i - g₁.shift), g₁.shift + g₂.shift⟩
  inv g := ⟨fun i => -g.signs (i + g.shift), -g.shift⟩
  one_mul g := MonomialShiftSucc.ext (funext fun i => by
    change 0 + g.signs (i - 0) = g.signs i
    rw [zero_add, sub_zero]) (zero_add g.shift)
  mul_one g := MonomialShiftSucc.ext (funext fun i => add_zero (g.signs i)) (add_zero g.shift)
  mul_assoc g₁ g₂ g₃ := MonomialShiftSucc.ext (funext fun i => by
    change (g₁.signs i + g₂.signs (i - g₁.shift)) + g₃.signs (i - (g₁.shift + g₂.shift)) =
      g₁.signs i + (g₂.signs (i - g₁.shift) + g₃.signs (i - g₁.shift - g₂.shift))
    rw [sub_add_eq_sub_sub, add_assoc]) (add_assoc g₁.shift g₂.shift g₃.shift)
  inv_mul_cancel g := MonomialShiftSucc.ext (funext fun i => by
    change -g.signs (i + g.shift) + g.signs (i - -g.shift) = 0
    rw [sub_neg_eq_add, neg_add_cancel]) (neg_add_cancel g.shift)
/-- Explicit non-commutativity of the rank-3 and rank-5 monomial-shift generators. -/
theorem monomialGen_noncomm_rank3_rank5 :
    u21MonomialGen * u21AltMonomialGen ≠ u21AltMonomialGen * u21MonomialGen ∧
      u32MonomialGen * u32AltMonomialGen ≠ u32AltMonomialGen * u32MonomialGen := by
  refine ⟨fun h3 => ?_, fun h5 => ?_⟩
  · exact (by decide : (u21MonomialGen * u21AltMonomialGen).signs 1 ≠
        (u21AltMonomialGen * u21MonomialGen).signs 1)
      (congrFun (congrArg MonomialShiftSucc.signs h3) 1)
  · exact (by decide : (u32MonomialGen * u32AltMonomialGen).signs 0 ≠
        (u32AltMonomialGen * u32MonomialGen).signs 0)
      (congrFun (congrArg MonomialShiftSucc.signs h5) 0)
/-- Equivalence between `MonomialShiftSucc m` and `(ZMod (m + 1) → ZMod 2) × ZMod (m + 1)`. -/
def monomialShiftEquivProd (m : ℕ) :
    MonomialShiftSucc m ≃ (ZMod (m + 1) → ZMod 2) × ZMod (m + 1) where
  toFun g := (g.signs, g.shift)
  invFun p := ⟨p.1, p.2⟩
  left_inv g := by
    cases g
    rfl
  right_inv p := by
    cases p
    rfl
/-- Finite-type instance of cardinality $2^{m+1}(m + 1)$ on `MonomialShiftSucc m`. -/
scoped instance instFintypeMonomialShiftSucc (m : ℕ) : Fintype (MonomialShiftSucc m) :=
  Fintype.ofEquiv ((ZMod (m + 1) → ZMod 2) × ZMod (m + 1)) (monomialShiftEquivProd m).symm
/-- Discrete measurable space on `MonomialShiftSucc m`. -/
scoped instance instMeasurableSpaceMonomialShiftSucc (m : ℕ) :
    MeasurableSpace (MonomialShiftSucc m) := ⊤
/-- Singleton measurability on `MonomialShiftSucc m`. -/
scoped instance instMeasurableSingletonMonomialShift (m : ℕ) :
    MeasurableSingletonClass (MonomialShiftSucc m) := ⟨fun _ => trivial⟩
/-- Normalized Haar probability measure on `MonomialShiftSucc m`. -/
noncomputable def monomialHaarMeasure (m : ℕ) : Measure (MonomialShiftSucc m) :=
  ENNReal.ofReal ((2 ^ (m + 1) * (m + 1 : ℝ))⁻¹) • Measure.count
/-- Finite-measure instance for `monomialHaarMeasure m`. -/
scoped instance instIsFiniteMeasureMonomialHaar (m : ℕ) :
    IsFiniteMeasure (monomialHaarMeasure m) := ⟨by
  rw [monomialHaarMeasure, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top Measure.count Set.univ)⟩
/-- Unitary sign character $\mathrm{ZMod}\,2 \to \{\pm 1\} \subset \mathbb{C}$. -/
def zmod2Sign (s : ZMod 2) : ℂ := if s = 0 then 1 else -1

private lemma zmod2_eq_zero_or_one (s : ZMod 2) : s = 0 ∨ s = 1 := by
  rcases s with ⟨val, hlt⟩
  interval_cases val
  · exact Or.inl rfl
  · exact Or.inr rfl
private lemma zmod2Sign_zero : zmod2Sign 0 = 1 := rfl
private lemma zmod2Sign_one : zmod2Sign 1 = -1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [zmod2Sign, h10]
private lemma zmod2Sign_add (a b : ZMod 2) : zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · rw [zero_add, zmod2Sign_zero, one_mul]
  · rcases zmod2_eq_zero_or_one b with rfl | rfl
    · rw [add_zero, zmod2Sign_zero, mul_one]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, zmod2Sign_zero, zmod2Sign_one]
      ring
private lemma zmod2Sign_star (s : ZMod 2) : star (zmod2Sign s) = zmod2Sign s := by
  rcases zmod2_eq_zero_or_one s with rfl | rfl
  · exact star_one ℂ
  · rw [zmod2Sign_one, star_neg, star_one]
private lemma zmod2Sign_mul_self (s : ZMod 2) : zmod2Sign s * zmod2Sign s = 1 := by
  rcases zmod2_eq_zero_or_one s with rfl | rfl
  · rw [zmod2Sign_zero, mul_one]
  · rw [zmod2Sign_one]
    ring
private lemma zmod2Sign_norm (s : ZMod 2) : ‖zmod2Sign s‖ = 1 := by
  rcases zmod2_eq_zero_or_one s with rfl | rfl
  · rw [zmod2Sign_zero, norm_one]
  · rw [zmod2Sign_one, norm_neg, norm_one]
private lemma sum_signs_orthog (m : ℕ) (i j : ZMod (m + 1)) :
    (∑ ε : ZMod (m + 1) → ZMod 2, zmod2Sign (ε i) * zmod2Sign (ε j)) =
      if i = j then (2 ^ (m + 1) : ℂ) else 0 := by
  split_ifs with hij
  · subst hij
    simp only [zmod2Sign_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Nat.cast_pow, Nat.cast_ofNat, nsmul_eq_mul, mul_one]
  · have hsum :
        (∑ ε : ZMod (m + 1) → ZMod 2, zmod2Sign (ε i) * zmod2Sign (ε j)) =
          -(∑ ε : ZMod (m + 1) → ZMod 2, zmod2Sign (ε i) * zmod2Sign (ε j)) := by
      let delta : ZMod (m + 1) → ZMod 2 := Pi.single i 1
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight delta)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ε _ => ?_
      have hi : Equiv.addRight delta ε i = ε i + 1 := by simp [delta]
      have hj : Equiv.addRight delta ε j = ε j := by simp [delta, Pi.single_eq_of_ne (Ne.symm hij)]
      rw [hi, hj, zmod2Sign_add, zmod2Sign_one]
      ring
    linear_combination (1 / 2 : ℂ) * hsum
private lemma sum_signs_norm_sq (m : ℕ) (c : ZMod (m + 1) → ℂ) :
    (∑ ε : ZMod (m + 1) → ZMod 2, ‖∑ i : ZMod (m + 1), zmod2Sign (ε i) * c i‖ ^ 2) =
      (2 ^ (m + 1) : ℝ) * ∑ i : ZMod (m + 1), ‖c i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  simp_rw [complex_ofReal_norm_sq]
  have hprod : ∀ ε : ZMod (m + 1) → ZMod 2,
      (∑ i : ZMod (m + 1), zmod2Sign (ε i) * c i) *
        star (∑ j : ZMod (m + 1), zmod2Sign (ε j) * c j) =
        ∑ i : ZMod (m + 1), ∑ j : ZMod (m + 1),
          (c i * star (c j)) * (zmod2Sign (ε i) * zmod2Sign (ε j)) := fun ε => by
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [star_mul, zmod2Sign_star]
    ring
  simp_rw [hprod]
  rw [Finset.sum_comm]
  trans (∑ i : ZMod (m + 1), ∑ j : ZMod (m + 1), (c i * star (c j)) *
      ∑ ε : ZMod (m + 1) → ZMod 2, zmod2Sign (ε i) * zmod2Sign (ε j))
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  · simp_rw [sum_signs_orthog m]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      ring
    · exact fun j _ hji => by simp [Ne.symm hji]
    · exact fun hi_mem => False.elim (hi_mem (Finset.mem_univ i))
/-- Irreducible $(m + 1)$-dimensional unitary representation of `MonomialShiftSucc m`. -/
noncomputable def monomialRep (m : ℕ) :
    MonomialShiftSucc m →*
      (EuclideanSpace ℂ (ZMod (m + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod (m + 1))) where
  toFun g := LinearIsometryEquiv.ofBounds
    { toFun := fun u => WithLp.toLp 2 fun i => zmod2Sign (g.signs i) * u.ofLp (i - g.shift)
      map_add' := fun u v => by
        ext i
        simp [mul_add]
      map_smul' := fun c u => by
        ext i
        simp [mul_left_comm]
      invFun := fun u =>
        WithLp.toLp 2 fun i => zmod2Sign (-g.signs (i + g.shift)) * u.ofLp (i - -g.shift)
      left_inv := fun u => by
        ext i
        simp only [sub_neg_eq_add, add_sub_cancel_right, ← mul_assoc, ← zmod2Sign_add,
          neg_add_cancel, zmod2Sign_zero, one_mul]
      right_inv := fun u => by
        ext i
        simp only [sub_neg_eq_add, sub_add_cancel, ← mul_assoc, ← zmod2Sign_add, add_neg_cancel,
          zmod2Sign_zero, one_mul] }
    (fun u => by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : ZMod (m + 1),
          ‖zmod2Sign (g.signs i) * u.ofLp (i - g.shift)‖ ^ 2 = ‖u.ofLp (i - g.shift)‖ ^ 2 :=
        fun i => by rw [norm_mul, zmod2Sign_norm, one_mul]
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hterm]
      exact le_of_eq (Equiv.sum_comp (Equiv.subRight g.shift) fun k => ‖u.ofLp k‖ ^ 2))
    (fun u => by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : ZMod (m + 1),
          ‖zmod2Sign (-g.signs (i + g.shift)) * u.ofLp (i - -g.shift)‖ ^ 2 =
            ‖u.ofLp (i - -g.shift)‖ ^ 2 :=
        fun i => by rw [norm_mul, zmod2Sign_norm, one_mul]
      simp only [LinearEquiv.coe_symm_mk, hterm]
      exact le_of_eq (Equiv.sum_comp (Equiv.subRight (-g.shift)) fun k => ‖u.ofLp k‖ ^ 2))
  map_one' := by
    ext u i
    change zmod2Sign 0 * u.ofLp (i - 0) = u.ofLp i
    rw [zmod2Sign_zero, one_mul, sub_zero]
  map_mul' g₁ g₂ := by
    ext u i
    change zmod2Sign (g₁.signs i + g₂.signs (i - g₁.shift)) *
        u.ofLp (i - (g₁.shift + g₂.shift)) =
      zmod2Sign (g₁.signs i) *
        (zmod2Sign (g₂.signs (i - g₁.shift)) * u.ofLp (i - g₁.shift - g₂.shift))
    rw [zmod2Sign_add, sub_add_eq_sub_sub, mul_assoc]
/-- Exact formal degree $d(\pi) = m + 1$ for `monomialRep m` under normalized Haar measure. -/
theorem isSquareIntegrableRep_monomialRep (m : ℕ) :
    IsSquareIntegrableRep (MonomialShiftSucc m) (EuclideanSpace ℂ (ZMod (m + 1)))
      (monomialHaarMeasure m) (monomialRep m) (m + 1 : ℝ) := by
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hw_pos : (0 : ℝ) < (2 ^ (m + 1) * (m + 1 : ℝ))⁻¹ := by positivity
  refine ⟨hm_pos, fun _ _ => Integrable.of_finite, fun u v => ?_⟩
  unfold monomialHaarMeasure
  rw [integral_smul_measure, integral_count, ENNReal.toReal_ofReal (le_of_lt hw_pos), smul_eq_mul,
    ← Equiv.sum_comp (monomialShiftEquivProd m).symm, Fintype.sum_prod_type, Finset.sum_comm]
  have hexp : ∀ (t : ZMod (m + 1)) (ε : ZMod (m + 1) → ZMod 2),
      matrixCoeff (MonomialShiftSucc m) (EuclideanSpace ℂ (ZMod (m + 1)))
          (monomialRep m) u v ((monomialShiftEquivProd m).symm (ε, t)) =
        ∑ i : ZMod (m + 1), zmod2Sign (ε i) * (star (u.ofLp (i - t)) * v.ofLp i) := fun t ε => by
    unfold matrixCoeff
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change inner ℂ (zmod2Sign (ε i) • u.ofLp (i - t)) (v.ofLp i) =
      zmod2Sign (ε i) * (star (u.ofLp (i - t)) * v.ofLp i)
    rw [inner_smul_left, RCLike.inner_apply, ← Complex.star_def, zmod2Sign_star]
    ring
  simp_rw [hexp, sum_signs_norm_sq, norm_mul, norm_star, mul_pow]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hshift : ∀ i : ZMod (m + 1),
      (∑ t : ZMod (m + 1), ‖u.ofLp (i - t)‖ ^ 2 * ‖v.ofLp i‖ ^ 2) = ‖u‖ ^ 2 * ‖v.ofLp i‖ ^ 2 :=
    fun i => by
      have hbij : (∑ t : ZMod (m + 1), ‖u.ofLp (i - t)‖ ^ 2) =
          ∑ k : ZMod (m + 1), ‖u.ofLp k‖ ^ 2 :=
        Equiv.sum_comp (Equiv.subLeft i) fun k => ‖u.ofLp k‖ ^ 2
      rw [← Finset.sum_mul, hbij, ← EuclideanSpace.norm_sq_eq]
  simp_rw [hshift]
  rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
  have h2_ne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  have hm_ne : (m + 1 : ℝ) ≠ 0 := ne_of_gt hm_pos
  field_simp [h2_ne, hm_ne]
/-- Closed rank-3 realization of `IsSquareIntegrableRep` with formal degree $d = 3$. -/
theorem isSquareIntegrableRep_rank3 :
    IsSquareIntegrableRep (MonomialShiftSucc 2) (EuclideanSpace ℂ (ZMod 3))
      (monomialHaarMeasure 2) (monomialRep 2) 3 := by
  have h21 : (2 + 1 : ℝ) = 3 := by norm_num
  rw [← h21]
  exact isSquareIntegrableRep_monomialRep 2
/-- Closed rank-4 realization of `IsSquareIntegrableRep` with formal degree $d = 4$. -/
theorem isSquareIntegrableRep_rank4 :
    IsSquareIntegrableRep (MonomialShiftSucc 3) (EuclideanSpace ℂ (ZMod 4))
      (monomialHaarMeasure 3) (monomialRep 3) 4 := by
  have h31 : (3 + 1 : ℝ) = 4 := by norm_num
  rw [← h31]
  exact isSquareIntegrableRep_monomialRep 3
/-- First-factor 3-dimensional unitary representation on `MonomialShiftSucc 2 × MonomialShiftSucc 0`
for orthogonal-packet testing. -/
noncomputable def fstMonomialRep3 :
    (MonomialShiftSucc 2 × MonomialShiftSucc 0) →*
      (EuclideanSpace ℂ (ZMod 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod 3)) :=
  (monomialRep 2).comp (MonoidHom.fst (MonomialShiftSucc 2) (MonomialShiftSucc 0))
/-- Sign-twisted 3-dimensional unitary representation inequivalent to `fstMonomialRep3`. -/
noncomputable def twistedMonomialRep3 :
    (MonomialShiftSucc 2 × MonomialShiftSucc 0) →*
      (EuclideanSpace ℂ (ZMod 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod 3)) where
  toFun pq :=
    (LinearIsometryEquiv.ofBounds
      { toFun := fun u => zmod2Sign (pq.2.signs 0) • u
        map_add' := fun u v => smul_add _ u v
        map_smul' := fun c u => smul_comm _ c u
        invFun := fun u => zmod2Sign (pq.2.signs 0) • u
        left_inv := fun u => by
          dsimp
          rw [smul_smul, zmod2Sign_mul_self, one_smul]
        right_inv := fun u => by
          dsimp
          rw [smul_smul, zmod2Sign_mul_self, one_smul] }
      (fun u => by simp [norm_smul, zmod2Sign_norm])
      (fun u => by simp [norm_smul, zmod2Sign_norm])) * monomialRep 2 pq.1
  map_one' := by
    ext u i
    change zmod2Sign 0 * ((monomialRep 2 1) u).ofLp i = u.ofLp i
    simp [zmod2Sign_zero]
  map_mul' x y := by
    ext u i
    have hz : (0 : ZMod 1) - x.2.shift = 0 := Subsingleton.elim _ _
    simp only [Prod.fst_mul, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    change zmod2Sign (x.2.signs 0 + y.2.signs (0 - x.2.shift)) *
        ((monomialRep 2 x.1) ((monomialRep 2 y.1) u)).ofLp i =
      zmod2Sign (x.2.signs 0) *
        ((monomialRep 2 x.1) (zmod2Sign (y.2.signs 0) • (monomialRep 2 y.1) u)).ofLp i
    rw [hz, zmod2Sign_add, map_smul, PiLp.smul_apply, smul_eq_mul, mul_assoc]
/-- Closed rank-3 realization of `AreOrthogonalReps` for `fstMonomialRep3` and
`twistedMonomialRep3`. -/
theorem areOrthogonalReps_twistedRank3 :
    AreOrthogonalReps (MonomialShiftSucc 2 × MonomialShiftSucc 0) Measure.count
      (EuclideanSpace ℂ (ZMod 3)) (EuclideanSpace ℂ (ZMod 3))
      fstMonomialRep3 twistedMonomialRep3 := by
  refine ⟨fun _ _ _ _ => Integrable.of_finite, fun u₁ v₁ u₂ v₂ => ?_⟩
  rw [integral_count, Fintype.sum_prod_type]
  have hfactor : ∀ g₁ : MonomialShiftSucc 2,
      (∑ g₂ : MonomialShiftSucc 0,
        matrixCoeff (MonomialShiftSucc 2 × MonomialShiftSucc 0)
            (EuclideanSpace ℂ (ZMod 3)) fstMonomialRep3 u₁ v₁ (g₁, g₂) *
          star (matrixCoeff (MonomialShiftSucc 2 × MonomialShiftSucc 0)
            (EuclideanSpace ℂ (ZMod 3)) twistedMonomialRep3 u₂ v₂ (g₁, g₂))) =
        (∑ g₂ : MonomialShiftSucc 0, zmod2Sign (g₂.signs 0)) *
          (matrixCoeff (MonomialShiftSucc 2) (EuclideanSpace ℂ (ZMod 3)) (monomialRep 2) u₁ v₁ g₁ *
            star (matrixCoeff (MonomialShiftSucc 2) (EuclideanSpace ℂ (ZMod 3))
              (monomialRep 2) u₂ v₂ g₁)) := fun g₁ => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g₂ _ => ?_
    change inner ℂ (monomialRep 2 g₁ u₁) v₁ *
        star (inner ℂ (zmod2Sign (g₂.signs 0) • (monomialRep 2 g₁ u₂)) v₂) = _
    rw [inner_smul_left, ← Complex.star_def, zmod2Sign_star, star_mul, zmod2Sign_star, matrixCoeff,
      matrixCoeff]
    ring
  simp_rw [hfactor]
  have hzero_char : (∑ g₂ : MonomialShiftSucc 0, zmod2Sign (g₂.signs 0)) = 0 := by
    rw [← Equiv.sum_comp (monomialShiftEquivProd 0).symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hneg : (∑ ε : ZMod 1 → ZMod 2, zmod2Sign (ε 0)) =
        -(∑ ε : ZMod 1 → ZMod 2, zmod2Sign (ε 0)) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod 1 → ZMod 2))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ε _ => ?_
      change zmod2Sign (ε 0 + 1) = -zmod2Sign (ε 0)
      rw [zmod2Sign_add, zmod2Sign_one]
      ring
    exact (by linear_combination (1 / 2 : ℂ) * hneg :
      (∑ ε : ZMod 1 → ZMod 2, zmod2Sign (ε 0)) = 0)
  simp [hzero_char]

end HigherRankMonomialRealization

section HigherRankEvaluationsAndCounterexamples

/-- Holomorphic discrete-series Blattner parameter $(4, 1, -2)$ on $U(2, 1)$. -/
noncomputable def u21Chamber0Weight : Fin 3 → ℝ := ![4, 1, -2]
/-- Middle non-holomorphic discrete-series Blattner parameter $(4, -2, 1)$ on $U(2, 1)$. -/
noncomputable def u21Chamber1Weight : Fin 3 → ℝ := ![4, -2, 1]
/-- Anti-holomorphic discrete-series Blattner parameter $(1, -2, 4)$ on $U(2, 1)$. -/
noncomputable def u21Chamber2Weight : Fin 3 → ℝ := ![1, -2, 4]
/-- Singular root-wall weight $(2, 2, -4)$ on $U(2, 1)$ with $\lambda_0 = \lambda_1$. -/
noncomputable def u21SingularWallWeight : Fin 3 → ℝ := ![2, 2, -4]
/-- Singular root-wall weight $(3/2, 1/2, 1/2, -5/2)$ on $U(2, 2)$ with $\lambda_1 = \lambda_2$. -/
noncomputable def u22SingularWallWeight : Fin 4 → ℝ := ![3 / 2, 1 / 2, 1 / 2, -5 / 2]

private lemma posRoots_three_eq : posRoots 3 = {(0, 1), (0, 2), (1, 2)} := by decide
private lemma posRoots_four_eq :
    posRoots 4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
private lemma u21Chamber1_eq_weylAct :
    u21Chamber1Weight = weylAct (Equiv.swap 1 2) u21RegularParam.weight := by
  ext ⟨k, hk⟩
  interval_cases k
  · rfl
  · rfl
  · rfl
private lemma u21Chamber2_eq_weylAct :
    u21Chamber2Weight = weylAct (Equiv.swap 1 2 * Equiv.swap 0 1) u21RegularParam.weight := by
  ext ⟨k, hk⟩
  interval_cases k
  · rfl
  · rfl
  · rfl
/-- Strict Weyl dominance of `u21RegularParam.weight`. -/
theorem isStrictlyDominant_u21Regular : IsStrictlyDominant u21RegularParam.weight := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hij_nat : i < j := hij
  interval_cases i
  · interval_cases j
    · norm_num [u21RegularParam]
    · norm_num [u21RegularParam]
  · interval_cases j
    norm_num [u21RegularParam]
  · omega
/-- Regularity of `u21RegularParam.weight`. -/
theorem isRegularWeight_u21Regular : IsRegularWeight u21RegularParam.weight :=
  isStrictlyDominant_u21Regular.isRegularWeight
/-- Strict Weyl dominance of `u22RegularParam.weight`. -/
theorem isStrictlyDominant_u22Regular : IsStrictlyDominant u22RegularParam.weight := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hij_nat : i < j := hij
  interval_cases i
  · interval_cases j
    · norm_num [u22RegularParam]
    · norm_num [u22RegularParam]
    · norm_num [u22RegularParam]
  · interval_cases j
    · norm_num [u22RegularParam]
    · norm_num [u22RegularParam]
  · interval_cases j
    norm_num [u22RegularParam]
  · omega
/-- Regularity of `u22RegularParam.weight`. -/
theorem isRegularWeight_u22Regular : IsRegularWeight u22RegularParam.weight :=
  isStrictlyDominant_u22Regular.isRegularWeight

private lemma blattnerDominant_u21_of_lt {lam : Fin 3 → ℝ} (hlt : lam 1 < lam 0)
    (hreg : IsRegularWeight lam) : IsBlattnerDominant 2 1 lam := by
  refine ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ hij hjp => ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hip hij => ?_, hreg⟩
  · have hij_nat : i < j := hij
    have hjp_nat : j < 2 := hjp
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0
    subst hj1
    exact hlt
  · have hij_nat : i < j := hij
    have hip_nat : 2 ≤ i := hip
    omega
/-- $K$-dominance of all three Blattner chamber representatives of the $U(2, 1)$ $L$-packet. -/
theorem isBlattnerDominant_u21Chambers :
    IsBlattnerDominant 2 1 u21Chamber0Weight ∧
      IsBlattnerDominant 2 1 u21Chamber1Weight ∧
      IsBlattnerDominant 2 1 u21Chamber2Weight := by
  refine ⟨blattnerDominant_u21_of_lt (by norm_num [u21Chamber0Weight]) isRegularWeight_u21Regular,
    blattnerDominant_u21_of_lt (by norm_num [u21Chamber1Weight]) ?_,
    blattnerDominant_u21_of_lt (by norm_num [u21Chamber2Weight]) ?_⟩
  · rw [u21Chamber1_eq_weylAct, isRegularWeight_weylAct_iff]
    exact isRegularWeight_u21Regular
  · rw [u21Chamber2_eq_weylAct, isRegularWeight_weylAct_iff]
    exact isRegularWeight_u21Regular
/-- $K$-dominance of `u22RegularParam.weight` on $U(2, 2)$. -/
theorem isBlattnerDominant_u22Regular : IsBlattnerDominant 2 2 u22RegularParam.weight :=
  ⟨fun i j hij _ => isStrictlyDominant_u22Regular i j hij,
    fun i j _ hij => isStrictlyDominant_u22Regular i j hij,
    isRegularWeight_u22Regular⟩
/-- Exact evaluation of the canonical $U(2, 1)$ $L$-packet formal degrees ($d = 27$ across all
$\binom{3}{2} = 3$ Blattner chambers) and separation ($27 \neq 9$) from `u21SecondParam`. -/
theorem u21_packet_formalDegree_eval :
    u21Signature.packetCard = 3 ∧
      u21RegularParam.formalDegree = 27 ∧
      upqFormalDegree 3 1 u21Chamber1Weight = 27 ∧
      upqFormalDegree 3 1 u21Chamber2Weight = 27 ∧
      u21SecondParam.formalDegree = 9 ∧
      u21RegularParam.formalDegree ≠ u21SecondParam.formalDegree := by
  have hrho3 : absRootProd (rhoVec 3) = 2 := by
    rw [absRootProd_rhoVec]
    exact_mod_cast (by decide : superfactorial 3 = 2)
  have hd1 : u21RegularParam.formalDegree = 27 := by
    rw [HarishChandraParam.formalDegree, upqFormalDegree, hrho3]
    norm_num [absRootProd, rootPair, posRoots_three_eq, u21RegularParam]
  have hd2 : u21SecondParam.formalDegree = 9 := by
    rw [HarishChandraParam.formalDegree, upqFormalDegree, hrho3]
    norm_num [absRootProd, rootPair, posRoots_three_eq, u21SecondParam]
  refine ⟨by decide, hd1, ?_, ?_, hd2, by linarith⟩
  · rw [u21Chamber1_eq_weylAct, upqFormalDegree_weylAct]
    exact hd1
  · rw [u21Chamber2_eq_weylAct, upqFormalDegree_weylAct]
    exact hd1
/-- Exact evaluation of the canonical $U(2, 2)$ $L$-packet formal degrees ($\binom{4}{2} = 6$
Blattner chambers, $d = 32$, packet sum $192$) and separation ($32 \neq 15$) from `u22SecondParam`.
-/
theorem u22_packet_formalDegree_eval :
    (IndefiniteSignature.mk 2 2 (1 / 2)).packetCard = 6 ∧
      u22RegularParam.formalDegree = 32 ∧
      (∑ c : Equiv.Perm (Fin (2 + 2)) ⧸ compactWeylSubgroup 2 2,
        chamberFormalDegree 2 2 (1 / 2) u22RegularParam.weight c) = 192 ∧
      u22SecondParam.formalDegree = 15 ∧
      u22RegularParam.formalDegree ≠ u22SecondParam.formalDegree := by
  have hrho4 : absRootProd (rhoVec 4) = 12 := by
    rw [absRootProd_rhoVec]
    exact_mod_cast (by decide : superfactorial 4 = 12)
  have hd1 : u22RegularParam.formalDegree = 32 := by
    rw [HarishChandraParam.formalDegree, upqFormalDegree, hrho4]
    norm_num [absRootProd, rootPair, posRoots_four_eq, u22RegularParam]
  have hd2 : u22SecondParam.formalDegree = 15 := by
    rw [HarishChandraParam.formalDegree, upqFormalDegree, hrho4]
    norm_num [absRootProd, rootPair, posRoots_four_eq, u22SecondParam]
  have hch : (2 + 2).choose 2 = 6 := by decide
  have hsum :
      (∑ c : Equiv.Perm (Fin (2 + 2)) ⧸ compactWeylSubgroup 2 2,
        chamberFormalDegree 2 2 (1 / 2) u22RegularParam.weight c) = 192 := by
    rw [lpacket_formalDegree_sum, hch]
    change (6 : ℝ) * u22RegularParam.formalDegree = 192
    rw [hd1]
    norm_num
  exact ⟨by decide, hd1, hsum, hd2, by linarith⟩

private lemma not_regular_of_singular {n : ℕ} {lam : Fin n → ℝ} (hsing : IsSingularWeight lam) :
    ¬ IsRegularWeight lam := fun hreg => by
  rcases hsing with ⟨α, hα, hz⟩
  exact hreg α hα hz
/-- Closed singular-wall membership on $U(2, 1)$: `u21SingularWallWeight` satisfies
`IsSingularWeight`. -/
theorem isSingularWeight_u21SingularWall : IsSingularWeight u21SingularWallWeight :=
  ⟨(0, 1), by decide, by norm_num [rootPair, u21SingularWallWeight]⟩
/-- Closed singular-wall membership on $U(2, 2)$: `u22SingularWallWeight` satisfies
`IsSingularWeight`. -/
theorem isSingularWeight_u22SingularWall : IsSingularWeight u22SingularWallWeight :=
  ⟨(1, 2), by decide, by norm_num [rootPair, u22SingularWallWeight]⟩
/-- Sharpness counterexample on $U(2, 1)$: singular root-wall weight `u21SingularWallWeight`
satisfies `IsSingularWeight`, fails `IsRegularWeight`, and gives `upqFormalDegree = 0`. -/
theorem u21_singularWall_vanishing (cG : ℝ) :
    IsSingularWeight u21SingularWallWeight ∧
      ¬ IsRegularWeight u21SingularWallWeight ∧
      upqFormalDegree 3 cG u21SingularWallWeight = 0 :=
  ⟨isSingularWeight_u21SingularWall,
    not_regular_of_singular isSingularWeight_u21SingularWall,
    upqFormalDegree_eq_zero_of_singular cG isSingularWeight_u21SingularWall⟩
/-- Sharpness counterexample on $U(2, 2)$: singular root-wall weight `u22SingularWallWeight`
satisfies `IsSingularWeight`, fails `IsRegularWeight`, and gives `upqFormalDegree = 0`. -/
theorem u22_singularWall_vanishing (cG : ℝ) :
    IsSingularWeight u22SingularWallWeight ∧
      ¬ IsRegularWeight u22SingularWallWeight ∧
      upqFormalDegree 4 cG u22SingularWallWeight = 0 :=
  ⟨isSingularWeight_u22SingularWall,
    not_regular_of_singular isSingularWeight_u22SingularWall,
    upqFormalDegree_eq_zero_of_singular cG isSingularWeight_u22SingularWall⟩

end HigherRankEvaluationsAndCounterexamples

end RepresentationTheory.RealReductive.FormalDegreeProduct
