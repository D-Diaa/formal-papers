module

public import PaperLib.Dynamics.Hyperbolic.DominatedSplitting.ProjLine
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Dominated Splitting for Bounded Two-Sided Matrix Sequences

This module develops the theory of dominated splitting for bounded two-sided sequences
$B : \mathbb{Z} \to \mathrm{M}(2, \mathbb{C})$ on top of the $\mathbb{C}\mathbb{P}^1$ chordal
geometry and projective matrix actions from
`PaperLib.Dynamics.Hyperbolic.DominatedSplitting.ProjLine`. All results are proved under standard
Lean axioms.

## Main declarations

- **Cocycle products and dominated splitting**:
  `PaperLib.DominatedSplitting.seqCocycleProd`,
  `PaperLib.DominatedSplitting.IsSubspaceInvariant`,
  `PaperLib.DominatedSplitting.IsSeqDominatedSplittingFor`,
  `PaperLib.DominatedSplitting.HasSeqDominatedSplitting`, and
  `PaperLib.DominatedSplitting.exists_pos_le_iff_pos_iInf`.
- **Structural properties**:
  `PaperLib.DominatedSplitting.IsSeqDominatedSplittingFor.apply_unstable_ne_zero`,
  `PaperLib.DominatedSplitting.IsSeqDominatedSplittingFor.map_unstable_eq`,
  `PaperLib.DominatedSplitting.IsSeqDominatedSplittingFor.norm_apply_unstable_ge`,
  `PaperLib.DominatedSplitting.IsSeqDominatedSplittingFor.domination_mul`,
  `PaperLib.DominatedSplitting.hasSeqDominatedSplitting_iff_lambda_two`,
  `PaperLib.DominatedSplitting.IsSeqDominatedSplittingFor.forall_pos_norm_lower_bound`,
  `PaperLib.DominatedSplitting.IsSeqDominatedSplittingFor.unique_directions`,
  `PaperLib.DominatedSplitting.HasSeqDominatedSplitting.shift`,
  `PaperLib.DominatedSplitting.HasSeqDominatedSplitting.conj`, and
  `PaperLib.DominatedSplitting.hasSeqDominatedSplitting_iff_block`.
- **Non-vacuity and negative witnesses**:
  `PaperLib.DominatedSplitting.hasSeqDominatedSplitting_const_diagonal_two_one` and
  `PaperLib.DominatedSplitting.not_hasSeqDominatedSplitting_const_one`.

## References

- J. Bochi and N. Gourmelon, *Some characterizations of domination*, Mathematische Zeitschrift
  (2009), `doi:10.1007/s00209-009-0494-y`.
- A. Avila, J. Bochi, and J.-C. Yoccoz, *Uniformly hyperbolic finite-valued SL(2, R)-cocycles*,
  Commentarii Mathematici Helvetici (2010), `doi:10.4171/cmh/212`.
- E. R. Pujals and M. Sambarino, *On the dynamics of dominated splitting*, Annals of Mathematics
  (2009), `doi:10.4007/annals.2009.169.675`.
- C. Bonatti, L. J. Díaz, and M. Viana, *Dynamics Beyond Uniform Hyperbolicity*,
  Springer-Verlag, Berlin, 2005, `doi:10.1007/b138174`.
- M. Viana, *Lectures on Lyapunov Exponents*, Cambridge University Press, 2014,
  `doi:10.1017/cbo9781139976602`.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, `doi:10.1017/cbo9780511809187`.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix Matrix.Norms.L2Operator

namespace PaperLib.DominatedSplitting

local notation "Vec2ℂ" => EuclideanSpace ℂ (Fin 2)
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "CP1" => ℙ ℂ (EuclideanSpace ℂ (Fin 2))
local notation "op2" => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)

private noncomputable def unitVec (p : CP1) : Vec2ℂ := ((‖p.rep‖ : ℂ)⁻¹) • p.rep

private lemma unitVec_norm (p : CP1) : ‖unitVec p‖ = 1 := by
  simp [unitVec, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr p.rep_ne_zero)]

private lemma unitVec_ne_zero (p : CP1) : unitVec p ≠ 0 := fun h ↦ by
  have := unitVec_norm p; simp [h] at this

private lemma unitVec_mem (p : CP1) : unitVec p ∈ p.submodule := by
  rw [Projectivization.submodule_eq]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

private lemma mk_eq_of_mem_submodule {p : CP1} {v : Vec2ℂ} (hv_mem : v ∈ p.submodule)
    (hv : v ≠ 0) : Projectivization.mk ℂ v hv = p := by
  apply Projectivization.submodule_injective
  rw [Projectivization.submodule_mk]
  exact Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hv_mem)
    (by rw [finrank_span_singleton hv, p.finrank_submodule])

private lemma two_mul_norm_detCols_unitVec (p q : CP1) :
    2 * ‖detCols (unitVec p) (unitVec q)‖ = chordalDist p q := by
  have hp := mk_eq_of_mem_submodule (unitVec_mem p) (unitVec_ne_zero p)
  have hq := mk_eq_of_mem_submodule (unitVec_mem q) (unitVec_ne_zero q)
  conv_rhs => rw [← hp, ← hq]
  rw [chordalDist_mk, unitVec_norm, unitVec_norm, mul_one, div_one]

private lemma norm_apply_comp_of_mem (A B : Mat2ℂ) {p : CP1} {v w : Vec2ℂ}
    (hAv : op2 A v ∈ p.submodule) (hw_mem : w ∈ p.submodule) (hw : ‖w‖ = 1) :
    ‖op2 (B * A) v‖ = ‖op2 A v‖ * ‖op2 B w‖ := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hp : p.submodule = ℂ ∙ w := by
    rw [← mk_eq_of_mem_submodule hw_mem hw0, Projectivization.submodule_mk]
  rw [hp, Submodule.mem_span_singleton] at hAv
  obtain ⟨c, hc⟩ := hAv
  rw [map_mul, mul_apply_eq_comp, ← hc, map_smul, norm_smul, norm_smul, hw, mul_one]


/-! ### Section 3: Sequence cocycle iterates and dominated splitting -/

private lemma exists_pow_gt_of_one_lt {lam : ℝ} (hlam : 1 < lam) (a : ℝ) :
    ∃ k : ℕ, a < lam ^ k := by
  have hd : 0 < lam - 1 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (a / (lam - 1))
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (lam - 1) ≤ lam ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith [mul_nonneg (Nat.cast_nonneg n) hd.le]
  exact ⟨k, lt_of_lt_of_le (by linarith [(div_lt_iff₀ hd).mp hk]) (hbern k)⟩

private lemma chordalDist_le_of_domination {u s : Vec2ℂ} {a b : ℂ} {α β Λ : ℝ}
    (hα : 0 < α) (hαa : α ≤ ‖a‖) (hbβ : ‖b‖ ≤ β) (hΛ : 0 < Λ) (hβΛ : β / Λ ≤ α / 2)
    (hdom : Λ * ‖s‖ < ‖u‖) (hu : u ≠ 0) (hv : a • u + b • s ≠ 0) :
    chordalDist (Projectivization.mk ℂ u hu) (Projectivization.mk ℂ (a • u + b • s) hv) ≤
      4 * β / (α * Λ) := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hβ : 0 ≤ β := (norm_nonneg b).trans hbβ
  have hs_lt : ‖s‖ < ‖u‖ / Λ := (lt_div_iff₀ hΛ).mpr (by linarith)
  have hsub : ‖a‖ * ‖u‖ - ‖b‖ * ‖s‖ ≤ ‖a • u + b • s‖ := by
    have := norm_sub_norm_le (a • u) (-(b • s))
    simpa only [sub_neg_eq_add, norm_neg, norm_smul] using this
  have hb_term : ‖b‖ * ‖s‖ ≤ (α / 2) * ‖u‖ := calc
    ‖b‖ * ‖s‖ ≤ β * (‖u‖ / Λ) := mul_le_mul hbβ hs_lt.le (norm_nonneg _) hβ
    _ = (β / Λ) * ‖u‖ := by ring
    _ ≤ (α / 2) * ‖u‖ := mul_le_mul_of_nonneg_right hβΛ hu_pos.le
  have hv_ge : (α / 2) * ‖u‖ ≤ ‖a • u + b • s‖ := by
    nlinarith [mul_le_mul_of_nonneg_right hαa hu_pos.le]
  rw [chordalDist_mk, detCols_add_right, detCols_smul_right, detCols_smul_right, detCols_self,
    mul_zero, zero_add, norm_mul]
  have hnum : 2 * (‖b‖ * ‖detCols u s‖) ≤ 2 * β * (‖u‖ * (‖u‖ / Λ)) := by
    have h1 := mul_le_mul hbβ ((norm_detCols_le u s).trans
      (mul_le_mul_of_nonneg_left hs_lt.le hu_pos.le)) (norm_nonneg _) hβ
    linarith
  have hden : (α / 2) * ‖u‖ ^ 2 ≤ ‖u‖ * ‖a • u + b • s‖ := by
    rw [sq]; nlinarith [mul_le_mul_of_nonneg_left hv_ge hu_pos.le]
  calc 2 * (‖b‖ * ‖detCols u s‖) / (‖u‖ * ‖a • u + b • s‖)
      ≤ (2 * β * (‖u‖ * (‖u‖ / Λ))) / ((α / 2) * ‖u‖ ^ 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 4 * β / (α * Λ) := by field_simp [hα.ne', hu_pos.ne', hΛ.ne']; ring

/-- Forward cocycle product $B_n(j) = B(j + n - 1) \cdots B(j)$ with $B_0(j) = I_2$. -/
def seqCocycleProd (B : ℤ → Mat2ℂ) : ℕ → ℤ → Mat2ℂ
  | 0, _ => 1
  | n + 1, j => B (j + n) * seqCocycleProd B n j

/-- Recursive characterization of `seqCocycleProd`. -/
lemma seqCocycleProd_def (B : ℤ → Mat2ℂ) (n : ℕ) :
    seqCocycleProd B n = Nat.rec (motive := fun _ ↦ ℤ → Mat2ℂ) (fun _ ↦ 1)
      (fun k ih j ↦ B (j + k) * ih j) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact funext fun j ↦ congrArg (B (j + n) * ·) (congrFun ih j)

@[simp, grind =]
lemma seqCocycleProd_zero (B : ℤ → Mat2ℂ) (j : ℤ) : seqCocycleProd B 0 j = 1 := by rfl

@[simp, grind =]
lemma seqCocycleProd_succ (B : ℤ → Mat2ℂ) (n : ℕ) (j : ℤ) :
    seqCocycleProd B (n + 1) j = B (j + n) * seqCocycleProd B n j := by rfl

@[grind =]
lemma seqCocycleProd_one (B : ℤ → Mat2ℂ) (j : ℤ) : seqCocycleProd B 1 j = B j := by
  simp [seqCocycleProd_succ, seqCocycleProd_zero]

/-- Multiplicative cocycle law $B_{m+n}(j) = B_m(j + n)\,B_n(j)$. -/
theorem seqCocycleProd_add (B : ℤ → Mat2ℂ) (m n : ℕ) (j : ℤ) :
    seqCocycleProd B (m + n) j = seqCocycleProd B m (j + n) * seqCocycleProd B n j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, seqCocycleProd_succ, seqCocycleProd_succ, ih, Matrix.mul_assoc]
    congr 2; push_cast; ring

/-- Determinant of a cocycle product: $\det B_n(j) = \prod_{k=0}^{n-1} \det B(j + k)$. -/
theorem det_seqCocycleProd (B : ℤ → Mat2ℂ) (n : ℕ) (j : ℤ) :
    (seqCocycleProd B n j).det = ∏ k ∈ Finset.range n, (B (j + k)).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [seqCocycleProd_succ, Matrix.det_mul, Finset.prod_range_succ, ih, mul_comm]

/-- Submultiplicative norm bound $\|B_n(j)\| \le M^n$ when $\|B(k)\| \le M$ for all $k$. -/
theorem norm_seqCocycleProd_le {B : ℤ → Mat2ℂ} {M : ℝ} (hB : ∀ k, ‖B k‖ ≤ M) (hM : 0 ≤ M)
    (n : ℕ) (j : ℤ) : ‖seqCocycleProd B n j‖ ≤ M ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [seqCocycleProd_succ, pow_succ']
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hB _) ih (norm_nonneg _) hM)

/-- A family of complex lines $E : \mathbb{Z} \to \mathbb{C}\mathbb{P}^1$ is $B$-invariant if
$B(j)[E(j)] \subseteq E(j + 1)$ for every $j \in \mathbb{Z}$. -/
def IsSubspaceInvariant (B : ℤ → Mat2ℂ) (E : ℤ → CP1) : Prop :=
  ∀ j : ℤ, (E j).submodule.map (op2 (B j)).toLinearMap ≤ (E (j + 1)).submodule

/-- Definitional equality for `IsSubspaceInvariant`. -/
lemma isSubspaceInvariant_def (B : ℤ → Mat2ℂ) (E : ℤ → CP1) :
    IsSubspaceInvariant B E =
      (∀ j : ℤ, (E j).submodule.map (op2 (B j)).toLinearMap ≤ (E (j + 1)).submodule) := by rfl

@[grind =]
lemma isSubspaceInvariant_iff {B : ℤ → Mat2ℂ} {E : ℤ → CP1} :
    IsSubspaceInvariant B E ↔
      ∀ j : ℤ, (E j).submodule.map (op2 (B j)).toLinearMap ≤ (E (j + 1)).submodule := Iff.rfl

/-- Iterated invariance $B_n(j)[E(j)] \subseteq E(j + n)$ for all $n \in \mathbb{N}$ and
$j \in \mathbb{Z}$. -/
theorem IsSubspaceInvariant.map_seqCocycleProd {B : ℤ → Mat2ℂ} {E : ℤ → CP1}
    (hE : IsSubspaceInvariant B E) (n : ℕ) (j : ℤ) :
    (E j).submodule.map (op2 (seqCocycleProd B n j)).toLinearMap ≤ (E (j + n)).submodule := by
  induction n with
  | zero => intro x hx; rcases Submodule.mem_map.mp hx with ⟨v, hv, rfl⟩; simpa using hv
  | succ n ih =>
    intro x hx
    rcases Submodule.mem_map.mp hx with ⟨v, hv, rfl⟩
    have hv' : op2 (seqCocycleProd B n j) v ∈ (E (j + n)).submodule :=
      ih (Submodule.mem_map_of_mem hv)
    have hstep := hE (j + n) (Submodule.mem_map_of_mem hv')
    simpa [seqCocycleProd_succ, map_mul, mul_apply_eq_comp, add_assoc] using hstep

private lemma IsSubspaceInvariant.apply_mem {B : ℤ → Mat2ℂ} {E : ℤ → CP1}
    (hE : IsSubspaceInvariant B E) (n : ℕ) {j : ℤ} {v : Vec2ℂ} (hv : v ∈ (E j).submodule) :
    op2 (seqCocycleProd B n j) v ∈ (E (j + n)).submodule :=
  hE.map_seqCocycleProd n j (Submodule.mem_map_of_mem hv)

/-- Explicit dominated-splitting certificate for a matrix sequence $B : \mathbb{Z} \to
\mathrm{M}(2, \mathbb{C})$ with invariant lines $E^u, E^s$, step $N > 0$, domination factor
$\lambda > 1$, chordal separation $\delta > 0$, and lower norm bound $c > 0$. -/
def IsSeqDominatedSplittingFor (B : ℤ → Mat2ℂ) (Eu Es : ℤ → CP1) (N : ℕ) (lam δ c : ℝ) : Prop :=
  (IsSubspaceInvariant B Eu ∧ IsSubspaceInvariant B Es) ∧
    (0 < N ∧ 1 < lam ∧ ∀ j u s, u ∈ (Eu j).submodule → ‖u‖ = 1 →
      s ∈ (Es j).submodule → ‖s‖ = 1 →
      lam * ‖op2 (seqCocycleProd B N j) s‖ < ‖op2 (seqCocycleProd B N j) u‖) ∧
    (0 < δ ∧ ∀ j, δ < chordalDist (Eu j) (Es j)) ∧
    (0 < c ∧ ∀ j, c ≤ ‖seqCocycleProd B N j‖)

/-- Definitional equality for `IsSeqDominatedSplittingFor`. -/
lemma isSeqDominatedSplittingFor_def (B : ℤ → Mat2ℂ) (Eu Es : ℤ → CP1) (N : ℕ) (lam δ c : ℝ) :
    IsSeqDominatedSplittingFor B Eu Es N lam δ c =
      ((IsSubspaceInvariant B Eu ∧ IsSubspaceInvariant B Es) ∧
        (0 < N ∧ 1 < lam ∧ ∀ j u s, u ∈ (Eu j).submodule → ‖u‖ = 1 →
          s ∈ (Es j).submodule → ‖s‖ = 1 →
          lam * ‖op2 (seqCocycleProd B N j) s‖ < ‖op2 (seqCocycleProd B N j) u‖) ∧
        (0 < δ ∧ ∀ j, δ < chordalDist (Eu j) (Es j)) ∧
        (0 < c ∧ ∀ j, c ≤ ‖seqCocycleProd B N j‖)) := by rfl

@[grind =]
lemma isSeqDominatedSplittingFor_iff {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1} {N : ℕ} {lam δ c : ℝ} :
    IsSeqDominatedSplittingFor B Eu Es N lam δ c ↔
      (IsSubspaceInvariant B Eu ∧ IsSubspaceInvariant B Es) ∧
        (0 < N ∧ 1 < lam ∧ ∀ j u s, u ∈ (Eu j).submodule → ‖u‖ = 1 →
          s ∈ (Es j).submodule → ‖s‖ = 1 →
          lam * ‖op2 (seqCocycleProd B N j) s‖ < ‖op2 (seqCocycleProd B N j) u‖) ∧
        (0 < δ ∧ ∀ j, δ < chordalDist (Eu j) (Es j)) ∧
        (0 < c ∧ ∀ j, c ≤ ‖seqCocycleProd B N j‖) := Iff.rfl

/-- A matrix sequence $B : \mathbb{Z} \to \mathrm{M}(2, \mathbb{C})$ admits a dominated splitting
if it is uniformly bounded and satisfies `IsSeqDominatedSplittingFor` for some invariant lines and
constants. -/
def HasSeqDominatedSplitting (B : ℤ → Mat2ℂ) : Prop :=
  (∃ M, ∀ j, ‖B j‖ ≤ M) ∧ ∃ Eu Es N lam δ c, IsSeqDominatedSplittingFor B Eu Es N lam δ c

/-- Definitional equality for `HasSeqDominatedSplitting`. -/
lemma hasSeqDominatedSplitting_def (B : ℤ → Mat2ℂ) :
    HasSeqDominatedSplitting B =
      ((∃ M, ∀ j, ‖B j‖ ≤ M) ∧
        ∃ Eu Es N lam δ c, IsSeqDominatedSplittingFor B Eu Es N lam δ c) := by rfl

@[grind =]
lemma hasSeqDominatedSplitting_iff {B : ℤ → Mat2ℂ} :
    HasSeqDominatedSplitting B ↔
      (∃ M, ∀ j, ‖B j‖ ≤ M) ∧
        ∃ Eu Es N lam δ c, IsSeqDominatedSplittingFor B Eu Es N lam δ c := Iff.rfl

/-- Equivalence between a uniform positive lower bound and strict positivity of the infimum for a
nonnegative sequence $f : \mathbb{Z} \to \mathbb{R}$. -/
theorem exists_pos_le_iff_pos_iInf {f : ℤ → ℝ} (hf : ∀ j, 0 ≤ f j) :
    (∃ c > 0, ∀ j : ℤ, c ≤ f j) ↔ 0 < ⨅ j : ℤ, f j := by
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨j, rfl⟩; exact hf j⟩
  exact ⟨fun ⟨c, hc, hle⟩ ↦ hc.trans_le (le_ciInf hle),
    fun hpos ↦ ⟨⨅ j : ℤ, f j, hpos, fun j ↦ ciInf_le hbdd j⟩⟩

/-- Under a dominated splitting, $B(j)$ never annihilates a nonzero vector in the unstable line
$E^u(j)$. -/
theorem IsSeqDominatedSplittingFor.apply_unstable_ne_zero {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    {N : ℕ} {lam δ c : ℝ} (h : IsSeqDominatedSplittingFor B Eu Es N lam δ c)
    (j : ℤ) {u : Vec2ℂ} (hu_mem : u ∈ (Eu j).submodule) (hu0 : u ≠ 0) : op2 (B j) u ≠ 0 := by
  let u₁ : Vec2ℂ := ((‖u‖ : ℂ)⁻¹) • u
  have hu₁_norm : ‖u₁‖ = 1 := by simp [u₁, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
  have hdom := h.2.1.2.2 j u₁ (unitVec (Es j)) (Submodule.smul_mem _ _ hu_mem) hu₁_norm
    (unitVec_mem _) (unitVec_norm _)
  have hBN_pos : 0 < ‖op2 (seqCocycleProd B N j) u₁‖ :=
    lt_of_le_of_lt (mul_nonneg (by linarith [h.2.1.2.1]) (norm_nonneg _)) hdom
  intro hBu0
  have hsplit : seqCocycleProd B N j = seqCocycleProd B (N - 1) (j + 1) * B j := by
    have h1 := seqCocycleProd_add B (N - 1) 1 j
    rw [Nat.sub_add_cancel h.2.1.1, seqCocycleProd_one] at h1
    simpa [Int.ofNat_one] using h1
  have hBu₁0 : op2 (B j) u₁ = 0 := by simp [u₁, map_smul, hBu0]
  rw [hsplit, map_mul, mul_apply_eq_comp, hBu₁0, map_zero, norm_zero] at hBN_pos
  exact lt_irrefl 0 hBN_pos

/-- Under a dominated splitting, $B(j)$ maps $E^u(j)$ onto $E^u(j + 1)$. -/
theorem IsSeqDominatedSplittingFor.map_unstable_eq {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    {N : ℕ} {lam δ c : ℝ} (h : IsSeqDominatedSplittingFor B Eu Es N lam δ c) (j : ℤ) :
    (Eu j).submodule.map (op2 (B j)).toLinearMap = (Eu (j + 1)).submodule := by
  refine Submodule.eq_of_le_of_finrank_eq (h.1.1 j) ?_
  have hne := h.apply_unstable_ne_zero j (unitVec_mem _) (unitVec_ne_zero _)
  have hle1 : 1 ≤ Module.finrank ℂ ((Eu j).submodule.map (op2 (B j)).toLinearMap) := by
    rw [← finrank_span_singleton (K := ℂ) hne]
    exact Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.mem_map_of_mem (unitVec_mem _)))
  have hle2 : Module.finrank ℂ ((Eu j).submodule.map (op2 (B j)).toLinearMap) ≤ 1 := by
    rw [← (Eu (j + 1)).finrank_submodule]; exact Submodule.finrank_mono (h.1.1 j)
  rw [(Eu (j + 1)).finrank_submodule]; omega

private lemma opNorm_le_of_basis_bound {T : Vec2ℂ →L[ℂ] Vec2ℂ} {u s : Vec2ℂ} {δ C : ℝ}
    (hδ : 0 < δ) (hu : ‖u‖ = 1) (hs : ‖s‖ = 1) (hdet : δ / 2 < ‖detCols u s‖)
    (hTu : ‖T u‖ ≤ C) (hTs : ‖T s‖ ≤ C) : ‖T‖ ≤ (4 / δ) * C := by
  have hdet_ne : detCols u s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hC : 0 ≤ C := (norm_nonneg (T u)).trans hTu
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hc1 : ‖detCols x s / detCols u s‖ ≤ (2 / δ) * ‖x‖ := by
    rw [norm_div]
    calc ‖detCols x s‖ / ‖detCols u s‖ ≤ ‖x‖ / (δ / 2) :=
          div_le_div₀ (norm_nonneg _) (by simpa [hs] using norm_detCols_le x s)
            (by positivity) hdet.le
      _ = (2 / δ) * ‖x‖ := by ring
  have hc2 : ‖detCols u x / detCols u s‖ ≤ (2 / δ) * ‖x‖ := by
    rw [norm_div]
    calc ‖detCols u x‖ / ‖detCols u s‖ ≤ ‖x‖ / (δ / 2) :=
          div_le_div₀ (norm_nonneg _) (by simpa [hu] using norm_detCols_le u x)
            (by positivity) hdet.le
      _ = (2 / δ) * ‖x‖ := by ring
  have hTx : T x = (detCols x s / detCols u s) • T u + (detCols u x / detCols u s) • T s := by
    conv_lhs => rw [cramer_expansion hdet_ne x]; rw [map_add, map_smul, map_smul]
  rw [hTx]
  calc ‖_ + _‖ ≤ ‖detCols x s / detCols u s‖ * ‖T u‖ + ‖detCols u x / detCols u s‖ * ‖T s‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])
    _ ≤ (2 / δ) * ‖x‖ * C + (2 / δ) * ‖x‖ * C := add_le_add
        (mul_le_mul hc1 hTu (norm_nonneg _) (by positivity))
        (mul_le_mul hc2 hTs (norm_nonneg _) (by positivity))
    _ = (4 / δ) * C * ‖x‖ := by ring

/-- Lower bound on the action of $B_N(j)$ along the unstable line:
$c \delta / 4 \le \|B_N(j) u\|$ for every unit $u \in E^u(j)$. -/
theorem IsSeqDominatedSplittingFor.norm_apply_unstable_ge {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    {N : ℕ} {lam δ c : ℝ} (h : IsSeqDominatedSplittingFor B Eu Es N lam δ c)
    (j : ℤ) {u : Vec2ℂ} (hu_mem : u ∈ (Eu j).submodule) (hu : ‖u‖ = 1) :
    c * δ / 4 ≤ ‖op2 (seqCocycleProd B N j) u‖ := by
  have hδ_pos : 0 < δ := h.2.2.1.1
  let s : Vec2ℂ := unitVec (Es j)
  have hdom := h.2.1.2.2 j u s hu_mem hu (unitVec_mem _) (unitVec_norm _)
  have hs_le_u : ‖op2 (seqCocycleProd B N j) s‖ ≤ ‖op2 (seqCocycleProd B N j) u‖ := by
    nlinarith [h.2.1.2.1, norm_nonneg (op2 (seqCocycleProd B N j) s)]
  have hdet_eq : 2 * ‖detCols u s‖ = chordalDist (Eu j) (Es j) := by
    have h1 := mk_eq_of_mem_submodule hu_mem (fun h0 ↦ by simp [h0] at hu)
    have h2 := mk_eq_of_mem_submodule (unitVec_mem (Es j)) (unitVec_ne_zero _)
    conv_rhs => rw [← h1, ← h2]
    rw [chordalDist_mk, hu, unitVec_norm, mul_one, div_one]
  have hnorm_le : ‖seqCocycleProd B N j‖ ≤ (4 / δ) * ‖op2 (seqCocycleProd B N j) u‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact opNorm_le_of_basis_bound hδ_pos hu (unitVec_norm _) (by linarith [h.2.2.1.2 j])
      le_rfl hs_le_u
  have hc := (h.2.2.2.2 j).trans hnorm_le
  have hmul : (4 / δ) * ‖op2 (seqCocycleProd B N j) u‖ * δ =
      4 * ‖op2 (seqCocycleProd B N j) u‖ := by field_simp [hδ_pos.ne']
  nlinarith [mul_le_mul_of_nonneg_right hc hδ_pos.le]

/-- Iteration of dominated splitting: for any $k \ge 1$, step $kN$ has domination factor
$\lambda^k$ and norm lower bound $(c \delta / 4)^k$. -/
theorem IsSeqDominatedSplittingFor.domination_mul {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    {N : ℕ} {lam δ c : ℝ} (h : IsSeqDominatedSplittingFor B Eu Es N lam δ c)
    {k : ℕ} (hk : 1 ≤ k) :
    IsSeqDominatedSplittingFor B Eu Es (k * N) (lam ^ k) δ ((c * δ / 4) ^ k) := by
  have hlam : 1 < lam := h.2.1.2.1; have hδ : 0 < δ := h.2.2.1.1; have hc : 0 < c := h.2.2.2.1
  have hkey : ∀ m ≥ 1, ∀ j u s, u ∈ (Eu j).submodule → ‖u‖ = 1 →
      s ∈ (Es j).submodule → ‖s‖ = 1 →
      lam ^ m * ‖op2 (seqCocycleProd B (m * N) j) s‖ < ‖op2 (seqCocycleProd B (m * N) j) u‖ ∧
      (c * δ / 4) ^ m ≤ ‖op2 (seqCocycleProd B (m * N) j) u‖ := by
    intro m hm; induction m with
    | zero => omega
    | succ m ih =>
      intro j u s hu_mem hu hs_mem hs
      by_cases hm0 : m = 0
      · subst hm0
        simpa using ⟨h.2.1.2.2 j u s hu_mem hu hs_mem hs, h.norm_apply_unstable_ge j hu_mem hu⟩
      · obtain ⟨hdom_m, hge_m⟩ := ih (Nat.pos_of_ne_zero hm0) j u s hu_mem hu hs_mem hs
        have hsplit : seqCocycleProd B ((m + 1) * N) j =
            seqCocycleProd B N (j + (m * N : ℕ)) * seqCocycleProd B (m * N) j := by
          rw [Nat.add_mul, one_mul, add_comm, seqCocycleProd_add]
        have hu_c : ‖op2 (seqCocycleProd B ((m + 1) * N) j) u‖ =
            ‖op2 (seqCocycleProd B (m * N) j) u‖ *
              ‖op2 (seqCocycleProd B N (j + (m * N : ℕ))) (unitVec (Eu (j + (m * N : ℕ))))‖ :=
          hsplit ▸ norm_apply_comp_of_mem _ _ (h.1.1.apply_mem (m * N) hu_mem)
            (unitVec_mem _) (unitVec_norm _)
        have hs_c : ‖op2 (seqCocycleProd B ((m + 1) * N) j) s‖ =
            ‖op2 (seqCocycleProd B (m * N) j) s‖ *
              ‖op2 (seqCocycleProd B N (j + (m * N : ℕ))) (unitVec (Es (j + (m * N : ℕ))))‖ :=
          hsplit ▸ norm_apply_comp_of_mem _ _ (h.1.2.apply_mem (m * N) hs_mem)
            (unitVec_mem _) (unitVec_norm _)
        have hdom_s := h.2.1.2.2 (j + (m * N : ℕ)) _ _ (unitVec_mem _) (unitVec_norm _)
          (unitVec_mem _) (unitVec_norm _)
        have hge_s := h.norm_apply_unstable_ge (j + (m * N : ℕ)) (unitVec_mem _) (unitVec_norm _)
        have hu_pos : 0 < ‖op2 (seqCocycleProd B (m * N) j) u‖ :=
          lt_of_lt_of_le (by positivity) hge_m
        have hu'_pos : 0 < ‖op2 (seqCocycleProd B N (j + (m * N : ℕ)))
            (unitVec (Eu (j + (m * N : ℕ))))‖ := lt_of_lt_of_le (by positivity) hge_s
        refine ⟨?_, by
          rw [hu_c, pow_succ]; exact mul_le_mul hge_m hge_s (by positivity) hu_pos.le⟩
        rw [hu_c, hs_c, pow_succ]
        calc lam ^ m * lam * (_ * _) = (lam ^ m * _) * (lam * _) := by ring
          _ ≤ (lam ^ m * _) * _ := mul_le_mul_of_nonneg_left hdom_s.le (by positivity)
          _ < _ * _ := mul_lt_mul_of_pos_right hdom_m hu'_pos
  refine ⟨h.1, ⟨Nat.mul_pos hk h.2.1.1, one_lt_pow₀ hlam (by omega),
    fun j u s hu_mem hu hs_mem hs ↦ (hkey k hk j u s hu_mem hu hs_mem hs).1⟩, h.2.2.1,
    ⟨by positivity, fun j ↦ ((hkey k hk j _ _ (unitVec_mem _) (unitVec_norm _) (unitVec_mem _)
      (unitVec_norm _)).2).trans <| by
        rw [← Matrix.l2_opNorm_toEuclideanCLM]
        simpa [unitVec_norm] using ContinuousLinearMap.le_opNorm
          (op2 (seqCocycleProd B (k * N) j)) (unitVec (Eu j))⟩⟩

/-- Without loss of generality, the domination factor $\lambda$ in `HasSeqDominatedSplitting` can
be normalized to $\lambda = 2$. -/
theorem hasSeqDominatedSplitting_iff_lambda_two {B : ℤ → Mat2ℂ} :
    HasSeqDominatedSplitting B ↔
      (∃ M, ∀ j, ‖B j‖ ≤ M) ∧ ∃ Eu Es N δ c, IsSeqDominatedSplittingFor B Eu Es N 2 δ c := by
  refine ⟨?_, fun ⟨hM, Eu, Es, N, δ, c, hds⟩ ↦ ⟨hM, Eu, Es, N, 2, δ, c, hds⟩⟩
  rintro ⟨hM, Eu, Es, N, lam, δ, c, hds⟩
  obtain ⟨k, hk⟩ := exists_pow_gt_of_one_lt hds.2.1.2.1 2
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; norm_num at hk
  have hmul := hds.domination_mul hk1
  refine ⟨hM, Eu, Es, k * N, δ, (c * δ / 4) ^ k, hmul.1,
    ⟨hmul.2.1.1, by norm_num, fun j u s hu_mem hu hs_mem hs ↦
      (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)).trans_lt
        (hmul.2.1.2.2 j u s hu_mem hu hs_mem hs)⟩, hmul.2.2.1, hmul.2.2.2⟩

/-- Under boundedness of $B$ and dominated splitting at step $N$, every positive-length cocycle
product $B_n(j)$ ($n \ge 1$) satisfies a uniform positive norm lower bound $\inf_j \|B_n(j)\| > 0$.
-/
theorem IsSeqDominatedSplittingFor.forall_pos_norm_lower_bound {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    {N : ℕ} {lam δ c : ℝ} (h : IsSeqDominatedSplittingFor B Eu Es N lam δ c)
    {M : ℝ} (hB : ∀ j, ‖B j‖ ≤ M) :
    ∀ n : ℕ, 1 ≤ n → ∃ cₙ > 0, ∀ j : ℤ, cₙ ≤ ‖seqCocycleProd B n j‖ := by
  let M₁ : ℝ := max M 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB₁ : ∀ j, ‖B j‖ ≤ M₁ := fun j ↦ (hB j).trans (le_max_left _ _)
  let η : ℝ := c * δ / (4 * M₁ ^ (N - 1))
  have hη_pos : 0 < η := by have := h.2.2.2.1; have := h.2.2.1.1; positivity
  have hstep : ∀ j : ℤ, η ≤ ‖op2 (B j) (unitVec (Eu j))‖ := fun j ↦ by
    have hge := h.norm_apply_unstable_ge j (unitVec_mem _) (unitVec_norm _)
    have hsplit : seqCocycleProd B N j = seqCocycleProd B (N - 1) (j + 1) * B j := by
      have h1 := seqCocycleProd_add B (N - 1) 1 j
      rw [Nat.sub_add_cancel h.2.1.1, seqCocycleProd_one] at h1; simpa [Int.ofNat_one] using h1
    have hle : ‖op2 (seqCocycleProd B N j) (unitVec (Eu j))‖ ≤
        M₁ ^ (N - 1) * ‖op2 (B j) (unitVec (Eu j))‖ := by
      rw [hsplit, map_mul, mul_apply_eq_comp]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      exact mul_le_mul_of_nonneg_right (norm_seqCocycleProd_le hB₁ hM₁_pos.le _ _) (norm_nonneg _)
    rw [div_le_iff₀ (by positivity)]; linarith
  have hprod : ∀ n : ℕ, ∀ j : ℤ, η ^ n ≤ ‖op2 (seqCocycleProd B n j) (unitVec (Eu j))‖ := by
    intro n; induction n with
    | zero => intro j; simp [unitVec_norm]
    | succ n ih =>
      intro j
      rw [seqCocycleProd_succ, norm_apply_comp_of_mem _ _ (h.1.1.apply_mem n (unitVec_mem _))
        (unitVec_mem _) (unitVec_norm _), pow_succ]
      exact mul_le_mul (ih j) (hstep (j + n)) hη_pos.le (norm_nonneg _)
  intro n _
  refine ⟨η ^ n, pow_pos hη_pos n, fun j ↦ (hprod n j).trans ?_⟩
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  simpa [unitVec_norm] using ContinuousLinearMap.le_opNorm
    (op2 (seqCocycleProd B n j)) (unitVec (Eu j))

/-- Uniqueness of the invariant directions $E^u$ and $E^s$ in a dominated splitting. -/
theorem IsSeqDominatedSplittingFor.unique_directions {B : ℤ → Mat2ℂ}
    {Eu Es Fu Fs : ℤ → CP1} {N₁ N₂ : ℕ} {lam₁ lam₂ δ₁ δ₂ c₁ c₂ : ℝ}
    (h₁ : IsSeqDominatedSplittingFor B Eu Es N₁ lam₁ δ₁ c₁)
    (h₂ : IsSeqDominatedSplittingFor B Fu Fs N₂ lam₂ δ₂ c₂) :
    Eu = Fu ∧ Es = Fs := by
  let N : ℕ := N₁ * N₂; let lam : ℝ := min (lam₁ ^ N₂) (lam₂ ^ N₁)
  have hlam : 1 < lam := lt_min (one_lt_pow₀ h₁.2.1.2.1 h₂.2.1.1.ne')
    (one_lt_pow₀ h₂.2.1.2.1 h₁.2.1.1.ne')
  have hdom₁ : ∀ k ≥ 1, ∀ j, lam ^ k * ‖op2 (seqCocycleProd B (k * N) j) (unitVec (Es j))‖ <
      ‖op2 (seqCocycleProd B (k * N) j) (unitVec (Eu j))‖ := fun k hk j ↦ by
    have hm := h₁.domination_mul (k := k * N₂) (Nat.mul_pos hk h₂.2.1.1)
    rw [show k * N₂ * N₁ = k * N by simp [N]; ring] at hm
    have hpow : lam ^ k ≤ lam₁ ^ (k * N₂) := by
      rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by linarith) (min_le_left _ _) k
    exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans_lt
      (hm.2.1.2.2 j _ _ (unitVec_mem _) (unitVec_norm _) (unitVec_mem _) (unitVec_norm _))
  have hdom₂ : ∀ k ≥ 1, ∀ j, lam ^ k * ‖op2 (seqCocycleProd B (k * N) j) (unitVec (Fs j))‖ <
      ‖op2 (seqCocycleProd B (k * N) j) (unitVec (Fu j))‖ := fun k hk j ↦ by
    have hm := h₂.domination_mul (k := k * N₁) (Nat.mul_pos hk h₁.2.1.1)
    rw [show k * N₁ * N₂ = k * N by simp [N]; ring] at hm
    have hpow : lam ^ k ≤ lam₂ ^ (k * N₁) := by
      rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by linarith) (min_le_right _ _) k
    exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans_lt
      (hm.2.1.2.2 j _ _ (unitVec_mem _) (unitVec_norm _) (unitVec_mem _) (unitVec_norm _))
  have hEs : Es = Fs := by
    funext j
    have hdet_ne : detCols (unitVec (Eu j)) (unitVec (Es j)) ≠ 0 := norm_pos_iff.mp <| by
      linarith [two_mul_norm_detCols_unitVec (Eu j) (Es j), h₁.2.2.1.1, h₁.2.2.1.2 j]
    set a := detCols (unitVec (Fs j)) (unitVec (Es j)) / detCols (unitVec (Eu j)) (unitVec (Es j))
    set b := detCols (unitVec (Eu j)) (unitVec (Fs j)) / detCols (unitVec (Eu j)) (unitVec (Es j))
    set c := detCols (unitVec (Fu j)) (unitVec (Es j)) / detCols (unitVec (Eu j)) (unitVec (Es j))
    set d := detCols (unitVec (Eu j)) (unitVec (Fu j)) / detCols (unitVec (Eu j)) (unitVec (Es j))
    have ha0 : a = 0 := by
      by_contra ha_ne; have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
      obtain ⟨k, hk⟩ := exists_pow_gt_of_one_lt hlam ((‖b‖ + ‖c‖ + ‖d‖ + 1) / ‖a‖)
      set T := op2 (seqCocycleProd B ((k + 1) * N) j)
      have hdom1 := hdom₁ (k + 1) (Nat.succ_pos k) j; have hdom2 := hdom₂ (k + 1) (Nat.succ_pos k) j
      have hTu_pos : 0 < ‖T (unitVec (Eu j))‖ :=
        lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) hdom1
      have hTs_le : ‖T (unitVec (Es j))‖ ≤ ‖T (unitVec (Eu j))‖ := by
        nlinarith [one_le_pow₀ hlam.le (n := k + 1), norm_nonneg (T (unitVec (Es j)))]
      have hTs'_ge : ‖a‖ * ‖T (unitVec (Eu j))‖ - ‖b‖ * ‖T (unitVec (Es j))‖ ≤
          ‖T (unitVec (Fs j))‖ := by
        have hlin : T (unitVec (Fs j)) = a • T (unitVec (Eu j)) + b • T (unitVec (Es j)) := by
          conv_lhs => rw [cramer_expansion hdet_ne (unitVec (Fs j))]
          rw [map_add, map_smul, map_smul]
        rw [hlin]; simpa only [sub_neg_eq_add, norm_neg, norm_smul] using
          norm_sub_norm_le (a • T (unitVec (Eu j))) (-(b • T (unitVec (Es j))))
      have hTu'_le : ‖T (unitVec (Fu j))‖ ≤
          ‖c‖ * ‖T (unitVec (Eu j))‖ + ‖d‖ * ‖T (unitVec (Es j))‖ := by
        have hlin : T (unitVec (Fu j)) = c • T (unitVec (Eu j)) + d • T (unitVec (Es j)) := by
          conv_lhs => rw [cramer_expansion hdet_ne (unitVec (Fu j))]
          rw [map_add, map_smul, map_smul]
        rw [hlin]; exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])
      have h1 : lam ^ (k + 1) * (‖a‖ * ‖T (unitVec (Eu j))‖ - ‖b‖ * ‖T (unitVec (Es j))‖) <
          ‖c‖ * ‖T (unitVec (Eu j))‖ + ‖d‖ * ‖T (unitVec (Es j))‖ :=
        (mul_le_mul_of_nonneg_left hTs'_ge (by positivity)).trans_lt (hdom2.trans_le hTu'_le)
      have h2 : lam ^ (k + 1) * ‖a‖ * ‖T (unitVec (Eu j))‖ <
          (‖b‖ + ‖c‖ + ‖d‖) * ‖T (unitVec (Eu j))‖ := by
        nlinarith [mul_le_mul_of_nonneg_left hdom1.le (norm_nonneg b),
          mul_le_mul_of_nonneg_left hTs_le (norm_nonneg d)]
      have h3 : lam ^ (k + 1) * ‖a‖ < ‖b‖ + ‖c‖ + ‖d‖ := lt_of_mul_lt_mul_right h2 hTu_pos.le
      have h4 : (‖b‖ + ‖c‖ + ‖d‖ + 1) / ‖a‖ < lam ^ (k + 1) :=
        hk.trans_le (by rw [pow_succ]; nlinarith [pow_pos (by linarith : 0 < lam) k])
      linarith [(div_lt_iff₀ ha_pos).mp h4]
    rw [← chordalDist_eq_zero_iff, chordalDist_comm, ← two_mul_norm_detCols_unitVec,
      (div_eq_zero_iff.mp ha0).resolve_right hdet_ne, norm_zero, mul_zero]
  refine ⟨?_, hEs⟩
  funext j; rw [← chordalDist_eq_zero_iff]; refine le_antisymm ?_ (chordalDist_nonneg _ _)
  by_contra hpos; push Not at hpos
  have hδ₁ : 0 < δ₁ := h₁.2.2.1.1; have hδ₂ : 0 < δ₂ := h₂.2.2.1.1
  obtain ⟨k, hk⟩ := exists_pow_gt_of_one_lt hlam
    (max (8 / (δ₁ * δ₂)) (16 / (δ₁ * δ₂ * chordalDist (Eu j) (Fu j))))
  let n : ℕ := (k + 1) * N; let r : ℤ := j - n; have hrn : r + n = j := by simp [r]
  have hdet_ne : detCols (unitVec (Eu r)) (unitVec (Es r)) ≠ 0 := norm_pos_iff.mp <| by
    linarith [two_mul_norm_detCols_unitVec (Eu r) (Es r), h₁.2.2.1.2 r]
  set a := detCols (unitVec (Fu r)) (unitVec (Es r)) / detCols (unitVec (Eu r)) (unitVec (Es r))
  set b := detCols (unitVec (Eu r)) (unitVec (Fu r)) / detCols (unitVec (Eu r)) (unitVec (Es r))
  have ha_ge : δ₂ / 2 ≤ ‖a‖ := by
    rw [norm_div]
    have hnum : δ₂ < 2 * ‖detCols (unitVec (Fu r)) (unitVec (Es r))‖ := by
      rw [two_mul_norm_detCols_unitVec, hEs]; exact h₂.2.2.1.2 r
    exact (by linarith : δ₂ / 2 ≤ ‖detCols (unitVec (Fu r)) (unitVec (Es r))‖ / 1).trans
      (div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.mpr hdet_ne)
        (by simpa [unitVec_norm] using norm_detCols_le (unitVec (Eu r)) (unitVec (Es r))))
  have hb_le : ‖b‖ ≤ 2 / δ₁ := by
    rw [norm_div]
    have hden : δ₁ / 2 < ‖detCols (unitVec (Eu r)) (unitVec (Es r))‖ := by
      linarith [two_mul_norm_detCols_unitVec (Eu r) (Es r), h₁.2.2.1.2 r]
    exact (div_le_div₀ zero_le_one
      (by simpa [unitVec_norm] using norm_detCols_le (unitVec (Eu r)) (unitVec (Fu r)))
      (by positivity) hden.le).trans_eq (by ring)
  set T := op2 (seqCocycleProd B n r)
  have hdom1 : lam ^ (k + 1) * ‖T (unitVec (Es r))‖ < ‖T (unitVec (Eu r))‖ :=
    hdom₁ (k + 1) (Nat.succ_pos k) r
  have hdom2 : lam ^ (k + 1) * ‖T (unitVec (Fs r))‖ < ‖T (unitVec (Fu r))‖ :=
    hdom₂ (k + 1) (Nat.succ_pos k) r
  have hTu_ne : T (unitVec (Eu r)) ≠ 0 := norm_pos_iff.mp <|
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) hdom1
  have hTu'_ne : T (unitVec (Fu r)) ≠ 0 := norm_pos_iff.mp <|
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) hdom2
  have hTu'_exp : T (unitVec (Fu r)) = a • T (unitVec (Eu r)) + b • T (unitVec (Es r)) := by
    conv_lhs => rw [cramer_expansion hdet_ne (unitVec (Fu r))]; rw [map_add, map_smul, map_smul]
  have hEu_mk : Projectivization.mk ℂ (T (unitVec (Eu r))) hTu_ne = Eu j :=
    mk_eq_of_mem_submodule (by rw [← hrn]; exact h₁.1.1.apply_mem n (unitVec_mem _)) hTu_ne
  have hFu_mk : Projectivization.mk ℂ (a • T (unitVec (Eu r)) + b • T (unitVec (Es r)))
      (hTu'_exp ▸ hTu'_ne) = Fu j :=
    mk_eq_of_mem_submodule (by rw [← hTu'_exp, ← hrn]; exact h₂.1.1.apply_mem n (unitVec_mem _)) _
  have hlam_gt : max (8 / (δ₁ * δ₂)) (16 / (δ₁ * δ₂ * chordalDist (Eu j) (Fu j))) <
      lam ^ (k + 1) := hk.trans_le (by rw [pow_succ]; nlinarith [pow_pos (by linarith : 0 < lam) k])
  have hlam_pos : 0 < lam ^ (k + 1) := pow_pos (by linarith) _
  have hβΛ : (2 / δ₁) / lam ^ (k + 1) ≤ (δ₂ / 2) / 2 := by
    rw [div_le_iff₀ hlam_pos, div_le_iff₀ hδ₁]
    have hlt := (div_lt_iff₀ (mul_pos hδ₁ hδ₂)).mp ((le_max_left _ _).trans_lt hlam_gt)
    exact (by linarith [hlt] : (2 : ℝ) ≤ lam ^ (k + 1) * (δ₁ * δ₂) / 4).trans_eq (by ring)
  have hdist := chordalDist_le_of_domination (by positivity : 0 < δ₂ / 2) ha_ge hb_le hlam_pos
    hβΛ hdom1 hTu_ne (hTu'_exp ▸ hTu'_ne)
  rw [hEu_mk, hFu_mk] at hdist
  have hEq : 4 * (2 / δ₁) / (δ₂ / 2 * lam ^ (k + 1)) = 16 / (δ₁ * δ₂ * lam ^ (k + 1)) := by
    field_simp [hδ₁.ne', hδ₂.ne', hlam_pos.ne']; ring
  have hcontra : 16 / (δ₁ * δ₂ * lam ^ (k + 1)) < chordalDist (Eu j) (Fu j) := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ (mul_pos (mul_pos hδ₁ hδ₂) hpos)).mp ((le_max_right _ _).trans_lt hlam_gt)
    linarith
  linarith

/-- Shifting a sequence $j \mapsto B(j + k)$ preserves dominated splitting with shifted invariant
lines $j \mapsto E^u(j + k)$ and $j \mapsto E^s(j + k)$. -/
theorem HasSeqDominatedSplitting.shift {B : ℤ → Mat2ℂ} (hB : HasSeqDominatedSplitting B) (k : ℤ) :
    HasSeqDominatedSplitting (fun j ↦ B (j + k)) := by
  rcases hB with ⟨⟨M, hM⟩, Eu, Es, N, lam, δ, c, hds⟩
  have hprod : ∀ n : ℕ, ∀ j : ℤ, seqCocycleProd (fun i ↦ B (i + k)) n j =
      seqCocycleProd B n (j + k) := fun n j ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [seqCocycleProd_succ, seqCocycleProd_succ, ih, show j + (n : ℤ) + k = j + k + n by ring]
  refine ⟨⟨M, fun j ↦ hM (j + k)⟩, fun j ↦ Eu (j + k), fun j ↦ Es (j + k), N, lam, δ, c,
    ⟨fun j ↦ by simpa [add_right_comm] using hds.1.1 (j + k),
      fun j ↦ by simpa [add_right_comm] using hds.1.2 (j + k)⟩,
    ⟨hds.2.1.1, hds.2.1.2.1, fun j u s hu_m hu hs_m hs ↦ by
      rw [hprod]; exact hds.2.1.2.2 (j + k) u s hu_m hu hs_m hs⟩,
    ⟨hds.2.2.1.1, fun j ↦ hds.2.2.1.2 (j + k)⟩,
    ⟨hds.2.2.2.1, fun j ↦ by rw [hprod]; exact hds.2.2.2.2 (j + k)⟩⟩

private lemma det_inv_ne_zero {A : Mat2ℂ} (hA : A.det ≠ 0) : A⁻¹.det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_of_isUnit (isUnit_iff_ne_zero.mpr hA)]
  exact Units.ne_zero _

private lemma inv_inv_of_det_ne_zero {A : Mat2ℂ} (hA : A.det ≠ 0) : A⁻¹⁻¹ = A :=
  Matrix.nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)

private lemma mem_projAct_inv_submodule {A : Mat2ℂ} (hA : A.det ≠ 0) (p : CP1) {v : Vec2ℂ} :
    v ∈ (projAct A⁻¹ p (projAct_cond_of_det_ne_zero (det_inv_ne_zero hA) p)).submodule ↔
      op2 A v ∈ p.submodule := by
  have hp_mk := mk_eq_of_mem_submodule (unitVec_mem p) (unitVec_ne_zero p)
  have hproj : projAct A⁻¹ p (projAct_cond_of_det_ne_zero (det_inv_ne_zero hA) p) =
      Projectivization.mk ℂ (op2 A⁻¹ (unitVec p))
        (projAct_cond_of_det_ne_zero (det_inv_ne_zero hA) p _ (unitVec_mem p)
          (unitVec_ne_zero p)) := by conv_lhs => rw [← hp_mk]; exact projAct_mk _ _ _ _
  have hmi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA)
  have him : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)
  have hp_span : p.submodule = ℂ ∙ unitVec p := by
    conv_lhs => rw [← hp_mk]
    exact Projectivization.submodule_mk _ _
  rw [hproj, Projectivization.submodule_mk, Submodule.mem_span_singleton, hp_span,
    Submodule.mem_span_singleton]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩⟩
  · rw [← ht, map_smul, ← mul_apply_eq_comp, ← map_mul, hmi, map_one, one_apply_eq_self]
  · rw [← map_smul, ht, ← mul_apply_eq_comp, ← map_mul, him, map_one, one_apply_eq_self]

private lemma isSeqDominatedSplittingFor_conj {B D : ℤ → Mat2ℂ} {C : ℝ} {Eu Es : ℤ → CP1}
    {N : ℕ} {lam δ c : ℝ} (hC : 0 < C) (hD_det : ∀ j, (D j).det ≠ 0)
    (hD_le : ∀ j, ‖D j‖ ≤ C) (hDinv_le : ∀ j, ‖(D j)⁻¹‖ ≤ C)
    (hds : IsSeqDominatedSplittingFor B Eu Es N lam δ c) :
    ∃ k ≥ 1, IsSeqDominatedSplittingFor (fun j ↦ (D (j + 1))⁻¹ * B j * D j)
      (fun j ↦ projAct (D j)⁻¹ (Eu j) (projAct_cond_of_det_ne_zero (det_inv_ne_zero (hD_det j)) _))
      (fun j ↦ projAct (D j)⁻¹ (Es j) (projAct_cond_of_det_ne_zero (det_inv_ne_zero (hD_det j)) _))
      (k * N) 2 (δ / (2 * C ^ 4)) ((c * δ / 4) ^ k / C ^ 2) := by
  let B' : ℤ → Mat2ℂ := fun j ↦ (D (j + 1))⁻¹ * B j * D j
  have hmi : ∀ j, D j * (D j)⁻¹ = 1 := fun j ↦
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hD_det j))
  have him : ∀ j, (D j)⁻¹ * D j = 1 := fun j ↦
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hD_det j))
  have hprod : ∀ n : ℕ, ∀ j : ℤ,
      seqCocycleProd B' n j = (D (j + n))⁻¹ * seqCocycleProd B n j * D j := fun n j ↦ by
    induction n with
    | zero => simp [him]
    | succ n ih =>
      rw [seqCocycleProd_succ, seqCocycleProd_succ, ih]
      simp only [B', show j + ((n + 1 : ℕ) : ℤ) = j + (n : ℤ) + 1 by push_cast; ring,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (D (j + n)) (D (j + n))⁻¹, hmi, Matrix.one_mul]
  have hinv_F : ∀ (E : ℤ → CP1), IsSubspaceInvariant B E → IsSubspaceInvariant B'
      (fun j ↦ projAct (D j)⁻¹ (E j)
        (projAct_cond_of_det_ne_zero (det_inv_ne_zero (hD_det j)) _)) :=
    fun E hE j x hx ↦ by
      rcases Submodule.mem_map.mp hx with ⟨v, hv, rfl⟩
      rw [mem_projAct_inv_submodule (hD_det j)] at hv
      rw [mem_projAct_inv_submodule (hD_det (j + 1))]
      have hact : op2 (D (j + 1)) ((op2 (B' j)).toLinearMap v) = op2 (B j) (op2 (D j) v) := by
        change op2 (D (j + 1)) (op2 (B' j) v) = _
        rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
        congr 1; simp only [B', ← Matrix.mul_assoc, hmi, Matrix.one_mul]
      rw [hact]; exact hE j (Submodule.mem_map_of_mem hv)
  obtain ⟨k, hk⟩ := exists_pow_gt_of_one_lt hds.2.1.2.1 (2 * C ^ 4)
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; have h1C : 1 ≤ C := by
      have : (1 : ℝ) ≤ ‖D 0‖ * ‖(D 0)⁻¹‖ := by
        rw [show (1 : ℝ) = ‖(1 : Mat2ℂ)‖ by
            rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one, norm_one],
          ← hmi 0]; exact Matrix.l2_opNorm_mul _ _
      nlinarith [mul_le_mul (hD_le 0) (hDinv_le 0) (norm_nonneg _) hC.le]
    nlinarith [pow_le_pow_left₀ zero_le_one h1C 4]
  have hmul := hds.domination_mul hk1
  have hD_op : ∀ j (v : Vec2ℂ), ‖op2 (D j) v‖ ≤ C * ‖v‖ ∧ ‖v‖ / C ≤ ‖op2 (D j) v‖ := fun j v ↦
    ⟨(ContinuousLinearMap.le_opNorm _ _).trans (by
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      exact mul_le_mul_of_nonneg_right (hD_le j) (norm_nonneg _)),
     (div_le_iff₀ hC).mpr <| by
      have h1 : ‖v‖ = ‖op2 (D j)⁻¹ (op2 (D j) v)‖ := by
        rw [← mul_apply_eq_comp, ← map_mul, him, map_one, one_apply_eq_self]
      have h2 : ‖op2 (D j)⁻¹ (op2 (D j) v)‖ ≤ C * ‖op2 (D j) v‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (by
          rw [Matrix.l2_opNorm_toEuclideanCLM]
          exact mul_le_mul_of_nonneg_right (hDinv_le j) (norm_nonneg _))
      linarith⟩
  have hDi_op : ∀ j (v : Vec2ℂ), ‖op2 (D j)⁻¹ v‖ ≤ C * ‖v‖ ∧ ‖v‖ / C ≤ ‖op2 (D j)⁻¹ v‖ := fun j v ↦
    ⟨(ContinuousLinearMap.le_opNorm _ _).trans (by
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      exact mul_le_mul_of_nonneg_right (hDinv_le j) (norm_nonneg _)),
     (div_le_iff₀ hC).mpr <| by
      have h1 : ‖v‖ = ‖op2 (D j) (op2 (D j)⁻¹ v)‖ := by
        rw [← mul_apply_eq_comp, ← map_mul, hmi, map_one, one_apply_eq_self]
      linarith [(hD_op j (op2 (D j)⁻¹ v)).1]⟩
  have hδ : 0 < δ := hds.2.2.1.1; have hc : 0 < c := hds.2.2.2.1
  refine ⟨k, hk1, ⟨hinv_F Eu hds.1.1, hinv_F Es hds.1.2⟩, ⟨hmul.2.1.1, by norm_num, ?_⟩,
    ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
  · intro j u s hu_m hu hs_m hs
    rw [mem_projAct_inv_submodule (hD_det j)] at hu_m hs_m
    have hDu_pos : 0 < ‖op2 (D j) u‖ := lt_of_lt_of_le (by rw [hu]; positivity) (hD_op j u).2
    have hDs_pos : 0 < ‖op2 (D j) s‖ := lt_of_lt_of_le (by rw [hs]; positivity) (hD_op j s).2
    let u₁ : Vec2ℂ := ((‖op2 (D j) u‖ : ℂ)⁻¹) • op2 (D j) u
    let s₁ : Vec2ℂ := ((‖op2 (D j) s‖ : ℂ)⁻¹) • op2 (D j) s
    have hu₁_n : ‖u₁‖ = 1 := by
      dsimp only [u₁]; rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hDu_pos.le,
        inv_mul_cancel₀ hDu_pos.ne']
    have hs₁_n : ‖s₁‖ = 1 := by
      dsimp only [s₁]; rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hDs_pos.le,
        inv_mul_cancel₀ hDs_pos.ne']
    have hdom := hmul.2.1.2.2 j u₁ s₁ (Submodule.smul_mem _ _ hu_m) hu₁_n
      (Submodule.smul_mem _ _ hs_m) hs₁_n
    have hB's_le : ‖op2 (seqCocycleProd B' (k * N) j) s‖ ≤
        C ^ 2 * ‖op2 (seqCocycleProd B (k * N) j) s₁‖ := by
      rw [hprod, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
      refine (hDi_op _ _).1.trans ?_
      have hBs : ‖op2 (seqCocycleProd B (k * N) j) (op2 (D j) s)‖ =
          ‖op2 (D j) s‖ * ‖op2 (seqCocycleProd B (k * N) j) s₁‖ := by
        dsimp only [s₁]; rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hDs_pos.le, mul_inv_cancel_left₀ hDs_pos.ne']
      rw [hBs, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((hD_op j s).1.trans_eq (by rw [hs, mul_one])) (norm_nonneg _)) hC.le
    have hB'u_ge : ‖op2 (seqCocycleProd B (k * N) j) u₁‖ / C ^ 2 ≤
        ‖op2 (seqCocycleProd B' (k * N) j) u‖ := by
      rw [hprod, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
      refine le_trans ?_ (hDi_op _ _).2
      have hBu : ‖op2 (seqCocycleProd B (k * N) j) (op2 (D j) u)‖ =
          ‖op2 (D j) u‖ * ‖op2 (seqCocycleProd B (k * N) j) u₁‖ := by
        dsimp only [u₁]; rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hDu_pos.le, mul_inv_cancel_left₀ hDu_pos.ne']
      rw [hBu, show ‖op2 (seqCocycleProd B (k * N) j) u₁‖ / C ^ 2 =
        (1 / C) * ‖op2 (seqCocycleProd B (k * N) j) u₁‖ / C by field_simp [hC.ne']]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by simpa [hu] using (hD_op j u).2) (norm_nonneg _)) hC.le
    calc 2 * ‖op2 (seqCocycleProd B' (k * N) j) s‖
        ≤ 2 * (C ^ 2 * ‖op2 (seqCocycleProd B (k * N) j) s₁‖) := by linarith
      _ = (2 * C ^ 4 * ‖op2 (seqCocycleProd B (k * N) j) s₁‖) / C ^ 2 := by
          field_simp [hC.ne']
      _ < ‖op2 (seqCocycleProd B (k * N) j) u₁‖ / C ^ 2 := div_lt_div_of_pos_right
          ((mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)).trans_lt hdom) (sq_pos_of_pos hC)
      _ ≤ ‖op2 (seqCocycleProd B' (k * N) j) u‖ := hB'u_ge
  · intro j
    have hdet_ge : 1 / C ^ 2 ≤ ‖(D j)⁻¹.det‖ := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_of_isUnit (isUnit_iff_ne_zero.mpr (hD_det j)),
        Units.val_inv_eq_inv_val, IsUnit.unit_spec, norm_inv, one_div]
      exact inv_anti₀ (norm_pos_iff.mpr (hD_det j))
        ((norm_det_le_sq_norm (D j)).trans (pow_le_pow_left₀ (norm_nonneg _) (hD_le j) 2))
    have hbd := (chordalDist_projAct_bounds (by positivity : 0 < 1 / C ^ 2) hdet_ge (hDinv_le j)
      (Eu j) (Es j) (projAct_cond_of_det_ne_zero (det_inv_ne_zero (hD_det j)) (Eu j))
      (projAct_cond_of_det_ne_zero (det_inv_ne_zero (hD_det j)) (Es j))).1
    have hsep : δ / (2 * C ^ 4) < (1 / C ^ 2 / C ^ 2) * chordalDist (Eu j) (Es j) := by
      rw [show 1 / C ^ 2 / C ^ 2 = 1 / C ^ 4 by field_simp [hC.ne'], one_div, inv_mul_eq_div]
      calc δ / (2 * C ^ 4) < δ / C ^ 4 := by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith [hds.2.2.1.1, pow_pos hC 4]
        _ < chordalDist (Eu j) (Es j) / C ^ 4 :=
            div_lt_div_of_pos_right (hds.2.2.1.2 j) (pow_pos hC 4)
    exact hsep.trans_le hbd
  · intro j
    have hBn : seqCocycleProd B (k * N) j = D (j + (k * N : ℕ)) * seqCocycleProd B' (k * N) j *
        (D j)⁻¹ := by
      rw [hprod]; simp only [Matrix.mul_assoc, hmi, Matrix.mul_one]
      rw [← Matrix.mul_assoc (D (j + (k * N : ℕ))), hmi, Matrix.one_mul]
    have hle : ‖seqCocycleProd B (k * N) j‖ ≤ C ^ 2 * ‖seqCocycleProd B' (k * N) j‖ := by
      rw [hBn]
      calc ‖_ * _ * _‖ ≤ ‖D (j + (k * N : ℕ)) * seqCocycleProd B' (k * N) j‖ * ‖(D j)⁻¹‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ (‖D (j + (k * N : ℕ))‖ * ‖seqCocycleProd B' (k * N) j‖) * ‖(D j)⁻¹‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (C * ‖seqCocycleProd B' (k * N) j‖) * C := mul_le_mul
            (mul_le_mul_of_nonneg_right (hD_le _) (norm_nonneg _)) (hDinv_le j) (norm_nonneg _)
            (by positivity)
        _ = C ^ 2 * ‖seqCocycleProd B' (k * N) j‖ := by ring
    exact (div_le_iff₀ (sq_pos_of_pos hC)).mpr
      (by linarith [(hmul.2.2.2.2 j).trans hle])

/-- Bounded invertible conjugacy preserves dominated splitting: if $D : \mathbb{Z} \to
\mathrm{GL}(2, \mathbb{C})$ satisfies $\|D(j)\| \le C$ and $\|D(j)^{-1}\| \le C$, then $B$ admits
a dominated splitting if and only if $j \mapsto D(j + 1)^{-1} B(j) D(j)$ does. -/
theorem HasSeqDominatedSplitting.conj {B D : ℤ → Mat2ℂ} {C : ℝ} (hC : 0 < C)
    (hD_det : ∀ j, (D j).det ≠ 0) (hD_le : ∀ j, ‖D j‖ ≤ C) (hDinv_le : ∀ j, ‖(D j)⁻¹‖ ≤ C) :
    HasSeqDominatedSplitting B ↔ HasSeqDominatedSplitting (fun j ↦ (D (j + 1))⁻¹ * B j * D j) := by
  have hfwd : ∀ (B₀ D₀ : ℤ → Mat2ℂ), (∀ j, (D₀ j).det ≠ 0) → (∀ j, ‖D₀ j‖ ≤ C) →
      (∀ j, ‖(D₀ j)⁻¹‖ ≤ C) → HasSeqDominatedSplitting B₀ →
      HasSeqDominatedSplitting (fun j ↦ (D₀ (j + 1))⁻¹ * B₀ j * D₀ j) := by
    rintro B₀ D₀ hdet hle hinv ⟨⟨M, hM⟩, Eu, Es, N, lam, δ, c, hds⟩
    obtain ⟨k, _, hds'⟩ := isSeqDominatedSplittingFor_conj hC hdet hle hinv hds
    refine ⟨⟨C * max M 0 * C, fun j ↦ ?_⟩, _, _, _, _, _, _, hds'⟩
    calc ‖_ * _ * _‖ ≤ ‖(D₀ (j + 1))⁻¹ * B₀ j‖ * ‖D₀ j‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(D₀ (j + 1))⁻¹‖ * ‖B₀ j‖) * ‖D₀ j‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (C * max M 0) * C := mul_le_mul
          (mul_le_mul (hinv _) ((hM j).trans (le_max_left _ _)) (norm_nonneg _) hC.le)
          (hle j) (norm_nonneg _) (by positivity)
  refine ⟨hfwd B D hD_det hD_le hDinv_le, fun hB' ↦ ?_⟩
  have hback := hfwd _ (fun j ↦ (D j)⁻¹) (fun j ↦ det_inv_ne_zero (hD_det j)) hDinv_le
    (fun j ↦ by rw [inv_inv_of_det_ne_zero (hD_det j)]; exact hD_le j) hB'
  have heq : (fun j ↦ ((D (j + 1))⁻¹)⁻¹ * ((D (j + 1))⁻¹ * B j * D j) * (D j)⁻¹) = B := by
    funext j; rw [inv_inv_of_det_ne_zero (hD_det (j + 1))]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hD_det j)),
      Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hD_det (j + 1))),
      Matrix.one_mul]
  rwa [heq] at hback

private lemma block_seqCocycleProd_eq {B : ℤ → Mat2ℂ} (N : ℕ) (m : ℤ) (k : ℕ) (j : ℤ) :
    seqCocycleProd (fun i ↦ seqCocycleProd B N (i * N + m)) k j =
      seqCocycleProd B (k * N) (j * N + m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [seqCocycleProd_succ, ih, Nat.succ_mul, add_comm (k * N) N, seqCocycleProd_add]
    congr 2; push_cast; ring

private lemma submodule_eq_span_unitVec (p : CP1) : p.submodule = ℂ ∙ unitVec p := by
  conv_lhs => rw [← mk_eq_of_mem_submodule (unitVec_mem p) (unitVec_ne_zero p)]
  rfl

private lemma seqCocycleProd_shift_comm (B : ℤ → Mat2ℂ) (L : ℕ) (j : ℤ) :
    seqCocycleProd B L (j + 1) * B j = B (j + L) * seqCocycleProd B L j := by
  have hA := seqCocycleProd_add B L 1 j; have hB2 := seqCocycleProd_add B 1 L j
  rw [seqCocycleProd_one, add_comm L 1] at hA; rw [seqCocycleProd_one] at hB2
  simpa using hA.symm.trans hB2

private lemma block_inv_stable {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1} {M₁ δ c₀ : ℝ} {L₀ : ℕ}
    (hL₀ : 0 < L₀) (hM₁ : 0 < M₁) (hB₁ : ∀ j, ‖B j‖ ≤ M₁) (hδ : 0 < δ) (hc₀ : 0 < c₀)
    (hsep : ∀ j, δ < chordalDist (Eu j) (Es j))
    (hdom : ∀ p ≥ 1, ∀ j, (2 : ℝ) ^ p * ‖op2 (seqCocycleProd B (p * L₀) j) (unitVec (Es j))‖ <
      ‖op2 (seqCocycleProd B (p * L₀) j) (unitVec (Eu j))‖)
    (hinv : ∀ p j, op2 (seqCocycleProd B (p * L₀) j) (unitVec (Eu j)) ∈
      (Eu (j + (p * L₀ : ℕ))).submodule)
    (hge : ∀ j, c₀ * δ / 4 ≤ ‖op2 (seqCocycleProd B L₀ j) (unitVec (Eu j))‖) :
    IsSubspaceInvariant B Es := fun j x hx ↦ by
  rcases Submodule.mem_map.mp hx with ⟨v, hv, rfl⟩
  rw [submodule_eq_span_unitVec, Submodule.mem_span_singleton] at hv; rcases hv with ⟨t, rfl⟩
  rw [map_smul]; refine Submodule.smul_mem _ _ ?_
  have hdet_ne : detCols (unitVec (Eu (j + 1))) (unitVec (Es (j + 1))) ≠ 0 := norm_pos_iff.mp <| by
    linarith [two_mul_norm_detCols_unitVec (Eu (j + 1)) (Es (j + 1)), hsep (j + 1)]
  set a := detCols (op2 (B j) (unitVec (Es j))) (unitVec (Es (j + 1))) /
    detCols (unitVec (Eu (j + 1))) (unitVec (Es (j + 1)))
  set b := detCols (unitVec (Eu (j + 1))) (op2 (B j) (unitVec (Es j))) /
    detCols (unitVec (Eu (j + 1))) (unitVec (Es (j + 1)))
  set c := detCols (op2 (B j) (unitVec (Eu j))) (unitVec (Es (j + 1))) /
    detCols (unitVec (Eu (j + 1))) (unitVec (Es (j + 1)))
  set d := detCols (unitVec (Eu (j + 1))) (op2 (B j) (unitVec (Eu j))) /
    detCols (unitVec (Eu (j + 1))) (unitVec (Es (j + 1)))
  have ha0 : a = 0 := by
    by_contra ha_ne; have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
    let C₀ : ℝ := 2 * (‖b‖ + ‖c‖ + ‖d‖ + 1) / ‖a‖
    obtain ⟨p, hp⟩ := exists_pow_gt_of_one_lt (by norm_num : (1 : ℝ) < 2)
      (max C₀ (4 * M₁ ^ L₀ * C₀ / (c₀ * δ)))
    let p' : ℕ := p + 1; let L : ℕ := p' * L₀
    have h2p_gt : max C₀ (4 * M₁ ^ L₀ * C₀ / (c₀ * δ)) < (2 : ℝ) ^ p' :=
      hp.trans_le (by rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) p])
    have h2p_pos : (0 : ℝ) < 2 ^ p' := by positivity
    have hdom1 := hdom p' (Nat.succ_pos p) (j + 1); have hdom0 := hdom p' (Nat.succ_pos p) j
    set T := op2 (seqCocycleProd B L (j + 1)); set S := op2 (seqCocycleProd B L j)
    have hSu_pos : 0 < ‖S (unitVec (Eu j))‖ :=
      lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) hdom0
    have hTu_pos : 0 < ‖T (unitVec (Eu (j + 1)))‖ :=
      lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) hdom1
    have hTs_le : ‖T (unitVec (Es (j + 1)))‖ ≤ ‖T (unitVec (Eu (j + 1)))‖ := by
      nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := p'),
        norm_nonneg (T (unitVec (Es (j + 1))))]
    have hTBs_ge : ‖a‖ * ‖T (unitVec (Eu (j + 1)))‖ - ‖b‖ * ‖T (unitVec (Es (j + 1)))‖ ≤
        ‖T (op2 (B j) (unitVec (Es j)))‖ := by
      have hlin : T (op2 (B j) (unitVec (Es j))) =
          a • T (unitVec (Eu (j + 1))) + b • T (unitVec (Es (j + 1))) := by
        conv_lhs => rw [cramer_expansion hdet_ne (op2 (B j) (unitVec (Es j)))]
        rw [map_add, map_smul, map_smul]
      rw [hlin]; simpa only [sub_neg_eq_add, norm_neg, norm_smul] using
        norm_sub_norm_le (a • T (unitVec (Eu (j + 1)))) (-(b • T (unitVec (Es (j + 1)))))
    have hTBu_le : ‖T (op2 (B j) (unitVec (Eu j)))‖ ≤
        ‖c‖ * ‖T (unitVec (Eu (j + 1)))‖ + ‖d‖ * ‖T (unitVec (Es (j + 1)))‖ := by
      have hlin : T (op2 (B j) (unitVec (Eu j))) =
          c • T (unitVec (Eu (j + 1))) + d • T (unitVec (Es (j + 1))) := by
        conv_lhs => rw [cramer_expansion hdet_ne (op2 (B j) (unitVec (Eu j)))]
        rw [map_add, map_smul, map_smul]
      rw [hlin]; exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])
    have hhalf : ‖a‖ / 2 * ‖T (unitVec (Eu (j + 1)))‖ ≤ ‖T (op2 (B j) (unitVec (Es j)))‖ := by
      have hdiv : ‖b‖ / (2 : ℝ) ^ p' ≤ ‖a‖ / 2 := by
        rw [div_le_iff₀ h2p_pos]
        have := (div_lt_iff₀ ha_pos).mp ((le_max_left _ _).trans_lt h2p_gt)
        nlinarith [norm_nonneg b, norm_nonneg c, norm_nonneg d]
      have hTs : ‖T (unitVec (Es (j + 1)))‖ ≤ ‖T (unitVec (Eu (j + 1)))‖ / (2 : ℝ) ^ p' :=
        (le_div_iff₀ h2p_pos).mpr (by linarith)
      have hb_lt : ‖b‖ * ‖T (unitVec (Es (j + 1)))‖ ≤ ‖a‖ / 2 * ‖T (unitVec (Eu (j + 1)))‖ :=
        calc ‖b‖ * ‖T (unitVec (Es (j + 1)))‖
            ≤ ‖b‖ * (‖T (unitVec (Eu (j + 1)))‖ / (2 : ℝ) ^ p') :=
              mul_le_mul_of_nonneg_left hTs (norm_nonneg _)
          _ = (‖b‖ / (2 : ℝ) ^ p') * ‖T (unitVec (Eu (j + 1)))‖ := by ring
          _ ≤ ‖a‖ / 2 * ‖T (unitVec (Eu (j + 1)))‖ := mul_le_mul_of_nonneg_right hdiv hTu_pos.le
      linarith
    have hBu_le_Bs : ‖T (op2 (B j) (unitVec (Eu j)))‖ ≤ C₀ * ‖T (op2 (B j) (unitVec (Es j)))‖ := by
      have h1 : ‖c‖ * ‖T (unitVec (Eu (j + 1)))‖ + ‖d‖ * ‖T (unitVec (Es (j + 1)))‖ ≤
          (‖b‖ + ‖c‖ + ‖d‖ + 1) * ‖T (unitVec (Eu (j + 1)))‖ := by
        nlinarith [mul_le_mul_of_nonneg_left hTs_le (norm_nonneg d), norm_nonneg b]
      have h2 : (‖b‖ + ‖c‖ + ‖d‖ + 1) * ‖T (unitVec (Eu (j + 1)))‖ =
          C₀ * (‖a‖ / 2 * ‖T (unitVec (Eu (j + 1)))‖) := by simp only [C₀]; field_simp [ha_pos.ne']
      exact (hTBu_le.trans h1).trans (h2 ▸ mul_le_mul_of_nonneg_left hhalf (by positivity))
    have hBu_eq : ‖T (op2 (B j) (unitVec (Eu j)))‖ =
        ‖S (unitVec (Eu j))‖ * ‖op2 (B (j + L)) (unitVec (Eu (j + L)))‖ := by
      rw [← mul_apply_eq_comp, ← map_mul, seqCocycleProd_shift_comm]
      exact norm_apply_comp_of_mem _ _ (hinv p' j) (unitVec_mem _) (unitVec_norm _)
    have hBs_le : ‖T (op2 (B j) (unitVec (Es j)))‖ ≤ M₁ * ‖S (unitVec (Es j))‖ := by
      rw [← mul_apply_eq_comp, ← map_mul, seqCocycleProd_shift_comm, map_mul, mul_apply_eq_comp]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by
        rw [Matrix.l2_opNorm_toEuclideanCLM]
        exact mul_le_mul_of_nonneg_right (hB₁ _) (norm_nonneg _))
    have hstep_lt : ‖op2 (B (j + L)) (unitVec (Eu (j + L)))‖ < C₀ * M₁ / (2 : ℝ) ^ p' := by
      have hC₀_pos : 0 < C₀ := by positivity
      have h1 : ‖S (unitVec (Eu j))‖ * ‖op2 (B (j + L)) (unitVec (Eu (j + L)))‖ <
          C₀ * M₁ * (‖S (unitVec (Eu j))‖ / (2 : ℝ) ^ p') := by
        have hSs : ‖S (unitVec (Es j))‖ < ‖S (unitVec (Eu j))‖ / (2 : ℝ) ^ p' :=
          (lt_div_iff₀ h2p_pos).mpr (by linarith)
        calc _ = ‖T (op2 (B j) (unitVec (Eu j)))‖ := hBu_eq.symm
          _ ≤ C₀ * (M₁ * ‖S (unitVec (Es j))‖) := hBu_le_Bs.trans
              (mul_le_mul_of_nonneg_left hBs_le hC₀_pos.le)
          _ = C₀ * M₁ * ‖S (unitVec (Es j))‖ := by ring
          _ < C₀ * M₁ * (‖S (unitVec (Eu j))‖ / (2 : ℝ) ^ p') :=
              mul_lt_mul_of_pos_left hSs (mul_pos hC₀_pos hM₁)
      have h2 : ‖op2 (B (j + L)) (unitVec (Eu (j + L)))‖ * ‖S (unitVec (Eu j))‖ <
          (C₀ * M₁ / (2 : ℝ) ^ p') * ‖S (unitVec (Eu j))‖ := by
        have hrew : C₀ * M₁ * (‖S (unitVec (Eu j))‖ / (2 : ℝ) ^ p') =
            (C₀ * M₁ / (2 : ℝ) ^ p') * ‖S (unitVec (Eu j))‖ := by ring
        linarith
      exact lt_of_mul_lt_mul_right h2 hSu_pos.le
    have hL₀_split : seqCocycleProd B L₀ (j + L) =
        seqCocycleProd B (L₀ - 1) (j + L + 1) * B (j + L) := by
      have h1 := seqCocycleProd_add B (L₀ - 1) 1 (j + L)
      rw [Nat.sub_add_cancel hL₀, seqCocycleProd_one] at h1; simpa using h1
    have hpow : M₁ ^ (L₀ - 1) * M₁ = M₁ ^ L₀ := by rw [← pow_succ, Nat.sub_add_cancel hL₀]
    have hL₀_lt : ‖op2 (seqCocycleProd B L₀ (j + L)) (unitVec (Eu (j + L)))‖ <
        M₁ ^ L₀ * C₀ / (2 : ℝ) ^ p' := by
      rw [hL₀_split, map_mul, mul_apply_eq_comp]
      have h1 : ‖op2 (seqCocycleProd B (L₀ - 1) (j + L + 1))
            (op2 (B (j + L)) (unitVec (Eu (j + L))))‖ ≤
          M₁ ^ (L₀ - 1) * ‖op2 (B (j + L)) (unitVec (Eu (j + L)))‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (by
          rw [Matrix.l2_opNorm_toEuclideanCLM]
          exact mul_le_mul_of_nonneg_right (norm_seqCocycleProd_le hB₁ hM₁.le (L₀ - 1) _)
            (norm_nonneg _))
      calc _ ≤ M₁ ^ (L₀ - 1) * ‖op2 (B (j + L)) (unitVec (Eu (j + L)))‖ := h1
        _ < M₁ ^ (L₀ - 1) * (C₀ * M₁ / (2 : ℝ) ^ p') :=
            mul_lt_mul_of_pos_left hstep_lt (by positivity)
        _ = M₁ ^ L₀ * C₀ / (2 : ℝ) ^ p' := by rw [← hpow]; ring
    have hgt : M₁ ^ L₀ * C₀ / (2 : ℝ) ^ p' < c₀ * δ / 4 := by
      rw [div_lt_iff₀ h2p_pos]
      have := (div_lt_iff₀ (mul_pos hc₀ hδ)).mp ((le_max_right _ _).trans_lt h2p_gt); linarith
    linarith [hge (j + L)]
  rw [submodule_eq_span_unitVec, Submodule.mem_span_singleton]
  exact ((detCols_eq_zero_iff (unitVec_ne_zero _)).mp
    ((div_eq_zero_iff.mp ha0).resolve_right hdet_ne)).imp fun c hc ↦ hc.symm

private lemma block_inv_unstable {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1} {M₁ δ c₀ : ℝ} {L₀ : ℕ}
    (hL₀ : 0 < L₀) (hM₁ : 0 < M₁) (hB₁ : ∀ j, ‖B j‖ ≤ M₁) (hδ : 0 < δ) (hc₀ : 0 < c₀)
    (hEs_inv : IsSubspaceInvariant B Es) (hsep : ∀ j, δ < chordalDist (Eu j) (Es j))
    (hdom : ∀ p ≥ 1, ∀ j, (2 : ℝ) ^ p * ‖op2 (seqCocycleProd B (p * L₀) j) (unitVec (Es j))‖ <
      ‖op2 (seqCocycleProd B (p * L₀) j) (unitVec (Eu j))‖)
    (hinvU : ∀ p j, op2 (seqCocycleProd B (p * L₀) j) (unitVec (Eu j)) ∈
      (Eu (j + (p * L₀ : ℕ))).submodule)
    (hinvS : ∀ p j, op2 (seqCocycleProd B (p * L₀) j) (unitVec (Es j)) ∈
      (Es (j + (p * L₀ : ℕ))).submodule)
    (hge : ∀ j, c₀ * δ / 4 ≤ ‖op2 (seqCocycleProd B L₀ j) (unitVec (Eu j))‖) :
    IsSubspaceInvariant B Eu := fun j x hx ↦ by
  rcases Submodule.mem_map.mp hx with ⟨v, hv, rfl⟩
  by_cases hBv : op2 (B j) v = 0
  · change op2 (B j) v ∈ (Eu (j + 1)).submodule; rw [hBv]; exact Submodule.zero_mem _
  · suffices hEq : Projectivization.mk ℂ (op2 (B j) v) hBv = Eu (j + 1) by
      rw [← hEq, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
    rw [← chordalDist_eq_zero_iff]; refine le_antisymm ?_ (chordalDist_nonneg _ _)
    by_contra hpos; push Not at hpos
    by_cases hsing : ∃ t : ℕ, (B (j - t)).det = 0
    · let t₀ : ℕ := Nat.find hsing; have ht₀_det := Nat.find_spec hsing
      let p : ℕ := t₀ / L₀ + 1; let L : ℕ := p * L₀; let r : ℤ := j + 1 - L
      have ht₀_lt : t₀ < L := by
        have h1 := Nat.lt_div_mul_add (a := t₀) hL₀
        have h2 : L = t₀ / L₀ * L₀ + L₀ := by simp only [L, p, Nat.add_mul, one_mul]
        omega
      have hBL_det : (seqCocycleProd B L r).det = 0 := by
        rw [det_seqCocycleProd]
        refine Finset.prod_eq_zero (Finset.mem_range.mpr (show L - 1 - t₀ < L by omega)) ?_
        rw [show r + ((L - 1 - t₀ : ℕ) : ℤ) = j - t₀ by simp only [r]; omega]; exact ht₀_det
      have hBL_u_ne : op2 (seqCocycleProd B L r) (unitVec (Eu r)) ≠ 0 :=
        norm_pos_iff.mp (lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _))
          (hdom p (Nat.succ_pos _) r))
      have hBL_u_mem : op2 (seqCocycleProd B L r) (unitVec (Eu r)) ∈ (Eu (j + 1)).submodule := by
        have h1 := hinvU p r; rwa [show r + (L : ℕ) = j + 1 by simp only [r]; omega] at h1
      have hBjL_ne : op2 (seqCocycleProd B L (j - L)) (unitVec (Eu (j - L))) ≠ 0 :=
        norm_pos_iff.mp (lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _))
          (hdom p (Nat.succ_pos _) (j - L)))
      have hBjL_mem : op2 (seqCocycleProd B L (j - L)) (unitVec (Eu (j - L))) ∈
          (Eu j).submodule := by
        have h1 := hinvU p (j - L); rwa [show j - (L : ℤ) + (L : ℕ) = j by omega] at h1
      have hv_span : (Eu j).submodule =
          ℂ ∙ op2 (seqCocycleProd B L (j - L)) (unitVec (Eu (j - L))) := by
        rw [← mk_eq_of_mem_submodule hBjL_mem hBjL_ne]; rfl
      rw [hv_span, Submodule.mem_span_singleton] at hv; obtain ⟨c, rfl⟩ := hv
      have hsp := seqCocycleProd_shift_comm B L (j - L)
      rw [show j - (L : ℤ) + 1 = r by simp only [r]; omega,
        show j - (L : ℤ) + (L : ℕ) = j by omega] at hsp
      have hdet0 : detCols (op2 (B j) (c • op2 (seqCocycleProd B L (j - L)) (unitVec (Eu (j - L)))))
          (op2 (seqCocycleProd B L r) (unitVec (Eu r))) = 0 := by
        rw [map_smul, ← mul_apply_eq_comp, ← map_mul, ← hsp, map_mul, mul_apply_eq_comp,
          detCols_smul_left, detCols_mulVec, hBL_det, zero_mul, mul_zero]
      have hzero : chordalDist (Projectivization.mk ℂ _ hBv) (Eu (j + 1)) = 0 := by
        rw [← mk_eq_of_mem_submodule hBL_u_mem hBL_u_ne, chordalDist_mk, hdet0, norm_zero,
          mul_zero, zero_div]
      linarith
    · push Not at hsing
      rw [submodule_eq_span_unitVec, Submodule.mem_span_singleton] at hv; rcases hv with ⟨t, rfl⟩
      have hBu_ne : op2 (B j) (unitVec (Eu j)) ≠ 0 := fun h0 ↦ hBv (by simp [map_smul, h0])
      have hmk_eq : Projectivization.mk ℂ (op2 (B j) (t • unitVec (Eu j))) hBv =
          Projectivization.mk ℂ (op2 (B j) (unitVec (Eu j))) hBu_ne := by
        rw [Projectivization.mk_eq_mk_iff']; exact ⟨t, (map_smul (op2 (B j)) t _).symm⟩
      rw [hmk_eq] at hpos
      let q : CP1 := Projectivization.mk ℂ (op2 (B j) (unitVec (Eu j))) hBu_ne
      have hdet_q : detCols (unitVec (Eu (j + 1))) (unitVec (Es (j + 1))) ≠ 0 := norm_pos_iff.mp <|
        by linarith [two_mul_norm_detCols_unitVec (Eu (j + 1)) (Es (j + 1)), hsep (j + 1)]
      set α := detCols (unitVec q) (unitVec (Es (j + 1))) /
        detCols (unitVec (Eu (j + 1))) (unitVec (Es (j + 1)))
      set β := detCols (unitVec (Eu (j + 1))) (unitVec q) /
        detCols (unitVec (Eu (j + 1))) (unitVec (Es (j + 1)))
      have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr fun hβ0 ↦ by
        have h0 := (div_eq_zero_iff.mp hβ0).resolve_right hdet_q
        have hzero : chordalDist q (Eu (j + 1)) = 0 := by
          rw [chordalDist_comm, ← two_mul_norm_detCols_unitVec, h0, norm_zero, mul_zero]
        linarith
      let R : ℝ := max (2 * (‖α‖ + 1) / ‖β‖) (64 * M₁ ^ L₀ * (‖α‖ + 1) / (‖β‖ * c₀ * δ ^ 3))
      obtain ⟨p, hp⟩ := exists_pow_gt_of_one_lt (by norm_num : (1 : ℝ) < 2) R
      let p' : ℕ := p + 1; let L : ℕ := p' * L₀; let r : ℤ := j + 1 - L
      have h2p_gt : R < (2 : ℝ) ^ p' :=
        hp.trans_le (by rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) p])
      have h2p_pos : (0 : ℝ) < 2 ^ p' := by positivity
      have hBL_det : (seqCocycleProd B L r).det ≠ 0 := by
        rw [det_seqCocycleProd, Finset.prod_ne_zero_iff]
        intro k hk; rw [Finset.mem_range] at hk
        rw [show r + (k : ℤ) = j - ((L - 1 - k : ℕ) : ℤ) by simp only [r]; omega]
        exact hsing (L - 1 - k)
      set P := op2 (seqCocycleProd B L r); set Pinv := op2 (seqCocycleProd B L r)⁻¹
      have hPPi : ∀ w, P (Pinv w) = w := fun w ↦ by
        rw [← mul_apply_eq_comp, ← map_mul,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hBL_det), map_one, one_apply_eq_self]
      have hPiP : ∀ w, Pinv (P w) = w := fun w ↦ by
        rw [← mul_apply_eq_comp, ← map_mul,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hBL_det), map_one, one_apply_eq_self]
      have hdom_r := hdom p' (Nat.succ_pos p) r
      have hPu_ne : P (unitVec (Eu r)) ≠ 0 :=
        norm_pos_iff.mp (lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) hdom_r)
      have hPs_ne : P (unitVec (Es r)) ≠ 0 :=
        projAct_cond_of_det_ne_zero hBL_det (Es r) _ (unitVec_mem _) (unitVec_ne_zero _)
      have hPu_mem : P (unitVec (Eu r)) ∈ (Eu (j + 1)).submodule := by
        have h1 := hinvU p' r; rwa [show r + (L : ℕ) = j + 1 by simp only [r]; omega] at h1
      have hPs_mem : P (unitVec (Es r)) ∈ (Es (j + 1)).submodule := by
        have h1 := hinvS p' r; rwa [show r + (L : ℕ) = j + 1 by simp only [r]; omega] at h1
      have hPi_norm : ∀ {E₁ E₂ : CP1}, P (unitVec E₁) ∈ E₂.submodule → P (unitVec E₁) ≠ 0 →
          ‖Pinv (unitVec E₂)‖ = ‖P (unitVec E₁)‖⁻¹ ∧ Pinv (unitVec E₂) ∈ E₁.submodule :=
        fun {E₁ E₂} hP hne ↦ by
          have hsp : E₂.submodule = ℂ ∙ P (unitVec E₁) := by
            rw [← mk_eq_of_mem_submodule hP hne]; rfl
          rcases Submodule.mem_span_singleton.mp (hsp ▸ unitVec_mem _) with ⟨t0, ht0⟩
          have h1 : Pinv (unitVec E₂) = t0 • unitVec E₁ := by rw [← ht0, map_smul, hPiP]
          have h2 : ‖t0‖ * ‖P (unitVec E₁)‖ = 1 := by rw [← norm_smul, ht0, unitVec_norm]
          exact ⟨by rw [h1, norm_smul, unitVec_norm, mul_one]; exact eq_inv_of_mul_eq_one_left h2,
            h1 ▸ Submodule.smul_mem _ _ (unitVec_mem _)⟩
      obtain ⟨hPiu_n, _⟩ := hPi_norm hPu_mem hPu_ne
      obtain ⟨hPis_n, hPis_m⟩ := hPi_norm hPs_mem hPs_ne
      have hPinv_dom : (2 : ℝ) ^ p' * ‖Pinv (unitVec (Eu (j + 1)))‖ <
          ‖Pinv (unitVec (Es (j + 1)))‖ := by
        rw [hPiu_n, hPis_n]
        have h1 : (2 : ℝ) ^ p' * ‖P (unitVec (Eu r))‖⁻¹ * ‖P (unitVec (Eu r))‖ <
            ‖P (unitVec (Es r))‖⁻¹ * ‖P (unitVec (Eu r))‖ := by
          rw [mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hPu_ne), mul_one]
          exact (lt_inv_mul_iff₀ (norm_pos_iff.mpr hPs_ne)).mpr (by linarith)
        exact lt_of_mul_lt_mul_right h1 (norm_nonneg _)
      have hPis_ne : Pinv (unitVec (Es (j + 1))) ≠ 0 :=
        norm_pos_iff.mp (lt_of_le_of_lt (mul_nonneg h2p_pos.le (norm_nonneg _)) hPinv_dom)
      have hPiq_ne : Pinv (unitVec q) ≠ 0 := projAct_cond_of_det_ne_zero
        (det_inv_ne_zero hBL_det) q _ (unitVec_mem _) (unitVec_ne_zero _)
      have hPiq_exp : β • Pinv (unitVec (Es (j + 1))) + α • Pinv (unitVec (Eu (j + 1))) =
          Pinv (unitVec q) := by
        rw [add_comm, ← map_smul, ← map_smul, ← map_add, ← cramer_expansion hdet_q (unitVec q)]
      have hdist_r : chordalDist (Es r) (Projectivization.mk ℂ (Pinv (unitVec q)) hPiq_ne) ≤
          4 * (‖α‖ + 1) / (‖β‖ * (2 : ℝ) ^ p') := by
        have hαΛ : (‖α‖ + 1) / (2 : ℝ) ^ p' ≤ ‖β‖ / 2 := by
          rw [div_le_iff₀ h2p_pos]
          have := (div_lt_iff₀ hβ_pos).mp ((le_max_left _ _).trans_lt h2p_gt); linarith
        have hne' : β • Pinv (unitVec (Es (j + 1))) + α • Pinv (unitVec (Eu (j + 1))) ≠ 0 :=
          hPiq_exp.symm ▸ hPiq_ne
        have hd := chordalDist_le_of_domination hβ_pos le_rfl (by linarith : ‖α‖ ≤ ‖α‖ + 1)
          h2p_pos hαΛ hPinv_dom hPis_ne hne'
        rw [mk_eq_of_mem_submodule hPis_m hPis_ne] at hd
        have hmk' : Projectivization.mk ℂ _ hne' =
            Projectivization.mk ℂ (Pinv (unitVec q)) hPiq_ne := by congr 1
        rwa [hmk'] at hd
      have hBr_u_ne : op2 (B (j - L)) (unitVec (Eu (j - L))) ≠ 0 :=
        projAct_cond_of_det_ne_zero (hsing L) (Eu (j - L)) _ (unitVec_mem _) (unitVec_ne_zero _)
      have hBr_u_mem : op2 (B (j - L)) (unitVec (Eu (j - L))) ∈
          (Projectivization.mk ℂ (Pinv (unitVec q)) hPiq_ne).submodule := by
        have hBjL_m : op2 (seqCocycleProd B L (j - L)) (unitVec (Eu (j - L))) ∈
            (Eu j).submodule := by
          have h1 := hinvU p' (j - L); rwa [show j - (L : ℤ) + (L : ℕ) = j by omega] at h1
        rcases Submodule.mem_span_singleton.mp (submodule_eq_span_unitVec (Eu j) ▸ hBjL_m)
          with ⟨tj, htj⟩
        have hBq_m : op2 (B j) (unitVec (Eu j)) ∈ q.submodule := by
          rw [show q = Projectivization.mk ℂ _ hBu_ne from rfl, Projectivization.submodule_mk]
          exact Submodule.mem_span_singleton_self _
        rcases Submodule.mem_span_singleton.mp (submodule_eq_span_unitVec q ▸ hBq_m) with ⟨tq, htq⟩
        have hsp := seqCocycleProd_shift_comm B L (j - L)
        rw [show j - (L : ℤ) + 1 = r by simp only [r]; omega,
          show j - (L : ℤ) + (L : ℕ) = j by omega] at hsp
        rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]; refine ⟨tj * tq, ?_⟩
        have h1 : P (op2 (B (j - L)) (unitVec (Eu (j - L)))) =
            P ((tj * tq) • Pinv (unitVec q)) := by
          rw [← mul_apply_eq_comp, ← map_mul, hsp, map_mul, mul_apply_eq_comp, ← htj,
            map_smul, ← htq, map_smul, hPPi, smul_smul]
        have h2 := congrArg Pinv h1; rw [hPiP, hPiP] at h2; exact h2.symm
      let w₁ : Vec2ℂ := ((‖op2 (B (j - L)) (unitVec (Eu (j - L)))‖ : ℂ)⁻¹) •
        op2 (B (j - L)) (unitVec (Eu (j - L)))
      have hw₁_pos : 0 < ‖op2 (B (j - L)) (unitVec (Eu (j - L)))‖ := norm_pos_iff.mpr hBr_u_ne
      have hw₁_norm : ‖w₁‖ = 1 := by
        dsimp only [w₁]; rw [norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hw₁_pos.le, inv_mul_cancel₀ hw₁_pos.ne']
      have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ by simp [h0] at hw₁_norm
      have hw₁_mk : Projectivization.mk ℂ w₁ hw₁_ne =
          Projectivization.mk ℂ (Pinv (unitVec q)) hPiq_ne := by
        rw [← mk_eq_of_mem_submodule hBr_u_mem hBr_u_ne, Projectivization.mk_eq_mk_iff']
        exact ⟨(‖op2 (B (j - L)) (unitVec (Eu (j - L)))‖ : ℂ)⁻¹, rfl⟩
      have hdet_r : detCols (unitVec (Eu r)) (unitVec (Es r)) ≠ 0 := norm_pos_iff.mp <| by
        linarith [two_mul_norm_detCols_unitVec (Eu r) (Es r), hsep r]
      set μ := detCols w₁ (unitVec (Es r)) / detCols (unitVec (Eu r)) (unitVec (Es r))
      set ν := detCols (unitVec (Eu r)) w₁ / detCols (unitVec (Eu r)) (unitVec (Es r))
      have hμ_le : ‖μ‖ ≤ 4 * (‖α‖ + 1) / (‖β‖ * δ * (2 : ℝ) ^ p') := by
        rw [norm_div]
        have hch : 2 * ‖detCols w₁ (unitVec (Es r))‖ =
            chordalDist (Es r) (Projectivization.mk ℂ (Pinv (unitVec q)) hPiq_ne) := by
          rw [chordalDist_comm, ← hw₁_mk]
          conv_rhs => rw [← mk_eq_of_mem_submodule (unitVec_mem (Es r)) (unitVec_ne_zero _)]
          rw [chordalDist_mk, hw₁_norm, unitVec_norm, mul_one, div_one]
        have hden : δ / 2 < ‖detCols (unitVec (Eu r)) (unitVec (Es r))‖ := by
          linarith [two_mul_norm_detCols_unitVec (Eu r) (Es r), hsep r]
        have hnum : ‖detCols w₁ (unitVec (Es r))‖ ≤ 2 * (‖α‖ + 1) / (‖β‖ * (2 : ℝ) ^ p') := by
          have h1 : 2 * ‖detCols w₁ (unitVec (Es r))‖ ≤
              2 * (2 * (‖α‖ + 1) / (‖β‖ * (2 : ℝ) ^ p')) :=
            (hch.symm ▸ hdist_r).trans_eq (by ring)
          linarith [h1]
        calc _ ≤ (2 * (‖α‖ + 1) / (‖β‖ * (2 : ℝ) ^ p')) / (δ / 2) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden.le
          _ = 4 * (‖α‖ + 1) / (‖β‖ * δ * (2 : ℝ) ^ p') := by
              field_simp [hβ_pos.ne', hδ.ne', h2p_pos.ne']; norm_num
      let j' : ℤ := j - L + (L₀ : ℕ)
      have hsp_L₀ : seqCocycleProd B L₀ (j - L) = seqCocycleProd B (L₀ - 1) r * B (j - L) := by
        have h1 := seqCocycleProd_add B (L₀ - 1) 1 (j - L)
        rw [Nat.sub_add_cancel hL₀, seqCocycleProd_one,
          show j - (L : ℤ) + (1 : ℕ) = r by simp only [r]; omega] at h1
        exact h1
      have hQw₁_mem : op2 (seqCocycleProd B (L₀ - 1) r) w₁ ∈ (Eu j').submodule := by
        have h1 : op2 (seqCocycleProd B (L₀ - 1) r) w₁ =
            ((‖op2 (B (j - L)) (unitVec (Eu (j - L)))‖ : ℂ)⁻¹) •
              op2 (seqCocycleProd B L₀ (j - L)) (unitVec (Eu (j - L))) := by
          rw [hsp_L₀, map_mul, mul_apply_eq_comp, ← map_smul]
        rw [h1]; exact Submodule.smul_mem _ _ (by simpa using hinvU 1 (j - L))
      have hQs_mem : op2 (seqCocycleProd B (L₀ - 1) r) (unitVec (Es r)) ∈ (Es j').submodule := by
        have h1 := hEs_inv.apply_mem (L₀ - 1) (unitVec_mem (Es r))
        rwa [show r + ((L₀ - 1 : ℕ) : ℤ) = j' by simp only [r, j']; omega] at h1
      have hdet_Qw₁_eq : detCols (op2 (seqCocycleProd B (L₀ - 1) r) w₁) (unitVec (Es j')) =
          μ * detCols (op2 (seqCocycleProd B (L₀ - 1) r) (unitVec (Eu r))) (unitVec (Es j')) := by
        have hzero_s : detCols (op2 (seqCocycleProd B (L₀ - 1) r) (unitVec (Es r)))
            (unitVec (Es j')) = 0 := by
          rcases Submodule.mem_span_singleton.mp (submodule_eq_span_unitVec (Es j') ▸ hQs_mem)
            with ⟨t', ht'⟩
          rw [← ht', detCols_smul_left, detCols_self, mul_zero]
        have hlin : op2 (seqCocycleProd B (L₀ - 1) r) w₁ =
            μ • op2 (seqCocycleProd B (L₀ - 1) r) (unitVec (Eu r)) +
            ν • op2 (seqCocycleProd B (L₀ - 1) r) (unitVec (Es r)) := by
          conv_lhs => rw [cramer_expansion hdet_r w₁]; rw [map_add, map_smul, map_smul]
        rw [hlin, detCols_add_left, detCols_smul_left, detCols_smul_left, hzero_s, mul_zero,
          add_zero]
      have hQw₁_ge : c₀ * δ / (4 * M₁) ≤ ‖op2 (seqCocycleProd B (L₀ - 1) r) w₁‖ := by
        have h1 : ‖op2 (seqCocycleProd B L₀ (j - L)) (unitVec (Eu (j - L)))‖ =
            ‖op2 (B (j - L)) (unitVec (Eu (j - L)))‖ *
              ‖op2 (seqCocycleProd B (L₀ - 1) r) w₁‖ := by
          rw [hsp_L₀, map_mul, mul_apply_eq_comp]
          dsimp only [w₁]; rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hw₁_pos.le, mul_inv_cancel_left₀ hw₁_pos.ne']
        have hBr_le : ‖op2 (B (j - L)) (unitVec (Eu (j - L)))‖ ≤ M₁ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (by rw [Matrix.l2_opNorm_toEuclideanCLM, unitVec_norm, mul_one]; exact hB₁ _)
        have hle := mul_le_mul_of_nonneg_right hBr_le
          (norm_nonneg (op2 (seqCocycleProd B (L₀ - 1) r) w₁))
        rw [div_le_iff₀ (by positivity)]; linarith [hge (j - L)]
      have hQw₁_ne : op2 (seqCocycleProd B (L₀ - 1) r) w₁ ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hQw₁_ge)
      have hdet_ge : (δ / 2) * (c₀ * δ / (4 * M₁)) ≤
          ‖detCols (op2 (seqCocycleProd B (L₀ - 1) r) w₁) (unitVec (Es j'))‖ := by
        have hch : 2 * ‖detCols (op2 (seqCocycleProd B (L₀ - 1) r) w₁) (unitVec (Es j'))‖ /
            (‖op2 (seqCocycleProd B (L₀ - 1) r) w₁‖ * 1) = chordalDist (Eu j') (Es j') := by
          conv_rhs =>
            rw [← mk_eq_of_mem_submodule hQw₁_mem hQw₁_ne,
              ← mk_eq_of_mem_submodule (unitVec_mem (Es j')) (unitVec_ne_zero _)]
          rw [chordalDist_mk, unitVec_norm]
        have hsep' := hsep j'
        rw [← hch, mul_one, lt_div_iff₀ (norm_pos_iff.mpr hQw₁_ne)] at hsep'; nlinarith
      have hdet_le : ‖detCols (op2 (seqCocycleProd B (L₀ - 1) r) w₁) (unitVec (Es j'))‖ ≤
          ‖μ‖ * M₁ ^ (L₀ - 1) := by
        rw [hdet_Qw₁_eq, norm_mul]
        refine mul_le_mul_of_nonneg_left ((norm_detCols_le _ _).trans ?_) (norm_nonneg _)
        rw [unitVec_norm, mul_one]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (by rw [Matrix.l2_opNorm_toEuclideanCLM, unitVec_norm, mul_one]
              exact norm_seqCocycleProd_le hB₁ hM₁.le (L₀ - 1) _)
      have hpow : M₁ ^ (L₀ - 1) * M₁ = M₁ ^ L₀ := by rw [← pow_succ, Nat.sub_add_cancel hL₀]
      have hfinal : c₀ * δ ^ 2 / (8 * M₁) ≤
          4 * (‖α‖ + 1) * M₁ ^ (L₀ - 1) / (‖β‖ * δ * (2 : ℝ) ^ p') := by
        calc c₀ * δ ^ 2 / (8 * M₁) = (δ / 2) * (c₀ * δ / (4 * M₁)) := by ring
          _ ≤ ‖μ‖ * M₁ ^ (L₀ - 1) := hdet_ge.trans hdet_le
          _ ≤ (4 * (‖α‖ + 1) / (‖β‖ * δ * (2 : ℝ) ^ p')) * M₁ ^ (L₀ - 1) :=
              mul_le_mul_of_nonneg_right hμ_le (by positivity)
          _ = 4 * (‖α‖ + 1) * M₁ ^ (L₀ - 1) / (‖β‖ * δ * (2 : ℝ) ^ p') := by ring
      have hcontra : 4 * (‖α‖ + 1) * M₁ ^ (L₀ - 1) / (‖β‖ * δ * (2 : ℝ) ^ p') <
          c₀ * δ ^ 2 / (8 * M₁) := by
        have hR2 := (div_lt_iff₀ (by positivity : 0 < ‖β‖ * c₀ * δ ^ 3)).mp
          ((le_max_right _ _).trans_lt h2p_gt)
        rw [div_lt_div_iff₀ (by positivity) (by positivity),
          show 4 * (‖α‖ + 1) * M₁ ^ (L₀ - 1) * (8 * M₁) = 32 * (‖α‖ + 1) * M₁ ^ L₀ by
            rw [← hpow]; ring,
          show c₀ * δ ^ 2 * (‖β‖ * δ * (2 : ℝ) ^ p') = (2 : ℝ) ^ p' * (‖β‖ * c₀ * δ ^ 3) by ring]
        have hnn : 0 ≤ (‖α‖ + 1) * M₁ ^ L₀ := by positivity
        linarith
      linarith

/-- Block equivalence of dominated splitting: a bounded sequence $B : \mathbb{Z} \to
\mathrm{M}(2, \mathbb{C})$ admits a dominated splitting if and only if there exists $N > 0$ such
that every block subsequence $j \mapsto B_N(jN + m)$ ($m \in \mathrm{Fin}\,N$) admits a dominated
splitting. -/
theorem hasSeqDominatedSplitting_iff_block {B : ℤ → Mat2ℂ} (hB : ∃ M, ∀ j, ‖B j‖ ≤ M) :
    HasSeqDominatedSplitting B ↔
      ∃ N > 0, ∀ m : Fin N, HasSeqDominatedSplitting (fun j ↦ seqCocycleProd B N (j * N + m)) := by
  obtain ⟨M, hM⟩ := hB; have hM0 : 0 ≤ M := (norm_nonneg (B 0)).trans (hM 0)
  constructor
  · rintro ⟨_, Eu, Es, N, lam, δ, c, hds⟩
    refine ⟨N, hds.2.1.1, fun m ↦ ⟨⟨M ^ N, fun j ↦ norm_seqCocycleProd_le hM hM0 N _⟩,
      fun j ↦ Eu (j * N + m), fun j ↦ Es (j * N + m), 1, lam, δ, c,
      ⟨fun j ↦ by simpa [add_mul, one_mul, add_right_comm] using
          hds.1.1.map_seqCocycleProd N (j * N + m),
       fun j ↦ by simpa [add_mul, one_mul, add_right_comm] using
          hds.1.2.map_seqCocycleProd N (j * N + m)⟩,
      ⟨Nat.one_pos, hds.2.1.2.1, fun j u s hu_m hu hs_m hs ↦ by
        rw [seqCocycleProd_one]; exact hds.2.1.2.2 _ u s hu_m hu hs_m hs⟩,
      ⟨hds.2.2.1.1, fun j ↦ hds.2.2.1.2 _⟩,
      ⟨hds.2.2.2.1, fun j ↦ by rw [seqCocycleProd_one]; exact hds.2.2.2.2 _⟩⟩⟩
  · rintro ⟨N, hN, hblock⟩
    classical
    have hN_int : (0 : ℤ) < N := Int.natCast_pos.mpr hN
    let M₁ : ℝ := max M 1
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hB₁ : ∀ j, ‖B j‖ ≤ M₁ := fun j ↦ (hM j).trans (le_max_left _ _)
    choose Eum Esm Km δm cm hdsm using fun m : Fin N ↦
      (hasSeqDominatedSplitting_iff_lambda_two.mp (hblock m)).2
    let K : ℕ := ∏ m : Fin N, Km m
    have hK_pos : 0 < K := Finset.prod_pos fun m _ ↦ (hdsm m).2.1.1
    have hK_ds : ∀ m : Fin N, ∃ c' > 0, IsSeqDominatedSplittingFor
        (fun j ↦ seqCocycleProd B N (j * N + m)) (Eum m) (Esm m) K 2 (δm m) c' := fun m ↦ by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem Km (Finset.mem_univ m)
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 ↦ by subst hq0; simp at hq; omega
      have hmul := (hdsm m).domination_mul hq1; rw [mul_comm, ← hq] at hmul
      refine ⟨_, hmul.2.2.2.1, hmul.1, ⟨hK_pos, by norm_num, fun j u s hu_m hu hs_m hs ↦ ?_⟩,
        hmul.2.2.1, hmul.2.2.2⟩
      exact (mul_le_mul_of_nonneg_right
        ((pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) hq1))
        (norm_nonneg _)).trans_lt (hmul.2.1.2.2 j u s hu_m hu hs_m hs)
    choose cm' hcm'_pos hdsmK using hK_ds
    have hne_fin : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    let δ : ℝ := (Finset.univ.image δm).min' (hne_fin.image _)
    have hδ_pos : 0 < δ := by
      rcases Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image δm) (hne_fin.image _))
        with ⟨m, -, hm⟩
      change 0 < (Finset.univ.image δm).min' _; rw [← hm]; exact (hdsm m).2.2.1.1
    have hδ_le : ∀ m : Fin N, δ ≤ δm m := fun m ↦
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))
    let c₀ : ℝ := (Finset.univ.image cm').min' (hne_fin.image _)
    have hc₀_pos : 0 < c₀ := by
      rcases Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image cm') (hne_fin.image _))
        with ⟨m, -, hm⟩
      change 0 < (Finset.univ.image cm').min' _; rw [← hm]; exact hcm'_pos m
    have hc₀_le : ∀ m : Fin N, c₀ ≤ cm' m := fun m ↦
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))
    let modFin : ℤ → Fin N := fun j ↦ ⟨(j % N).toNat, by
      have := Int.emod_lt_of_pos j hN_int; have := Int.emod_nonneg j hN_int.ne'; omega⟩
    let Eu : ℤ → CP1 := fun j ↦ Eum (modFin j) (j / N)
    let Es : ℤ → CP1 := fun j ↦ Esm (modFin j) (j / N)
    have hdecomp : ∀ j : ℤ, (j / N) * N + (modFin j : ℤ) = j := fun j ↦ by
      have hnn := Int.emod_nonneg j hN_int.ne'
      have hdm := Int.mul_ediv_add_emod j N
      simp only [modFin, Int.toNat_of_nonneg hnn]
      linarith
    have hEu_at : ∀ (m : Fin N) (k : ℤ), Eu (k * N + m) = Eum m k := fun m k ↦ by
      have hmod : (k * N + m) % N = m := by
        rw [Int.mul_add_emod_self_right,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast m.2)]
      have hdiv : (k * N + m) / N = k := by
        rw [Int.mul_add_ediv_right _ _ hN_int.ne',
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast m.2), add_zero]
      simp only [Eu, modFin, hmod, Int.toNat_natCast, Fin.eta, hdiv]
    have hEs_at : ∀ (m : Fin N) (k : ℤ), Es (k * N + m) = Esm m k := fun m k ↦ by
      have hmod : (k * N + m) % N = m := by
        rw [Int.mul_add_emod_self_right,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast m.2)]
      have hdiv : (k * N + m) / N = k := by
        rw [Int.mul_add_ediv_right _ _ hN_int.ne',
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast m.2), add_zero]
      simp only [Es, modFin, hmod, Int.toNat_natCast, Fin.eta, hdiv]
    have hdom_all : ∀ p ≥ 1, ∀ j : ℤ,
        (2 : ℝ) ^ p * ‖op2 (seqCocycleProd B (p * (K * N)) j) (unitVec (Es j))‖ <
          ‖op2 (seqCocycleProd B (p * (K * N)) j) (unitVec (Eu j))‖ := fun p hp j ↦ by
      have h1 := ((hdsmK (modFin j)).domination_mul hp).2.1.2.2 (j / N) _ _
        (unitVec_mem _) (unitVec_norm _) (unitVec_mem _) (unitVec_norm _)
      rwa [block_seqCocycleProd_eq, mul_assoc, hdecomp j] at h1
    have hsep_all : ∀ j : ℤ, δ < chordalDist (Eu j) (Es j) := fun j ↦
      (hδ_le (modFin j)).trans_lt ((hdsmK (modFin j)).2.2.1.2 (j / N))
    have hnorm_all : ∀ j : ℤ, c₀ ≤ ‖seqCocycleProd B (K * N) j‖ := fun j ↦ by
      have h1 := (hc₀_le (modFin j)).trans ((hdsmK (modFin j)).2.2.2.2 (j / N))
      rwa [block_seqCocycleProd_eq, hdecomp j] at h1
    have hinvU : ∀ p j, op2 (seqCocycleProd B (p * (K * N)) j) (unitVec (Eu j)) ∈
        (Eu (j + (p * (K * N) : ℕ))).submodule := fun p j ↦ by
      have hidx : (j / N + ((p * K : ℕ) : ℤ)) * N + (modFin j : ℤ) = j + (p * (K * N) : ℕ) := by
        have := hdecomp j; push_cast; linarith
      have h1 := (hdsmK (modFin j)).1.1.apply_mem (p * K) (unitVec_mem (Eum (modFin j) (j / N)))
      rw [block_seqCocycleProd_eq, mul_assoc, hdecomp j] at h1
      simpa only [← hidx, hEu_at] using h1
    have hinvS : ∀ p j, op2 (seqCocycleProd B (p * (K * N)) j) (unitVec (Es j)) ∈
        (Es (j + (p * (K * N) : ℕ))).submodule := fun p j ↦ by
      have hidx : (j / N + ((p * K : ℕ) : ℤ)) * N + (modFin j : ℤ) = j + (p * (K * N) : ℕ) := by
        have := hdecomp j; push_cast; linarith
      have h1 := (hdsmK (modFin j)).1.2.apply_mem (p * K) (unitVec_mem (Esm (modFin j) (j / N)))
      rw [block_seqCocycleProd_eq, mul_assoc, hdecomp j] at h1
      simpa only [← hidx, hEs_at] using h1
    have hEu_ge : ∀ j, c₀ * δ / 4 ≤ ‖op2 (seqCocycleProd B (K * N) j) (unitVec (Eu j))‖ :=
      fun j ↦ by
        have h1 := (hdsmK (modFin j)).norm_apply_unstable_ge (j / N)
          (unitVec_mem _) (unitVec_norm _)
        rw [block_seqCocycleProd_eq, hdecomp j] at h1
        exact (div_le_div_of_nonneg_right (mul_le_mul (hc₀_le _) (hδ_le _) hδ_pos.le
          (hcm'_pos _).le) (by norm_num)).trans h1
    have hEs_inv := block_inv_stable (Nat.mul_pos hK_pos hN) hM₁_pos hB₁ hδ_pos hc₀_pos
      hsep_all hdom_all hinvU hEu_ge
    have hEu_inv := block_inv_unstable (Nat.mul_pos hK_pos hN) hM₁_pos hB₁ hδ_pos hc₀_pos
      hEs_inv hsep_all hdom_all hinvU hinvS hEu_ge
    refine ⟨⟨M, hM⟩, Eu, Es, K * N, 2, δ, c₀, ⟨hEu_inv, hEs_inv⟩,
      ⟨Nat.mul_pos hK_pos hN, by norm_num, fun j u s hu_m hu hs_m hs ↦ ?_⟩,
      ⟨hδ_pos, hsep_all⟩, ⟨hc₀_pos, hnorm_all⟩⟩
    have h1 := (hdsmK (modFin j)).2.1.2.2 (j / N) u s hu_m hu hs_m hs
    rwa [block_seqCocycleProd_eq, hdecomp j] at h1

/-- Positive non-vacuity witness: the constant diagonal sequence $\mathrm{diag}(2, 1)$ admits a
dominated splitting. -/
theorem hasSeqDominatedSplitting_const_diagonal_two_one :
    HasSeqDominatedSplitting (fun _ : ℤ ↦ Matrix.diagonal ![(2 : ℂ), 1]) := by
  let D : Mat2ℂ := Matrix.diagonal ![(2 : ℂ), 1]
  have hD_e0 : ∀ c : ℂ, op2 D (c • euclidVec 1 0) = (2 * c) • euclidVec 1 0 := fun c ↦ by
    ext i; rw [Matrix.toEuclideanCLM_apply_apply]; fin_cases i <;> simp [D, Fin.sum_univ_two]
  have hD_e1 : ∀ c : ℂ, op2 D (c • euclidVec 0 1) = c • euclidVec 0 1 := fun c ↦ by
    ext i; rw [Matrix.toEuclideanCLM_apply_apply]; fin_cases i <;> simp [D, Fin.sum_univ_two]
  have hD_norm : ‖D‖ = 2 := by
    rw [Matrix.l2_opNorm_diagonal]; refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_; fin_cases i <;> norm_num
    · calc (2 : ℝ) = ‖(![(2 : ℂ), 1] : Fin 2 → ℂ) 0‖ := by norm_num
        _ ≤ ‖(![(2 : ℂ), 1] : Fin 2 → ℂ)‖ := norm_le_pi_norm _ 0
  refine ⟨⟨2, fun _ ↦ hD_norm.le⟩, fun _ ↦ Projectivization.mk ℂ (euclidVec 1 0) (by simp),
    fun _ ↦ Projectivization.mk ℂ (euclidVec 0 1) (by simp), 1, 3 / 2, 1, 1,
    ⟨fun _ x hx ↦ ?_, fun _ x hx ↦ ?_⟩, ⟨Nat.one_pos, by norm_num, ?_⟩, ⟨zero_lt_one, ?_⟩,
    ⟨zero_lt_one, fun _ ↦ by rw [seqCocycleProd_one, hD_norm]; norm_num⟩⟩
  · rcases Submodule.mem_map.mp hx with ⟨v, hv, rfl⟩
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hv ⊢
    rcases hv with ⟨c, rfl⟩; exact ⟨2 * c, (hD_e0 c).symm⟩
  · rcases Submodule.mem_map.mp hx with ⟨v, hv, rfl⟩
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hv ⊢
    rcases hv with ⟨c, rfl⟩; exact ⟨c, (hD_e1 c).symm⟩
  · intro _ u s hu_m hu hs_m hs
    rw [seqCocycleProd_one]
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hu_m hs_m
    rcases hu_m with ⟨a, rfl⟩; rcases hs_m with ⟨b, rfl⟩
    have ha : ‖a‖ = 1 := by simpa [norm_smul, norm_euclidVec] using hu
    have hb : ‖b‖ = 1 := by simpa [norm_smul, norm_euclidVec] using hs
    rw [hD_e0, hD_e1, norm_smul, norm_smul, norm_mul, ha, hb, norm_euclidVec, norm_euclidVec]
    norm_num
  · intro _; rw [chordalDist_mk, norm_euclidVec, norm_euclidVec]; simp [detCols_def]

/-- Negative witness: the constant identity sequence $j \mapsto I_2$ does not admit a dominated
splitting. -/
theorem not_hasSeqDominatedSplitting_const_one :
    ¬ HasSeqDominatedSplitting (fun _ : ℤ ↦ (1 : Mat2ℂ)) := by
  rintro ⟨_, Eu, Es, N, lam, δ, c, hds⟩
  have hprod : ∀ n : ℕ, seqCocycleProd (fun _ : ℤ ↦ (1 : Mat2ℂ)) n 0 = 1 := fun n ↦ by
    induction n with | zero => rfl | succ n ih => simp [seqCocycleProd_succ, ih]
  have hdom := hds.2.1.2.2 0 (unitVec (Eu 0)) (unitVec (Es 0))
    (unitVec_mem _) (unitVec_norm _) (unitVec_mem _) (unitVec_norm _)
  rw [hprod N, map_one, one_apply_eq_self, one_apply_eq_self, unitVec_norm, unitVec_norm,
    mul_one] at hdom
  linarith [hds.2.1.2.1]

end PaperLib.DominatedSplitting
