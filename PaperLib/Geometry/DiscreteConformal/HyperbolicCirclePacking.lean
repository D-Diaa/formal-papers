module

public import PaperLib.Geometry.DiscreteConformal.HyperbolicJacobian

/-!
# Hyperbolic Circle-Packing Jacobian Signs, Asymptotics, and Angle Decay

Single-triangle Thurston hyperbolic circle-packing ($\varepsilon \equiv 1$, $\eta_k \in (-1, 1]$)
off-diagonal Jacobian sign and vanishing characterizations, Glickenstein–Thomas row-sum and
quadratic-form decompositions, uniform positive two-sided asymptotic bounds for $r_a \ge R > 0$ on
$e^{-2(r_0 + r_1 + r_2)} G(u)$, edge area-derivative terms, and Jacobian row sums, and
single-triangle interior angle decay as $r_i \to +\infty$.

## Main declarations

- `DiscreteConformal.hyperEdgeWeight_nonneg_of_thurston`,
  `DiscreteConformal.hyperTriJacobian_offDiag_nonpos_of_thurston`,
  `DiscreteConformal.hyperEdgeWeight_eq_zero_iff_of_thurston`,
  `DiscreteConformal.hyperTriJacobian_offDiag_eq_zero_iff_of_thurston`: off-diagonal nonpositivity
  $M_{ij} \le 0$ and exact vanishing characterization $M_{ij} = 0 \iff \eta_k = 1 \wedge
  \eta_i + \eta_j = 0$, together with strict negativity corollaries
  (`hyperTriJacobian_offDiag_neg_of_thurston_lt_one`,
  `hyperTriJacobian_offDiag_neg_of_circlePacking`).
- `DiscreteConformal.hyperTriJacobian_rowSum_eq_sum_offDiag`,
  `DiscreteConformal.hyperTriJacobian_rowSum_pos_of_thurston`,
  `DiscreteConformal.hyperTriJacobian_quadForm_eq_rowSum_add_laplacian`,
  `DiscreteConformal.hyperTriJacobian_quadForm_le_mul_rowSum`: Glickenstein–Thomas row-sum
  representation $\sum_j M_{ij} = \sum_{j \ne i} (-M_{ij})(\cosh l_{ij} - 1) > 0$, quadratic-form
  splitting $L = A + B$, and uniform upper bound $L \le (1 + 3 / C_0) A$.
- `DiscreteConformal.exp_neg_two_sum_mul_hyperGramDet_ge_of_thurston`,
  `DiscreteConformal.exp_neg_two_sum_mul_hyperGramDet_le_of_thurston`: uniform positive two-sided
  bounds on $e^{-2(r_0 + r_1 + r_2)} G(u)$ when $r_a \ge R > 0$.
- `DiscreteConformal.neg_hyperTriJacobian_mul_cosh_sub_one_ge_of_thurston`,
  `DiscreteConformal.neg_hyperTriJacobian_mul_cosh_sub_one_le_of_thurston`,
  `DiscreteConformal.hyperTriJacobian_rowSum_ge_of_thurston`,
  `DiscreteConformal.hyperTriJacobian_rowSum_le_of_thurston`: uniform positive two-sided bounds on
  $(-M_{ij})(\cosh l_{ij} - 1)$ and $\sum_j M_{ij} = \frac{\partial\,\mathrm{Area}}{\partial u_i}$
  when $r_a \ge R > 0$.
- `DiscreteConformal.exists_radius_hyperAngle_lt_of_thurston`: single-triangle angle decay
  ($\theta_i < \varepsilon_{\mathrm{ang}}$ once $\mathrm{hyperRadiusOfU}(u_i) > R_2$).
-/

@[expose] public section

namespace DiscreteConformal

/-! ### Off-diagonal sign, vanishing characterization, and Glickenstein–Thomas splitting -/

/-- Nonnegativity of the numerator `hyperEdgeWeightNum` for generalized Thurston hyperbolic circle
packings ($\varepsilon \equiv 1$, $\eta_k \in (-1, 1]$, `HyperTriStructCond (fun _ ↦ 1) η`,
$u_a < 0$). -/
lemma hyperEdgeWeightNum_nonneg_of_thurston {η u : Fin 3 → ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hu : ∀ a, u a < 0) (k : Fin 3) :
    0 ≤ hyperEdgeWeightNum (fun _ ↦ 1) η u k := by
  have hval : HyperParamValid (fun _ ↦ 1) u := fun a _ ↦ hu a
  set i := triNext k; set j := triPrev k
  have hCi := hyperVertexCosh_pos (Or.inr rfl) (hval i)
  have hCj := hyperVertexCosh_pos (Or.inr rfl) (hval j)
  have hCk := hyperVertexCosh_pos (Or.inr rfl) (hval k)
  have hSi := hyperVertexSinh_pos (Or.inr rfl) (hval i)
  have hSj := hyperVertexSinh_pos (Or.inr rfl) (hval j)
  have hSk := hyperVertexSinh_pos (Or.inr rfl) (hval k)
  have hsq : 0 ≤ 1 * 1 - η k ^ 2 := by nlinarith [(hη k).1, (hη k).2]
  have hfj : 0 ≤ 1 * η j + η k * η i := by
    have hcond := (h.2 j).2.2.2
    have hn : triNext j = k := by fin_cases k <;> decide
    have hp : triPrev j = i := by fin_cases k <;> decide
    rw [hn, hp] at hcond; exact hcond
  have hfi : 0 ≤ 1 * η i + η k * η j := by
    have hcond := (h.2 i).2.2.2
    have hn : triNext i = j := by fin_cases k <;> decide
    have hp : triPrev i = k := by fin_cases k <;> decide
    rw [hn, hp] at hcond; linarith
  rw [hyperEdgeWeightNum_def]; dsimp only
  positivity

/-- Under generalized Thurston hyperbolic circle-packing weights ($\varepsilon \equiv 1$,
$\eta_k \in (-1, 1]$, `HyperTriStructCond (fun _ ↦ 1) η`, $u_a < 0$), every edge weight
`hyperEdgeWeight (fun _ ↦ 1) η u k` is nonnegative. -/
theorem hyperEdgeWeight_nonneg_of_thurston {η u : Fin 3 → ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hu : ∀ a, u a < 0) (k : Fin 3) :
    0 ≤ hyperEdgeWeight (fun _ ↦ 1) η u k := by
  have hadm := isHyperTriAdmissible_of_thurston hη h hu
  have hnum := hyperEdgeWeightNum_nonneg_of_thurston hη h hu k
  have hc := hadm.2.1 k
  have hdk : 0 < hyperCoshEdgeLen (fun _ ↦ 1) η u k ^ 2 - 1 := by nlinarith
  rw [hyperEdgeWeight_def]
  exact div_nonneg hnum (mul_nonneg hdk.le (Real.sqrt_nonneg _))

/-- Under generalized Thurston hyperbolic circle-packing weights, all off-diagonal entries of
`hyperTriJacobian` are nonpositive ($M_{ij} \le 0$, equivalently
$\frac{\partial \theta_i}{\partial u_j} \ge 0$). -/
theorem hyperTriJacobian_offDiag_nonpos_of_thurston {η u : Fin 3 → ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hu : ∀ a, u a < 0) {i j : Fin 3} (hij : i ≠ j) :
    hyperTriJacobian (fun _ ↦ 1) η u i j ≤ 0 := by
  rw [hyperTriJacobian_offDiag _ _ _ hij, neg_nonpos]
  exact hyperEdgeWeight_nonneg_of_thurston hη h hu (triOther i j)

/-- Exact vanishing characterization of `hyperEdgeWeightNum` under Thurston hyperbolic
circle-packing weights: `hyperEdgeWeightNum (fun _ ↦ 1) η u k = 0` iff
`η k = 1 ∧ η (triNext k) + η (triPrev k) = 0`. -/
lemma hyperEdgeWeightNum_eq_zero_iff_of_thurston {η u : Fin 3 → ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hu : ∀ a, u a < 0) (k : Fin 3) :
    hyperEdgeWeightNum (fun _ ↦ 1) η u k = 0 ↔
      η k = 1 ∧ η (triNext k) + η (triPrev k) = 0 := by
  have hval : HyperParamValid (fun _ ↦ 1) u := fun a _ ↦ hu a
  set i := triNext k; set j := triPrev k
  have hCi := hyperVertexCosh_pos (Or.inr rfl) (hval i)
  have hCj := hyperVertexCosh_pos (Or.inr rfl) (hval j)
  have hCk := hyperVertexCosh_pos (Or.inr rfl) (hval k)
  have hSi := hyperVertexSinh_pos (Or.inr rfl) (hval i)
  have hSj := hyperVertexSinh_pos (Or.inr rfl) (hval j)
  have hSk := hyperVertexSinh_pos (Or.inr rfl) (hval k)
  have hsq : 0 ≤ 1 * 1 - η k ^ 2 := by nlinarith [(hη k).1, (hη k).2]
  have hfj : 0 ≤ 1 * η j + η k * η i := by
    have hcond := (h.2 j).2.2.2
    have hn : triNext j = k := by fin_cases k <;> decide
    have hp : triPrev j = i := by fin_cases k <;> decide
    rw [hn, hp] at hcond; exact hcond
  have hfi : 0 ≤ 1 * η i + η k * η j := by
    have hcond := (h.2 i).2.2.2
    have hn : triNext i = j := by fin_cases k <;> decide
    have hp : triPrev i = k := by fin_cases k <;> decide
    rw [hn, hp] at hcond; linarith
  set p1 := hyperVertexCosh 1 (u k) * hyperVertexSinh 1 (u i) ^ 2 *
      hyperVertexSinh 1 (u j) ^ 2
  set p2 := hyperVertexCosh 1 (u i) * hyperVertexSinh 1 (u i) *
      hyperVertexSinh 1 (u j) ^ 2 * hyperVertexSinh 1 (u k)
  set p3 := hyperVertexCosh 1 (u j) * hyperVertexSinh 1 (u i) ^ 2 *
      hyperVertexSinh 1 (u j) * hyperVertexSinh 1 (u k)
  have hp1 : 0 < p1 := by positivity
  have hp2 : 0 < p2 := by positivity
  have hp3 : 0 < p3 := by positivity
  rw [hyperEdgeWeightNum_def]; dsimp only
  change p1 * (1 * 1 - η k ^ 2) + p2 * (1 * η j + η k * η i) +
      p3 * (1 * η i + η k * η j) = 0 ↔ η k = 1 ∧ η i + η j = 0
  constructor
  · intro hz
    have ht1 : p1 * (1 * 1 - η k ^ 2) = 0 := by
      nlinarith [mul_nonneg hp1.le hsq, mul_nonneg hp2.le hfj, mul_nonneg hp3.le hfi]
    have ht2 : p2 * (1 * η j + η k * η i) = 0 := by
      nlinarith [mul_nonneg hp1.le hsq, mul_nonneg hp2.le hfj, mul_nonneg hp3.le hfi]
    have hsq0 : 1 - η k ^ 2 = 0 := by
      linarith [(mul_eq_zero.mp ht1).resolve_left hp1.ne']
    have hfj0 : 1 * η j + η k * η i = 0 := (mul_eq_zero.mp ht2).resolve_left hp2.ne'
    have hηk : η k = 1 := by
      rcases mul_eq_zero.mp (show (1 - η k) * (1 + η k) = 0 by linarith) with h1 | h2
      · linarith
      · linarith [(hη k).1]
    exact ⟨hηk, by rw [hηk] at hfj0; linarith⟩
  · rintro ⟨hηk, hsum⟩
    rw [hηk]; linear_combination (p2 + p3) * hsum

/-- Exact vanishing characterization of `hyperEdgeWeight` under Thurston hyperbolic circle-packing
weights: `hyperEdgeWeight (fun _ ↦ 1) η u k = 0 ↔ η k = 1 ∧ η (triNext k) + η (triPrev k) = 0`. -/
theorem hyperEdgeWeight_eq_zero_iff_of_thurston {η u : Fin 3 → ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hu : ∀ a, u a < 0) (k : Fin 3) :
    hyperEdgeWeight (fun _ ↦ 1) η u k = 0 ↔
      η k = 1 ∧ η (triNext k) + η (triPrev k) = 0 := by
  have hadm := isHyperTriAdmissible_of_thurston hη h hu
  have hc := hadm.2.1 k
  have hden : (hyperCoshEdgeLen (fun _ ↦ 1) η u k ^ 2 - 1) *
      Real.sqrt (hyperGramDet (fun _ ↦ 1) η u) ≠ 0 :=
    mul_ne_zero (by nlinarith) (Real.sqrt_pos.mpr hadm.hyperGramDet_pos).ne'
  rw [hyperEdgeWeight_def, div_eq_zero_iff, or_iff_left hden]
  exact hyperEdgeWeightNum_eq_zero_iff_of_thurston hη h hu k

/-- Exact vanishing characterization of an off-diagonal entry of `hyperTriJacobian` under
generalized Thurston hyperbolic circle-packing weights: for $i \ne j$,
$M_{ij} = 0 \iff \eta_{\mathrm{other}(i, j)} = 1 \wedge \eta_i + \eta_j = 0$. -/
theorem hyperTriJacobian_offDiag_eq_zero_iff_of_thurston {η u : Fin 3 → ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hu : ∀ a, u a < 0) {i j : Fin 3} (hij : i ≠ j) :
    hyperTriJacobian (fun _ ↦ 1) η u i j = 0 ↔
      η (triOther i j) = 1 ∧ η i + η j = 0 := by
  rw [hyperTriJacobian_offDiag _ _ _ hij, neg_eq_zero,
    hyperEdgeWeight_eq_zero_iff_of_thurston hη h hu]
  have hcases : (triNext (triOther i j) = i ∧ triPrev (triOther i j) = j) ∨
      (triNext (triOther i j) = j ∧ triPrev (triOther i j) = i) := by
    revert hij; fin_cases i <;> fin_cases j <;> decide
  rcases hcases with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · rw [hn, hp]
  · rw [hn, hp, add_comm]

/-- Under strictly sub-tangential generalized Thurston weights ($\eta_k \in (-1, 1)$), every
off-diagonal entry of `hyperTriJacobian` is strictly negative. -/
theorem hyperTriJacobian_offDiag_neg_of_thurston_lt_one {η u : Fin 3 → ℝ}
    (hη : ∀ k, -1 < η k ∧ η k < 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hu : ∀ a, u a < 0) {i j : Fin 3} (hij : i ≠ j) :
    hyperTriJacobian (fun _ ↦ 1) η u i j < 0 := by
  have hη' : ∀ k, -1 < η k ∧ η k ≤ 1 := fun k ↦ ⟨(hη k).1, (hη k).2.le⟩
  refine lt_of_le_of_ne (hyperTriJacobian_offDiag_nonpos_of_thurston hη' h hu hij) fun heq ↦ ?_
  have h1 := ((hyperTriJacobian_offDiag_eq_zero_iff_of_thurston hη' h hu hij).mp heq).1
  linarith [(hη (triOther i j)).2]

/-- Under strictly positive classical circle-packing weights ($\eta_k \in (0, 1]$), every
off-diagonal entry of `hyperTriJacobian` is strictly negative. -/
theorem hyperTriJacobian_offDiag_neg_of_circlePacking {η u : Fin 3 → ℝ}
    (hη : ∀ k, 0 < η k ∧ η k ≤ 1) (hu : ∀ a, u a < 0) {i j : Fin 3} (hij : i ≠ j) :
    hyperTriJacobian (fun _ ↦ 1) η u i j < 0 := by
  have hη' : ∀ k, -1 < η k ∧ η k ≤ 1 := fun k ↦ ⟨by linarith [(hη k).1], (hη k).2⟩
  have h := hyperTriStructCond_of_circlePacking fun k ↦ (hη k).1.le
  refine lt_of_le_of_ne (hyperTriJacobian_offDiag_nonpos_of_thurston hη' h hu hij) fun heq ↦ ?_
  have hsum := ((hyperTriJacobian_offDiag_eq_zero_iff_of_thurston hη' h hu hij).mp heq).2
  linarith [(hη i).1, (hη j).1]

/-- Off-diagonal representation of the $i$-th row sum of `hyperTriJacobian`:
$\sum_j M_{ij} = \sum_{j \ne i} (-M_{ij})(\cosh l_{\{i, j\}} - 1)$. -/
lemma hyperTriJacobian_rowSum_eq_sum_offDiag (ε η u : Fin 3 → ℝ) (i : Fin 3) :
    ∑ j : Fin 3, hyperTriJacobian ε η u i j =
      ∑ j ∈ Finset.univ.erase i,
        (-hyperTriJacobian ε η u i j) * (hyperCoshEdgeLen ε η u (triOther i j) - 1) := by
  rw [hyperTriJacobian_rowSum_eq]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide,
      show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide,
      show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide,
      Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
      Finset.sum_singleton,
      hyperTriJacobian_offDiag _ _ _ (by decide : (0 : Fin 3) ≠ 1),
      hyperTriJacobian_offDiag _ _ _ (by decide : (0 : Fin 3) ≠ 2),
      hyperTriJacobian_offDiag _ _ _ (by decide : (1 : Fin 3) ≠ 0),
      hyperTriJacobian_offDiag _ _ _ (by decide : (1 : Fin 3) ≠ 2),
      hyperTriJacobian_offDiag _ _ _ (by decide : (2 : Fin 3) ≠ 0),
      hyperTriJacobian_offDiag _ _ _ (by decide : (2 : Fin 3) ≠ 1),
      neg_neg, triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two,
      show triOther 0 1 = 2 from rfl, show triOther 0 2 = 1 from rfl,
      show triOther 1 0 = 2 from rfl, show triOther 1 2 = 0 from rfl,
      show triOther 2 0 = 1 from rfl, show triOther 2 1 = 0 from rfl] <;> ring

/-- Strict positivity of every row sum $\sum_j M_{ij} = \frac{\partial\,\mathrm{Area}}{\partial u_i}
> 0$ under generalized Thurston hyperbolic circle-packing weights. -/
theorem hyperTriJacobian_rowSum_pos_of_thurston {η u : Fin 3 → ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hu : ∀ a, u a < 0) (i : Fin 3) :
    0 < ∑ j : Fin 3, hyperTriJacobian (fun _ ↦ 1) η u i j := by
  have hadm := isHyperTriAdmissible_of_thurston hη h hu
  rw [hyperTriJacobian_rowSum_eq]
  have hc1 : 0 < hyperCoshEdgeLen (fun _ ↦ 1) η u (triNext i) - 1 := by
    linarith [hadm.2.1 (triNext i)]
  have hc2 : 0 < hyperCoshEdgeLen (fun _ ↦ 1) η u (triPrev i) - 1 := by
    linarith [hadm.2.1 (triPrev i)]
  have hw1 := hyperEdgeWeight_nonneg_of_thurston hη h hu (triNext i)
  have hw2 := hyperEdgeWeight_nonneg_of_thurston hη h hu (triPrev i)
  by_contra! hle
  have hz1 : hyperEdgeWeight (fun _ ↦ 1) η u (triNext i) = 0 :=
    (mul_eq_zero.mp (by nlinarith : (hyperCoshEdgeLen (fun _ ↦ 1) η u (triNext i) - 1) *
      hyperEdgeWeight (fun _ ↦ 1) η u (triNext i) = 0)).resolve_left hc1.ne'
  have hz2 : hyperEdgeWeight (fun _ ↦ 1) η u (triPrev i) = 0 :=
    (mul_eq_zero.mp (by nlinarith : (hyperCoshEdgeLen (fun _ ↦ 1) η u (triPrev i) - 1) *
      hyperEdgeWeight (fun _ ↦ 1) η u (triPrev i) = 0)).resolve_left hc2.ne'
  rw [hyperEdgeWeight_eq_zero_iff_of_thurston hη h hu] at hz1 hz2
  have hn1 : triNext (triNext i) = triPrev i := by fin_cases i <;> decide
  have hp1 : triPrev (triNext i) = i := by fin_cases i <;> decide
  have hn2 : triNext (triPrev i) = i := by fin_cases i <;> decide
  have hp2 : triPrev (triPrev i) = triNext i := by fin_cases i <;> decide
  rw [hn1, hp1] at hz1; rw [hn2, hp2] at hz2
  linarith [hz1.1, hz1.2, hz2.1, hz2.2, (hη i).1]

/-- Single-triangle decomposition
$x^T L_{\triangle}^H x = x^T A_{\triangle} x + x^T B_{\triangle} x$
into the diagonal area-derivative quadratic form and the graph-Laplacian quadratic form. -/
theorem hyperTriJacobian_quadForm_eq_rowSum_add_laplacian (ε η u x : Fin 3 → ℝ) :
    dotProduct x ((hyperTriJacobian ε η u).mulVec x) =
      (∑ i : Fin 3, (∑ j : Fin 3, hyperTriJacobian ε η u i j) * x i ^ 2) +
        ∑ k : Fin 3, hyperEdgeWeight ε η u k * (x (triNext k) - x (triPrev k)) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hyperTriJacobian_apply, ↓reduceIte,
    Fin.isValue, one_ne_zero, zero_ne_one,
    (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
    (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1),
    triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two,
    show triOther 0 1 = 2 from rfl, show triOther 1 0 = 2 from rfl,
    show triOther 0 2 = 1 from rfl, show triOther 2 0 = 1 from rfl,
    show triOther 1 2 = 0 from rfl, show triOther 2 1 = 0 from rfl]; ring

/-- Single-triangle quadratic-form comparison $x^T L_{\triangle}^H x \le (1 + 3 / C_0)
\sum_i (\sum_j M_{ij}) x_i^2$ when all edge weights are nonnegative and
$\cosh l_k - 1 \ge C_0 > 0$. -/
theorem hyperTriJacobian_quadForm_le_mul_rowSum {ε η u : Fin 3 → ℝ} {C₀ : ℝ}
    (hw : ∀ k, 0 ≤ hyperEdgeWeight ε η u k) (hC₀ : 0 < C₀)
    (hc : ∀ k, C₀ ≤ hyperCoshEdgeLen ε η u k - 1) (x : Fin 3 → ℝ) :
    dotProduct x ((hyperTriJacobian ε η u).mulVec x) ≤
      (1 + 3 / C₀) * ∑ i : Fin 3, (∑ j : Fin 3, hyperTriJacobian ε η u i j) * x i ^ 2 := by
  rw [hyperTriJacobian_quadForm_eq_rowSum_add_laplacian]
  set A := ∑ i : Fin 3, (∑ j : Fin 3, hyperTriJacobian ε η u i j) * x i ^ 2
  set B := ∑ k : Fin 3, hyperEdgeWeight ε η u k * (x (triNext k) - x (triPrev k)) ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ by
    rw [hyperTriJacobian_rowSum_eq]
    have h1 : 0 ≤ hyperCoshEdgeLen ε η u (triNext i) - 1 := hC₀.le.trans (hc _)
    have h2 : 0 ≤ hyperCoshEdgeLen ε η u (triPrev i) - 1 := hC₀.le.trans (hc _)
    have hw1 := hw (triNext i); have hw2 := hw (triPrev i)
    positivity
  have hA_eq : A = ∑ i : Fin 3, ((hyperCoshEdgeLen ε η u (triNext i) - 1) *
      hyperEdgeWeight ε η u (triNext i) + (hyperCoshEdgeLen ε η u (triPrev i) - 1) *
      hyperEdgeWeight ε η u (triPrev i)) * x i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hyperTriJacobian_rowSum_eq]
  have hdiff : 2 * A - C₀ * B =
      ∑ k : Fin 3, (2 * hyperEdgeWeight ε η u k * (hyperCoshEdgeLen ε η u k - 1 - C₀) *
          (x (triNext k) ^ 2 + x (triPrev k) ^ 2) +
        C₀ * hyperEdgeWeight ε η u k * (x (triNext k) + x (triPrev k)) ^ 2) := by
    rw [hA_eq]
    simp only [B, Fin.sum_univ_three,
      triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two]; ring
  have h2A : C₀ * B ≤ 2 * A := by
    have hnn : 0 ≤ 2 * A - C₀ * B := hdiff ▸ Finset.sum_nonneg fun k _ ↦ by
      have hk : 0 ≤ hyperCoshEdgeLen ε η u k - 1 - C₀ := sub_nonneg.mpr (hc k)
      have hwk := hw k
      positivity
    linarith
  have hB3 : B ≤ 3 / C₀ * A := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hC₀]; linarith
  linarith

/-! ### Uniform Gram determinant and area-derivative asymptotics for $r_a \ge R > 0$ -/

private lemma tanh_mul_cosh_le_sinh {R r : ℝ} (hr : R ≤ r) :
    Real.tanh R * Real.cosh r ≤ Real.sinh r := by
  rw [Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div, div_le_iff₀ (Real.cosh_pos R)]
  have hsub : 0 ≤ Real.sinh (r - R) := Real.sinh_nonneg_iff.mpr (by linarith)
  rw [Real.sinh_sub] at hsub; linarith

private lemma exp_le_two_cosh (r : ℝ) : Real.exp r ≤ 2 * Real.cosh r := by
  rw [Real.cosh_eq]; linarith [Real.exp_pos (-r)]

private lemma cosh_le_exp_of_nonneg {r : ℝ} (hr : 0 ≤ r) : Real.cosh r ≤ Real.exp r := by
  rw [Real.cosh_eq]
  have hle : Real.exp (-r) ≤ Real.exp r := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Uniform positive lower bound on $e^{-2(r_0 + r_1 + r_2)} G(u)$ when
$r_a = \mathrm{hyperRadiusOfU}(u_a) \ge R > 0$:
$\frac{\tanh^6 R}{32} (1 + \eta_0)(1 + \eta_1)(1 + \eta_2) \le e^{-2(r_0 + r_1 + r_2)} G(u)$,
where the lower constant is strictly positive. -/
theorem exp_neg_two_sum_mul_hyperGramDet_ge_of_thurston {η u : Fin 3 → ℝ} {R : ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hR : 0 < R) (hu : ∀ a, u a < 0) (hr : ∀ a, R ≤ hyperRadiusOfU (u a)) :
    let r := fun a ↦ hyperRadiusOfU (u a)
    Real.tanh R ^ 6 / 32 * ((1 + η 0) * (1 + η 1) * (1 + η 2)) ≤
      Real.exp (-2 * (r 0 + r 1 + r 2)) * hyperGramDet (fun _ ↦ 1) η u := by
  intro r
  have htanh_pos : 0 < Real.tanh R :=
    Real.tanh_eq_sinh_div_cosh R ▸ div_pos (Real.sinh_pos_iff.mpr hR) (Real.cosh_pos R)
  have hp0 : 0 < 1 + η 0 := by linarith [(hη 0).1]
  have hp1 : 0 < 1 + η 1 := by linarith [(hη 1).1]
  have hp2 : 0 < 1 + η 2 := by linarith [(hη 2).1]
  have hge := hyperGramDet_one_ge_of_thurston hη h hu
  rw [← sinh_hyperRadiusOfU, ← sinh_hyperRadiusOfU, ← sinh_hyperRadiusOfU] at hge
  have hSC : ∀ a, Real.exp (r a) * Real.tanh R / 2 ≤ Real.sinh (r a) := fun a ↦ by
    have h1 := exp_le_two_cosh (r a)
    have h2 := tanh_mul_cosh_le_sinh (hr a)
    calc Real.exp (r a) * Real.tanh R / 2
        = Real.tanh R * (Real.exp (r a) / 2) := by ring
      _ ≤ Real.tanh R * Real.cosh (r a) :=
          mul_le_mul_of_nonneg_left (by linarith) htanh_pos.le
      _ ≤ Real.sinh (r a) := h2
  have hS_sq : ∀ a, (Real.exp (r a) * Real.tanh R / 2) ^ 2 ≤ Real.sinh (r a) ^ 2 := fun a ↦
    pow_le_pow_left₀ (by positivity) (hSC a) 2
  have hprod : (Real.exp (r 0) * Real.tanh R / 2) ^ 2 *
      (Real.exp (r 1) * Real.tanh R / 2) ^ 2 *
      (Real.exp (r 2) * Real.tanh R / 2) ^ 2 ≤
      Real.sinh (r 0) ^ 2 * Real.sinh (r 1) ^ 2 * Real.sinh (r 2) ^ 2 :=
    mul_le_mul (mul_le_mul (hS_sq 0) (hS_sq 1) (sq_nonneg _) (sq_nonneg _))
      (hS_sq 2) (sq_nonneg _) (by positivity)
  have hexp_cancel : Real.exp (-2 * (r 0 + r 1 + r 2)) *
      (Real.exp (r 0) ^ 2 * Real.exp (r 1) ^ 2 * Real.exp (r 2) ^ 2) = 1 := by
    rw [sq, sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add, ← Real.exp_add,
      show -2 * (r 0 + r 1 + r 2) + (r 0 + r 0 + (r 1 + r 1) + (r 2 + r 2)) = 0 by ring,
      Real.exp_zero]
  calc Real.tanh R ^ 6 / 32 * ((1 + η 0) * (1 + η 1) * (1 + η 2))
      = Real.exp (-2 * (r 0 + r 1 + r 2)) *
          (2 * ((1 + η 0) * (1 + η 1) * (1 + η 2)) *
            ((Real.exp (r 0) * Real.tanh R / 2) ^ 2 *
              (Real.exp (r 1) * Real.tanh R / 2) ^ 2 *
              (Real.exp (r 2) * Real.tanh R / 2) ^ 2)) := by
        linear_combination -Real.tanh R ^ 6 / 32 * ((1 + η 0) * (1 + η 1) * (1 + η 2)) *
          hexp_cancel
    _ ≤ Real.exp (-2 * (r 0 + r 1 + r 2)) *
          (2 * ((1 + η 0) * (1 + η 1) * (1 + η 2)) *
            (Real.sinh (r 0) ^ 2 * Real.sinh (r 1) ^ 2 * Real.sinh (r 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (by positivity))
          (Real.exp_pos _).le
    _ = Real.exp (-2 * (r 0 + r 1 + r 2)) *
          (2 * (1 + η 0) * (1 + η 1) * (1 + η 2) *
            Real.sinh (r 0) ^ 2 * Real.sinh (r 1) ^ 2 * Real.sinh (r 2) ^ 2) := by ring
    _ ≤ Real.exp (-2 * (r 0 + r 1 + r 2)) * hyperGramDet (fun _ ↦ 1) η u :=
        mul_le_mul_of_nonneg_left hge (Real.exp_pos _).le

/-- Uniform upper bound $e^{-2(r_0 + r_1 + r_2)} G(u) \le 16$ for Thurston hyperbolic circle
packings ($u_a < 0$). -/
theorem exp_neg_two_sum_mul_hyperGramDet_le_of_thurston {η u : Fin 3 → ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (hu : ∀ a, u a < 0) :
    let r := fun a ↦ hyperRadiusOfU (u a)
    Real.exp (-2 * (r 0 + r 1 + r 2)) * hyperGramDet (fun _ ↦ 1) η u ≤ 16 := by
  intro r
  have hle := hyperGramDet_one_le_of_thurston hη hu
  have hc_exp : ∀ a, Real.cosh (r a) ^ 2 ≤ Real.exp (r a) ^ 2 := fun a ↦
    pow_le_pow_left₀ (Real.cosh_pos _).le
      (cosh_le_exp_of_nonneg (hyperRadiusOfU_pos (hu a)).le) 2
  have hprod : Real.cosh (r 0) ^ 2 * Real.cosh (r 1) ^ 2 * Real.cosh (r 2) ^ 2 ≤
      Real.exp (r 0) ^ 2 * Real.exp (r 1) ^ 2 * Real.exp (r 2) ^ 2 :=
    mul_le_mul (mul_le_mul (hc_exp 0) (hc_exp 1) (sq_nonneg _) (sq_nonneg _))
      (hc_exp 2) (sq_nonneg _) (by positivity)
  have hexp_cancel : Real.exp (-2 * (r 0 + r 1 + r 2)) *
      (16 * Real.exp (r 0) ^ 2 * Real.exp (r 1) ^ 2 * Real.exp (r 2) ^ 2) = 16 := by
    rw [show 16 * Real.exp (r 0) ^ 2 * Real.exp (r 1) ^ 2 * Real.exp (r 2) ^ 2 =
        16 * (Real.exp (r 0) * Real.exp (r 0) * (Real.exp (r 1) * Real.exp (r 1)) *
          (Real.exp (r 2) * Real.exp (r 2))) by ring,
      ← mul_assoc, mul_comm (Real.exp _) 16, mul_assoc]
    simp only [← Real.exp_add]
    rw [show -2 * (r 0 + r 1 + r 2) + (r 0 + r 0 + (r 1 + r 1) + (r 2 + r 2)) = 0 by ring,
      Real.exp_zero, mul_one]
  calc Real.exp (-2 * (r 0 + r 1 + r 2)) * hyperGramDet (fun _ ↦ 1) η u
      ≤ Real.exp (-2 * (r 0 + r 1 + r 2)) *
          (16 * Real.cosh (r 0) ^ 2 * Real.cosh (r 1) ^ 2 * Real.cosh (r 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ ≤ Real.exp (-2 * (r 0 + r 1 + r 2)) *
          (16 * Real.exp (r 0) ^ 2 * Real.exp (r 1) ^ 2 * Real.exp (r 2) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        linarith
    _ = 16 := hexp_cancel

private lemma hyperEdgeWeightNum_two_bounds {η u : Fin 3 → ℝ} {R : ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hu : ∀ a, u a < 0) (hr : ∀ a, R ≤ hyperRadiusOfU (u a)) (hR : 0 < R) :
    let r := fun a ↦ hyperRadiusOfU (u a)
    let W2 := (1 - η 2 ^ 2) + (η 0 + η 2 * η 1) + (η 1 + η 2 * η 0)
    Real.tanh R ^ 4 * (Real.cosh (r 0) ^ 2 * Real.cosh (r 1) ^ 2 * Real.cosh (r 2)) * W2 ≤
        hyperEdgeWeightNum (fun _ ↦ 1) η u 2 ∧
      hyperEdgeWeightNum (fun _ ↦ 1) η u 2 ≤
        Real.cosh (r 0) ^ 2 * Real.cosh (r 1) ^ 2 * Real.cosh (r 2) * W2 := by
  intro r W2
  set C0 := Real.cosh (r 0); set C1 := Real.cosh (r 1); set C2 := Real.cosh (r 2)
  set S0 := Real.sinh (r 0); set S1 := Real.sinh (r 1); set S2 := Real.sinh (r 2)
  have htanh_pos : 0 < Real.tanh R :=
    Real.tanh_eq_sinh_div_cosh R ▸ div_pos (Real.sinh_pos_iff.mpr hR) (Real.cosh_pos R)
  have hC0 : 0 < C0 := Real.cosh_pos _; have hC1 : 0 < C1 := Real.cosh_pos _
  have hC2 : 0 < C2 := Real.cosh_pos _
  have hS0 : 0 < S0 := Real.sinh_pos_iff.mpr (hyperRadiusOfU_pos (hu 0))
  have hS1 : 0 < S1 := Real.sinh_pos_iff.mpr (hyperRadiusOfU_pos (hu 1))
  have hS2 : 0 < S2 := Real.sinh_pos_iff.mpr (hyperRadiusOfU_pos (hu 2))
  have hSC0 : S0 ≤ C0 := (Real.sinh_lt_cosh _).le
  have hSC1 : S1 ≤ C1 := (Real.sinh_lt_cosh _).le
  have hSC2 : S2 ≤ C2 := (Real.sinh_lt_cosh _).le
  have htc0 : Real.tanh R * C0 ≤ S0 := tanh_mul_cosh_le_sinh (hr 0)
  have htc1 : Real.tanh R * C1 ≤ S1 := tanh_mul_cosh_le_sinh (hr 1)
  have htc2 : Real.tanh R * C2 ≤ S2 := tanh_mul_cosh_le_sinh (hr 2)
  have hN2_rad : hyperEdgeWeightNum (fun _ ↦ 1) η u 2 =
      C2 * S0 ^ 2 * S1 ^ 2 * (1 - η 2 ^ 2) +
        C0 * S0 * S1 ^ 2 * S2 * (η 1 + η 2 * η 0) +
        C1 * S0 ^ 2 * S1 * S2 * (η 0 + η 2 * η 1) := by
    rw [hyperEdgeWeightNum_def]; dsimp only
    rw [triNext_two, triPrev_two, ← cosh_hyperRadiusOfU (hu 0), ← cosh_hyperRadiusOfU (hu 1),
      ← cosh_hyperRadiusOfU (hu 2), ← sinh_hyperRadiusOfU, ← sinh_hyperRadiusOfU,
      ← sinh_hyperRadiusOfU]; ring
  have he2 : 0 ≤ 1 - η 2 ^ 2 := by nlinarith [(hη 2).1, (hη 2).2]
  have hf0 : 0 ≤ η 0 + η 2 * η 1 := by
    have := (h.2 0).2.2.2; simp only [triNext_zero, triPrev_zero] at this; linarith
  have hf1 : 0 ≤ η 1 + η 2 * η 0 := by
    have := (h.2 1).2.2.2; simp only [triNext_one, triPrev_one] at this; linarith
  have ht0_sq : (Real.tanh R * C0) ^ 2 ≤ S0 ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg htanh_pos.le hC0.le) htc0 2
  have ht1_sq : (Real.tanh R * C1) ^ 2 ≤ S1 ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg htanh_pos.le hC1.le) htc1 2
  have hSC0_sq : S0 ^ 2 ≤ C0 ^ 2 := pow_le_pow_left₀ hS0.le hSC0 2
  have hSC1_sq : S1 ^ 2 ≤ C1 ^ 2 := pow_le_pow_left₀ hS1.le hSC1 2
  set M_lo := Real.tanh R ^ 4 * (C0 ^ 2 * C1 ^ 2 * C2)
  set M_hi := C0 ^ 2 * C1 ^ 2 * C2
  have hm1_ge : M_lo ≤ C2 * S0 ^ 2 * S1 ^ 2 := by
    calc M_lo = C2 * ((Real.tanh R * C0) ^ 2 * (Real.tanh R * C1) ^ 2) := by ring
      _ ≤ C2 * (S0 ^ 2 * S1 ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul ht0_sq ht1_sq (sq_nonneg _) (sq_nonneg _)) hC2.le
      _ = C2 * S0 ^ 2 * S1 ^ 2 := by ring
  have hm2_ge : M_lo ≤ C0 * S0 * S1 ^ 2 * S2 := by
    have ha : Real.tanh R * C0 ^ 2 ≤ C0 * S0 := by
      calc Real.tanh R * C0 ^ 2 = C0 * (Real.tanh R * C0) := by ring
        _ ≤ C0 * S0 := mul_le_mul_of_nonneg_left htc0 hC0.le
    have hb : (Real.tanh R * C1) ^ 2 * (Real.tanh R * C2) ≤ S1 ^ 2 * S2 :=
      mul_le_mul ht1_sq htc2 (mul_nonneg htanh_pos.le hC2.le) (sq_nonneg _)
    calc M_lo = (Real.tanh R * C0 ^ 2) * ((Real.tanh R * C1) ^ 2 * (Real.tanh R * C2)) := by ring
      _ ≤ (C0 * S0) * (S1 ^ 2 * S2) :=
          mul_le_mul ha hb (by positivity) (mul_nonneg hC0.le hS0.le)
      _ = C0 * S0 * S1 ^ 2 * S2 := by ring
  have hm3_ge : M_lo ≤ C1 * S0 ^ 2 * S1 * S2 := by
    have ha : (Real.tanh R * C0) ^ 2 * (Real.tanh R * C1 ^ 2) ≤ S0 ^ 2 * (C1 * S1) := by
      refine mul_le_mul ht0_sq ?_ (by positivity) (sq_nonneg _)
      calc Real.tanh R * C1 ^ 2 = C1 * (Real.tanh R * C1) := by ring
        _ ≤ C1 * S1 := mul_le_mul_of_nonneg_left htc1 hC1.le
    calc M_lo = ((Real.tanh R * C0) ^ 2 * (Real.tanh R * C1 ^ 2)) * (Real.tanh R * C2) := by ring
      _ ≤ (S0 ^ 2 * (C1 * S1)) * S2 :=
          mul_le_mul ha htc2 (mul_nonneg htanh_pos.le hC2.le)
            (mul_nonneg (sq_nonneg _) (mul_nonneg hC1.le hS1.le))
      _ = C1 * S0 ^ 2 * S1 * S2 := by ring
  have hm1_le : C2 * S0 ^ 2 * S1 ^ 2 ≤ M_hi := by
    calc C2 * S0 ^ 2 * S1 ^ 2 = C2 * (S0 ^ 2 * S1 ^ 2) := by ring
      _ ≤ C2 * (C0 ^ 2 * C1 ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hSC0_sq hSC1_sq (sq_nonneg _) (sq_nonneg _)) hC2.le
      _ = M_hi := by ring
  have hm2_le : C0 * S0 * S1 ^ 2 * S2 ≤ M_hi := by
    have ha : (C0 * S0) * S1 ^ 2 ≤ C0 ^ 2 * C1 ^ 2 := by
      refine mul_le_mul ?_ hSC1_sq (sq_nonneg _) (sq_nonneg _)
      simpa [sq] using mul_le_mul_of_nonneg_left hSC0 hC0.le
    exact mul_le_mul ha hSC2 hS2.le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hm3_le : C1 * S0 ^ 2 * S1 * S2 ≤ M_hi := by
    have ha : S0 ^ 2 * (C1 * S1) ≤ C0 ^ 2 * C1 ^ 2 := by
      refine mul_le_mul hSC0_sq ?_ (mul_nonneg hC1.le hS1.le) (sq_nonneg _)
      simpa [sq] using mul_le_mul_of_nonneg_left hSC1 hC1.le
    calc C1 * S0 ^ 2 * S1 * S2 = (S0 ^ 2 * (C1 * S1)) * S2 := by ring
      _ ≤ (C0 ^ 2 * C1 ^ 2) * C2 :=
          mul_le_mul ha hSC2 hS2.le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [hN2_rad]
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hm1_ge he2
    have h2 := mul_le_mul_of_nonneg_right hm2_ge hf1
    have h3 := mul_le_mul_of_nonneg_right hm3_ge hf0
    have hsum : M_lo * W2 = M_lo * (1 - η 2 ^ 2) + M_lo * (η 1 + η 2 * η 0) +
        M_lo * (η 0 + η 2 * η 1) := by dsimp only [W2]; ring
    linarith
  · have h1 := mul_le_mul_of_nonneg_right hm1_le he2
    have h2 := mul_le_mul_of_nonneg_right hm2_le hf1
    have h3 := mul_le_mul_of_nonneg_right hm3_le hf0
    have hsum : M_hi * W2 = M_hi * (1 - η 2 ^ 2) + M_hi * (η 1 + η 2 * η 0) +
        M_hi * (η 0 + η 2 * η 1) := by dsimp only [W2]; ring
    linarith

private lemma hyperEdgeWeight_mul_sub_one_two_bounds {η u : Fin 3 → ℝ} {R : ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hR : 0 < R) (hu : ∀ a, u a < 0) (hr : ∀ a, R ≤ hyperRadiusOfU (u a)) :
    let W2 := (1 - η 2 ^ 2) + (η 0 + η 2 * η 1) + (η 1 + η 2 * η 0)
    let K2 := (1 + η 2) *
      Real.sqrt (2 * ((1 + η 0) * (1 + η 1) * (1 + η 2))) * Real.tanh R ^ 3
    Real.tanh R ^ 4 / 12 * W2 ≤
        hyperEdgeWeight (fun _ ↦ 1) η u 2 * (hyperCoshEdgeLen (fun _ ↦ 1) η u 2 - 1) ∧
      hyperEdgeWeight (fun _ ↦ 1) η u 2 * (hyperCoshEdgeLen (fun _ ↦ 1) η u 2 - 1) ≤
        2 / K2 * W2 := by
  intro W2 K2
  have hadm := isHyperTriAdmissible_of_thurston hη h hu
  obtain ⟨hnum_ge, hnum_le⟩ := hyperEdgeWeightNum_two_bounds hη h hu hr hR
  set r := fun a ↦ hyperRadiusOfU (u a)
  set C0 := Real.cosh (r 0); set C1 := Real.cosh (r 1); set C2 := Real.cosh (r 2)
  set S0 := Real.sinh (r 0); set S1 := Real.sinh (r 1); set S2 := Real.sinh (r 2)
  set c2 := hyperCoshEdgeLen (fun _ ↦ 1) η u 2
  set sG := Real.sqrt (hyperGramDet (fun _ ↦ 1) η u)
  have htanh_pos : 0 < Real.tanh R :=
    Real.tanh_eq_sinh_div_cosh R ▸ div_pos (Real.sinh_pos_iff.mpr hR) (Real.cosh_pos R)
  have hC0 : 1 ≤ C0 := Real.one_le_cosh _; have hC1 : 1 ≤ C1 := Real.one_le_cosh _
  have hC2 : 1 ≤ C2 := Real.one_le_cosh _
  have hC0_pos : 0 < C0 := Real.cosh_pos _; have hC1_pos : 0 < C1 := Real.cosh_pos _
  have hC2_pos : 0 < C2 := Real.cosh_pos _
  have hS0 : 0 < S0 := Real.sinh_pos_iff.mpr (hyperRadiusOfU_pos (hu 0))
  have hS1 : 0 < S1 := Real.sinh_pos_iff.mpr (hyperRadiusOfU_pos (hu 1))
  have hSC0 : S0 ≤ C0 := (Real.sinh_lt_cosh _).le
  have hSC1 : S1 ≤ C1 := (Real.sinh_lt_cosh _).le
  have htc0 : Real.tanh R * C0 ≤ S0 := tanh_mul_cosh_le_sinh (hr 0)
  have htc1 : Real.tanh R * C1 ≤ S1 := tanh_mul_cosh_le_sinh (hr 1)
  have htc2 : Real.tanh R * C2 ≤ S2 := tanh_mul_cosh_le_sinh (hr 2)
  have hc2_gt : 1 < c2 := hadm.2.1 2
  have hsG_pos : 0 < sG := Real.sqrt_pos.mpr hadm.hyperGramDet_pos
  have heq : hyperEdgeWeight (fun _ ↦ 1) η u 2 * (c2 - 1) =
      hyperEdgeWeightNum (fun _ ↦ 1) η u 2 / ((c2 + 1) * sG) := by
    rw [hyperEdgeWeight_def, show c2 ^ 2 - 1 = (c2 - 1) * (c2 + 1) by ring,
      mul_assoc, div_mul_eq_mul_div, mul_comm _ (c2 - 1),
      mul_div_mul_left _ _ (by linarith : c2 - 1 ≠ 0)]
  have he2 : 0 ≤ 1 - η 2 ^ 2 := by nlinarith [(hη 2).1, (hη 2).2]
  have hf0 : 0 ≤ η 0 + η 2 * η 1 := by
    have := (h.2 0).2.2.2; simp only [triNext_zero, triPrev_zero] at this; linarith
  have hf1 : 0 ≤ η 1 + η 2 * η 0 := by
    have := (h.2 1).2.2.2; simp only [triNext_one, triPrev_one] at this; linarith
  have hW2_nn : 0 ≤ W2 := by dsimp only [W2]; linarith
  have hc2_rad : c2 = C0 * C1 + η 2 * S0 * S1 := by
    have h2 := hyperCoshEdgeLen_one_eq_radius (η := η) hu 2
    rw [triNext_two, triPrev_two] at h2; exact h2
  have hc2_le : c2 + 1 ≤ 3 * (C0 * C1) := by
    rw [hc2_rad]
    have hSS : S0 * S1 ≤ C0 * C1 := mul_le_mul hSC0 hSC1 hS1.le hC0_pos.le
    have h1CC : 1 ≤ C0 * C1 := one_le_mul_of_one_le_of_one_le hC0 hC1
    have hηSS : η 2 * S0 * S1 ≤ C0 * C1 := by
      calc η 2 * S0 * S1 = η 2 * (S0 * S1) := by ring
        _ ≤ 1 * (S0 * S1) := mul_le_mul_of_nonneg_right (hη 2).2 (mul_pos hS0 hS1).le
        _ ≤ C0 * C1 := by linarith
    linarith
  have hc2_ge : (1 + η 2) / 2 * (C0 * C1) ≤ c2 + 1 := by
    rw [hc2_rad]
    have hSS : S0 * S1 ≤ C0 * C1 := mul_le_mul hSC0 hSC1 hS1.le hC0_pos.le
    have hid : C0 * C1 + η 2 * S0 * S1 - (1 + η 2) / 2 * (C0 * C1) =
        (1 - η 2) / 2 * (C0 * C1 - S0 * S1) + (1 + η 2) / 2 * (S0 * S1) := by ring
    have ht1 : 0 ≤ (1 - η 2) / 2 * (C0 * C1 - S0 * S1) :=
      mul_nonneg (by linarith [(hη 2).2]) (sub_nonneg.mpr hSS)
    have ht2 : 0 ≤ (1 + η 2) / 2 * (S0 * S1) :=
      mul_nonneg (by linarith [(hη 2).1]) (mul_pos hS0 hS1).le
    linarith
  have hsG_le : sG ≤ 4 * C0 * C1 * C2 := by
    have hGle := hyperGramDet_one_le_of_thurston hη hu
    rw [show 16 * C0 ^ 2 * C1 ^ 2 * C2 ^ 2 = (4 * C0 * C1 * C2) ^ 2 by ring] at hGle
    exact (Real.sqrt_le_sqrt hGle).trans (Real.sqrt_sq (by positivity)).le
  have hp0 : 0 < 1 + η 0 := by linarith [(hη 0).1]
  have hp1 : 0 < 1 + η 1 := by linarith [(hη 1).1]
  have hp2 : 0 < 1 + η 2 := by linarith [(hη 2).1]
  have hprod_p : 0 < 2 * ((1 + η 0) * (1 + η 1) * (1 + η 2)) := by positivity
  have hsG_ge : Real.sqrt (2 * ((1 + η 0) * (1 + η 1) * (1 + η 2))) *
      Real.tanh R ^ 3 * (C0 * C1 * C2) ≤ sG := by
    have hGge := hyperGramDet_one_ge_of_thurston hη h hu
    rw [← sinh_hyperRadiusOfU, ← sinh_hyperRadiusOfU, ← sinh_hyperRadiusOfU] at hGge
    have hS012 : (Real.tanh R * C0) ^ 2 * (Real.tanh R * C1) ^ 2 * (Real.tanh R * C2) ^ 2 ≤
        S0 ^ 2 * S1 ^ 2 * S2 ^ 2 :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) htc0 2)
        (pow_le_pow_left₀ (by positivity) htc1 2) (sq_nonneg _) (sq_nonneg _))
        (pow_le_pow_left₀ (by positivity) htc2 2) (sq_nonneg _) (by positivity)
    have hlow : (Real.sqrt (2 * ((1 + η 0) * (1 + η 1) * (1 + η 2))) *
        Real.tanh R ^ 3 * (C0 * C1 * C2)) ^ 2 ≤ hyperGramDet (fun _ ↦ 1) η u := by
      calc (Real.sqrt (2 * ((1 + η 0) * (1 + η 1) * (1 + η 2))) *
              Real.tanh R ^ 3 * (C0 * C1 * C2)) ^ 2
          = 2 * ((1 + η 0) * (1 + η 1) * (1 + η 2)) *
              ((Real.tanh R * C0) ^ 2 * (Real.tanh R * C1) ^ 2 * (Real.tanh R * C2) ^ 2) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hprod_p.le]; ring
        _ ≤ 2 * ((1 + η 0) * (1 + η 1) * (1 + η 2)) * (S0 ^ 2 * S1 ^ 2 * S2 ^ 2) :=
            mul_le_mul_of_nonneg_left hS012 hprod_p.le
        _ = 2 * (1 + η 0) * (1 + η 1) * (1 + η 2) * S0 ^ 2 * S1 ^ 2 * S2 ^ 2 := by ring
        _ ≤ hyperGramDet (fun _ ↦ 1) η u := hGge
    exact (Real.sqrt_sq (by positivity)).symm.le.trans (Real.sqrt_le_sqrt hlow)
  have hden_pos : 0 < (c2 + 1) * sG := mul_pos (by linarith) hsG_pos
  have hCC_pos : 0 < C0 ^ 2 * C1 ^ 2 * C2 := by positivity
  have hden_le : (c2 + 1) * sG ≤ 12 * (C0 ^ 2 * C1 ^ 2 * C2) := by
    calc (c2 + 1) * sG ≤ (3 * (C0 * C1)) * (4 * C0 * C1 * C2) :=
          mul_le_mul hc2_le hsG_le hsG_pos.le (by positivity)
      _ = 12 * (C0 ^ 2 * C1 ^ 2 * C2) := by ring
  have hK2_pos : 0 < K2 := by dsimp only [K2]; positivity
  have hden_ge : K2 / 2 * (C0 ^ 2 * C1 ^ 2 * C2) ≤ (c2 + 1) * sG := by
    calc K2 / 2 * (C0 ^ 2 * C1 ^ 2 * C2)
        = ((1 + η 2) / 2 * (C0 * C1)) *
            (Real.sqrt (2 * ((1 + η 0) * (1 + η 1) * (1 + η 2))) *
              Real.tanh R ^ 3 * (C0 * C1 * C2)) := by dsimp only [K2]; ring
      _ ≤ (c2 + 1) * sG := mul_le_mul hc2_ge hsG_ge (by positivity) (by linarith)
  rw [heq]
  refine ⟨?_, ?_⟩
  · calc Real.tanh R ^ 4 / 12 * W2
        = (Real.tanh R ^ 4 * (C0 ^ 2 * C1 ^ 2 * C2) * W2) / (12 * (C0 ^ 2 * C1 ^ 2 * C2)) := by
          field_simp
      _ ≤ (Real.tanh R ^ 4 * (C0 ^ 2 * C1 ^ 2 * C2) * W2) / ((c2 + 1) * sG) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ ≤ hyperEdgeWeightNum (fun _ ↦ 1) η u 2 / ((c2 + 1) * sG) :=
          div_le_div_of_nonneg_right hnum_ge hden_pos.le
  · calc hyperEdgeWeightNum (fun _ ↦ 1) η u 2 / ((c2 + 1) * sG)
        ≤ (C0 ^ 2 * C1 ^ 2 * C2 * W2) / ((c2 + 1) * sG) :=
          div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ ≤ (C0 ^ 2 * C1 ^ 2 * C2 * W2) / (K2 / 2 * (C0 ^ 2 * C1 ^ 2 * C2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = 2 / K2 * W2 := by field_simp

/-- Uniform lower bound on the single-edge area-derivative term
$(-M_{ij})(\cosh l_{\{i,j\}} - 1)$ when $r_a \ge R > 0$:
$\frac{\tanh^4 R}{12}((1 - \eta_k^2) + (\eta_i + \eta_k \eta_j) + (\eta_j + \eta_k \eta_i))
\le (-M_{ij})(\cosh l_k - 1)$ where $k = \mathrm{triOther}(i, j)$. -/
theorem neg_hyperTriJacobian_mul_cosh_sub_one_ge_of_thurston {η u : Fin 3 → ℝ} {R : ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hR : 0 < R) (hu : ∀ a, u a < 0) (hr : ∀ a, R ≤ hyperRadiusOfU (u a))
    {i j : Fin 3} (hij : i ≠ j) :
    let k := triOther i j
    Real.tanh R ^ 4 / 12 *
        ((1 - η k ^ 2) + (η i + η k * η j) + (η j + η k * η i)) ≤
      (-hyperTriJacobian (fun _ ↦ 1) η u i j) *
        (hyperCoshEdgeLen (fun _ ↦ 1) η u k - 1) := by
  intro k
  rw [hyperTriJacobian_offDiag _ _ _ hij, neg_neg]
  let σ : Equiv.Perm (Fin 3) :=
    match k with
    | 0 => Equiv.swap 0 2 * Equiv.swap 0 1
    | 1 => Equiv.swap 0 1 * Equiv.swap 0 2
    | 2 => 1
  have hb := (hyperEdgeWeight_mul_sub_one_two_bounds
    (η := η ∘ σ) (u := u ∘ σ) (R := R)
    (fun a ↦ hη (σ a)) ((hyperTriStructCond_perm σ).mpr h) hR
    (fun a ↦ hu (σ a)) (fun a ↦ hr (σ a))).1
  have hw_perm : hyperEdgeWeight (fun _ ↦ 1) (η ∘ σ) (u ∘ σ) 2 =
      hyperEdgeWeight (fun _ ↦ 1) η u (σ 2) :=
    hyperEdgeWeight_perm σ (fun _ ↦ 1) η u 2
  have hc_perm : hyperCoshEdgeLen (fun _ ↦ 1) (η ∘ σ) (u ∘ σ) 2 =
      hyperCoshEdgeLen (fun _ ↦ 1) η u (σ 2) :=
    hyperCoshEdgeLen_perm σ (fun _ ↦ 1) η u 2
  rw [hw_perm, hc_perm] at hb
  simp only [Function.comp_apply] at hb
  have hcases : ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) ∨
      ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) ∨
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
    revert hij; fin_cases i <;> fin_cases j <;> decide
  rcases hcases with hij' | hij' | hij'
  · rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hk : k = 0 := rfl
      have h0 : σ 0 = 1 := by decide
      have h1 : σ 1 = 2 := by decide
      have h2 : σ 2 = 0 := by decide
      rw [h0, h1, h2] at hb; rw [hk, show triOther 1 2 = 0 from rfl]; linarith
    · have hk : k = 0 := rfl
      have h0 : σ 0 = 1 := by decide
      have h1 : σ 1 = 2 := by decide
      have h2 : σ 2 = 0 := by decide
      rw [h0, h1, h2] at hb; rw [hk, show triOther 2 1 = 0 from rfl]; linarith
  · rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hk : k = 1 := rfl
      have h0 : σ 0 = 2 := by decide
      have h1 : σ 1 = 0 := by decide
      have h2 : σ 2 = 1 := by decide
      rw [h0, h1, h2] at hb; rw [hk, show triOther 0 2 = 1 from rfl]; linarith
    · have hk : k = 1 := rfl
      have h0 : σ 0 = 2 := by decide
      have h1 : σ 1 = 0 := by decide
      have h2 : σ 2 = 1 := by decide
      rw [h0, h1, h2] at hb; rw [hk, show triOther 2 0 = 1 from rfl]; linarith
  · rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hk : k = 2 := rfl
      have h0 : σ 0 = 0 := by decide
      have h1 : σ 1 = 1 := by decide
      have h2 : σ 2 = 2 := by decide
      rw [h0, h1, h2] at hb; rw [hk, show triOther 0 1 = 2 from rfl]; linarith
    · have hk : k = 2 := rfl
      have h0 : σ 0 = 0 := by decide
      have h1 : σ 1 = 1 := by decide
      have h2 : σ 2 = 2 := by decide
      rw [h0, h1, h2] at hb; rw [hk, show triOther 1 0 = 2 from rfl]; linarith

/-- Uniform upper bound on the single-edge area-derivative term
$(-M_{ij})(\cosh l_{\{i,j\}} - 1)$ when $r_a \ge R > 0$:
$(-M_{ij})(\cosh l_k - 1) \le \frac{2}{(1 + \eta_k)\sqrt{2(1+\eta_0)(1+\eta_1)(1+\eta_2)}\tanh^3 R}
\bigl((1 - \eta_k^2) + (\eta_i + \eta_k \eta_j) + (\eta_j + \eta_k \eta_i)\bigr)$. -/
theorem neg_hyperTriJacobian_mul_cosh_sub_one_le_of_thurston {η u : Fin 3 → ℝ} {R : ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hR : 0 < R) (hu : ∀ a, u a < 0) (hr : ∀ a, R ≤ hyperRadiusOfU (u a))
    {i j : Fin 3} (hij : i ≠ j) :
    let k := triOther i j
    (-hyperTriJacobian (fun _ ↦ 1) η u i j) *
        (hyperCoshEdgeLen (fun _ ↦ 1) η u k - 1) ≤
      2 / ((1 + η k) * Real.sqrt (2 * ((1 + η 0) * (1 + η 1) * (1 + η 2))) * Real.tanh R ^ 3) *
        ((1 - η k ^ 2) + (η i + η k * η j) + (η j + η k * η i)) := by
  intro k
  rw [hyperTriJacobian_offDiag _ _ _ hij, neg_neg]
  let σ : Equiv.Perm (Fin 3) :=
    match k with
    | 0 => Equiv.swap 0 2 * Equiv.swap 0 1
    | 1 => Equiv.swap 0 1 * Equiv.swap 0 2
    | 2 => 1
  have hb := (hyperEdgeWeight_mul_sub_one_two_bounds
    (η := η ∘ σ) (u := u ∘ σ) (R := R)
    (fun a ↦ hη (σ a)) ((hyperTriStructCond_perm σ).mpr h) hR
    (fun a ↦ hu (σ a)) (fun a ↦ hr (σ a))).2
  have hw_perm : hyperEdgeWeight (fun _ ↦ 1) (η ∘ σ) (u ∘ σ) 2 =
      hyperEdgeWeight (fun _ ↦ 1) η u (σ 2) :=
    hyperEdgeWeight_perm σ (fun _ ↦ 1) η u 2
  have hc_perm : hyperCoshEdgeLen (fun _ ↦ 1) (η ∘ σ) (u ∘ σ) 2 =
      hyperCoshEdgeLen (fun _ ↦ 1) η u (σ 2) :=
    hyperCoshEdgeLen_perm σ (fun _ ↦ 1) η u 2
  rw [hw_perm, hc_perm] at hb
  simp only [Function.comp_apply] at hb
  have hcases : ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) ∨
      ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) ∨
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
    revert hij; fin_cases i <;> fin_cases j <;> decide
  rcases hcases with hij' | hij' | hij'
  · rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hk : k = 0 := rfl
      have h0 : σ 0 = 1 := by decide
      have h1 : σ 1 = 2 := by decide
      have h2 : σ 2 = 0 := by decide
      rw [h0, h1, h2, show 2 * ((1 + η 1) * (1 + η 2) * (1 + η 0)) =
        2 * ((1 + η 0) * (1 + η 1) * (1 + η 2)) by ring] at hb
      rw [hk, show triOther 1 2 = 0 from rfl]; exact hb
    · have hk : k = 0 := rfl
      have h0 : σ 0 = 1 := by decide
      have h1 : σ 1 = 2 := by decide
      have h2 : σ 2 = 0 := by decide
      rw [h0, h1, h2, show 2 * ((1 + η 1) * (1 + η 2) * (1 + η 0)) =
        2 * ((1 + η 0) * (1 + η 1) * (1 + η 2)) by ring] at hb
      rw [hk, show triOther 2 1 = 0 from rfl]; convert hb using 2; ring
  · rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hk : k = 1 := rfl
      have h0 : σ 0 = 2 := by decide
      have h1 : σ 1 = 0 := by decide
      have h2 : σ 2 = 1 := by decide
      rw [h0, h1, h2, show 2 * ((1 + η 2) * (1 + η 0) * (1 + η 1)) =
        2 * ((1 + η 0) * (1 + η 1) * (1 + η 2)) by ring] at hb
      rw [hk, show triOther 0 2 = 1 from rfl]; convert hb using 2; ring
    · have hk : k = 1 := rfl
      have h0 : σ 0 = 2 := by decide
      have h1 : σ 1 = 0 := by decide
      have h2 : σ 2 = 1 := by decide
      rw [h0, h1, h2, show 2 * ((1 + η 2) * (1 + η 0) * (1 + η 1)) =
        2 * ((1 + η 0) * (1 + η 1) * (1 + η 2)) by ring] at hb
      rw [hk, show triOther 2 0 = 1 from rfl]; exact hb
  · rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hk : k = 2 := rfl
      have h0 : σ 0 = 0 := by decide
      have h1 : σ 1 = 1 := by decide
      have h2 : σ 2 = 2 := by decide
      rw [h0, h1, h2] at hb
      rw [hk, show triOther 0 1 = 2 from rfl]; exact hb
    · have hk : k = 2 := rfl
      have h0 : σ 0 = 0 := by decide
      have h1 : σ 1 = 1 := by decide
      have h2 : σ 2 = 2 := by decide
      rw [h0, h1, h2] at hb
      rw [hk, show triOther 1 0 = 2 from rfl]; convert hb using 2; ring

/-- Strict positivity of the combinatorial vertex weight sum
$\bigl((1 - \eta_{i+1}^2) + (\eta_i + \eta_{i+1}\eta_{i+2}) + (\eta_{i+2} + \eta_{i+1}\eta_i)\bigr)
+ \bigl((1 - \eta_{i+2}^2) + (\eta_i + \eta_{i+2}\eta_{i+1}) + (\eta_{i+1} + \eta_{i+2}\eta_i)\bigr)
> 0$ under Thurston circle-packing hypotheses. -/
lemma thurston_vertexWeightSum_pos {η : Fin 3 → ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η) (i : Fin 3) :
    let j := triNext i; let k := triPrev i
    0 < ((1 - η k ^ 2) + (η i + η k * η j) + (η j + η k * η i)) +
        ((1 - η j ^ 2) + (η i + η j * η k) + (η k + η j * η i)) := by
  intro j k
  have hek : 0 ≤ 1 - η k ^ 2 := by nlinarith [(hη k).1, (hη k).2]
  have hej : 0 ≤ 1 - η j ^ 2 := by nlinarith [(hη j).1, (hη j).2]
  have hfi : 0 ≤ η i + η j * η k := by
    have hc := (h.2 i).2.2.2; dsimp only [j, k]; linarith
  have hfj : 0 ≤ η j + η k * η i := by
    have hc := (h.2 j).2.2.2
    have hn : triNext j = k := by dsimp only [j, k]; fin_cases i <;> decide
    have hp : triPrev j = i := by dsimp only [j]; fin_cases i <;> decide
    rw [hn, hp] at hc; linarith
  have hfk : 0 ≤ η k + η i * η j := by
    have hc := (h.2 k).2.2.2
    have hn : triNext k = i := by dsimp only [k]; fin_cases i <;> decide
    have hp : triPrev k = j := by dsimp only [j, k]; fin_cases i <;> decide
    rw [hn, hp] at hc; linarith
  by_contra! hle
  have hk1 : η k = 1 := by
    rcases mul_eq_zero.mp (show (1 - η k) * (1 + η k) = 0 by linarith) with h1 | h2
    · linarith
    · linarith [(hη k).1]
  have hj1 : η j = 1 := by
    rcases mul_eq_zero.mp (show (1 - η j) * (1 + η j) = 0 by linarith) with h1 | h2
    · linarith
    · linarith [(hη j).1]
  have hfi0 : η i + η j * η k = 0 := by linarith
  rw [hj1, hk1] at hfi0; linarith [(hη i).1]

/-- Single-triangle uniform positive lower bound on $\sum_j M_{ij} =
\frac{\partial\,\mathrm{Area}}{\partial u_i}$ when $r_a \ge R > 0$. -/
theorem hyperTriJacobian_rowSum_ge_of_thurston {η u : Fin 3 → ℝ} {R : ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hR : 0 < R) (hu : ∀ a, u a < 0) (hr : ∀ a, R ≤ hyperRadiusOfU (u a)) (i : Fin 3) :
    let j := triNext i; let k := triPrev i
    Real.tanh R ^ 4 / 12 *
        (((1 - η k ^ 2) + (η i + η k * η j) + (η j + η k * η i)) +
          ((1 - η j ^ 2) + (η i + η j * η k) + (η k + η j * η i))) ≤
      ∑ m : Fin 3, hyperTriJacobian (fun _ ↦ 1) η u i m := by
  intro j k
  have hij : i ≠ j := (triNext_ne_self i).symm
  have hik : i ≠ k := (triPrev_ne_self i).symm
  have ho_ij : triOther i j = k := by dsimp only [j, k]; fin_cases i <;> decide
  have ho_ik : triOther i k = j := by dsimp only [j, k]; fin_cases i <;> decide
  have hb1 := neg_hyperTriJacobian_mul_cosh_sub_one_ge_of_thurston hη h hR hu hr hij
  have hb2 := neg_hyperTriJacobian_mul_cosh_sub_one_ge_of_thurston hη h hR hu hr hik
  dsimp only at hb1 hb2
  rw [ho_ij, hyperTriJacobian_offDiag _ _ _ hij, ho_ij, neg_neg] at hb1
  rw [ho_ik, hyperTriJacobian_offDiag _ _ _ hik, ho_ik, neg_neg] at hb2
  rw [hyperTriJacobian_rowSum_eq]; dsimp only [j, k] at hb1 hb2
  linarith

/-- Single-triangle uniform upper bound on $\sum_j M_{ij} =
\frac{\partial\,\mathrm{Area}}{\partial u_i}$ when $r_a \ge R > 0$. -/
theorem hyperTriJacobian_rowSum_le_of_thurston {η u : Fin 3 → ℝ} {R : ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hR : 0 < R) (hu : ∀ a, u a < 0) (hr : ∀ a, R ≤ hyperRadiusOfU (u a)) (i : Fin 3) :
    let j := triNext i; let k := triPrev i
    let S := Real.sqrt (2 * ((1 + η 0) * (1 + η 1) * (1 + η 2))) * Real.tanh R ^ 3
    ∑ m : Fin 3, hyperTriJacobian (fun _ ↦ 1) η u i m ≤
      2 / ((1 + η k) * S) * ((1 - η k ^ 2) + (η i + η k * η j) + (η j + η k * η i)) +
        2 / ((1 + η j) * S) * ((1 - η j ^ 2) + (η i + η j * η k) + (η k + η j * η i)) := by
  intro j k S
  have hij : i ≠ j := (triNext_ne_self i).symm
  have hik : i ≠ k := (triPrev_ne_self i).symm
  have ho_ij : triOther i j = k := by dsimp only [j, k]; fin_cases i <;> decide
  have ho_ik : triOther i k = j := by dsimp only [j, k]; fin_cases i <;> decide
  have hb1 := neg_hyperTriJacobian_mul_cosh_sub_one_le_of_thurston hη h hR hu hr hij
  have hb2 := neg_hyperTriJacobian_mul_cosh_sub_one_le_of_thurston hη h hR hu hr hik
  dsimp only at hb1 hb2
  rw [ho_ij, hyperTriJacobian_offDiag _ _ _ hij, ho_ij, neg_neg] at hb1
  rw [ho_ik, hyperTriJacobian_offDiag _ _ _ hik, ho_ik, neg_neg] at hb2
  rw [hyperTriJacobian_rowSum_eq]
  change (hyperCoshEdgeLen (fun _ ↦ 1) η u j - 1) * hyperEdgeWeight (fun _ ↦ 1) η u j +
      (hyperCoshEdgeLen (fun _ ↦ 1) η u k - 1) * hyperEdgeWeight (fun _ ↦ 1) η u k ≤ _
  have heq1 : (1 + η k) * S =
      (1 + η k) * Real.sqrt (2 * ((1 + η 0) * (1 + η 1) * (1 + η 2))) * Real.tanh R ^ 3 := by
    dsimp only [S]; ring
  have heq2 : (1 + η j) * S =
      (1 + η j) * Real.sqrt (2 * ((1 + η 0) * (1 + η 1) * (1 + η 2))) * Real.tanh R ^ 3 := by
    dsimp only [S]; ring
  rw [heq1, heq2, mul_comm (hyperCoshEdgeLen _ _ _ j - 1), mul_comm (hyperCoshEdgeLen _ _ _ k - 1)]
  linarith [hb1, hb2]

/-! ### Single-triangle angle decay as $r_i \to +\infty$ -/

private lemma hyperCosAngle_zero_nonneg_and_denom_ge {η u : Fin 3 → ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hu : ∀ a, u a < 0)
    (hC0_1 : 4 ≤ (1 + η 1) * Real.cosh (hyperRadiusOfU (u 0)))
    (hC0_2 : 4 ≤ (1 + η 2) * Real.cosh (hyperRadiusOfU (u 0))) :
    let r := fun a ↦ hyperRadiusOfU (u a)
    let c1 := hyperCoshEdgeLen (fun _ ↦ 1) η u 1
    let c2 := hyperCoshEdgeLen (fun _ ↦ 1) η u 2
    0 ≤ hyperCosAngle (fun _ ↦ 1) η u 0 ∧
      (1 + η 1) ^ 2 * (1 + η 2) ^ 2 / 64 *
        (Real.cosh (r 0) ^ 4 * Real.cosh (r 1) ^ 2 * Real.cosh (r 2) ^ 2) ≤
        (c1 ^ 2 - 1) * (c2 ^ 2 - 1) := by
  intro r c1 c2
  have hadm := isHyperTriAdmissible_of_thurston hη h hu
  have hp1 : 0 < 1 + η 1 := by linarith [(hη 1).1]
  have hp2 : 0 < 1 + η 2 := by linarith [(hη 2).1]
  set c0 := hyperCoshEdgeLen (fun _ ↦ 1) η u 0
  have hc1_gt : 1 < c1 := hadm.2.1 1
  have hc2_gt : 1 < c2 := hadm.2.1 2
  have hc1_sq_pos : 0 < c1 ^ 2 - 1 := by nlinarith
  have hc2_sq_pos : 0 < c2 ^ 2 - 1 := by nlinarith
  have hS0 : 0 ≤ Real.sinh (r 0) := Real.sinh_nonneg_iff.mpr (hyperRadiusOfU_pos (hu 0)).le
  have hS1 : 0 ≤ Real.sinh (r 1) := Real.sinh_nonneg_iff.mpr (hyperRadiusOfU_pos (hu 1)).le
  have hS2 : 0 ≤ Real.sinh (r 2) := Real.sinh_nonneg_iff.mpr (hyperRadiusOfU_pos (hu 2)).le
  have hc1_lb : (1 + η 1) / 2 * (Real.cosh (r 2) * Real.cosh (r 0)) ≤ c1 := by
    have hge := hyperCoshEdgeLen_one_ge_mul_add (η := η) (hη 1).2 hu (k := 1)
    dsimp only at hge
    rw [triNext_one, triPrev_one, min_eq_right (by linarith [(hη 1).2])] at hge
    exact (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)).trans hge
  have hc2_lb : (1 + η 2) / 2 * (Real.cosh (r 0) * Real.cosh (r 1)) ≤ c2 := by
    have hge := hyperCoshEdgeLen_one_ge_mul_add (η := η) (hη 2).2 hu (k := 2)
    dsimp only at hge
    rw [triNext_two, triPrev_two, min_eq_right (by linarith [(hη 2).2])] at hge
    exact (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)).trans hge
  have hc1_ge2 : 2 * Real.cosh (r 2) ≤ c1 := by
    calc 2 * Real.cosh (r 2) ≤ ((1 + η 1) / 2 * Real.cosh (r 0)) * Real.cosh (r 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.cosh_pos _).le
      _ = (1 + η 1) / 2 * (Real.cosh (r 2) * Real.cosh (r 0)) := by ring
      _ ≤ c1 := hc1_lb
  have hc2_ge2 : 2 * Real.cosh (r 1) ≤ c2 := by
    calc 2 * Real.cosh (r 1) ≤ ((1 + η 2) / 2 * Real.cosh (r 0)) * Real.cosh (r 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.cosh_pos _).le
      _ = (1 + η 2) / 2 * (Real.cosh (r 0) * Real.cosh (r 1)) := by ring
      _ ≤ c2 := hc2_lb
  have hc0_ub : c0 ≤ 2 * Real.cosh (r 1) * Real.cosh (r 2) := by
    have hle := hyperCoshEdgeLen_one_le_add (η := η) (hη 0).2 hu (k := 0)
    dsimp only at hle; rw [triNext_zero, triPrev_zero] at hle
    have hm := mul_le_mul (Real.sinh_lt_cosh (r 1)).le (Real.sinh_lt_cosh (r 2)).le hS2
      (Real.cosh_pos _).le
    linarith
  have hcos_nn : 0 ≤ hyperCosAngle (fun _ ↦ 1) η u 0 := by
    rw [hadm.hyperCosAngle_eq_coshEdge 0, triNext_zero, triPrev_zero]
    have hprod_c : c0 ≤ c1 * c2 := by
      have hm : (2 * Real.cosh (r 2)) * (2 * Real.cosh (r 1)) ≤ c1 * c2 :=
        mul_le_mul hc1_ge2 hc2_ge2 (by positivity) (by linarith)
      have hp : 0 ≤ Real.cosh (r 1) * Real.cosh (r 2) :=
        mul_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le
      linarith
    have hden_pos : 0 < Real.sqrt (c1 ^ 2 - 1) * Real.sqrt (c2 ^ 2 - 1) :=
      mul_pos (Real.sqrt_pos.mpr hc1_sq_pos) (Real.sqrt_pos.mpr hc2_sq_pos)
    exact div_nonneg (by linarith) hden_pos.le
  have hs1_lb : (1 + η 1) ^ 2 / 8 * (Real.cosh (r 0) ^ 2 * Real.cosh (r 2) ^ 2) ≤ c1 ^ 2 - 1 := by
    have hc1_2 : 2 ≤ c1 := by linarith [Real.one_le_cosh (r 2)]
    have hsq := mul_self_le_mul_self (by positivity) hc1_lb
    have hhalf : c1 ^ 2 / 2 ≤ c1 ^ 2 - 1 := by linarith [sq_nonneg (c1 - 2)]
    calc (1 + η 1) ^ 2 / 8 * (Real.cosh (r 0) ^ 2 * Real.cosh (r 2) ^ 2)
        = ((1 + η 1) / 2 * (Real.cosh (r 2) * Real.cosh (r 0))) *
            ((1 + η 1) / 2 * (Real.cosh (r 2) * Real.cosh (r 0))) / 2 := by ring
      _ ≤ (c1 * c1) / 2 := div_le_div_of_nonneg_right hsq zero_le_two
      _ = c1 ^ 2 / 2 := by ring
      _ ≤ c1 ^ 2 - 1 := hhalf
  have hs2_lb : (1 + η 2) ^ 2 / 8 * (Real.cosh (r 0) ^ 2 * Real.cosh (r 1) ^ 2) ≤ c2 ^ 2 - 1 := by
    have hc2_2 : 2 ≤ c2 := by linarith [Real.one_le_cosh (r 1)]
    have hsq := mul_self_le_mul_self (by positivity) hc2_lb
    have hhalf : c2 ^ 2 / 2 ≤ c2 ^ 2 - 1 := by linarith [sq_nonneg (c2 - 2)]
    calc (1 + η 2) ^ 2 / 8 * (Real.cosh (r 0) ^ 2 * Real.cosh (r 1) ^ 2)
        = ((1 + η 2) / 2 * (Real.cosh (r 0) * Real.cosh (r 1))) *
            ((1 + η 2) / 2 * (Real.cosh (r 0) * Real.cosh (r 1))) / 2 := by ring
      _ ≤ (c2 * c2) / 2 := div_le_div_of_nonneg_right hsq zero_le_two
      _ = c2 ^ 2 / 2 := by ring
      _ ≤ c2 ^ 2 - 1 := hhalf
  refine ⟨hcos_nn, ?_⟩
  calc (1 + η 1) ^ 2 * (1 + η 2) ^ 2 / 64 *
          (Real.cosh (r 0) ^ 4 * Real.cosh (r 1) ^ 2 * Real.cosh (r 2) ^ 2)
      = ((1 + η 1) ^ 2 / 8 * (Real.cosh (r 0) ^ 2 * Real.cosh (r 2) ^ 2)) *
          ((1 + η 2) ^ 2 / 8 * (Real.cosh (r 0) ^ 2 * Real.cosh (r 1) ^ 2)) := by ring
    _ ≤ (c1 ^ 2 - 1) * (c2 ^ 2 - 1) :=
        mul_le_mul hs1_lb hs2_lb (by positivity) hc1_sq_pos.le

private lemma hyperAngle_zero_lt_of_cosh_ge {η u : Fin 3 → ℝ} {ε_ang : ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hu : ∀ a, u a < 0) (hε_ang : 0 < ε_ang) (hpi : ε_ang < Real.pi)
    (hC0_1 : 4 ≤ (1 + η 1) * Real.cosh (hyperRadiusOfU (u 0)))
    (hC0_2 : 4 ≤ (1 + η 2) * Real.cosh (hyperRadiusOfU (u 0)))
    (hM_prod : 32 ≤ (1 + η 1) * (1 + η 2) *
      Real.sqrt ((1 - Real.cos ε_ang) / 2) * Real.cosh (hyperRadiusOfU (u 0))) :
    hyperAngle (fun _ ↦ 1) η u 0 < ε_ang := by
  have hadm := isHyperTriAdmissible_of_thurston hη h hu
  have hp1 : 0 < 1 + η 1 := by linarith [(hη 1).1]
  have hp2 : 0 < 1 + η 2 := by linarith [(hη 2).1]
  have hcos_lt : Real.cos ε_ang < 1 := Real.cos_zero ▸ Real.strictAntiOn_cos
    (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩) (Set.mem_Icc.mpr ⟨hε_ang.le, hpi.le⟩) hε_ang
  have hδ_pos : 0 < (1 - Real.cos ε_ang) / 2 := by linarith
  set r0 := hyperRadiusOfU (u 0); set r1 := hyperRadiusOfU (u 1); set r2 := hyperRadiusOfU (u 2)
  set c1 := hyperCoshEdgeLen (fun _ ↦ 1) η u 1
  set c2 := hyperCoshEdgeLen (fun _ ↦ 1) η u 2
  have hc1_sq_pos : 0 < c1 ^ 2 - 1 := by nlinarith [hadm.2.1 1]
  have hc2_sq_pos : 0 < c2 ^ 2 - 1 := by nlinarith [hadm.2.1 2]
  obtain ⟨hcos_nn, hden_lb⟩ := hyperCosAngle_zero_nonneg_and_denom_ge hη h hu hC0_1 hC0_2
  have hsq_δ : 1024 ≤ (1 + η 1) ^ 2 * (1 + η 2) ^ 2 *
      ((1 - Real.cos ε_ang) / 2) * Real.cosh r0 ^ 2 := by
    have hsq := mul_self_le_mul_self (by positivity) hM_prod
    have heq_sq : ((1 + η 1) * (1 + η 2) * Real.sqrt ((1 - Real.cos ε_ang) / 2) * Real.cosh r0) *
        ((1 + η 1) * (1 + η 2) * Real.sqrt ((1 - Real.cos ε_ang) / 2) * Real.cosh r0) =
        (1 + η 1) ^ 2 * (1 + η 2) ^ 2 * Real.sqrt ((1 - Real.cos ε_ang) / 2) ^ 2 *
          Real.cosh r0 ^ 2 := by ring
    rw [heq_sq, Real.sq_sqrt hδ_pos.le] at hsq; linarith
  have hG_le : hyperGramDet (fun _ ↦ 1) η u ≤
      (1 - Real.cos ε_ang) / 2 * ((c1 ^ 2 - 1) * (c2 ^ 2 - 1)) := by
    have h16 := hyperGramDet_one_le_of_thurston hη hu
    have hstep : 16 * Real.cosh r0 ^ 2 * Real.cosh r1 ^ 2 * Real.cosh r2 ^ 2 ≤
        (1 - Real.cos ε_ang) / 2 * ((1 + η 1) ^ 2 * (1 + η 2) ^ 2 / 64 *
          (Real.cosh r0 ^ 4 * Real.cosh r1 ^ 2 * Real.cosh r2 ^ 2)) := by
      calc 16 * Real.cosh r0 ^ 2 * Real.cosh r1 ^ 2 * Real.cosh r2 ^ 2
          = 1024 * (Real.cosh r0 ^ 2 * Real.cosh r1 ^ 2 * Real.cosh r2 ^ 2 / 64) := by ring
        _ ≤ ((1 + η 1) ^ 2 * (1 + η 2) ^ 2 * ((1 - Real.cos ε_ang) / 2) * Real.cosh r0 ^ 2) *
              (Real.cosh r0 ^ 2 * Real.cosh r1 ^ 2 * Real.cosh r2 ^ 2 / 64) :=
            mul_le_mul_of_nonneg_right hsq_δ (by positivity)
        _ = (1 - Real.cos ε_ang) / 2 * ((1 + η 1) ^ 2 * (1 + η 2) ^ 2 / 64 *
              (Real.cosh r0 ^ 4 * Real.cosh r1 ^ 2 * Real.cosh r2 ^ 2)) := by ring
    exact h16.trans (hstep.trans (mul_le_mul_of_nonneg_left hden_lb hδ_pos.le))
  have h1_sub : 1 - hyperCosAngle (fun _ ↦ 1) η u 0 ^ 2 ≤ (1 - Real.cos ε_ang) / 2 := by
    have hId := hadm.one_sub_hyperCosAngle_sq 0
    rw [triNext_zero, triPrev_zero] at hId
    rw [hId]
    exact (div_le_iff₀ (mul_pos hc1_sq_pos hc2_sq_pos)).mpr hG_le
  have hcos_gt : Real.cos ε_ang < hyperCosAngle (fun _ ↦ 1) η u 0 := by
    have hc_le1 : hyperCosAngle (fun _ ↦ 1) η u 0 ≤ 1 :=
      (abs_lt.mp (hadm.abs_hyperCosAngle_lt_one 0)).2.le
    have hsq_le : hyperCosAngle (fun _ ↦ 1) η u 0 ^ 2 ≤ hyperCosAngle (fun _ ↦ 1) η u 0 := by
      simpa [sq] using mul_le_mul_of_nonneg_left hc_le1 hcos_nn
    linarith
  rw [hyperAngle_def, ← Real.arccos_cos hε_ang.le hpi.le]
  exact Real.arccos_lt_arccos (Real.neg_one_le_cos ε_ang) hcos_gt
    (abs_lt.mp (hadm.abs_hyperCosAngle_lt_one 0)).2.le

private lemma exists_radius_hyperAngle_zero_lt_of_thurston {η : Fin 3 → ℝ} {ε_ang : ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (hε_ang : 0 < ε_ang) :
    ∃ R₂ > 0, ∀ u : Fin 3 → ℝ, (∀ a, u a < 0) →
      R₂ < hyperRadiusOfU (u 0) → hyperAngle (fun _ ↦ 1) η u 0 < ε_ang := by
  by_cases hpi : Real.pi ≤ ε_ang
  · refine ⟨1, zero_lt_one, fun u hu _ ↦ ?_⟩
    exact (hyperAngle_lt_pi (isHyperTriAdmissible_of_thurston hη h hu) 0).trans_le hpi
  · push Not at hpi
    have hp1 : 0 < 1 + η 1 := by linarith [(hη 1).1]
    have hp2 : 0 < 1 + η 2 := by linarith [(hη 2).1]
    have hcos_lt : Real.cos ε_ang < 1 := Real.cos_zero ▸ Real.strictAntiOn_cos
      (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩) (Set.mem_Icc.mpr ⟨hε_ang.le, hpi.le⟩) hε_ang
    have hδ_pos : 0 < (1 - Real.cos ε_ang) / 2 := by linarith
    have hsqrt_pos : 0 < Real.sqrt ((1 - Real.cos ε_ang) / 2) := Real.sqrt_pos.mpr hδ_pos
    let M : ℝ := max 1 (max (max (4 / (1 + η 1)) (4 / (1 + η 2)))
      (32 / ((1 + η 1) * (1 + η 2) * Real.sqrt ((1 - Real.cos ε_ang) / 2))))
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM_1 : 4 / (1 + η 1) ≤ M :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    have hM_2 : 4 / (1 + η 2) ≤ M :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    have hM_δ : 32 / ((1 + η 1) * (1 + η 2) * Real.sqrt ((1 - Real.cos ε_ang) / 2)) ≤ M :=
      (le_max_right _ _).trans (le_max_right _ _)
    have harcosh_nn : 0 ≤ Real.arcosh M := Real.arcosh_nonneg hM1
    refine ⟨Real.arcosh M + 1, by linarith, fun u hu hr0 ↦ ?_⟩
    have hr0_pos : 0 < hyperRadiusOfU (u 0) := by linarith
    have habs : |Real.arcosh M| < |hyperRadiusOfU (u 0)| := by
      rw [abs_of_nonneg harcosh_nn, abs_of_nonneg hr0_pos.le]; linarith
    have hC0_gt : M < Real.cosh (hyperRadiusOfU (u 0)) :=
      (Real.cosh_arcosh hM1) ▸ (Real.cosh_lt_cosh.mpr habs)
    have hC0_1 : 4 ≤ (1 + η 1) * Real.cosh (hyperRadiusOfU (u 0)) := by
      linarith [(div_le_iff₀ hp1).mp hM_1, mul_le_mul_of_nonneg_right hC0_gt.le hp1.le]
    have hC0_2 : 4 ≤ (1 + η 2) * Real.cosh (hyperRadiusOfU (u 0)) := by
      linarith [(div_le_iff₀ hp2).mp hM_2, mul_le_mul_of_nonneg_right hC0_gt.le hp2.le]
    have hM_prod : 32 ≤ (1 + η 1) * (1 + η 2) *
        Real.sqrt ((1 - Real.cos ε_ang) / 2) * Real.cosh (hyperRadiusOfU (u 0)) := by
      linarith [(div_le_iff₀ (by positivity)).mp hM_δ, mul_le_mul_of_nonneg_right hC0_gt.le
        (show 0 ≤ (1 + η 1) * (1 + η 2) * Real.sqrt ((1 - Real.cos ε_ang) / 2) by positivity)]
    exact hyperAngle_zero_lt_of_cosh_ge hη h hu hε_ang hpi hC0_1 hC0_2 hM_prod

/-- Single-triangle angle decay for generalized Thurston hyperbolic circle packings: for any
$\varepsilon_{\mathrm{ang}} > 0$ and vertex $i \in \mathrm{Fin}\, 3$, there exists $R_2 > 0$
(depending only on $(\eta, i, \varepsilon_{\mathrm{ang}})$) such that for all $u < 0$, if
$\mathrm{hyperRadiusOfU}(u_i) > R_2$, then $\theta_i(u) < \varepsilon_{\mathrm{ang}}$. -/
theorem exists_radius_hyperAngle_lt_of_thurston {η : Fin 3 → ℝ}
    (hη : ∀ k, -1 < η k ∧ η k ≤ 1) (h : HyperTriStructCond (fun _ ↦ 1) η)
    (i : Fin 3) {ε_ang : ℝ} (hε_ang : 0 < ε_ang) :
    ∃ R₂ > 0, ∀ u : Fin 3 → ℝ, (∀ a, u a < 0) →
      R₂ < hyperRadiusOfU (u i) → hyperAngle (fun _ ↦ 1) η u i < ε_ang := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  obtain ⟨R₂, hR₂, hbound⟩ := exists_radius_hyperAngle_zero_lt_of_thurston
    (η := η ∘ σ) (fun k ↦ hη (σ k)) ((hyperTriStructCond_perm σ).mpr h) hε_ang
  refine ⟨R₂, hR₂, fun u hu hri ↦ ?_⟩
  have hσ0 : σ 0 = i := Equiv.swap_apply_left 0 i
  have hri' : R₂ < hyperRadiusOfU ((u ∘ σ) 0) := by
    rw [Function.comp_apply, hσ0]; exact hri
  have hlt := hbound (u ∘ σ) (fun a ↦ hu (σ a)) hri'
  have hperm := hyperAngle_perm σ (fun _ ↦ 1) η u 0
  have heps : ((fun _ : Fin 3 ↦ (1 : ℝ)) ∘ σ) = fun _ ↦ 1 := rfl
  rw [heps, hσ0] at hperm
  rwa [← hperm]

/-! ### Concrete `[Nontrivial]` and sharpness witnesses -/

/-- Attainable off-diagonal vanishing witness: for $\varepsilon \equiv 1$, $\eta = (1, 0, 0) \in
(-1, 1]^3$, and $u \equiv -1$, `HyperTriStructCond` holds and `hyperTriJacobian` has vanishing
off-diagonal entry $M_{12} = 0$, while its row sum at vertex $1$ remains strictly positive. -/
lemma hyperTriJacobian_offDiag_zero_witness :
    HyperTriStructCond (fun _ ↦ 1) ![1, 0, 0] ∧
      hyperTriJacobian (fun _ ↦ 1) ![1, 0, 0] (fun _ ↦ -1) 1 2 = 0 ∧
      0 < ∑ j : Fin 3, hyperTriJacobian (fun _ ↦ 1) ![1, 0, 0] (fun _ ↦ -1) 1 j := by
  have hη : ∀ k : Fin 3, -1 < (![1, 0, 0] : Fin 3 → ℝ) k ∧ (![1, 0, 0] : Fin 3 → ℝ) k ≤ 1 := by
    intro k; fin_cases k <;> norm_num
  have hcond : HyperTriStructCond (fun _ ↦ 1) ![1, 0, 0] :=
    hyperTriStructCond_of_circlePacking fun k ↦ by fin_cases k <;> norm_num
  have hu : ∀ a : Fin 3, (fun _ : Fin 3 ↦ (-1 : ℝ)) a < 0 := fun _ ↦ by norm_num
  refine ⟨hcond, ?_, hyperTriJacobian_rowSum_pos_of_thurston hη hcond hu 1⟩
  rw [hyperTriJacobian_offDiag_eq_zero_iff_of_thurston hη hcond hu (by decide : (1 : Fin 3) ≠ 2)]
  simp [show triOther 1 2 = 0 from rfl]

/-- Active witness for `exists_radius_hyperAngle_lt_of_thurston`: in an equilateral tangential
hyperbolic circle packing ($\varepsilon \equiv 1$, $\eta \equiv 1$), there exists $R_2 > 0$ above
which $\theta_0(u) < \pi / 6$. -/
lemma exists_radius_hyperAngle_lt_pi_div_six_witness :
    ∃ R₂ > 0, ∀ u : Fin 3 → ℝ, (∀ a, u a < 0) →
      R₂ < hyperRadiusOfU (u 0) → hyperAngle (fun _ ↦ 1) (fun _ ↦ 1) u 0 < Real.pi / 6 :=
  exists_radius_hyperAngle_lt_of_thurston
    (fun _ ↦ ⟨by norm_num, le_rfl⟩)
    (hyperTriStructCond_of_circlePacking fun _ ↦ zero_le_one) 0
    (by positivity)

end DiscreteConformal
