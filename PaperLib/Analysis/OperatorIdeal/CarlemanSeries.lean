module

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Multilinear Hilbert–Schmidt Traces and the Carleman Series
  $\sum_{\ell \ge 2} \frac{1}{\ell}\mathrm{tr}(A^\ell)$

For bounded Hilbert–Schmidt endomorphisms $A, A_i \colon H \to_L H$ on a complete Hilbert space
over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, products of length $\ell \ge 2$ belong to the
trace-class ideal and satisfy
$\|\mathrm{tr}(A_1 \cdots A_\ell)\| \le \prod_{i=1}^\ell \|A_i\|_{\mathrm{HS}}$. In particular,
the renormalized Carleman trace series
\[
  \alpha(A) := \sum_{\ell=2}^\infty \frac{1}{\ell} \mathrm{tr}(A^\ell)
\]
converges absolutely on the open unit Hilbert–Schmidt ball $\|A\|_{\mathrm{HS}} < 1$, is
Fréchet differentiable (and $C^1$ over $\mathbb{R}$ and $\mathbb{K}$) with derivative
$D\alpha(A)(K) = \sum_{\ell=2}^\infty \mathrm{tr}(A^{\ell-1} K)$, satisfies the quantitative
self-adjoint coercivity estimate
\[
  \frac{1}{3}\|A\|_{\mathrm{HS}}^2 \le \mathrm{Re}\,\alpha(A) \le \frac{2}{3}\|A\|_{\mathrm{HS}}^2
\]
whenever $A$ is self-adjoint and $\|A\|_{\mathrm{HS}} \le \frac{1}{3}$, and differentiates along
any $C^1$ curve $t \mapsto A(t)$ in `TauCeti.HilbertSchmidtOp 𝕜 H H`.

## Main declarations

- `ContinuousLinearMap.IsHilbertSchmidt.norm_le`,
  `ContinuousLinearMap.IsHilbertSchmidt.hilbertSchmidtNorm_comp_le`: basis-free operator-norm
  domination $\|T\| \le \|T\|_{\mathrm{HS}}$ and submultiplicativity
  $\|A \circ B\|_{\mathrm{HS}} \le \|A\|_{\mathrm{HS}}\,\|B\|_{\mathrm{HS}}$.
- `ContinuousLinearMap.IsHilbertSchmidt.listProd_mem_traceClass`,
  `ContinuousLinearMap.IsHilbertSchmidt.norm_operatorTrace_listProd_le`,
  `ContinuousLinearMap.IsHilbertSchmidt.pow_mem_traceClass`,
  `ContinuousLinearMap.IsHilbertSchmidt.norm_operatorTrace_pow_le`,
  `ContinuousLinearMap.IsHilbertSchmidt.pow_comp_mem_traceClass`,
  `ContinuousLinearMap.IsHilbertSchmidt.norm_operatorTrace_pow_comp_le`,
  `ContinuousLinearMap.IsHilbertSchmidt.operatorTrace_pow_comp_pow`: trace-class membership,
  multilinear Hilbert–Schmidt trace bounds, and cyclic power traces for products of length $\ge 2$.
- `ContinuousLinearMap.operatorTrace_sq_of_isSelfAdjoint`,
  `ContinuousLinearMap.star_operatorTrace_pow_of_isSelfAdjoint`,
  `ContinuousLinearMap.ofReal_re_operatorTrace_pow_of_isSelfAdjoint`: exact quadratic trace
  identity $\mathrm{tr}(A^2) = \|A\|_{\mathrm{HS}}^2$ and reality of $\mathrm{tr}(A^n)$ for
  self-adjoint Hilbert–Schmidt operators.
- `ContinuousLinearMap.carlemanSeries`,
  `ContinuousLinearMap.carlemanSeriesDerivFun`,
  `ContinuousLinearMap.norm_carlemanSeries_sub_half_sq_le`,
  `ContinuousLinearMap.sq_hilbertSchmidtNorm_div_three_le_re_carlemanSeries`,
  `ContinuousLinearMap.re_carlemanSeries_le_two_mul_sq_div_three`,
  `ContinuousLinearMap.ofReal_re_carlemanSeries`: Carleman series, coercivity bounds on
  $\|A\|_{\mathrm{HS}} \le \frac{1}{3}$, and derivative functional.
- `TauCeti.HilbertSchmidtOp.carlemanSeriesFDeriv`,
  `TauCeti.HilbertSchmidtOp.carlemanSeriesFDeriv_apply`,
  `TauCeti.HilbertSchmidtOp.carlemanSeriesFDeriv_zero`,
  `TauCeti.HilbertSchmidtOp.norm_carlemanSeriesFDeriv_sub_le`,
  `TauCeti.HilbertSchmidtOp.hasFDerivAt_carlemanSeries`,
  `ContinuousLinearMap.contDiffOn_carlemanSeries`,
  `ContinuousLinearMap.contDiffOn_real_carlemanSeries`,
  `ContinuousLinearMap.hasDerivAt_carlemanSeries_comp`,
  `ContinuousLinearMap.exists_closedNeighborhood_carlemanSeries_c1`: Fréchet differentiability
  and $C^1$ regularity on the open unit Hilbert–Schmidt ball, plus curve differentiation and the
  local coercivity lemma.
- `ContinuousLinearMap.rankOne_quarter_carlemanSeries_coercive`,
  `ContinuousLinearMap.not_summable_carlemanSeriesDerivFun_rankOne_unit`: nontrivial
  rank-one witness on $\ell^2(\mathbb{N}, \mathbb{C})$ and sharpness at $\|A\|_{\mathrm{HS}} = 1$.
-/

public section

noncomputable section

open Filter Finset Topology InnerProductSpace
open scoped BigOperators ContDiff ENNReal NNReal InnerProductSpace lp

/-! ### Multilinear and power Hilbert–Schmidt trace inequalities -/

namespace ContinuousLinearMap

section BasicNormAndProd

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace F] in
/-- Basis-free operator-norm domination: `‖T‖ ≤ ‖T‖_HS` for every Hilbert–Schmidt operator
between complete Hilbert spaces. -/
theorem IsHilbertSchmidt.norm_le {T : E →L[𝕜] F} (hT : T.IsHilbertSchmidt) :
    ‖T‖ ≤ T.hilbertSchmidtNorm :=
  let b := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  T.norm_le_hilbertSchmidtNorm b (hT.hilbertSchmidtEnergy_ne_top b)

omit [CompleteSpace F] in
/-- Basis-free triangle inequality for the Hilbert–Schmidt norm of two Hilbert–Schmidt
operators. -/
theorem IsHilbertSchmidt.hilbertSchmidtNorm_add_le {S T : E →L[𝕜] F} (hS : S.IsHilbertSchmidt)
    (_hT : T.IsHilbertSchmidt) :
    (S + T).hilbertSchmidtNorm ≤ S.hilbertSchmidtNorm + T.hilbertSchmidtNorm :=
  let b := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  ContinuousLinearMap.hilbertSchmidtNorm_add_le S T b (hS.hilbertSchmidtEnergy_ne_top b)

omit [CompleteSpace H] in
/-- Submultiplicativity of the Hilbert–Schmidt norm under composition of Hilbert–Schmidt
operators: `‖A ∘L B‖_HS ≤ ‖A‖_HS * ‖B‖_HS`. -/
theorem IsHilbertSchmidt.hilbertSchmidtNorm_comp_le {A : G →L[𝕜] H} {B : E →L[𝕜] G}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) :
    (A ∘L B).hilbertSchmidtNorm ≤ A.hilbertSchmidtNorm * B.hilbertSchmidtNorm := by
  let c := (exists_hilbertBasis 𝕜 G).choose_spec.choose
  have h1 := hilbertSchmidtNorm_comp_comp_le (ContinuousLinearMap.id 𝕜 H) A B c
    (hA.hilbertSchmidtEnergy_ne_top c)
  rw [ContinuousLinearMap.id_comp] at h1
  exact h1.trans (mul_le_mul (mul_le_of_le_one_left A.hilbertSchmidtNorm_nonneg norm_id_le)
    hB.norm_le (norm_nonneg B) A.hilbertSchmidtNorm_nonneg)

omit [CompleteSpace H] in
private theorem hilbertSchmidtNorm_comp_le_hilbertSchmidtNorm_mul_opNorm
    {A : G →L[𝕜] H} {B : E →L[𝕜] G} (hA : A.IsHilbertSchmidt) :
    (A ∘L B).hilbertSchmidtNorm ≤ A.hilbertSchmidtNorm * ‖B‖ := by
  let c := (exists_hilbertBasis 𝕜 G).choose_spec.choose
  have h1 := hilbertSchmidtNorm_comp_comp_le (ContinuousLinearMap.id 𝕜 H) A B c
    (hA.hilbertSchmidtEnergy_ne_top c)
  rw [ContinuousLinearMap.id_comp] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left A.hilbertSchmidtNorm_nonneg norm_id_le) (norm_nonneg B))

omit [CompleteSpace G] [CompleteSpace H] in
private theorem hilbertSchmidtNorm_comp_left_le {A : G →L[𝕜] H} {B : E →L[𝕜] G}
    (hB : B.IsHilbertSchmidt) :
    (A ∘L B).hilbertSchmidtNorm ≤ ‖A‖ * B.hilbertSchmidtNorm := by
  let b := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  have h1 := hilbertSchmidtNorm_comp_comp_le A B (ContinuousLinearMap.id 𝕜 E) b
    (hB.hilbertSchmidtEnergy_ne_top b)
  rw [ContinuousLinearMap.comp_id] at h1
  exact h1.trans (mul_le_of_le_one_right
    (mul_nonneg (norm_nonneg A) B.hilbertSchmidtNorm_nonneg) norm_id_le)

end BasicNormAndProd

section EndoTraceBounds

variable {𝕜 : Type*} [RCLike 𝕜]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem norm_listProd_le_prod_norm (L : List (H →L[𝕜] H)) :
    ‖L.prod‖ ≤ (L.map norm).prod := by
  induction L with
  | nil => simpa [one_def] using (norm_id_le : ‖ContinuousLinearMap.id 𝕜 H‖ ≤ 1)
  | cons A L ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    exact (opNorm_comp_le A L.prod).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg A))

private theorem norm_listProd_le_prod_hilbertSchmidtNorm (L : List (H →L[𝕜] H))
    (hL : ∀ A ∈ L, A.IsHilbertSchmidt) :
    ‖L.prod‖ ≤ (L.map hilbertSchmidtNorm).prod := by
  refine (norm_listProd_le_prod_norm L).trans ?_
  induction L with
  | nil => simp
  | cons A L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    have hA : A.IsHilbertSchmidt := hL A List.mem_cons_self
    have hnonneg : 0 ≤ (L.map norm).prod := List.prod_nonneg fun x hx ↦ by
      obtain ⟨B, -, rfl⟩ := List.mem_map.1 hx
      exact norm_nonneg B
    exact mul_le_mul hA.norm_le (ih fun B hB ↦ hL B (List.mem_cons_of_mem _ hB))
      hnonneg A.hilbertSchmidtNorm_nonneg

/-- Any product of at least two Hilbert–Schmidt endomorphisms belongs to the trace-class ideal. -/
theorem IsHilbertSchmidt.listProd_mem_traceClass {L : List (H →L[𝕜] H)}
    (hL : ∀ A ∈ L, A.IsHilbertSchmidt) (hlen : 2 ≤ L.length) :
    L.prod ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule := by
  match L with
  | A :: B :: tail =>
    have hA : A.IsHilbertSchmidt := hL A List.mem_cons_self
    have hB : B.IsHilbertSchmidt := hL B (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [List.prod_cons, List.prod_cons]
    exact hA.comp_mem_traceClass (hB.comp_right tail.prod)
  | [] | [_] => simp at hlen

/-- Nuclear norm bound for a product of at least two Hilbert–Schmidt endomorphisms:
`‖A_1 ∘ ⋯ ∘ A_ℓ‖₁ ≤ ∏_{i=1}^ℓ ‖A_i‖_HS`. -/
theorem IsHilbertSchmidt.nuclearENorm_listProd_le {L : List (H →L[𝕜] H)}
    (hL : ∀ A ∈ L, A.IsHilbertSchmidt) (hlen : 2 ≤ L.length) :
    L.prod.nuclearENorm ≤ ENNReal.ofReal (L.map hilbertSchmidtNorm).prod := by
  match L with
  | A :: B :: tail =>
    have hA : A.IsHilbertSchmidt := hL A List.mem_cons_self
    have hB : B.IsHilbertSchmidt := hL B (List.mem_cons_of_mem _ List.mem_cons_self)
    have htail : ∀ C ∈ tail, C.IsHilbertSchmidt := fun C hC ↦
      hL C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC))
    rw [List.prod_cons, List.prod_cons, List.map_cons, List.map_cons,
      List.prod_cons, List.prod_cons]
    have hnucl := hA.nuclearENorm_comp_le_ofReal (hB.comp_right tail.prod)
    have hBtail : (B ∘L tail.prod).hilbertSchmidtNorm ≤
        B.hilbertSchmidtNorm * (tail.map hilbertSchmidtNorm).prod :=
      (hilbertSchmidtNorm_comp_le_hilbertSchmidtNorm_mul_opNorm hB).trans
        (mul_le_mul_of_nonneg_left (norm_listProd_le_prod_hilbertSchmidtNorm tail htail)
          B.hilbertSchmidtNorm_nonneg)
    exact hnucl.trans <| ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_left hBtail A.hilbertSchmidtNorm_nonneg
  | [] | [_] => simp at hlen

/-- **Multilinear Hilbert–Schmidt trace bound:** for $\ell \ge 2$ Hilbert–Schmidt
endomorphisms $A_1, \dots, A_\ell$,
$\|\mathrm{tr}(A_1 \cdots A_\ell)\| \le \prod_{i=1}^\ell \|A_i\|_{\mathrm{HS}}$. -/
theorem IsHilbertSchmidt.norm_operatorTrace_listProd_le {L : List (H →L[𝕜] H)}
    (hL : ∀ A ∈ L, A.IsHilbertSchmidt) (hlen : 2 ≤ L.length) :
    ‖L.prod.operatorTrace‖ ≤ (L.map hilbertSchmidtNorm).prod := by
  have hmem := IsHilbertSchmidt.listProd_mem_traceClass hL hlen
  have htr := norm_operatorTrace_le_nuclearENorm hmem
  have hle := IsHilbertSchmidt.nuclearENorm_listProd_le hL hlen
  have hprod0 : 0 ≤ (L.map hilbertSchmidtNorm).prod :=
    List.prod_nonneg fun x hx ↦ by
      obtain ⟨A, -, rfl⟩ := List.mem_map.1 hx
      exact A.hilbertSchmidtNorm_nonneg
  exact htr.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal hprod0))

/-- For any Hilbert–Schmidt endomorphism $A$ and integer $n \ge 1$, $A^n$ is Hilbert–Schmidt. -/
theorem IsHilbertSchmidt.pow {A : H →L[𝕜] H} (hA : A.IsHilbertSchmidt)
    {n : ℕ} (hn : 1 ≤ n) : (A ^ n).IsHilbertSchmidt := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_succ']
  exact hA.comp_right (A ^ k)

/-- Hilbert–Schmidt norm bound for powers $A^n$ ($n \ge 1$):
$\|A^n\|_{\mathrm{HS}} \le \|A\|_{\mathrm{HS}}^n$. -/
theorem IsHilbertSchmidt.hilbertSchmidtNorm_pow_le {A : H →L[𝕜] H} (hA : A.IsHilbertSchmidt)
    {n : ℕ} (hn : 1 ≤ n) : (A ^ n).hilbertSchmidtNorm ≤ A.hilbertSchmidtNorm ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [pow_succ, pow_succ]
    change ((A ^ k) ∘L A).hilbertSchmidtNorm ≤ A.hilbertSchmidtNorm ^ k * A.hilbertSchmidtNorm
    exact ((hA.pow hk).hilbertSchmidtNorm_comp_le hA).trans
      (mul_le_mul_of_nonneg_right ih A.hilbertSchmidtNorm_nonneg)

/-- For any Hilbert–Schmidt endomorphism $A$ and integer $n \ge 2$, $A^n$ is trace-class. -/
theorem IsHilbertSchmidt.pow_mem_traceClass {A : H →L[𝕜] H} (hA : A.IsHilbertSchmidt)
    {n : ℕ} (hn : 2 ≤ n) :
    A ^ n ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule := by
  rw [← List.prod_replicate (n := n) (a := A)]
  refine IsHilbertSchmidt.listProd_mem_traceClass ?_ (by simpa using hn)
  intro B hB
  rw [List.mem_replicate] at hB
  exact hB.2 ▸ hA

/-- Trace bound for powers $A^n$ ($n \ge 2$):
$\|\mathrm{tr}(A^n)\| \le \|A\|_{\mathrm{HS}}^n$. -/
theorem IsHilbertSchmidt.norm_operatorTrace_pow_le {A : H →L[𝕜] H} (hA : A.IsHilbertSchmidt)
    {n : ℕ} (hn : 2 ≤ n) : ‖(A ^ n).operatorTrace‖ ≤ A.hilbertSchmidtNorm ^ n := by
  have h1 := IsHilbertSchmidt.norm_operatorTrace_listProd_le
    (L := List.replicate n A) (fun B hB ↦ (List.mem_replicate.1 hB).2 ▸ hA) (by simpa using hn)
  simpa [List.prod_replicate, List.map_replicate] using h1

/-- For Hilbert–Schmidt endomorphisms $A, B$ and $k \ge 1$, $A^k B$ is trace-class. -/
theorem IsHilbertSchmidt.pow_comp_mem_traceClass {A B : H →L[𝕜] H} (hA : A.IsHilbertSchmidt)
    (hB : B.IsHilbertSchmidt) {k : ℕ} (hk : 1 ≤ k) :
    (A ^ k) ∘L B ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
  (hA.pow hk).comp_mem_traceClass hB

/-- Trace bound for $A^k B$ ($k \ge 1$):
$\|\mathrm{tr}(A^k B)\| \le \|A\|_{\mathrm{HS}}^k \|B\|_{\mathrm{HS}}$. -/
theorem IsHilbertSchmidt.norm_operatorTrace_pow_comp_le {A B : H →L[𝕜] H} (hA : A.IsHilbertSchmidt)
    (hB : B.IsHilbertSchmidt) {k : ℕ} (hk : 1 ≤ k) :
    ‖((A ^ k) ∘L B).operatorTrace‖ ≤ A.hilbertSchmidtNorm ^ k * B.hilbertSchmidtNorm := by
  have hmem := IsHilbertSchmidt.pow_comp_mem_traceClass hA hB hk
  have hle := (hA.pow hk).nuclearENorm_comp_le_ofReal hB
  have htr := norm_operatorTrace_le_nuclearENorm hmem
  have hmul : (A ^ k).hilbertSchmidtNorm * B.hilbertSchmidtNorm ≤
      A.hilbertSchmidtNorm ^ k * B.hilbertSchmidtNorm :=
    mul_le_mul_of_nonneg_right (hA.hilbertSchmidtNorm_pow_le hk) B.hilbertSchmidtNorm_nonneg
  exact htr.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans
    (ENNReal.ofReal_le_ofReal hmul))).trans_eq (ENNReal.toReal_ofReal
      (mul_nonneg (pow_nonneg A.hilbertSchmidtNorm_nonneg _) B.hilbertSchmidtNorm_nonneg)))

/-- Cyclicity of the trace for products $A^j B A^m$ when $A, B$ are Hilbert–Schmidt:
$\mathrm{tr}(A^j B A^m) = \mathrm{tr}(A^{j + m} B)$. -/
theorem IsHilbertSchmidt.operatorTrace_pow_comp_pow {A B : H →L[𝕜] H}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) (j m : ℕ) :
    (((A ^ j) ∘L B) ∘L (A ^ m)).operatorTrace = ((A ^ (j + m)) ∘L B).operatorTrace := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [pow_zero, one_def]
  · have hBm := hB.comp_left (A ^ j)
    have hAm := hA.pow hm
    rw [hBm.operatorTrace_comp_comm hAm, ← mul_def, ← mul_def, ← mul_def, ← mul_assoc,
      ← pow_add, add_comm m j]

/-- For a self-adjoint endomorphism $A$, $\mathrm{tr}(A^2) = \|A\|_{\mathrm{HS}}^2$. -/
theorem operatorTrace_sq_of_isSelfAdjoint {A : H →L[𝕜] H} (hsa : IsSelfAdjoint A) :
    (A ^ 2).operatorTrace = (A.hilbertSchmidtNorm : 𝕜) ^ 2 := by
  have hadj : adjoint A = A := hsa
  rw [sq, mul_def, show A ∘L A = adjoint A ∘L A from by rw [hadj], operatorTrace_adjoint_comp,
    hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]

/-- For a self-adjoint endomorphism $A$, $\mathrm{tr}(A^n)$ is fixed by conjugation, hence real. -/
theorem star_operatorTrace_pow_of_isSelfAdjoint {A : H →L[𝕜] H} (hsa : IsSelfAdjoint A)
    (n : ℕ) : star ((A ^ n).operatorTrace) = (A ^ n).operatorTrace := by
  rw [← operatorTrace_adjoint]
  congr 1
  exact hsa.pow n

/-- For a self-adjoint endomorphism $A$, `(A ^ n).operatorTrace` equals its real part coerced to
`𝕜`. -/
theorem ofReal_re_operatorTrace_pow_of_isSelfAdjoint {A : H →L[𝕜] H} (hsa : IsSelfAdjoint A)
    (n : ℕ) : ((RCLike.re (A ^ n).operatorTrace : ℝ) : 𝕜) = (A ^ n).operatorTrace := by
  have hstar : starRingEnd 𝕜 ((A ^ n).operatorTrace) = (A ^ n).operatorTrace := by
    simpa only [RCLike.star_def] using star_operatorTrace_pow_of_isSelfAdjoint hsa n
  exact RCLike.conj_eq_iff_re.1 hstar

end EndoTraceBounds

/-! ### The Carleman series, coercivity, and derivative functional -/

section CarlemanDef

variable {𝕜 : Type*} [RCLike 𝕜]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The renormalized Carleman trace series $\alpha(A) := \sum_{\ell=2}^\infty
\frac{1}{\ell} \mathrm{tr}(A^\ell)$ for an endomorphism $A \colon H \to_L H$. Converges
absolutely when $A$ is Hilbert–Schmidt with $\|A\|_{\mathrm{HS}} < 1$. -/
def carlemanSeries (A : H →L[𝕜] H) : 𝕜 :=
  ∑' k : ℕ, ((k + 2 : ℕ) : 𝕜)⁻¹ * (A ^ (k + 2)).operatorTrace

/-- Definitional formula for `ContinuousLinearMap.carlemanSeries`. -/
theorem carlemanSeries_def (A : H →L[𝕜] H) :
    carlemanSeries A = ∑' k : ℕ, ((k + 2 : ℕ) : 𝕜)⁻¹ * (A ^ (k + 2)).operatorTrace := by
  unfold carlemanSeries; rfl

@[simp]
theorem carlemanSeries_zero : carlemanSeries (0 : H →L[𝕜] H) = 0 := by
  simp [carlemanSeries_def]

/-- The formal derivative functional $K \mapsto \sum_{\ell=2}^\infty \mathrm{tr}(A^{\ell-1} K)$
of `carlemanSeries` at $A$. -/
def carlemanSeriesDerivFun (A K : H →L[𝕜] H) : 𝕜 :=
  ∑' k : ℕ, ((A ^ (k + 1)) ∘L K).operatorTrace

/-- Definitional formula for `ContinuousLinearMap.carlemanSeriesDerivFun`. -/
theorem carlemanSeriesDerivFun_def (A K : H →L[𝕜] H) :
    carlemanSeriesDerivFun A K = ∑' k : ℕ, ((A ^ (k + 1)) ∘L K).operatorTrace := by
  unfold carlemanSeriesDerivFun; rfl

@[simp]
theorem carlemanSeriesDerivFun_zero_left (K : H →L[𝕜] H) :
    carlemanSeriesDerivFun (0 : H →L[𝕜] H) K = 0 := by
  simp [carlemanSeriesDerivFun_def]

@[simp]
theorem carlemanSeriesDerivFun_zero_right (A : H →L[𝕜] H) :
    carlemanSeriesDerivFun A (0 : H →L[𝕜] H) = 0 := by
  simp [carlemanSeriesDerivFun_def]

/-- Summability of the Carleman trace series when $A$ is Hilbert–Schmidt with
$\|A\|_{\mathrm{HS}} < 1$. -/
theorem IsHilbertSchmidt.summable_carlemanSeries {A : H →L[𝕜] H} (hA : A.IsHilbertSchmidt)
    (hnorm : A.hilbertSchmidtNorm < 1) :
    Summable fun k : ℕ ↦ ((k + 2 : ℕ) : 𝕜)⁻¹ * (A ^ (k + 2)).operatorTrace := by
  refine .of_norm_bounded ((summable_geometric_of_lt_one A.hilbertSchmidtNorm_nonneg hnorm).mul_left
    (A.hilbertSchmidtNorm ^ 2)) fun k ↦ ?_
  have htr : ‖(A ^ (k + 2)).operatorTrace‖ ≤ A.hilbertSchmidtNorm ^ (k + 2) :=
    hA.norm_operatorTrace_pow_le (by omega)
  have hcoeff : ‖(((k + 2 : ℕ) : 𝕜)⁻¹)‖ ≤ 1 := by
    rw [norm_inv, RCLike.norm_natCast]
    exact inv_le_one_of_one_le₀ (by norm_cast; omega)
  rw [norm_mul]
  calc ‖(((k + 2 : ℕ) : 𝕜)⁻¹)‖ * ‖(A ^ (k + 2)).operatorTrace‖
      ≤ 1 * A.hilbertSchmidtNorm ^ (k + 2) :=
        mul_le_mul hcoeff htr (norm_nonneg _) zero_le_one
    _ = A.hilbertSchmidtNorm ^ 2 * A.hilbertSchmidtNorm ^ k := by rw [pow_add]; ring

/-- Summability of the derivative series $k \mapsto \mathrm{tr}(A^{k+1} K)$ when
$\|A\|_{\mathrm{HS}} < 1$. -/
theorem IsHilbertSchmidt.summable_carlemanSeriesDerivFun {A K : H →L[𝕜] H}
    (hA : A.IsHilbertSchmidt) (hK : K.IsHilbertSchmidt) (hnorm : A.hilbertSchmidtNorm < 1) :
    Summable fun k : ℕ ↦ ((A ^ (k + 1)) ∘L K).operatorTrace := by
  refine .of_norm_bounded ((summable_geometric_of_lt_one A.hilbertSchmidtNorm_nonneg hnorm).mul_left
    (A.hilbertSchmidtNorm * K.hilbertSchmidtNorm)) fun k ↦ ?_
  have htr := IsHilbertSchmidt.norm_operatorTrace_pow_comp_le hA hK (k := k + 1) (by omega)
  exact htr.trans_eq (by rw [pow_succ']; ring)

/-- Quantitative tail bound for the Carleman series around its quadratic term:
if $A$ is Hilbert–Schmidt and self-adjoint with $\|A\|_{\mathrm{HS}} < 1$, then
$\|\alpha(A) - \frac{1}{2}\|A\|_{\mathrm{HS}}^2\| \le
\frac{\|A\|_{\mathrm{HS}}^3}{3 (1 - \|A\|_{\mathrm{HS}})}$. -/
theorem norm_carlemanSeries_sub_half_sq_le {A : H →L[𝕜] H} (hA : A.IsHilbertSchmidt)
    (hsa : IsSelfAdjoint A) (hnorm : A.hilbertSchmidtNorm < 1) :
    ‖carlemanSeries A - (((A.hilbertSchmidtNorm ^ 2 / 2 : ℝ) : 𝕜))‖ ≤
      A.hilbertSchmidtNorm ^ 3 / (3 * (1 - A.hilbertSchmidtNorm)) := by
  have hs := IsHilbertSchmidt.summable_carlemanSeries hA hnorm
  have hsplit := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, zero_add] at hsplit
  have h0 : ((2 : 𝕜)⁻¹ * (A ^ 2).operatorTrace) = (((A.hilbertSchmidtNorm ^ 2 / 2 : ℝ) : 𝕜)) := by
    rw [operatorTrace_sq_of_isSelfAdjoint hsa]
    push_cast
    ring
  rw [show carlemanSeries A = ((2 : 𝕜)⁻¹ * (A ^ 2).operatorTrace) +
      ∑' i : ℕ, ((i + 1 + 2 : ℕ) : 𝕜)⁻¹ * (A ^ (i + 1 + 2)).operatorTrace from by
    simpa [carlemanSeries_def] using hsplit.symm]
  rw [h0, add_sub_cancel_left]
  have hs_tail : Summable fun i : ℕ ↦ ((i + 3 : ℕ) : 𝕜)⁻¹ * (A ^ (i + 3)).operatorTrace :=
    ((summable_nat_add_iff 1).2 hs).congr fun i ↦ by ring_nf
  have hgeo : HasSum (fun i : ℕ ↦ (1 / 3 : ℝ) * (A.hilbertSchmidtNorm ^ 3 *
      A.hilbertSchmidtNorm ^ i)) (A.hilbertSchmidtNorm ^ 3 / (3 * (1 - A.hilbertSchmidtNorm))) := by
    have hg := (hasSum_geometric_of_lt_one A.hilbertSchmidtNorm_nonneg hnorm).mul_left
      (1 / 3 * A.hilbertSchmidtNorm ^ 3)
    convert hg using 1
    · ext i; ring
    · field_simp [(sub_pos.2 hnorm).ne']
  have htail_eq : (∑' i : ℕ, ((i + 1 + 2 : ℕ) : 𝕜)⁻¹ * (A ^ (i + 1 + 2)).operatorTrace) =
      ∑' i : ℕ, ((i + 3 : ℕ) : 𝕜)⁻¹ * (A ^ (i + 3)).operatorTrace :=
    tsum_congr fun i ↦ by ring_nf
  rw [htail_eq]
  refine (norm_tsum_le_tsum_norm hs_tail.norm).trans ?_
  refine (hs_tail.norm.tsum_le_tsum (fun i ↦ ?_) hgeo.summable).trans_eq hgeo.tsum_eq
  have hcoeff : ‖(((i + 3 : ℕ) : 𝕜)⁻¹)‖ ≤ 1 / 3 := by
    rw [norm_inv, RCLike.norm_natCast]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 3) (by norm_cast; omega)).trans_eq (by norm_num)
  have htr : ‖(A ^ (i + 3)).operatorTrace‖ ≤ A.hilbertSchmidtNorm ^ (i + 3) :=
    hA.norm_operatorTrace_pow_le (by omega)
  rw [norm_mul]
  calc ‖(((i + 3 : ℕ) : 𝕜)⁻¹)‖ * ‖(A ^ (i + 3)).operatorTrace‖
      ≤ (1 / 3 : ℝ) * A.hilbertSchmidtNorm ^ (i + 3) :=
        mul_le_mul hcoeff htr (norm_nonneg _) (by positivity)
    _ = (1 / 3 : ℝ) * (A.hilbertSchmidtNorm ^ 3 * A.hilbertSchmidtNorm ^ i) := by
        rw [pow_add]; ring

/-- Lower coercivity bound: if $A$ is self-adjoint and Hilbert–Schmidt with
$\|A\|_{\mathrm{HS}} \le \frac{1}{3}$, then
$\frac{1}{3}\|A\|_{\mathrm{HS}}^2 \le \mathrm{Re}\,\alpha(A)$. -/
theorem sq_hilbertSchmidtNorm_div_three_le_re_carlemanSeries {A : H →L[𝕜] H}
    (hA : A.IsHilbertSchmidt) (hsa : IsSelfAdjoint A) (hnorm : A.hilbertSchmidtNorm ≤ 1 / 3) :
    A.hilbertSchmidtNorm ^ 2 / 3 ≤ RCLike.re (carlemanSeries A) := by
  have hnorm1 : A.hilbertSchmidtNorm < 1 := lt_of_le_of_lt hnorm (by norm_num)
  have herr := norm_carlemanSeries_sub_half_sq_le hA hsa hnorm1
  have hre : |RCLike.re (carlemanSeries A) - A.hilbertSchmidtNorm ^ 2 / 2| ≤
      A.hilbertSchmidtNorm ^ 3 / (3 * (1 - A.hilbertSchmidtNorm)) := by
    have h1 := (RCLike.abs_re_le_norm (carlemanSeries A -
      (((A.hilbertSchmidtNorm ^ 2 / 2 : ℝ) : 𝕜)))).trans herr
    rw [map_sub, RCLike.ofReal_re] at h1
    exact h1
  have htail : A.hilbertSchmidtNorm ^ 3 / (3 * (1 - A.hilbertSchmidtNorm)) ≤
      A.hilbertSchmidtNorm ^ 2 / 6 := by
    have hr0 := A.hilbertSchmidtNorm_nonneg
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg A.hilbertSchmidtNorm]
  linarith [(abs_sub_le_iff.1 (hre.trans htail)).2]

/-- Upper coercivity bound: if $A$ is self-adjoint and Hilbert–Schmidt with
$\|A\|_{\mathrm{HS}} \le \frac{1}{3}$, then
$\mathrm{Re}\,\alpha(A) \le \frac{2}{3}\|A\|_{\mathrm{HS}}^2$. -/
theorem re_carlemanSeries_le_two_mul_sq_div_three {A : H →L[𝕜] H}
    (hA : A.IsHilbertSchmidt) (hsa : IsSelfAdjoint A) (hnorm : A.hilbertSchmidtNorm ≤ 1 / 3) :
    RCLike.re (carlemanSeries A) ≤ 2 * A.hilbertSchmidtNorm ^ 2 / 3 := by
  have hnorm1 : A.hilbertSchmidtNorm < 1 := lt_of_le_of_lt hnorm (by norm_num)
  have herr := norm_carlemanSeries_sub_half_sq_le hA hsa hnorm1
  have hre : |RCLike.re (carlemanSeries A) - A.hilbertSchmidtNorm ^ 2 / 2| ≤
      A.hilbertSchmidtNorm ^ 3 / (3 * (1 - A.hilbertSchmidtNorm)) := by
    have h1 := (RCLike.abs_re_le_norm (carlemanSeries A -
      (((A.hilbertSchmidtNorm ^ 2 / 2 : ℝ) : 𝕜)))).trans herr
    rw [map_sub, RCLike.ofReal_re] at h1
    exact h1
  have htail : A.hilbertSchmidtNorm ^ 3 / (3 * (1 - A.hilbertSchmidtNorm)) ≤
      A.hilbertSchmidtNorm ^ 2 / 6 := by
    have hr0 := A.hilbertSchmidtNorm_nonneg
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg A.hilbertSchmidtNorm]
  linarith [(abs_sub_le_iff.1 (hre.trans htail)).1]

/-- For a self-adjoint Hilbert–Schmidt operator with $\|A\|_{\mathrm{HS}} < 1$,
$\alpha(A)$ is real. -/
theorem ofReal_re_carlemanSeries {A : H →L[𝕜] H} (hA : A.IsHilbertSchmidt)
    (hsa : IsSelfAdjoint A) (hnorm : A.hilbertSchmidtNorm < 1) :
    ((RCLike.re (carlemanSeries A) : ℝ) : 𝕜) = carlemanSeries A := by
  have hs := IsHilbertSchmidt.summable_carlemanSeries hA hnorm
  have hre_sum : HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)⁻¹ * RCLike.re ((A ^ (k + 2)).operatorTrace))
      (RCLike.re (carlemanSeries A)) := by
    have h1 := (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).hasSum hs.hasSum
    refine h1.congr_fun fun k ↦ ?_
    rw [RCLike.reCLM_apply, ← map_natCast (algebraMap ℝ 𝕜), ← map_inv₀ (algebraMap ℝ 𝕜),
      RCLike.algebraMap_eq_ofReal, RCLike.re_ofReal_mul]
  have hcast := ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).hasSum hre_sum).tsum_eq
  rw [RCLike.ofRealCLM_apply] at hcast
  rw [← hcast]
  refine tsum_congr fun k ↦ ?_
  rw [← RCLike.algebraMap_eq_ofReal, map_mul, map_inv₀, map_natCast,
    RCLike.algebraMap_eq_ofReal, ofReal_re_operatorTrace_pow_of_isSelfAdjoint hsa (k + 2)]

end CarlemanDef

end ContinuousLinearMap

/-! ### Fréchet differentiability and $C^1$ curve lemma on `TauCeti.HilbertSchmidtOp` -/

namespace TauCeti.HilbertSchmidtOp

open ContinuousLinearMap

section RealComplexInstances

/-- Underlying real module structure on complex Hilbert–Schmidt operators, definitionally
compatible with scalar multiplication on `TauCeti.OperatorGauge.Carrier`. -/
scoped instance instModuleRealHilbertSchmidtOpComplex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] :
    Module ℝ (TauCeti.HilbertSchmidtOp ℂ E F) :=
  OperatorGauge.Carrier.toContinuousLinearMap_injective.module ℝ
    { toFun := OperatorGauge.Carrier.toContinuousLinearMap
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

/-- Underlying real normed space structure on complex Hilbert–Schmidt operators. -/
scoped instance instNormedSpaceRealHilbertSchmidtOpComplex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] :
    NormedSpace ℝ (TauCeti.HilbertSchmidtOp ℂ E F) where
  norm_smul_le r T := by
    have hsmul : r • T = (r : ℂ) • T := OperatorGauge.Carrier.ext (Complex.coe_smul r _)
    rw [hsmul, norm_smul, Complex.norm_real]

/-- Scalar tower compatibility between `ℝ` and `ℂ` actions on complex Hilbert–Schmidt
operators. -/
scoped instance instIsScalarTowerRealHilbertSchmidtOpComplex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] :
    IsScalarTower ℝ ℂ (TauCeti.HilbertSchmidtOp ℂ E F) where
  smul_assoc r c T := OperatorGauge.Carrier.ext (smul_assoc r c T.toContinuousLinearMap)

end RealComplexInstances

section Differentiability

variable {𝕜 : Type*} [RCLike 𝕜]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma ring_pow_sub_pow {R : Type*} [Ring R] (X Y : R) :
    ∀ n : ℕ, X ^ n - Y ^ n = ∑ j ∈ Finset.range n, X ^ j * (X - Y) * Y ^ (n - 1 - j)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, pow_succ X n, pow_succ Y n, Nat.add_sub_cancel, Nat.sub_self,
      pow_zero, mul_one]
    have hsum : (∑ j ∈ Finset.range n, X ^ j * (X - Y) * Y ^ (n - 1 - j)) * Y =
        ∑ j ∈ Finset.range n, X ^ j * (X - Y) * Y ^ (n - j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [mul_assoc (X ^ j * (X - Y)), ← pow_succ, show n - 1 - j + 1 = n - j by omega]
    have hih := ring_pow_sub_pow X Y n
    calc X ^ n * X - Y ^ n * Y
        = (X ^ n - Y ^ n) * Y + X ^ n * (X - Y) := by noncomm_ring
      _ = (∑ j ∈ Finset.range n, X ^ j * (X - Y) * Y ^ (n - j)) + X ^ n * (X - Y) := by
          rw [hih, hsum]

private lemma operatorTrace_sum_of_mem_traceClass {ι : Type*} (s : Finset ι)
    (f : ι → H →L[𝕜] H)
    (hf : ∀ i ∈ s, f i ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    (∑ i ∈ s, f i).operatorTrace = ∑ i ∈ s, (f i).operatorTrace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : f a ∈
        ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
      hf a (Finset.mem_insert_self a s)
    have hfs : (∑ i ∈ s, f i) ∈
        ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
      Submodule.sum_mem _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [operatorTrace_add_of_mem_traceClass hfa hfs,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma operatorTrace_sub_of_mem_traceClass {S T : H →L[𝕜] H}
    (hS : S ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    (S - T).operatorTrace = S.operatorTrace - T.operatorTrace := by
  have heq : (S - T) + T = S := sub_add_cancel S T
  have hST : (S - T) ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
    Submodule.sub_mem _ hS hT
  have hsum := operatorTrace_add_of_mem_traceClass hST hT
  rw [heq] at hsum
  exact eq_sub_of_add_eq hsum.symm

private lemma norm_pow_hilbertSchmidt_le {U : H →L[𝕜] H} (hU : U.IsHilbertSchmidt) (m : ℕ) :
    ‖U ^ m‖ ≤ if m = 0 then 1 else U.hilbertSchmidtNorm ^ m := by
  split_ifs with hm
  · subst hm; simpa [one_def] using (norm_id_le : ‖ContinuousLinearMap.id 𝕜 H‖ ≤ 1)
  · exact (norm_pow_le' U (Nat.pos_of_ne_zero hm)).trans
      (pow_le_pow_left₀ (norm_nonneg U) hU.norm_le m)

private lemma hilbertSchmidtNorm_pow_comp_op_le {U K : H →L[𝕜] H} (hU : U.IsHilbertSchmidt)
    (hK : K.IsHilbertSchmidt) (m : ℕ) :
    ((U ^ m) ∘L K).hilbertSchmidtNorm ≤ U.hilbertSchmidtNorm ^ m * K.hilbertSchmidtNorm := by
  rcases m with rfl | m
  · simp [one_def]
  · refine (IsHilbertSchmidt.hilbertSchmidtNorm_comp_le (hU.pow (by omega)) hK).trans ?_
    exact mul_le_mul_of_nonneg_right (hU.hilbertSchmidtNorm_pow_le (by omega))
      K.hilbertSchmidtNorm_nonneg

private lemma hilbertSchmidtNorm_pow_comp_op_mul_pow_le {U K V : H →L[𝕜] H}
    (hU : U.IsHilbertSchmidt) (hK : K.IsHilbertSchmidt) (hV : V.IsHilbertSchmidt) (a b : ℕ) :
    (((U ^ a) ∘L K) ∘L (V ^ b)).hilbertSchmidtNorm ≤
      U.hilbertSchmidtNorm ^ a * K.hilbertSchmidtNorm * V.hilbertSchmidtNorm ^ b := by
  rcases b with rfl | b
  · simpa [pow_zero, one_def] using hilbertSchmidtNorm_pow_comp_op_le hU hK a
  · refine (IsHilbertSchmidt.hilbertSchmidtNorm_comp_le
      (hK.comp_left (U ^ a)) (hV.pow (by omega))).trans ?_
    exact mul_le_mul (hilbertSchmidtNorm_pow_comp_op_le hU hK a)
      (hV.hilbertSchmidtNorm_pow_le (by omega)) (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (mul_nonneg (pow_nonneg U.hilbertSchmidtNorm_nonneg a) K.hilbertSchmidtNorm_nonneg)

private lemma norm_operatorTrace_pow_remainder_le {A K : H →L[𝕜] H}
    (hA : A.IsHilbertSchmidt) (hK : K.IsHilbertSchmidt) {n : ℕ} (hn : 2 ≤ n) :
    ‖((A + K) ^ n).operatorTrace - (A ^ n).operatorTrace -
        (n : 𝕜) * ((A ^ (n - 1)) ∘L K).operatorTrace‖ ≤
      ((n * (n - 1) : ℕ) : ℝ) / 2 *
        (A.hilbertSchmidtNorm + K.hilbertSchmidtNorm) ^ (n - 2) * K.hilbertSchmidtNorm ^ 2 := by
  have hAK : (A + K).IsHilbertSchmidt := hA.add hK
  let termL (j : ℕ) : H →L[𝕜] H := A ^ j * K * A ^ (n - 1 - j)
  have htermL_mem (j : ℕ) (hj : j < n) :
      termL j ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule := by
    dsimp only [termL]
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [pow_zero, one_def, id_comp]
      exact hK.comp_mem_traceClass (hA.pow (by omega))
    · exact (hA.pow hj0).comp_mem_traceClass (hK.comp_right (A ^ (n - 1 - j)))
  let rem (j i : ℕ) : H →L[𝕜] H :=
    (((A + K) ^ i) ∘L K) ∘L (((A ^ (j - 1 - i)) ∘L K) ∘L (A ^ (n - 1 - j)))
  have hrem_eq (j i : ℕ) :
      rem j i = (A + K) ^ i * K * A ^ (j - 1 - i) * K * A ^ (n - 1 - j) := by
    simp only [rem, ContinuousLinearMap.mul_def, comp_assoc]
  have hrem_mem (j i : ℕ) :
      rem j i ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
    (hK.comp_left ((A + K) ^ i)).comp_mem_traceClass ((hK.comp_left (A ^ (j - 1 - i))).comp_right _)
  have hrem_norm (j : ℕ) (hj : j < n) (i : ℕ) (hi : i < j) :
      ‖(rem j i).operatorTrace‖ ≤
        (A.hilbertSchmidtNorm + K.hilbertSchmidtNorm) ^ (n - 2) * K.hilbertSchmidtNorm ^ 2 := by
    have hL := hilbertSchmidtNorm_pow_comp_op_le hAK hK i
    have hR := hilbertSchmidtNorm_pow_comp_op_mul_pow_le hA hK hA (j - 1 - i) (n - 1 - j)
    have htr := norm_operatorTrace_le_nuclearENorm (hrem_mem j i)
    have hnucl := (hK.comp_left ((A + K) ^ i)).nuclearENorm_comp_le_ofReal
      ((hK.comp_left (A ^ (j - 1 - i))).comp_right (A ^ (n - 1 - j)))
    have hAKnorm : (A + K).hilbertSchmidtNorm ≤ A.hilbertSchmidtNorm + K.hilbertSchmidtNorm :=
      hA.hilbertSchmidtNorm_add_le hK
    have hAnorm : A.hilbertSchmidtNorm ≤ A.hilbertSchmidtNorm + K.hilbertSchmidtNorm :=
      le_add_of_nonneg_right K.hilbertSchmidtNorm_nonneg
    have hpowL : (A + K).hilbertSchmidtNorm ^ i ≤
        (A.hilbertSchmidtNorm + K.hilbertSchmidtNorm) ^ i :=
      pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hAKnorm i
    have hpowR1 : A.hilbertSchmidtNorm ^ (j - 1 - i) ≤
        (A.hilbertSchmidtNorm + K.hilbertSchmidtNorm) ^ (j - 1 - i) :=
      pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hAnorm _
    have hpowR2 : A.hilbertSchmidtNorm ^ (n - 1 - j) ≤
        (A.hilbertSchmidtNorm + K.hilbertSchmidtNorm) ^ (n - 1 - j) :=
      pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hAnorm _
    have hexp : i + (j - 1 - i) + (n - 1 - j) = n - 2 := by omega
    have hprod_le : (((A + K) ^ i) ∘L K).hilbertSchmidtNorm *
        (((A ^ (j - 1 - i)) ∘L K) ∘L (A ^ (n - 1 - j))).hilbertSchmidtNorm ≤
        (A.hilbertSchmidtNorm + K.hilbertSchmidtNorm) ^ (n - 2) * K.hilbertSchmidtNorm ^ 2 := by
      calc (((A + K) ^ i) ∘L K).hilbertSchmidtNorm *
            (((A ^ (j - 1 - i)) ∘L K) ∘L (A ^ (n - 1 - j))).hilbertSchmidtNorm
          ≤ ((A + K).hilbertSchmidtNorm ^ i * K.hilbertSchmidtNorm) *
              (A.hilbertSchmidtNorm ^ (j - 1 - i) * K.hilbertSchmidtNorm *
                A.hilbertSchmidtNorm ^ (n - 1 - j)) :=
            mul_le_mul hL hR (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
              (mul_nonneg (pow_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) _)
                (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
        _ ≤ ((A.hilbertSchmidtNorm + K.hilbertSchmidtNorm) ^ i * K.hilbertSchmidtNorm) *
              ((A.hilbertSchmidtNorm + K.hilbertSchmidtNorm) ^ (j - 1 - i) *
                K.hilbertSchmidtNorm *
                (A.hilbertSchmidtNorm + K.hilbertSchmidtNorm) ^ (n - 1 - j)) := by
            have h0A := A.hilbertSchmidtNorm_nonneg
            have h0K := K.hilbertSchmidtNorm_nonneg
            gcongr
        _ = (A.hilbertSchmidtNorm + K.hilbertSchmidtNorm) ^ (i + (j - 1 - i) + (n - 1 - j)) *
              K.hilbertSchmidtNorm ^ 2 := by
            rw [pow_add, pow_add]; ring
        _ = (A.hilbertSchmidtNorm + K.hilbertSchmidtNorm) ^ (n - 2) *
              K.hilbertSchmidtNorm ^ 2 := by rw [hexp]
    exact htr.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hnucl.trans (ENNReal.ofReal_le_ofReal hprod_le))).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg
        (pow_nonneg (add_nonneg A.hilbertSchmidtNorm_nonneg K.hilbertSchmidtNorm_nonneg) _)
        (sq_nonneg _))))
  have hdiff_eq : (A + K) ^ n - A ^ n - ∑ j ∈ Finset.range n, termL j =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, rem j i := by
    have h1 := ring_pow_sub_pow (A + K) A n
    simp only [add_sub_cancel_left] at h1
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 := ring_pow_sub_pow (A + K) A j
    simp only [add_sub_cancel_left] at h2
    calc (A + K) ^ j * K * A ^ (n - 1 - j) - A ^ j * K * A ^ (n - 1 - j)
        = ((A + K) ^ j - A ^ j) * K * A ^ (n - 1 - j) := by noncomm_ring
      _ = (∑ i ∈ Finset.range j, (A + K) ^ i * K * A ^ (j - 1 - i)) * K * A ^ (n - 1 - j) := by
          rw [h2]
      _ = ∑ i ∈ Finset.range j, ((A + K) ^ i * K * A ^ (j - 1 - i)) * K * A ^ (n - 1 - j) := by
          simp_rw [Finset.sum_mul]
      _ = ∑ i ∈ Finset.range j, rem j i := by
          refine Finset.sum_congr rfl fun i _ ↦ (hrem_eq j i).symm
  have htr_lhs :
      ((A + K) ^ n - A ^ n - ∑ j ∈ Finset.range n, termL j).operatorTrace =
        ((A + K) ^ n).operatorTrace - (A ^ n).operatorTrace -
          (n : 𝕜) * ((A ^ (n - 1)) ∘L K).operatorTrace := by
    have htermL_sum_mem : (∑ j ∈ Finset.range n, termL j) ∈
        ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
      Submodule.sum_mem _ fun j hj ↦ htermL_mem j (Finset.mem_range.1 hj)
    have hsub1 : (A + K) ^ n - A ^ n ∈
        ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
      Submodule.sub_mem _ (hAK.pow_mem_traceClass hn) (hA.pow_mem_traceClass hn)
    rw [operatorTrace_sub_of_mem_traceClass hsub1 htermL_sum_mem,
      operatorTrace_sub_of_mem_traceClass (hAK.pow_mem_traceClass hn) (hA.pow_mem_traceClass hn),
      operatorTrace_sum_of_mem_traceClass _ _ fun j hj ↦ htermL_mem j (Finset.mem_range.1 hj)]
    have hterm_eq (j : ℕ) (hj : j ∈ Finset.range n) :
        (termL j).operatorTrace = ((A ^ (n - 1)) ∘L K).operatorTrace := by
      rw [Finset.mem_range] at hj
      have hcy := IsHilbertSchmidt.operatorTrace_pow_comp_pow hA hK j (n - 1 - j)
      simpa [termL, ContinuousLinearMap.mul_def,
        show j + (n - 1 - j) = n - 1 by omega] using hcy
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htr_rhs :
      (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, rem j i).operatorTrace =
        ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, (rem j i).operatorTrace := by
    rw [operatorTrace_sum_of_mem_traceClass _ _ fun j _ ↦
      Submodule.sum_mem _ fun i _ ↦ hrem_mem j i]
    refine Finset.sum_congr rfl fun j _ ↦
      operatorTrace_sum_of_mem_traceClass _ _ fun i _ ↦ hrem_mem j i
  rw [← htr_lhs, hdiff_eq, htr_rhs]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range n, ‖∑ i ∈ Finset.range j, (rem j i).operatorTrace‖
      ≤ ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, ‖(rem j i).operatorTrace‖ :=
        Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range n, ∑ _i ∈ Finset.range j,
          ((A.hilbertSchmidtNorm + K.hilbertSchmidtNorm) ^ (n - 2) *
            K.hilbertSchmidtNorm ^ 2) := by
        refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun i hi ↦ ?_
        exact hrem_norm j (Finset.mem_range.1 hj) i (Finset.mem_range.1 hi)
    _ = ((∑ j ∈ Finset.range n, j : ℕ) : ℝ) *
          ((A.hilbertSchmidtNorm + K.hilbertSchmidtNorm) ^ (n - 2) *
            K.hilbertSchmidtNorm ^ 2) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
    _ = ((n * (n - 1) : ℕ) : ℝ) / 2 *
          (A.hilbertSchmidtNorm + K.hilbertSchmidtNorm) ^ (n - 2) *
            K.hilbertSchmidtNorm ^ 2 := by
        rw [Finset.sum_range_id, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
          Nat.cast_ofNat]
        ring

/-- **Fréchet derivative linear map of the Carleman series** at $A \in \mathcal{L}_2(H)$
with $\|A\|_{\mathrm{HS}} < 1$: $K \mapsto \sum_{\ell=2}^\infty \mathrm{tr}(A^{\ell-1} K)$. -/
def carlemanSeriesFDeriv (A : TauCeti.HilbertSchmidtOp 𝕜 H H) :
    TauCeti.HilbertSchmidtOp 𝕜 H H →L[𝕜] 𝕜 :=
  if hnorm : ‖A‖ < 1 then
    LinearMap.mkContinuous
      { toFun K := carlemanSeriesDerivFun A.toContinuousLinearMap K.toContinuousLinearMap
        map_add' K₁ K₂ := by
          have hA := A.isHilbertSchmidt_toContinuousLinearMap
          have hnorm' : A.toContinuousLinearMap.hilbertSchmidtNorm < 1 := by
            rwa [← norm_eq_hilbertSchmidtNorm A]
          have hs₁ := IsHilbertSchmidt.summable_carlemanSeriesDerivFun hA
            K₁.isHilbertSchmidt_toContinuousLinearMap hnorm'
          have hs₂ := IsHilbertSchmidt.summable_carlemanSeriesDerivFun hA
            K₂.isHilbertSchmidt_toContinuousLinearMap hnorm'
          simp only [ContinuousLinearMap.carlemanSeriesDerivFun_def,
            OperatorGauge.Carrier.toContinuousLinearMap_add]
          rw [← hs₁.tsum_add hs₂]
          refine tsum_congr fun k ↦ ?_
          rw [comp_add]
          exact operatorTrace_add_of_mem_traceClass
            (IsHilbertSchmidt.pow_comp_mem_traceClass hA
              K₁.isHilbertSchmidt_toContinuousLinearMap (by omega))
            (IsHilbertSchmidt.pow_comp_mem_traceClass hA
              K₂.isHilbertSchmidt_toContinuousLinearMap (by omega))
        map_smul' c K := by
          simp only [ContinuousLinearMap.carlemanSeriesDerivFun_def,
            OperatorGauge.Carrier.toContinuousLinearMap_smul, RingHom.id_apply, smul_eq_mul]
          rw [← tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          rw [ContinuousLinearMap.comp_smul, operatorTrace_smul] }
      (‖A‖ / (1 - ‖A‖)) fun K ↦ by
        have hA := A.isHilbertSchmidt_toContinuousLinearMap
        have hK := K.isHilbertSchmidt_toContinuousLinearMap
        have hnorm' : A.toContinuousLinearMap.hilbertSchmidtNorm < 1 := by
          rwa [← norm_eq_hilbertSchmidtNorm A]
        have hs := IsHilbertSchmidt.summable_carlemanSeriesDerivFun hA hK hnorm'
        have hgeo : HasSum (fun k : ℕ ↦ (‖A‖ * ‖K‖) * ‖A‖ ^ k) (‖A‖ / (1 - ‖A‖) * ‖K‖) := by
          have hg := (hasSum_geometric_of_lt_one (norm_nonneg A) hnorm).mul_left (‖A‖ * ‖K‖)
          convert hg using 1
          field_simp [(sub_pos.2 hnorm).ne']
        refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
        have hle (k : ℕ) :
            ‖((A.toContinuousLinearMap ^ (k + 1)) ∘SL K.toContinuousLinearMap).operatorTrace‖ ≤
              (‖A‖ * ‖K‖) * ‖A‖ ^ k := by
          calc ‖((A.toContinuousLinearMap ^ (k + 1)) ∘SL
                  K.toContinuousLinearMap).operatorTrace‖
              ≤ ‖A‖ ^ (k + 1) * ‖K‖ := by
                simpa only [← norm_eq_hilbertSchmidtNorm] using
                  IsHilbertSchmidt.norm_operatorTrace_pow_comp_le hA hK (k := k + 1) (by omega)
            _ = (‖A‖ * ‖K‖) * ‖A‖ ^ k := by rw [pow_succ']; ring
        exact (hs.norm.tsum_le_tsum hle hgeo.summable).trans_eq hgeo.tsum_eq
  else 0

theorem carlemanSeriesFDeriv_apply {A : TauCeti.HilbertSchmidtOp 𝕜 H H} (hnorm : ‖A‖ < 1)
    (K : TauCeti.HilbertSchmidtOp 𝕜 H H) :
    carlemanSeriesFDeriv A K =
      carlemanSeriesDerivFun A.toContinuousLinearMap K.toContinuousLinearMap := by
  unfold carlemanSeriesFDeriv
  rw [dite_eq_left hnorm]
  rfl

@[simp]
theorem carlemanSeriesFDeriv_zero :
    carlemanSeriesFDeriv (0 : TauCeti.HilbertSchmidtOp 𝕜 H H) = 0 := by
  ext K
  rw [carlemanSeriesFDeriv_apply (by simp)]
  simp

theorem norm_carlemanSeriesFDeriv_sub_le {A B : TauCeti.HilbertSchmidtOp 𝕜 H H} {r : ℝ}
    (hr : r < 1) (hA : ‖A‖ ≤ r) (hB : ‖B‖ ≤ r) :
    ‖carlemanSeriesFDeriv B - carlemanSeriesFDeriv A‖ ≤
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ k) * ‖B - A‖ := by
  have hr0 : 0 ≤ r := (norm_nonneg A).trans hA
  have hA1 : ‖A‖ < 1 := hA.trans_lt hr
  have hB1 : ‖B‖ < 1 := hB.trans_lt hr
  have hAhs := A.isHilbertSchmidt_toContinuousLinearMap
  have hBhs := B.isHilbertSchmidt_toContinuousLinearMap
  have hBAhs := (B - A).isHilbertSchmidt_toContinuousLinearMap
  have hsum_coeff : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ k := by
    have h0 := summable_pow_mul_geometric_of_norm_lt_one 1
      (r := r) (by simpa [Real.norm_of_nonneg hr0])
    refine (h0.add (summable_geometric_of_lt_one hr0 hr)).congr fun k ↦ ?_
    simp [Nat.cast_add]; ring
  refine opNorm_le_bound _ (mul_nonneg (tsum_nonneg fun k ↦ by positivity) (norm_nonneg _))
    fun K ↦ ?_
  have hKhs := K.isHilbertSchmidt_toContinuousLinearMap
  rw [sub_apply, carlemanSeriesFDeriv_apply hB1, carlemanSeriesFDeriv_apply hA1,
    ContinuousLinearMap.carlemanSeriesDerivFun_def,
    ContinuousLinearMap.carlemanSeriesDerivFun_def]
  have hsB := IsHilbertSchmidt.summable_carlemanSeriesDerivFun hBhs hKhs
    (by rwa [← norm_eq_hilbertSchmidtNorm B])
  have hsA := IsHilbertSchmidt.summable_carlemanSeriesDerivFun hAhs hKhs
    (by rwa [← norm_eq_hilbertSchmidtNorm A])
  rw [← hsB.tsum_sub hsA]
  have hs_diff := hsB.sub hsA
  have hterm (k : ℕ) :
      ‖((B.toContinuousLinearMap ^ (k + 1)) ∘L K.toContinuousLinearMap).operatorTrace -
        ((A.toContinuousLinearMap ^ (k + 1)) ∘L K.toContinuousLinearMap).operatorTrace‖ ≤
      ((k + 1 : ℕ) : ℝ) * r ^ k * ‖B - A‖ * ‖K‖ := by
    have hmemB := IsHilbertSchmidt.pow_comp_mem_traceClass hBhs hKhs (k := k + 1) (by omega)
    have hmemA := IsHilbertSchmidt.pow_comp_mem_traceClass hAhs hKhs (k := k + 1) (by omega)
    rw [← operatorTrace_sub_of_mem_traceClass hmemB hmemA]
    have hsub_eq : (B.toContinuousLinearMap ^ (k + 1)) ∘L K.toContinuousLinearMap -
        (A.toContinuousLinearMap ^ (k + 1)) ∘L K.toContinuousLinearMap =
        ∑ j ∈ Finset.range (k + 1),
          ((B.toContinuousLinearMap ^ j) ∘L (B - A).toContinuousLinearMap) ∘L
            ((A.toContinuousLinearMap ^ (k - j)) ∘L K.toContinuousLinearMap) := by
      have hp := ring_pow_sub_pow B.toContinuousLinearMap A.toContinuousLinearMap (k + 1)
      have hBA : B.toContinuousLinearMap - A.toContinuousLinearMap =
          (B - A).toContinuousLinearMap :=
        (OperatorGauge.Carrier.toContinuousLinearMap_sub B A).symm
      rw [← sub_comp, hp, hBA]
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp [ContinuousLinearMap.mul_def]
    have hsumm_mem (j : ℕ) :
        (((B.toContinuousLinearMap ^ j) ∘L (B - A).toContinuousLinearMap) ∘L
          ((A.toContinuousLinearMap ^ (k - j)) ∘L K.toContinuousLinearMap)) ∈
        ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
      (hBAhs.comp_left _).comp_mem_traceClass (hKhs.comp_left _)
    rw [hsub_eq, operatorTrace_sum_of_mem_traceClass _ _ fun j _ ↦ hsumm_mem j]
    refine (norm_sum_le _ _).trans ?_
    have hterm_j (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
        ‖(((B.toContinuousLinearMap ^ j) ∘L (B - A).toContinuousLinearMap) ∘L
          ((A.toContinuousLinearMap ^ (k - j)) ∘L K.toContinuousLinearMap)).operatorTrace‖ ≤
          r ^ k * ‖B - A‖ * ‖K‖ := by
      rw [Finset.mem_range] at hj
      have htr := norm_operatorTrace_le_nuclearENorm (hsumm_mem j)
      have hnucl := (hBAhs.comp_left (B.toContinuousLinearMap ^ j)).nuclearENorm_comp_le_ofReal
        (hKhs.comp_left (A.toContinuousLinearMap ^ (k - j)))
      have hL := hilbertSchmidtNorm_pow_comp_op_le hBhs hBAhs j
      have hR := hilbertSchmidtNorm_pow_comp_op_le hAhs hKhs (k - j)
      rw [← norm_eq_hilbertSchmidtNorm B, ← norm_eq_hilbertSchmidtNorm (B - A)] at hL
      rw [← norm_eq_hilbertSchmidtNorm A, ← norm_eq_hilbertSchmidtNorm K] at hR
      have hprod :
          ((B.toContinuousLinearMap ^ j) ∘L (B - A).toContinuousLinearMap).hilbertSchmidtNorm *
          ((A.toContinuousLinearMap ^ (k - j)) ∘L K.toContinuousLinearMap).hilbertSchmidtNorm ≤
          r ^ k * ‖B - A‖ * ‖K‖ := by
        calc ((B.toContinuousLinearMap ^ j) ∘L (B - A).toContinuousLinearMap).hilbertSchmidtNorm *
              ((A.toContinuousLinearMap ^ (k - j)) ∘L K.toContinuousLinearMap).hilbertSchmidtNorm
            ≤ (‖B‖ ^ j * ‖B - A‖) * (‖A‖ ^ (k - j) * ‖K‖) :=
              mul_le_mul hL hR (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) (by positivity)
          _ ≤ (r ^ j * ‖B - A‖) * (r ^ (k - j) * ‖K‖) := by gcongr
          _ = r ^ (j + (k - j)) * ‖B - A‖ * ‖K‖ := by rw [pow_add]; ring
          _ = r ^ k * ‖B - A‖ * ‖K‖ := by rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 hj)]
      exact htr.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (hnucl.trans (ENNReal.ofReal_le_ofReal hprod))).trans_eq
        (ENNReal.toReal_ofReal (by positivity)))
    refine (Finset.sum_le_sum hterm_j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hmaj := hsum_coeff.mul_right (‖B - A‖ * ‖K‖)
  refine (norm_tsum_le_tsum_norm hs_diff.norm).trans ?_
  refine (hs_diff.norm.tsum_le_tsum (fun k ↦ (hterm k).trans_eq (by ring)) hmaj).trans_eq ?_
  rw [tsum_mul_right]
  ring

/-- **Fréchet differentiability of the Carleman series on the open unit ball** of
`TauCeti.HilbertSchmidtOp 𝕜 H H`. -/
theorem hasFDerivAt_carlemanSeries {A : TauCeti.HilbertSchmidtOp 𝕜 H H} (hnorm : ‖A‖ < 1) :
    HasFDerivAt (fun X : TauCeti.HilbertSchmidtOp 𝕜 H H ↦ carlemanSeries X.toContinuousLinearMap)
      (carlemanSeriesFDeriv A) A := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set r : ℝ := (‖A‖ + 1) / 2
  have hr : r < 1 := by dsimp [r]; linarith
  have hAr : ‖A‖ < r := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := (norm_nonneg A).trans hAr.le
  have hsum_coeff : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / 2 * r ^ k := by
    have h0 := summable_pow_mul_geometric_of_norm_lt_one 1
      (r := r) (by simpa [Real.norm_of_nonneg hr0])
    refine ((h0.add (summable_geometric_of_lt_one hr0 hr)).mul_right (1 / 2)).congr fun k ↦ ?_
    simp [Nat.cast_add]; ring
  set C : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) / 2 * r ^ k
  have hC0 : 0 ≤ C := tsum_nonneg fun k ↦ by positivity
  have hsq_o : (fun K : TauCeti.HilbertSchmidtOp 𝕜 H H ↦ C * ‖K‖ ^ 2) =o[𝓝 0]
      fun K : TauCeti.HilbertSchmidtOp 𝕜 H H ↦ K := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hrad : 0 < c / (C + 1) := by positivity
    filter_upwards [Metric.closedBall_mem_nhds (0 : TauCeti.HilbertSchmidtOp 𝕜 H H) hrad] with K hK
    rw [Metric.mem_closedBall, dist_zero_right] at hK
    have hCK : C * ‖K‖ ≤ c := by
      calc C * ‖K‖ ≤ C * (c / (C + 1)) := mul_le_mul_of_nonneg_left hK hC0
        _ ≤ (C + 1) * (c / (C + 1)) := by nlinarith [hrad]
        _ = c := by field_simp [(by linarith : 0 < C + 1).ne']
    rw [Real.norm_of_nonneg (mul_nonneg hC0 (sq_nonneg _))]
    calc C * ‖K‖ ^ 2 = (C * ‖K‖) * ‖K‖ := by ring
      _ ≤ c * ‖K‖ := mul_le_mul_of_nonneg_right hCK (norm_nonneg K)
  refine Asymptotics.IsBigO.trans_isLittleO ?_ hsq_o
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : TauCeti.HilbertSchmidtOp 𝕜 H H)
    (sub_pos.2 hAr)] with K hK
  rw [Metric.mem_closedBall, dist_zero_right] at hK
  have hAK_le : ‖A‖ + ‖K‖ ≤ r := by linarith
  have hAK_norm1 : ‖A + K‖ < 1 := (norm_add_le A K).trans_lt (hAK_le.trans_lt hr)
  have hAhs := A.isHilbertSchmidt_toContinuousLinearMap
  have hKhs := K.isHilbertSchmidt_toContinuousLinearMap
  have hAKhs := (A + K).isHilbertSchmidt_toContinuousLinearMap
  have hsAK := IsHilbertSchmidt.summable_carlemanSeries hAKhs
    (by rwa [← norm_eq_hilbertSchmidtNorm (A + K)])
  have hsA := IsHilbertSchmidt.summable_carlemanSeries hAhs
    (by rwa [← norm_eq_hilbertSchmidtNorm A])
  have hsD := IsHilbertSchmidt.summable_carlemanSeriesDerivFun hAhs hKhs
    (by rwa [← norm_eq_hilbertSchmidtNorm A])
  have hs_comb := (hsAK.sub hsA).sub hsD
  rw [carlemanSeriesFDeriv_apply hnorm K, ContinuousLinearMap.carlemanSeries_def,
    ContinuousLinearMap.carlemanSeries_def, ContinuousLinearMap.carlemanSeriesDerivFun_def,
    ← hsAK.tsum_sub hsA, ← (hsAK.sub hsA).tsum_sub hsD]
  have hbound (k : ℕ) :
      ‖((k + 2 : ℕ) : 𝕜)⁻¹ * ((A + K).toContinuousLinearMap ^ (k + 2)).operatorTrace -
          ((k + 2 : ℕ) : 𝕜)⁻¹ * (A.toContinuousLinearMap ^ (k + 2)).operatorTrace -
          ((A.toContinuousLinearMap ^ (k + 1)) ∘L K.toContinuousLinearMap).operatorTrace‖ ≤
        (((k + 1 : ℕ) : ℝ) / 2 * r ^ k) * ‖K‖ ^ 2 := by
    have hcoeff_ne : ((k + 2 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hfac :
        ((k + 2 : ℕ) : 𝕜)⁻¹ * ((A + K).toContinuousLinearMap ^ (k + 2)).operatorTrace -
          ((k + 2 : ℕ) : 𝕜)⁻¹ * (A.toContinuousLinearMap ^ (k + 2)).operatorTrace -
          ((A.toContinuousLinearMap ^ (k + 1)) ∘L K.toContinuousLinearMap).operatorTrace =
          ((k + 2 : ℕ) : 𝕜)⁻¹ *
            (((A.toContinuousLinearMap + K.toContinuousLinearMap) ^ (k + 2)).operatorTrace -
              (A.toContinuousLinearMap ^ (k + 2)).operatorTrace -
              ((k + 2 : ℕ) : 𝕜) *
                ((A.toContinuousLinearMap ^ (k + 1)) ∘L
                  K.toContinuousLinearMap).operatorTrace) := by
      simp only [OperatorGauge.Carrier.toContinuousLinearMap_add]
      field_simp [hcoeff_ne]
    rw [hfac, norm_mul, norm_inv, RCLike.norm_natCast]
    have hrem := norm_operatorTrace_pow_remainder_le hAhs hKhs (n := k + 2) (by omega)
    rw [← norm_eq_hilbertSchmidtNorm A, ← norm_eq_hilbertSchmidtNorm K,
      show k + 2 - 1 = k + 1 from rfl, Nat.add_sub_cancel] at hrem
    calc (((k + 2 : ℕ) : ℝ)⁻¹) *
          ‖((A.toContinuousLinearMap + K.toContinuousLinearMap) ^ (k + 2)).operatorTrace -
            (A.toContinuousLinearMap ^ (k + 2)).operatorTrace -
            ((k + 2 : ℕ) : 𝕜) *
              ((A.toContinuousLinearMap ^ (k + 1)) ∘L K.toContinuousLinearMap).operatorTrace‖
        ≤ (((k + 2 : ℕ) : ℝ)⁻¹) *
            ((((k + 2) * (k + 1) : ℕ) : ℝ) / 2 * (‖A‖ + ‖K‖) ^ k * ‖K‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hrem (by positivity)
      _ = ((k + 1 : ℝ) / 2 * (‖A‖ + ‖K‖) ^ k) * ‖K‖ ^ 2 := by
          push_cast; field_simp [show (k : ℝ) + 2 ≠ 0 by positivity]
      _ ≤ (((k + 1 : ℕ) : ℝ) / 2 * r ^ k) * ‖K‖ ^ 2 := by
          push_cast; gcongr
  have hmaj := hsum_coeff.mul_right (‖K‖ ^ 2)
  refine (norm_tsum_le_tsum_norm hs_comb.norm).trans ?_
  refine (hs_comb.norm.tsum_le_tsum hbound hmaj).trans_eq ?_
  rw [tsum_mul_right, one_mul, Real.norm_of_nonneg (mul_nonneg hC0 (sq_nonneg _))]

end Differentiability

end TauCeti.HilbertSchmidtOp

namespace ContinuousLinearMap

open TauCeti.HilbertSchmidtOp

section CurveDifferentiability

variable {𝕜 : Type*} [RCLike 𝕜]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Continuous differentiability ($C^1$) of the Carleman series** on the open unit ball of
`TauCeti.HilbertSchmidtOp 𝕜 H H`. -/
theorem contDiffOn_carlemanSeries :
    ContDiffOn 𝕜 1
      (fun X : TauCeti.HilbertSchmidtOp 𝕜 H H ↦ carlemanSeries X.toContinuousLinearMap)
      (Metric.ball 0 1) := by
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
  refine ⟨fun X hX ↦ (hasFDerivAt_carlemanSeries (by simpa using hX)).differentiableAt
    |>.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  refine (continuousOn_congr fun X hX ↦
    (hasFDerivAt_carlemanSeries (by simpa using hX)).fderiv).2 ?_
  rw [Metric.continuousOn_iff]
  intro A hA ε hε
  simp only [Metric.mem_ball, dist_zero_right] at hA
  set r : ℝ := (‖A‖ + 1) / 2
  have hr : r < 1 := by dsimp [r]; linarith
  have hAr : ‖A‖ < r := by dsimp [r]; linarith
  set L : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ k
  have hL0 : 0 ≤ L := tsum_nonneg fun k ↦ by positivity
  refine ⟨min (r - ‖A‖) (ε / (L + 1)), lt_min (sub_pos.2 hAr) (by positivity), fun B _ hBA ↦ ?_⟩
  have hBA' : ‖B - A‖ < min (r - ‖A‖) (ε / (L + 1)) := by simpa [dist_eq_norm] using hBA
  have hBr : ‖B‖ ≤ r := by
    have htri : ‖B‖ ≤ ‖B - A‖ + ‖A‖ := by simpa using norm_add_le (B - A) A
    linarith [hBA'.le.trans (min_le_left _ _)]
  have hdiff := norm_carlemanSeriesFDeriv_sub_le hr hAr.le hBr
  rw [dist_eq_norm]
  calc ‖carlemanSeriesFDeriv B - carlemanSeriesFDeriv A‖
      ≤ L * ‖B - A‖ := hdiff
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left (hBA'.le.trans (min_le_right _ _)) hL0
    _ < (L + 1) * (ε / (L + 1)) := by nlinarith [hε, show (0 : ℝ) < ε / (L + 1) by positivity]
    _ = ε := by field_simp [(by linarith : 0 < L + 1).ne']

/-- **Real $C^1$ regularity** of the Carleman series on the open unit ball of
`TauCeti.HilbertSchmidtOp 𝕜 H H`. -/
theorem contDiffOn_real_carlemanSeries
    [NormedSpace ℝ (TauCeti.HilbertSchmidtOp 𝕜 H H)]
    [IsScalarTower ℝ 𝕜 (TauCeti.HilbertSchmidtOp 𝕜 H H)] :
    ContDiffOn ℝ 1
      (fun X : TauCeti.HilbertSchmidtOp 𝕜 H H ↦ carlemanSeries X.toContinuousLinearMap)
      (Metric.ball 0 1) :=
  (contDiffOn_carlemanSeries (𝕜 := 𝕜) (H := H)).restrict_scalars ℝ

/-- **Pointwise curve differentiation along a differentiable curve** in
`TauCeti.HilbertSchmidtOp 𝕜 H H` inside the open unit ball:
$\frac{d}{dt}\alpha(A(t)) = \sum_{\ell=2}^\infty \mathrm{tr}(A(t)^{\ell-1} A'(t))$. -/
theorem hasDerivAt_carlemanSeries_comp
    [NormedSpace ℝ (TauCeti.HilbertSchmidtOp 𝕜 H H)]
    [IsScalarTower ℝ 𝕜 (TauCeti.HilbertSchmidtOp 𝕜 H H)]
    {A : ℝ → TauCeti.HilbertSchmidtOp 𝕜 H H}
    {dA : TauCeti.HilbertSchmidtOp 𝕜 H H} {t : ℝ} (hderiv : HasDerivAt A dA t)
    (hnorm : ‖A t‖ < 1) :
    HasDerivAt (fun s ↦ carlemanSeries (A s).toContinuousLinearMap)
      (carlemanSeriesDerivFun (A t).toContinuousLinearMap dA.toContinuousLinearMap) t := by
  have hf := ((hasFDerivAt_carlemanSeries hnorm).restrictScalars ℝ).comp_hasDerivAt t hderiv
  convert hf using 1
  · rfl
  · change _ = (A t).carlemanSeriesFDeriv dA
    rw [carlemanSeriesFDeriv_apply hnorm]

/-- **$C^1$ curve lemma and local self-adjoint coercivity for the Carleman series:** if
$t \mapsto A(t)$ is a $C^1$ curve in `TauCeti.HilbertSchmidtOp 𝕜 H H` with
$\|A(t_0)\|_{\mathrm{HS}} < \frac{1}{3}$, then there exists a closed neighborhood
$[t_0 - \delta, t_0 + \delta]$ ($\delta > 0$) on which $\|A(t)\|_{\mathrm{HS}} < \frac{1}{3}$,
$t \mapsto \alpha(A(t))$ is $C^1$ with derivative
$\sum_{\ell=2}^\infty \mathrm{tr}(A(t)^{\ell-1} A'(t))$, and if $A(t)$ is self-adjoint then
$\frac{1}{3}\|A(t)\|_{\mathrm{HS}}^2 \le \mathrm{Re}\,\alpha(A(t)) \le
\frac{2}{3}\|A(t)\|_{\mathrm{HS}}^2$. -/
theorem exists_closedNeighborhood_carlemanSeries_c1
    [NormedSpace ℝ (TauCeti.HilbertSchmidtOp 𝕜 H H)]
    [IsScalarTower ℝ 𝕜 (TauCeti.HilbertSchmidtOp 𝕜 H H)]
    {A : ℝ → TauCeti.HilbertSchmidtOp 𝕜 H H} {t₀ : ℝ}
    (hC1 : ContDiff ℝ 1 A) (hnorm₀ : ‖A t₀‖ < 1 / 3) :
    ∃ δ > 0,
      (∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), ‖A t‖ < 1 / 3) ∧
      ContDiffOn ℝ 1 (fun t ↦ carlemanSeries (A t).toContinuousLinearMap)
        (Set.Icc (t₀ - δ) (t₀ + δ)) ∧
      (∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ),
        HasDerivAt (fun s ↦ carlemanSeries (A s).toContinuousLinearMap)
          (carlemanSeriesDerivFun (A t).toContinuousLinearMap
            (deriv A t).toContinuousLinearMap) t) ∧
      (∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ),
        IsSelfAdjoint (A t).toContinuousLinearMap →
        ‖A t‖ ^ 2 / 3 ≤ RCLike.re (carlemanSeries (A t).toContinuousLinearMap) ∧
        RCLike.re (carlemanSeries (A t).toContinuousLinearMap) ≤ 2 * ‖A t‖ ^ 2 / 3) := by
  have hcont : Continuous fun t ↦ ‖A t‖ := continuous_norm.comp (hC1.continuous)
  have hev : ∀ᶠ t in 𝓝 t₀, ‖A t‖ < 1 / 3 := hcont.continuousAt.eventually (Iio_mem_nhds hnorm₀)
  obtain ⟨δ, hδpos, hδball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hdist {t : ℝ} (ht : t ∈ Set.Icc (t₀ - δ / 2) (t₀ + δ / 2)) : dist t t₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨δ / 2, by positivity, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact hδball t (hdist ht)
  · refine (contDiffOn_real_carlemanSeries (𝕜 := 𝕜) (H := H)).comp hC1.contDiffOn fun t ht ↦ ?_
    rw [Metric.mem_ball, dist_zero_right]
    exact (hδball t (hdist ht)).trans (by norm_num)
  · intro t ht
    have ht_lt : ‖A t‖ < 1 := (hδball t (hdist ht)).trans (by norm_num)
    exact hasDerivAt_carlemanSeries_comp ((hC1.differentiable one_ne_zero t).hasDerivAt) ht_lt
  · intro t ht hsa
    have ht_le : (A t).toContinuousLinearMap.hilbertSchmidtNorm ≤ 1 / 3 := by
      rw [← norm_eq_hilbertSchmidtNorm (A t)]
      exact (hδball t (hdist ht)).le
    rw [norm_eq_hilbertSchmidtNorm (A t)]
    exact ⟨sq_hilbertSchmidtNorm_div_three_le_re_carlemanSeries
        (A t).isHilbertSchmidt_toContinuousLinearMap hsa ht_le,
      re_carlemanSeries_le_two_mul_sq_div_three
        (A t).isHilbertSchmidt_toContinuousLinearMap hsa ht_le⟩

end CurveDifferentiability

/-! ### Nontrivial witnesses and sharpness on $\ell^2(\mathbb{N}, \mathbb{C})$ -/

section Witnesses

private lemma norm_unitVec0 : ‖(lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 : ℓ^2(ℕ, ℂ))‖ = 1 := by
  simp [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

private lemma rankOne_unitVec0_isSelfAdjoint :
    IsSelfAdjoint
      (InnerProductSpace.rankOne ℂ
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1) (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1)) := by
  change adjoint (InnerProductSpace.rankOne ℂ _ _) = _
  exact InnerProductSpace.adjoint_rankOne _ _

private lemma rankOne_unitVec0_pow_succ (n : ℕ) :
    (InnerProductSpace.rankOne ℂ
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1) (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1)) ^ (n + 1) =
      InnerProductSpace.rankOne ℂ
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1) (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [ContinuousLinearMap.mul_def, comp_apply, InnerProductSpace.rankOne_apply,
      inner_smul_right, inner_self_eq_norm_sq_to_K, norm_unitVec0]
    norm_num

/-- Positive coercive witness on $\ell^2(\mathbb{N}, \mathbb{C})$:
the rank-one self-adjoint operator $\frac{1}{4} (e_0 \otimes e_0)$ has Hilbert–Schmidt norm
$\frac{1}{4} \le \frac{1}{3}$ and satisfies
$\frac{1}{48} \le \mathrm{Re}\,\alpha(T) \le \frac{1}{24}$. -/
theorem rankOne_quarter_carlemanSeries_coercive :
    let e₀ : ℓ^2(ℕ, ℂ) := lp.single 2 0 1
    let T : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := ((1 / 4 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ e₀ e₀
    T.IsHilbertSchmidt ∧ IsSelfAdjoint T ∧ T.hilbertSchmidtNorm = 1 / 4 ∧
      (1 / 48 : ℝ) ≤ (carlemanSeries T).re ∧ (carlemanSeries T).re ≤ 1 / 24 := by
  dsimp only
  let e₀ : ℓ^2(ℕ, ℂ) := lp.single 2 0 1
  let T : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := ((1 / 4 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ e₀ e₀
  have hT_hs : T.IsHilbertSchmidt := by
    dsimp only [T]
    rw [InnerProductSpace.rankOne_def]
    exact (isHilbertSchmidt_rankOne e₀ e₀).smul _
  have hT_sa : IsSelfAdjoint T := by
    change adjoint T = T
    dsimp only [T]
    rw [ContinuousLinearMap.adjoint.map_smulₛₗ, Complex.conj_ofReal]
    exact congrArg (((1 / 4 : ℝ) : ℂ) • ·) rankOne_unitVec0_isSelfAdjoint
  have hT_norm : T.hilbertSchmidtNorm = 1 / 4 := by
    dsimp only [T]
    rw [InnerProductSpace.rankOne_def, hilbertSchmidtNorm_smul, hilbertSchmidtNorm_rankOne,
      norm_unitVec0, mul_one, mul_one]
    norm_num
  have hT_le : T.hilbertSchmidtNorm ≤ 1 / 3 := by rw [hT_norm]; norm_num
  have hlo := sq_hilbertSchmidtNorm_div_three_le_re_carlemanSeries hT_hs hT_sa hT_le
  have hhi := re_carlemanSeries_le_two_mul_sq_div_three hT_hs hT_sa hT_le
  rw [hT_norm] at hlo hhi
  norm_num at hlo hhi
  exact ⟨hT_hs, hT_sa, hT_norm, hlo, hhi⟩

/-- Sharpness witness at $\|A\|_{\mathrm{HS}} = 1$ on $\ell^2(\mathbb{N}, \mathbb{C})$:
for the rank-one self-adjoint projection $P_0 = e_0 \otimes e_0$ of Hilbert–Schmidt norm $1$,
every term $\mathrm{tr}(P_0^{k+1} P_0)$ equals $1$, so the derivative series
`carlemanSeriesDerivFun P₀ P₀` diverges. -/
theorem not_summable_carlemanSeriesDerivFun_rankOne_unit :
    let e₀ : ℓ^2(ℕ, ℂ) := lp.single 2 0 1
    let P₀ : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := InnerProductSpace.rankOne ℂ e₀ e₀
    P₀.IsHilbertSchmidt ∧ IsSelfAdjoint P₀ ∧ P₀.hilbertSchmidtNorm = 1 ∧
      ¬ Summable fun k : ℕ ↦ ((P₀ ^ (k + 1)) ∘L P₀).operatorTrace := by
  dsimp only
  let e₀ : ℓ^2(ℕ, ℂ) := lp.single 2 0 1
  let P₀ : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := InnerProductSpace.rankOne ℂ e₀ e₀
  have hP_hs : P₀.IsHilbertSchmidt := by
    dsimp only [P₀]
    rw [InnerProductSpace.rankOne_def]
    exact isHilbertSchmidt_rankOne e₀ e₀
  have hP_sa : IsSelfAdjoint P₀ := rankOne_unitVec0_isSelfAdjoint
  have hP_norm : P₀.hilbertSchmidtNorm = 1 := by
    dsimp only [P₀]
    rw [InnerProductSpace.rankOne_def, hilbertSchmidtNorm_rankOne, norm_unitVec0, mul_one]
  refine ⟨hP_hs, hP_sa, hP_norm, fun hs ↦ ?_⟩
  have hterm (k : ℕ) : ((P₀ ^ (k + 1)) ∘L P₀).operatorTrace = 1 := by
    rw [← ContinuousLinearMap.mul_def, ← pow_succ, rankOne_unitVec0_pow_succ (k + 1),
      operatorTrace_rankOne, inner_self_eq_norm_sq_to_K, norm_unitVec0]
    norm_num
  have hs1 : Summable (fun _ : ℕ ↦ (1 : ℂ)) := hs.congr hterm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs1.tendsto_atTop_zero)

end Witnesses

end ContinuousLinearMap
