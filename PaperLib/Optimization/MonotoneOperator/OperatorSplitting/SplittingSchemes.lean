module

public import PaperLib.Optimization.MonotoneOperator.Halpern

/-!
# Regularized Auxiliary Problems and Operator Splitting Schemes

Fixed-point encodings, transportation formulas, nonexpansiveness, and sharp contraction bounds
for monotone operator splitting schemes on real inner product and Hilbert spaces:

1. **Regularized auxiliary monotone inclusions**: Tikhonov–proximal regularization
   `PaperLib.MonotoneOperator.regAuxOp M G α β w` for $M(x) + \beta G(x) + \alpha(x - w)$ and
   its unique resolvent solution `PaperLib.MonotoneOperator.regAuxSol M G α β w` in
   $\mathrm{dom}(M)$.
2. **Forward-Backward splitting (`PaperLib.MonotoneOperator.fbSplit`)**:
   $J_{\gamma A} \circ (\mathrm{Id} - \gamma \Phi)$, fixed-point equality
   $\mathrm{Fix}(T_{\mathrm{FB}}) = \mathrm{zer}(A + \Phi)$, range in $\mathrm{dom}(A)$, and
   Zarantonello contraction bounds for $\gamma L^2 < 2\alpha$.
3. **Backward-Forward splitting (`PaperLib.MonotoneOperator.bfSplit`)**:
   $(\mathrm{Id} - \gamma \Phi) \circ J_{\gamma A}$, transportation formula
   $J_{\gamma A}(\mathrm{Fix}(T_{\mathrm{BF}})) = \mathrm{zer}(A + \Phi)$, and Zarantonello bounds.
4. **Douglas–Rachford splitting (`PaperLib.MonotoneOperator.drSplit`)**:
   $\frac{1}{2}(\mathrm{Id} + R_\Phi \circ R_A)$, transportation formula
   $J_A(\mathrm{Fix}(T_{\mathrm{DR}})) = \mathrm{zer}(A + \Phi)$, and the Moursi–Vandenberghe
   contraction bound for $R_\Phi$ and $T_{\mathrm{DR}}$.
5. **Davis–Yin three-operator splitting (`PaperLib.MonotoneOperator.davisYinSplit`)**:
   transportation formula $J_{\gamma B}(\mathrm{Fix}(T_\gamma)) = \mathrm{zer}(A + B + \Psi)$,
   $1$-Lipschitz nonexpansiveness under $\nu$-cocoercivity for $0 < \gamma \le 2\nu$, and strict
   contraction for Lipschitz $B$ and strongly monotone Lipschitz $\Psi$.

## Main definitions

- `PaperLib.MonotoneOperator.regAuxOp`: Tikhonov–proximal regularized auxiliary operator.
- `PaperLib.MonotoneOperator.regAuxSol`: unique regularized auxiliary resolvent solution.
- `PaperLib.MonotoneOperator.fbSplit`: Forward-Backward splitting operator
  $J_{\gamma A}(x - \gamma \Phi(x))$.
- `PaperLib.MonotoneOperator.bfSplit`: Backward-Forward splitting operator
  $J_{\gamma A}(x) - \gamma \Phi(J_{\gamma A}(x))$.
- `PaperLib.MonotoneOperator.drSplit`: Douglas–Rachford splitting operator
  $\frac{1}{2}(x + R_\Phi(R_A(x)))$.
- `PaperLib.MonotoneOperator.davisYinSplit`: Davis–Yin three-operator splitting operator.

## Main results

- **Regularized auxiliary inclusion**: `PaperLib.MonotoneOperator.regAuxOp_def`,
  `PaperLib.MonotoneOperator.mem_regAuxOp_iff`, `PaperLib.MonotoneOperator.regAuxSol_def`,
  `PaperLib.MonotoneOperator.isMaximalMonotone_regAuxOp`,
  `PaperLib.MonotoneOperator.mem_zeroSet_regAuxOp_iff_eq_regAuxSol`,
  `PaperLib.MonotoneOperator.regAuxSol_mem_zeroSet_regAuxOp`,
  `PaperLib.MonotoneOperator.existsUnique_mem_zeroSet_regAuxOp`,
  `PaperLib.MonotoneOperator.regAuxSol_mem_effectiveDomain`.
- **Forward-Backward**: `PaperLib.MonotoneOperator.fbSplit_def`,
  `PaperLib.MonotoneOperator.fbSplit_apply`, `PaperLib.MonotoneOperator.isFixedPt_fbSplit_iff`,
  `PaperLib.MonotoneOperator.fixedPoints_fbSplit`,
  `PaperLib.MonotoneOperator.range_fbSplit_subset_effectiveDomain`,
  `PaperLib.MonotoneOperator.norm_fbSplit_sub_sq_le`,
  `PaperLib.MonotoneOperator.lipschitzWith_fbSplit`,
  `PaperLib.MonotoneOperator.fbSplit_contraction_lt_one`,
  `PaperLib.MonotoneOperator.contractingWith_fbSplit`.
- **Backward-Forward**: `PaperLib.MonotoneOperator.bfSplit_def`,
  `PaperLib.MonotoneOperator.bfSplit_apply`,
  `PaperLib.MonotoneOperator.resolvent_mem_zeroSet_of_isFixedPt_bfSplit`,
  `PaperLib.MonotoneOperator.exists_isFixedPt_bfSplit_of_mem_zeroSet`,
  `PaperLib.MonotoneOperator.image_resolvent_fixedPoints_bfSplit`,
  `PaperLib.MonotoneOperator.norm_bfSplit_sub_sq_le`,
  `PaperLib.MonotoneOperator.lipschitzWith_bfSplit`,
  `PaperLib.MonotoneOperator.contractingWith_bfSplit`.
- **Douglas–Rachford**: `PaperLib.MonotoneOperator.drSplit_def`,
  `PaperLib.MonotoneOperator.drSplit_apply`,
  `PaperLib.MonotoneOperator.resolvent_mem_zeroSet_of_isFixedPt_drSplit`,
  `PaperLib.MonotoneOperator.exists_isFixedPt_drSplit_of_mem_zeroSet`,
  `PaperLib.MonotoneOperator.image_resolvent_fixedPoints_drSplit`,
  `PaperLib.MonotoneOperator.reflectedOp_resolvent_ofFun_lipschitzWith`,
  `PaperLib.MonotoneOperator.reflectedOp_resolvent_ofFun_factor_lt_one`,
  `PaperLib.MonotoneOperator.lipschitzWith_drSplit`,
  `PaperLib.MonotoneOperator.drSplit_contraction_lt_one`,
  `PaperLib.MonotoneOperator.contractingWith_drSplit`.
- **Davis–Yin**: `PaperLib.MonotoneOperator.davisYinSplit_def`,
  `PaperLib.MonotoneOperator.davisYinSplit_apply`,
  `PaperLib.MonotoneOperator.resolvent_right_mem_zeroSet_of_isFixedPt_davisYinSplit`,
  `PaperLib.MonotoneOperator.exists_isFixedPt_davisYinSplit_of_mem_zeroSet`,
  `PaperLib.MonotoneOperator.image_resolvent_right_fixedPoints_davisYinSplit`,
  `PaperLib.MonotoneOperator.norm_davisYinSplit_sub_sq_add_le_of_isCocoercive`,
  `PaperLib.MonotoneOperator.norm_davisYinSplit_sub_sq_le_of_isCocoercive`,
  `PaperLib.MonotoneOperator.lipschitzWith_one_davisYinSplit`,
  `PaperLib.MonotoneOperator.norm_davisYinSplit_sub_sq_le_of_lipschitz`,
  `PaperLib.MonotoneOperator.lipschitzWith_davisYinSplit_of_lipschitz`,
  `PaperLib.MonotoneOperator.davisYinSplit_contraction_lt_one`,
  `PaperLib.MonotoneOperator.davisYinSplit_rate_mem_Ioo`,
  `PaperLib.MonotoneOperator.contractingWith_davisYinSplit_of_lipschitz`.

## References

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017. DOI: `10.1007/978-3-319-48311-5`.
- F. Facchinei and J.-S. Pang, *Finite-Dimensional Variational Inequalities and Complementarity
  Problems*, Springer Series in Operations Research and Financial Engineering, Springer, 2003.
  DOI: `10.1007/b97544`.
- R. Glowinski and P. Le Tallec, *Augmented Lagrangian and Operator-Splitting Methods in Nonlinear
  Mechanics*, SIAM Studies in Applied Mathematics, SIAM, 1989. DOI: `10.1137/1.9781611970838`.
- P.-L. Lions and B. Mercier, *Splitting algorithms for the sum of two nonlinear operators*, SIAM
  J. Numer. Anal. 16(6) (1979), 964–979. DOI: `10.1137/0716071`.
- R. T. Rockafellar, *Monotone operators and the proximal point algorithm*, SIAM J. Control Optim.
  14(5) (1976), 877–898. DOI: `10.1137/0314056`.
- E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms and Analyses via Monotone
  Operators*, Cambridge University Press, 2022. DOI: `10.1017/9781009160865`.
- B. Stellato, G. Banjac, P. Goulart, A. Bemporad, and S. Boyd, *OSQP: an operator splitting
  solver for quadratic programs*, Math. Program. Comput. 12(4) (2020), 637–672.
  DOI: `10.1007/s12532-020-00179-2`.
-/

public section

open Set
open scoped InnerProductSpace NNReal

namespace PaperLib.MonotoneOperator

open _root_.MonotoneOperator

/-! ### Private Helpers -/

section PrivateHelpers

private lemma isMaximalMonotone_opAdd_ofFun_of_lipschitzWith {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {G : H → H} {K : ℝ≥0} (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith K G) :
    IsMaximalMonotone (opAdd A (ofFun G)) := by
  have hmono : IsSetMonotone (opAdd A (ofFun G)) :=
    isSetMonotone_opAdd hA.isSetMonotone (isSetMonotone_ofFun_iff.mpr hG_mono)
  let γ : ℝ := ((K : ℝ) + 1)⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr (by positivity)
  have hγK_lt : γ * (K : ℝ) < 1 := by
    dsimp only [γ]
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith
  let q : ℝ≥0 := ⟨γ * (K : ℝ), mul_nonneg hγ_pos.le K.coe_nonneg⟩
  have hq_lt : q < 1 := by exact_mod_cast hγK_lt
  have hsurj_scaled : ∀ y : H, ∃ x : H,
      y - x ∈ opSmul γ (opAdd A (ofFun G)) x := by
    intro y
    let Φ : H → H := fun x ↦ resolvent A γ (y - γ • G x)
    have hΦ_lip : LipschitzWith q Φ := by
      refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
      have hres := (hA.isFirmlyNonexpansive_resolvent hγ_pos).lipschitzWith_one.dist_le_mul
        (y - γ • G x₁) (y - γ • G x₂)
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hres
      have hsub : (y - γ • G x₁) - (y - γ • G x₂) = -(γ • (G x₁ - G x₂)) := by
        rw [smul_sub]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le] at hres
      have hG := hG_lip.dist_le_mul x₁ x₂
      rw [dist_eq_norm, dist_eq_norm] at hG
      change dist (Φ x₁) (Φ x₂) ≤ (γ * (K : ℝ)) * dist x₁ x₂
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖Φ x₁ - Φ x₂‖ ≤ γ * ‖G x₁ - G x₂‖ := hres
        _ ≤ γ * ((K : ℝ) * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left hG hγ_pos.le
        _ = (γ * (K : ℝ)) * ‖x₁ - x₂‖ := by ring
    have hcontr : ContractingWith q Φ := ⟨hq_lt, hΦ_lip⟩
    let x : H := hcontr.fixedPoint Φ
    have hx_fix : Φ x = x := hcontr.fixedPoint_isFixedPt
    have hmemA : γ⁻¹ • ((y - γ • G x) - x) ∈ A x := by
      have h := hA.sub_resolvent_mem hγ_pos (y - γ • G x)
      change γ⁻¹ • ((y - γ • G x) - Φ x) ∈ A (Φ x) at h
      rwa [hx_fix] at h
    refine ⟨x, γ⁻¹ • ((y - γ • G x) - x) + G x,
      ⟨γ⁻¹ • ((y - γ • G x) - x), hmemA, G x, rfl, rfl⟩, ?_⟩
    dsimp only
    rw [smul_add, smul_inv_smul₀ hγ_pos.ne']
    abel
  have hmax_scaled : IsMaximalMonotone (opSmul γ (opAdd A (ofFun G))) :=
    (isSetMonotone_opSmul hγ_pos.le hmono).isMaximalMonotone_of_surjective_id_add hsurj_scaled
  have hback := hmax_scaled.opSmul (inv_pos.mpr hγ_pos)
  rwa [opSmul_smul, inv_mul_cancel₀ hγ_pos.ne', opSmul_one] at hback

private lemma lipschitzWith_of_norm_sub_sq_le {H : Type*} [NormedAddCommGroup H]
    {T : H → H} {c : ℝ} (h : ∀ x y : H, ‖T x - T y‖ ^ 2 ≤ c * ‖x - y‖ ^ 2) :
    LipschitzWith (Real.toNNReal (Real.sqrt c)) T := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm, dist_eq_norm]
  rcases eq_or_ne x y with rfl | hne
  · simp
  · have hsq := h x y
    have hxpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
    have hc_nn : 0 ≤ c := by
      by_contra hneg
      push Not at hneg
      linarith [mul_neg_of_neg_of_pos hneg hxpos, sq_nonneg ‖T x - T y‖]
    have hrhs_sq : (Real.sqrt c * ‖x - y‖) ^ 2 = c * ‖x - y‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc_nn]
    have hrhs_nn : 0 ≤ Real.sqrt c * ‖x - y‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg (T x - T y)]

private lemma continuous_of_norm_sub_le {H : Type*} [NormedAddCommGroup H]
    {Φ : H → H} {L : ℝ} (hLip : ∀ x y : H, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖) :
    Continuous Φ := by
  have hL : LipschitzWith (Real.toNNReal (max L 0)) Φ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal _ (le_max_right _ _), dist_eq_norm, dist_eq_norm]
    exact (hLip x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  exact hL.continuous

private lemma isMaximalMonotone_ofFun_of_strong_lip {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Φ : H → H} {α L : ℝ} (hα : 0 < α)
    (hΦ_str : IsStronglyMonotoneOperator α Φ)
    (hΦ_lip : ∀ x y : H, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖) :
    IsMaximalMonotone (ofFun Φ) :=
  isMaximalMonotone_ofFun_of_continuous (hΦ_str.isMonotoneOperator hα.le)
    (continuous_of_norm_sub_le hΦ_lip)

end PrivateHelpers

/-! ### Regularized Auxiliary Monotone Inclusion -/

section RegularizedAuxiliary

section RegAuxDefs

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The Tikhonov–proximal regularized auxiliary operator
$x \mapsto M(x) + \beta G(x) + \alpha(x - w)$ associated with set-valued $M : H \to \mathcal{P}(H)$,
single-valued $G : H \to H$, regularization parameters $\alpha, \beta \in \mathbb{R}$, and
proximal center $w \in H$. -/
def regAuxOp (M : H → Set H) (G : H → H) (α β : ℝ) (w : H) : H → Set H :=
  opAdd M (ofFun fun x ↦ β • G x + α • (x - w))

/-- Definitional unfolding of `PaperLib.MonotoneOperator.regAuxOp`. -/
theorem regAuxOp_def (M : H → Set H) (G : H → H) (α β : ℝ) (w : H) :
    regAuxOp M G α β w = opAdd M (ofFun fun x ↦ β • G x + α • (x - w)) := by rfl

/-- Membership characterization for `PaperLib.MonotoneOperator.regAuxOp`. -/
@[simp, grind =]
theorem mem_regAuxOp_iff {M : H → Set H} {G : H → H} {α β : ℝ} {w x v : H} :
    v ∈ regAuxOp M G α β w x ↔ v - (β • G x + α • (x - w)) ∈ M x := by
  simp only [regAuxOp_def, mem_opAdd_iff, mem_ofFun_iff]
  exact ⟨fun ⟨u, hu, _, rfl, heq⟩ ↦ by rw [← heq, add_sub_cancel_right]; exact hu,
    fun h ↦ ⟨v - (β • G x + α • (x - w)), h, β • G x + α • (x - w), rfl, sub_add_cancel _ _⟩⟩

end RegAuxDefs

section RegAuxHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The unique regularized auxiliary solution
$\bar{u}_\beta(w) = J_{\alpha^{-1}(M + \beta G)}(w)$ solving
$0 \in M(u) + \beta G(u) + \alpha(u - w)$ for $\alpha > 0$. -/
noncomputable def regAuxSol (M : H → Set H) (G : H → H) (α β : ℝ) (w : H) : H :=
  resolvent (opAdd M (ofFun fun x ↦ β • G x)) α⁻¹ w

/-- Definitional unfolding of `PaperLib.MonotoneOperator.regAuxSol`. -/
theorem regAuxSol_def (M : H → Set H) (G : H → H) (α β : ℝ) (w : H) :
    regAuxSol M G α β w = resolvent (opAdd M (ofFun fun x ↦ β • G x)) α⁻¹ w := by rfl

variable [CompleteSpace H]

private lemma isMaximalMonotone_opAdd_smul {M : H → Set H} (hM : IsMaximalMonotone M)
    {G : H → H} {K : ℝ≥0} (hG_mono : IsMonotoneOperator G) (hG_lip : LipschitzWith K G)
    {β : ℝ} (hβ : 0 ≤ β) :
    IsMaximalMonotone (opAdd M (ofFun fun x ↦ β • G x)) := by
  have hmono : IsMonotoneOperator (fun x ↦ β • G x) := fun x y ↦ by
    rw [← smul_sub, real_inner_smul_left]
    exact mul_nonneg hβ (hG_mono x y)
  let β' : ℝ≥0 := ⟨β, hβ⟩
  have hlip : LipschitzWith (β' * K) (fun x ↦ β • G x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hβ,
      NNReal.coe_mul]
    change β * ‖G x - G y‖ ≤ β * (K : ℝ) * ‖x - y‖
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hG_lip.dist_le_mul x y) hβ
  exact isMaximalMonotone_opAdd_ofFun_of_lipschitzWith hM hmono hlip

/-- On a real Hilbert space, if $M$ is maximally monotone, $G$ is monotone and $K$-Lipschitz,
and $\alpha, \beta \ge 0$, then `regAuxOp M G α β w` is maximally monotone. -/
theorem isMaximalMonotone_regAuxOp {M : H → Set H} (hM : IsMaximalMonotone M)
    {G : H → H} {K : ℝ≥0} (hG_mono : IsMonotoneOperator G) (hG_lip : LipschitzWith K G)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (w : H) :
    IsMaximalMonotone (regAuxOp M G α β w) := by
  let F : H → H := fun x ↦ β • G x + α • (x - w)
  have hF_sub : ∀ x y : H, F x - F y = β • (G x - G y) + α • (x - y) := fun x y ↦ by
    dsimp only [F]
    module
  have hF_mono : IsMonotoneOperator F := fun x y ↦ by
    rw [hF_sub x y, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact add_nonneg (mul_nonneg hβ (hG_mono x y)) (mul_nonneg hα (sq_nonneg _))
  let β' : ℝ≥0 := ⟨β, hβ⟩
  let α' : ℝ≥0 := ⟨α, hα⟩
  have hF_lip : LipschitzWith (β' * K + α') F := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hF_sub x y, NNReal.coe_add, NNReal.coe_mul]
    have hG := hG_lip.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at hG
    change ‖β • (G x - G y) + α • (x - y)‖ ≤ (β * (K : ℝ) + α) * ‖x - y‖
    calc ‖β • (G x - G y) + α • (x - y)‖
        ≤ ‖β • (G x - G y)‖ + ‖α • (x - y)‖ := norm_add_le _ _
      _ = β * ‖G x - G y‖ + α * ‖x - y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ, Real.norm_of_nonneg hα]
      _ ≤ β * ((K : ℝ) * ‖x - y‖) + α * ‖x - y‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hG hβ) le_rfl
      _ = (β * (K : ℝ) + α) * ‖x - y‖ := by ring
  simpa only [regAuxOp_def] using isMaximalMonotone_opAdd_ofFun_of_lipschitzWith hM hF_mono hF_lip

/-- Characterization of zeros of `regAuxOp M G α β w`: for $\alpha > 0$ and $\beta \ge 0$,
$x \in \mathrm{zer}(\mathrm{regAuxOp}(M, G, \alpha, \beta, w))$ if and only if
$x = \mathrm{regAuxSol}(M, G, \alpha, \beta, w)$. -/
theorem mem_zeroSet_regAuxOp_iff_eq_regAuxSol {M : H → Set H} (hM : IsMaximalMonotone M)
    {G : H → H} {K : ℝ≥0} (hG_mono : IsMonotoneOperator G) (hG_lip : LipschitzWith K G)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) {w x : H} :
    x ∈ zeroSet (regAuxOp M G α β w) ↔ x = regAuxSol M G α β w := by
  have hMB := isMaximalMonotone_opAdd_smul hM hG_mono hG_lip hβ
  rw [regAuxSol_def, hMB.eq_resolvent_iff_mem (inv_pos.mpr hα), inv_inv]
  simp only [mem_zeroSet_iff, mem_regAuxOp_iff, zero_sub, mem_opAdd_iff, mem_ofFun_iff]
  have heq : -(β • G x + α • (x - w)) = α • (w - x) - β • G x := by
    rw [smul_sub, smul_sub]; abel
  constructor
  · intro hm
    refine ⟨-(β • G x + α • (x - w)), hm, β • G x, rfl, ?_⟩
    rw [heq, sub_add_cancel]
  · rintro ⟨u, hu, _, rfl, hsum⟩
    have hu_eq : u = -(β • G x + α • (x - w)) := by
      rw [heq]
      exact eq_sub_of_add_eq hsum
    rwa [← hu_eq]

/-- The point `regAuxSol M G α β w` is a zero of `regAuxOp M G α β w` for $\alpha > 0$ and
$\beta \ge 0$. -/
theorem regAuxSol_mem_zeroSet_regAuxOp {M : H → Set H} (hM : IsMaximalMonotone M)
    {G : H → H} {K : ℝ≥0} (hG_mono : IsMonotoneOperator G) (hG_lip : LipschitzWith K G)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (w : H) :
    regAuxSol M G α β w ∈ zeroSet (regAuxOp M G α β w) :=
  (mem_zeroSet_regAuxOp_iff_eq_regAuxSol hM hG_mono hG_lip hα hβ).mpr rfl

/-- Unique existence of a solution to the Tikhonov–proximal regularized inclusion
$0 \in M(u) + \beta G(u) + \alpha(u - w)$ for $\alpha > 0$ and $\beta \ge 0$. -/
theorem existsUnique_mem_zeroSet_regAuxOp {M : H → Set H} (hM : IsMaximalMonotone M)
    {G : H → H} {K : ℝ≥0} (hG_mono : IsMonotoneOperator G) (hG_lip : LipschitzWith K G)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (w : H) :
    ∃! x : H, x ∈ zeroSet (regAuxOp M G α β w) :=
  ⟨regAuxSol M G α β w, regAuxSol_mem_zeroSet_regAuxOp hM hG_mono hG_lip hα hβ w,
    fun _ hx ↦ (mem_zeroSet_regAuxOp_iff_eq_regAuxSol hM hG_mono hG_lip hα hβ).mp hx⟩

/-- For $\alpha > 0$ and $\beta \ge 0$, `regAuxSol M G α β w` lies in the effective domain
`effectiveDomain M`. -/
theorem regAuxSol_mem_effectiveDomain {M : H → Set H} (hM : IsMaximalMonotone M)
    {G : H → H} {K : ℝ≥0} (hG_mono : IsMonotoneOperator G) (hG_lip : LipschitzWith K G)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (w : H) :
    regAuxSol M G α β w ∈ effectiveDomain M := by
  have hMB := isMaximalMonotone_opAdd_smul hM hG_mono hG_lip hβ
  have hmem : regAuxSol M G α β w ∈
      effectiveDomain (opAdd M (ofFun fun x ↦ β • G x)) := by
    rw [hMB.effectiveDomain_eq_range_resolvent (inv_pos.mpr hα), regAuxSol_def]
    exact Set.mem_range_self w
  rw [effectiveDomain_opAdd, effectiveDomain_ofFun, Set.inter_univ] at hmem
  exact hmem

end RegAuxHilbert

end RegularizedAuxiliary

/-! ### Forward-Backward Splitting -/

section ForwardBackward

section ForwardBackwardDef

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Forward-backward splitting operator $T_{\mathrm{FB}}(x) = J_{\gamma A}(x - \gamma \Phi(x))$
associated with $A : H \to \mathcal{P}(H)$, $\Phi : H \to H$, and step size $\gamma \in \mathbb{R}$.
-/
noncomputable def fbSplit (A : H → Set H) (Φ : H → H) (γ : ℝ) (x : H) : H :=
  resolvent A γ (x - γ • Φ x)

/-- Definitional unfolding of `PaperLib.MonotoneOperator.fbSplit`. -/
theorem fbSplit_def (A : H → Set H) (Φ : H → H) (γ : ℝ) :
    fbSplit A Φ γ = fun x ↦ resolvent A γ (x - γ • Φ x) := by rfl

/-- Pointwise evaluation formula for `PaperLib.MonotoneOperator.fbSplit`. -/
@[simp, grind =]
theorem fbSplit_apply (A : H → Set H) (Φ : H → H) (γ : ℝ) (x : H) :
    fbSplit A Φ γ x = resolvent A γ (x - γ • Φ x) := by rfl

end ForwardBackwardDef

section ForwardBackwardHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For maximally monotone $A$ and $\gamma > 0$, fixed points of `fbSplit A Φ γ` coincide with
zeros of `opAdd A (ofFun Φ)`. -/
theorem isFixedPt_fbSplit_iff {A : H → Set H} (hA : IsMaximalMonotone A) (Φ : H → H)
    {γ : ℝ} (hγ : 0 < γ) {x : H} :
    Function.IsFixedPt (fbSplit A Φ γ) x ↔ x ∈ zeroSet (opAdd A (ofFun Φ)) := by
  rw [Function.IsFixedPt, fbSplit_apply, eq_comm, hA.eq_resolvent_iff_mem hγ]
  have hsub : γ⁻¹ • ((x - γ • Φ x) - x) = -Φ x := by
    rw [sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hγ.ne']
  rw [hsub]
  simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff]
  exact ⟨fun h ↦ ⟨-Φ x, h, Φ x, rfl, neg_add_cancel _⟩,
    fun ⟨u, hu, _, rfl, hsum⟩ ↦ by rwa [← eq_neg_of_add_eq_zero_left hsum]⟩

/-- For maximally monotone $A$ and $\gamma > 0$,
`Function.fixedPoints (fbSplit A Φ γ) = zeroSet (opAdd A (ofFun Φ))`. -/
theorem fixedPoints_fbSplit {A : H → Set H} (hA : IsMaximalMonotone A) (Φ : H → H)
    {γ : ℝ} (hγ : 0 < γ) :
    Function.fixedPoints (fbSplit A Φ γ) = zeroSet (opAdd A (ofFun Φ)) :=
  Set.ext fun _ ↦ isFixedPt_fbSplit_iff hA Φ hγ

/-- For maximally monotone $A$ and $\gamma > 0$, the range of `fbSplit A Φ γ` is contained in
`effectiveDomain A`. -/
theorem range_fbSplit_subset_effectiveDomain {A : H → Set H} (hA : IsMaximalMonotone A)
    (Φ : H → H) {γ : ℝ} (hγ : 0 < γ) :
    Set.range (fbSplit A Φ γ) ⊆ effectiveDomain A := by
  rintro _ ⟨x, rfl⟩
  rw [fbSplit_apply, hA.effectiveDomain_eq_range_resolvent hγ]
  exact Set.mem_range_self _

/-- Squared-norm Zarantonello contraction estimate for `fbSplit A Φ γ` when $A$ is maximally
monotone, $\Phi$ is $\alpha$-strongly monotone and $L$-Lipschitz, and $\gamma > 0$. -/
theorem norm_fbSplit_sub_sq_le {A : H → Set H} (hA : IsMaximalMonotone A) {Φ : H → H} {α L γ : ℝ}
    (hΦ_str : IsStronglyMonotoneOperator α Φ) (hΦ_lip : ∀ x y : H, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖)
    (hγ : 0 < γ) (x y : H) :
    ‖fbSplit A Φ γ x - fbSplit A Φ γ y‖ ^ 2 ≤
      (1 - 2 * γ * α + γ ^ 2 * L ^ 2) * ‖x - y‖ ^ 2 := by
  have hres : ‖resolvent A γ (x - γ • Φ x) - resolvent A γ (y - γ • Φ y)‖ ≤
      ‖(x - γ • Φ x) - (y - γ • Φ y)‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      (hA.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one.dist_le_mul
        (x - γ • Φ x) (y - γ • Φ y)
  have hres_sq : ‖fbSplit A Φ γ x - fbSplit A Φ γ y‖ ^ 2 ≤
      ‖(x - γ • Φ x) - (y - γ • Φ y)‖ ^ 2 := by
    rw [fbSplit_apply, fbSplit_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) hres 2
  have hzar := hΦ_str.norm_sub_smul_sub_sq_le hΦ_lip hγ.le 0 x y
  simp only [sub_zero] at hzar
  exact hres_sq.trans hzar

/-- Lipschitz bound for `fbSplit A Φ γ` with constant
$\sqrt{1 - 2\gamma\alpha + \gamma^2 L^2}$ under maximal monotonicity of $A$, $\alpha$-strong
monotonicity and $L$-Lipschitz continuity of $\Phi$, and $\gamma > 0$. -/
theorem lipschitzWith_fbSplit {A : H → Set H} (hA : IsMaximalMonotone A) {Φ : H → H} {α L γ : ℝ}
    (hΦ_str : IsStronglyMonotoneOperator α Φ) (hΦ_lip : ∀ x y : H, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖)
    (hγ : 0 < γ) :
    LipschitzWith (Real.toNNReal (Real.sqrt (1 - 2 * γ * α + γ ^ 2 * L ^ 2)))
      (fbSplit A Φ γ) :=
  lipschitzWith_of_norm_sub_sq_le (norm_fbSplit_sub_sq_le hA hΦ_str hΦ_lip hγ)

/-- Strict contraction inequality $\sqrt{1 - 2\gamma\alpha + \gamma^2 L^2} < 1$ when
$\gamma > 0$ and $\gamma L^2 < 2 \alpha$. -/
theorem fbSplit_contraction_lt_one {α L γ : ℝ} (hγ : 0 < γ) (hγL : γ * L ^ 2 < 2 * α) :
    Real.sqrt (1 - 2 * γ * α + γ ^ 2 * L ^ 2) < 1 := by
  have hr_lt : 1 - 2 * γ * α + γ ^ 2 * L ^ 2 < 1 := by nlinarith
  rcases le_or_gt (1 - 2 * γ * α + γ ^ 2 * L ^ 2) 0 with hr0 | hrpos
  · rw [Real.sqrt_eq_zero_of_nonpos hr0]; exact zero_lt_one
  · calc Real.sqrt (1 - 2 * γ * α + γ ^ 2 * L ^ 2) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt hrpos.le hr_lt
      _ = 1 := Real.sqrt_one

/-- `ContractingWith` bundle for `fbSplit A Φ γ` when $\gamma > 0$ and $\gamma L^2 < 2 \alpha$. -/
theorem contractingWith_fbSplit {A : H → Set H} (hA : IsMaximalMonotone A) {Φ : H → H} {α L γ : ℝ}
    (hΦ_str : IsStronglyMonotoneOperator α Φ) (hΦ_lip : ∀ x y : H, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖)
    (hγ : 0 < γ) (hγL : γ * L ^ 2 < 2 * α) :
    ContractingWith (Real.toNNReal (Real.sqrt (1 - 2 * γ * α + γ ^ 2 * L ^ 2)))
      (fbSplit A Φ γ) :=
  ⟨by
    change ((Real.toNNReal (Real.sqrt (1 - 2 * γ * α + γ ^ 2 * L ^ 2)) : ℝ≥0) : ℝ) < 1
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact fbSplit_contraction_lt_one hγ hγL,
    lipschitzWith_fbSplit hA hΦ_str hΦ_lip hγ⟩

end ForwardBackwardHilbert

end ForwardBackward

/-! ### Backward-Forward Splitting -/

section BackwardForward

section BackwardForwardDef

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Backward-forward splitting operator
$T_{\mathrm{BF}}(x) = J_{\gamma A}(x) - \gamma \Phi(J_{\gamma A}(x))$ associated with
$A : H \to \mathcal{P}(H)$, $\Phi : H \to H$, and step size $\gamma \in \mathbb{R}$. -/
noncomputable def bfSplit (A : H → Set H) (Φ : H → H) (γ : ℝ) (x : H) : H :=
  let u := resolvent A γ x
  u - γ • Φ u

/-- Definitional unfolding of `PaperLib.MonotoneOperator.bfSplit`. -/
theorem bfSplit_def (A : H → Set H) (Φ : H → H) (γ : ℝ) :
    bfSplit A Φ γ = fun x ↦ let u := resolvent A γ x; u - γ • Φ u := by rfl

/-- Pointwise evaluation formula for `PaperLib.MonotoneOperator.bfSplit`. -/
@[simp, grind =]
theorem bfSplit_apply (A : H → Set H) (Φ : H → H) (γ : ℝ) (x : H) :
    bfSplit A Φ γ x = resolvent A γ x - γ • Φ (resolvent A γ x) := by rfl

end BackwardForwardDef

section BackwardForwardHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If $x$ is a fixed point of `bfSplit A Φ γ` for maximally monotone $A$ and $\gamma > 0$, then
$J_{\gamma A}(x) \in \mathrm{zer}(A + \Phi)$. -/
theorem resolvent_mem_zeroSet_of_isFixedPt_bfSplit {A : H → Set H} (hA : IsMaximalMonotone A)
    {Φ : H → H} {γ : ℝ} (hγ : 0 < γ) {x : H} (hx : Function.IsFixedPt (bfSplit A Φ γ) x) :
    resolvent A γ x ∈ zeroSet (opAdd A (ofFun Φ)) := by
  have hx_eq : resolvent A γ x - γ • Φ (resolvent A γ x) = x := by
    simpa only [Function.IsFixedPt, bfSplit_apply] using hx
  have hmemA := hA.sub_resolvent_mem hγ x
  have hsub : x - resolvent A γ x = -(γ • Φ (resolvent A γ x)) := by
    calc x - resolvent A γ x
        = (resolvent A γ x - γ • Φ (resolvent A γ x)) - resolvent A γ x := by rw [hx_eq]
      _ = -(γ • Φ (resolvent A γ x)) := by abel
  rw [hsub, smul_neg, inv_smul_smul₀ hγ.ne'] at hmemA
  exact ⟨-Φ (resolvent A γ x), hmemA, Φ (resolvent A γ x), rfl, neg_add_cancel _⟩

/-- Every zero $u \in \mathrm{zer}(A + \Phi)$ lifts to a fixed point $x$ of `bfSplit A Φ γ`
satisfying $J_{\gamma A}(x) = u$. -/
theorem exists_isFixedPt_bfSplit_of_mem_zeroSet {A : H → Set H} (hA : IsMaximalMonotone A)
    {Φ : H → H} {γ : ℝ} (hγ : 0 < γ) {u : H} (hu : u ∈ zeroSet (opAdd A (ofFun Φ))) :
    ∃ x : H, Function.IsFixedPt (bfSplit A Φ γ) x ∧ resolvent A γ x = u := by
  obtain ⟨a, ha, _, rfl, hsum⟩ := hu
  have ha_eq : a = -Φ u := eq_neg_of_add_eq_zero_left hsum
  refine ⟨u - γ • Φ u, ?_, ?_⟩
  · have hres : u = resolvent A γ (u - γ • Φ u) := by
      rw [hA.eq_resolvent_iff_mem hγ, sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hγ.ne',
        ← ha_eq]
      exact ha
    change bfSplit A Φ γ (u - γ • Φ u) = u - γ • Φ u
    rw [bfSplit_apply, ← hres]
  · symm
    rw [hA.eq_resolvent_iff_mem hγ, sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hγ.ne', ← ha_eq]
    exact ha

/-- Transportation formula for backward-forward splitting:
$J_{\gamma A}(\mathrm{Fix}(T_{\mathrm{BF}})) = \mathrm{zer}(A + \Phi)$. -/
theorem image_resolvent_fixedPoints_bfSplit {A : H → Set H} (hA : IsMaximalMonotone A)
    (Φ : H → H) {γ : ℝ} (hγ : 0 < γ) :
    resolvent A γ '' Function.fixedPoints (bfSplit A Φ γ) = zeroSet (opAdd A (ofFun Φ)) := by
  ext u
  refine ⟨?_, fun hu ↦ exists_isFixedPt_bfSplit_of_mem_zeroSet hA hγ hu⟩
  rintro ⟨x, hx, rfl⟩
  exact resolvent_mem_zeroSet_of_isFixedPt_bfSplit hA hγ hx

/-- Squared-norm Zarantonello contraction estimate for `bfSplit A Φ γ` when $A$ is maximally
monotone, $\Phi$ is $\alpha$-strongly monotone and $L$-Lipschitz, and $\gamma > 0$. -/
theorem norm_bfSplit_sub_sq_le {A : H → Set H} (hA : IsMaximalMonotone A) {Φ : H → H} {α L γ : ℝ}
    (hΦ_str : IsStronglyMonotoneOperator α Φ) (hΦ_lip : ∀ x y : H, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖)
    (hγ : 0 < γ) (x y : H) :
    ‖bfSplit A Φ γ x - bfSplit A Φ γ y‖ ^ 2 ≤
      (1 - 2 * γ * α + γ ^ 2 * L ^ 2) * ‖x - y‖ ^ 2 := by
  by_cases hsub : Subsingleton H
  · simp [Subsingleton.elim x y]
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    have hαL : α ≤ L := hΦ_str.le_of_norm_sub_le hΦ_lip
    have hcoef_nn : 0 ≤ 1 - 2 * γ * α + γ ^ 2 * L ^ 2 := by
      rcases le_or_gt α 0 with hα0 | hαpos
      · have h1 : 0 ≤ -(2 * γ * α) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg zero_le_two hγ.le) hα0)
        nlinarith [sq_nonneg (γ * L)]
      · have hLsq : α ^ 2 ≤ L ^ 2 := by nlinarith
        nlinarith [sq_nonneg γ, sq_nonneg (1 - γ * α), hLsq]
    have hzar := hΦ_str.norm_sub_smul_sub_sq_le hΦ_lip hγ.le 0 (resolvent A γ x) (resolvent A γ y)
    simp only [sub_zero] at hzar
    have hres : ‖resolvent A γ x - resolvent A γ y‖ ≤ ‖x - y‖ := by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
        (hA.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one.dist_le_mul x y
    have hres_sq : ‖resolvent A γ x - resolvent A γ y‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hres 2
    rw [bfSplit_apply, bfSplit_apply]
    exact hzar.trans (mul_le_mul_of_nonneg_left hres_sq hcoef_nn)

/-- Lipschitz bound for `bfSplit A Φ γ` with constant
$\sqrt{1 - 2\gamma\alpha + \gamma^2 L^2}$ under maximal monotonicity of $A$, $\alpha$-strong
monotonicity and $L$-Lipschitz continuity of $\Phi$, and $\gamma > 0$. -/
theorem lipschitzWith_bfSplit {A : H → Set H} (hA : IsMaximalMonotone A) {Φ : H → H} {α L γ : ℝ}
    (hΦ_str : IsStronglyMonotoneOperator α Φ) (hΦ_lip : ∀ x y : H, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖)
    (hγ : 0 < γ) :
    LipschitzWith (Real.toNNReal (Real.sqrt (1 - 2 * γ * α + γ ^ 2 * L ^ 2)))
      (bfSplit A Φ γ) :=
  lipschitzWith_of_norm_sub_sq_le (norm_bfSplit_sub_sq_le hA hΦ_str hΦ_lip hγ)

/-- `ContractingWith` bundle for `bfSplit A Φ γ` when $\gamma > 0$ and $\gamma L^2 < 2 \alpha$. -/
theorem contractingWith_bfSplit {A : H → Set H} (hA : IsMaximalMonotone A) {Φ : H → H} {α L γ : ℝ}
    (hΦ_str : IsStronglyMonotoneOperator α Φ) (hΦ_lip : ∀ x y : H, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖)
    (hγ : 0 < γ) (hγL : γ * L ^ 2 < 2 * α) :
    ContractingWith (Real.toNNReal (Real.sqrt (1 - 2 * γ * α + γ ^ 2 * L ^ 2)))
      (bfSplit A Φ γ) :=
  ⟨by
    change ((Real.toNNReal (Real.sqrt (1 - 2 * γ * α + γ ^ 2 * L ^ 2)) : ℝ≥0) : ℝ) < 1
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact fbSplit_contraction_lt_one hγ hγL,
    lipschitzWith_bfSplit hA hΦ_str hΦ_lip hγ⟩

end BackwardForwardHilbert

end BackwardForward

/-! ### Douglas–Rachford Splitting and Moursi–Vandenberghe Contraction -/

section DouglasRachford

section DouglasRachfordDef

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Douglas–Rachford splitting operator
$T_{\mathrm{DR}}(x) = \frac{1}{2}\bigl(x + R_{\Phi}(R_A(x))\bigr)$, where
$R_B = 2 J_B - \mathrm{Id}$ is the reflected unit-step resolvent. -/
noncomputable def drSplit (A : H → Set H) (Φ : H → H) (x : H) : H :=
  (1 / 2 : ℝ) • (x + reflectedOp (resolvent (ofFun Φ) 1) (reflectedOp (resolvent A 1) x))

/-- Definitional unfolding of `PaperLib.MonotoneOperator.drSplit`. -/
theorem drSplit_def (A : H → Set H) (Φ : H → H) :
    drSplit A Φ = fun x ↦
      (1 / 2 : ℝ) • (x + reflectedOp (resolvent (ofFun Φ) 1) (reflectedOp (resolvent A 1) x)) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.MonotoneOperator.drSplit`. -/
@[simp, grind =]
theorem drSplit_apply (A : H → Set H) (Φ : H → H) (x : H) :
    drSplit A Φ x =
      (1 / 2 : ℝ) • (x + reflectedOp (resolvent (ofFun Φ) 1) (reflectedOp (resolvent A 1) x)) := by
  rfl

end DouglasRachfordDef

section DouglasRachfordHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If $x$ is a fixed point of `drSplit A Φ` for maximally monotone $A$ and `ofFun Φ`, then
$J_A(x) \in \mathrm{zer}(A + \Phi)$. -/
theorem resolvent_mem_zeroSet_of_isFixedPt_drSplit {A : H → Set H} (hA : IsMaximalMonotone A)
    {Φ : H → H} (hΦ : IsMaximalMonotone (ofFun Φ)) {x : H}
    (hx : Function.IsFixedPt (drSplit A Φ) x) :
    resolvent A 1 x ∈ zeroSet (opAdd A (ofFun Φ)) := by
  let u : H := resolvent A 1 x
  let y : H := reflectedOp (resolvent A 1) x
  let v : H := resolvent (ofFun Φ) 1 y
  have h2 : (2 : ℝ) • drSplit A Φ x = (2 : ℝ) • x := congrArg ((2 : ℝ) • ·) hx
  rw [drSplit_apply, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h2
  have hR : reflectedOp (resolvent (ofFun Φ) 1) y = x := by
    change x + reflectedOp (resolvent (ofFun Φ) 1) y = (2 : ℝ) • x at h2
    rw [two_smul] at h2
    exact add_left_cancel h2
  have hv_eq : v = u := by
    apply smul_right_injective H (by norm_num : (2 : ℝ) ≠ 0)
    have hv2 : (2 : ℝ) • v - y = x := by simpa [v, reflectedOp_apply] using hR
    have hy : y = (2 : ℝ) • u - x := by simp [y, u, reflectedOp_apply]
    calc (2 : ℝ) • v = x + y := eq_add_of_sub_eq hv2
      _ = x + ((2 : ℝ) • u - x) := by rw [hy]
      _ = (2 : ℝ) • u := by abel
  have hmemA : x - u ∈ A u := by simpa using hA.sub_resolvent_mem zero_lt_one x
  have hmemΦ : y - u ∈ ofFun Φ u := by
    have h := hΦ.sub_resolvent_mem zero_lt_one y
    simpa [v, hv_eq] using h
  rw [mem_ofFun_iff] at hmemΦ
  have hy_sub : y - u = -(x - u) := by
    simp only [y, u, reflectedOp_apply, two_smul]
    abel
  rw [hy_sub] at hmemΦ
  exact ⟨x - u, hmemA, Φ u, rfl, by rw [← hmemΦ]; abel⟩

/-- Every zero $u \in \mathrm{zer}(A + \Phi)$ lifts to a fixed point $x$ of `drSplit A Φ`
satisfying $J_A(x) = u$. -/
theorem exists_isFixedPt_drSplit_of_mem_zeroSet {A : H → Set H} (hA : IsMaximalMonotone A)
    {Φ : H → H} (hΦ : IsMaximalMonotone (ofFun Φ)) {u : H}
    (hu : u ∈ zeroSet (opAdd A (ofFun Φ))) :
    ∃ x : H, Function.IsFixedPt (drSplit A Φ) x ∧ resolvent A 1 x = u := by
  obtain ⟨a, ha, _, rfl, hsum⟩ := hu
  have ha_eq : a = -Φ u := eq_neg_of_add_eq_zero_left hsum
  let x : H := u - Φ u
  have hresA : u = resolvent A 1 x := by
    rw [hA.eq_resolvent_iff_mem zero_lt_one]
    simpa [x, ← ha_eq] using ha
  have hRA : reflectedOp (resolvent A 1) x = u + Φ u := by
    rw [reflectedOp_apply, ← hresA, two_smul]
    simp only [x]
    abel
  have hresΦ : u = resolvent (ofFun Φ) 1 (u + Φ u) := by
    rw [hΦ.eq_resolvent_iff_mem zero_lt_one, mem_ofFun_iff]
    simp
  have hRΦ : reflectedOp (resolvent (ofFun Φ) 1) (reflectedOp (resolvent A 1) x) = x := by
    rw [hRA, reflectedOp_apply, ← hresΦ, two_smul]
    simp only [x]
    abel
  refine ⟨x, ?_, hresA.symm⟩
  change drSplit A Φ x = x
  rw [drSplit_apply, hRΦ, ← two_smul ℝ x, smul_smul]
  norm_num

/-- Transportation formula for Douglas–Rachford splitting:
$J_A(\mathrm{Fix}(T_{\mathrm{DR}})) = \mathrm{zer}(A + \Phi)$. -/
theorem image_resolvent_fixedPoints_drSplit {A : H → Set H} (hA : IsMaximalMonotone A)
    {Φ : H → H} (hΦ : IsMaximalMonotone (ofFun Φ)) :
    resolvent A 1 '' Function.fixedPoints (drSplit A Φ) = zeroSet (opAdd A (ofFun Φ)) := by
  ext u
  refine ⟨?_, fun hu ↦ exists_isFixedPt_drSplit_of_mem_zeroSet hA hΦ hu⟩
  rintro ⟨x, hx, rfl⟩
  exact resolvent_mem_zeroSet_of_isFixedPt_drSplit hA hΦ hx

/-- **Moursi–Vandenberghe reflected resolvent bound**: if $\Phi : H \to H$ is $\alpha$-strongly
monotone ($\alpha > 0$) and $L$-Lipschitz, then the reflected resolvent
$R_\Phi = 2 J_\Phi - \mathrm{Id}$ is $\sqrt{\frac{1 - 2\alpha + L^2}{1 + 2\alpha + L^2}}$-Lipschitz.
-/
theorem reflectedOp_resolvent_ofFun_lipschitzWith {Φ : H → H} {α L : ℝ} (hα : 0 < α)
    (hΦ_str : IsStronglyMonotoneOperator α Φ) (hΦ_lip : ∀ x y : H, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖) :
    LipschitzWith (Real.toNNReal (Real.sqrt ((1 - 2 * α + L ^ 2) / (1 + 2 * α + L ^ 2))))
      (reflectedOp (resolvent (ofFun Φ) 1)) := by
  have hΦ := isMaximalMonotone_ofFun_of_strong_lip hα hΦ_str hΦ_lip
  refine lipschitzWith_of_norm_sub_sq_le fun x y ↦ ?_
  set u : H := resolvent (ofFun Φ) 1 x
  set v : H := resolvent (ofFun Φ) 1 y
  set d : H := u - v
  set p : H := Φ u - Φ v
  have hx_eq : x = u + Φ u := by
    have hm := hΦ.sub_resolvent_mem zero_lt_one x
    rw [inv_one, one_smul, mem_ofFun_iff] at hm
    exact eq_add_of_sub_eq' hm
  have hy_eq : y = v + Φ v := by
    have hm := hΦ.sub_resolvent_mem zero_lt_one y
    rw [inv_one, one_smul, mem_ofFun_iff] at hm
    exact eq_add_of_sub_eq' hm
  have hxy : x - y = d + p := by
    calc x - y = (u + Φ u) - (v + Φ v) := by rw [hx_eq, hy_eq]
      _ = d + p := by dsimp only [d, p]; abel
  have hRxy : reflectedOp (resolvent (ofFun Φ) 1) x - reflectedOp (resolvent (ofFun Φ) 1) y =
      d - p := by
    simp only [reflectedOp_apply, two_smul]
    calc (u + u - x) - (v + v - y) = (u + u - (u + Φ u)) - (v + v - (v + Φ v)) := by
          rw [← hx_eq, ← hy_eq]
      _ = d - p := by dsimp only [d, p]; abel
  have hdp_add : ‖d + p‖ ^ 2 = ‖d‖ ^ 2 + 2 * ⟪d, p⟫_ℝ + ‖p‖ ^ 2 := norm_add_sq_real d p
  have hdp_sub : ‖d - p‖ ^ 2 = ‖d‖ ^ 2 - 2 * ⟪d, p⟫_ℝ + ‖p‖ ^ 2 := norm_sub_sq_real d p
  have hid : (1 - 2 * α + L ^ 2) * ‖d + p‖ ^ 2 - (1 + 2 * α + L ^ 2) * ‖d - p‖ ^ 2 =
      4 * (1 + L ^ 2) * (⟪d, p⟫_ℝ - α * ‖d‖ ^ 2) + 4 * α * (L ^ 2 * ‖d‖ ^ 2 - ‖p‖ ^ 2) := by
    rw [hdp_add, hdp_sub]; ring
  have hmono_gap : 0 ≤ ⟪d, p⟫_ℝ - α * ‖d‖ ^ 2 := by
    have h := hΦ_str u v
    rw [real_inner_comm] at h
    exact sub_nonneg.mpr h
  have hlip_gap : 0 ≤ L ^ 2 * ‖d‖ ^ 2 - ‖p‖ ^ 2 := by
    have hp := hΦ_lip u v
    have hp0 := norm_nonneg p
    change ‖p‖ ≤ L * ‖d‖ at hp
    nlinarith
  have hnn : 0 ≤ 4 * (1 + L ^ 2) * (⟪d, p⟫_ℝ - α * ‖d‖ ^ 2) +
      4 * α * (L ^ 2 * ‖d‖ ^ 2 - ‖p‖ ^ 2) :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hmono_gap)
      (mul_nonneg (mul_nonneg (by norm_num) hα.le) hlip_gap)
  have hden_pos : 0 < 1 + 2 * α + L ^ 2 := by positivity
  rw [hRxy, hxy, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  linarith

/-- Strict contraction inequality $\sqrt{\frac{1 - 2\alpha + L^2}{1 + 2\alpha + L^2}} < 1$ for
$\alpha > 0$. -/
theorem reflectedOp_resolvent_ofFun_factor_lt_one {α L : ℝ} (hα : 0 < α) :
    Real.sqrt ((1 - 2 * α + L ^ 2) / (1 + 2 * α + L ^ 2)) < 1 := by
  have hden_pos : 0 < 1 + 2 * α + L ^ 2 := by positivity
  have hr_lt : (1 - 2 * α + L ^ 2) / (1 + 2 * α + L ^ 2) < 1 := by
    rw [div_lt_one hden_pos]; linarith
  rcases le_or_gt ((1 - 2 * α + L ^ 2) / (1 + 2 * α + L ^ 2)) 0 with hr0 | hrpos
  · rw [Real.sqrt_eq_zero_of_nonpos hr0]; exact zero_lt_one
  · calc Real.sqrt ((1 - 2 * α + L ^ 2) / (1 + 2 * α + L ^ 2)) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt hrpos.le hr_lt
      _ = 1 := Real.sqrt_one

/-- **Moursi–Vandenberghe contraction bound for Douglas–Rachford splitting**: if $A$ is maximally
monotone and $\Phi$ is $\alpha$-strongly monotone ($\alpha > 0$) and $L$-Lipschitz, then
`drSplit A Φ` is Lipschitz with constant
$\frac{1}{2} + \frac{1}{2}\sqrt{\frac{1 - 2\alpha + L^2}{1 + 2\alpha + L^2}}$. -/
theorem lipschitzWith_drSplit {A : H → Set H} (hA : IsMaximalMonotone A) {Φ : H → H} {α L : ℝ}
    (hα : 0 < α) (hΦ_str : IsStronglyMonotoneOperator α Φ)
    (hΦ_lip : ∀ x y : H, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖) :
    LipschitzWith
      (Real.toNNReal (1 / 2 + 1 / 2 * Real.sqrt ((1 - 2 * α + L ^ 2) / (1 + 2 * α + L ^ 2))))
      (drSplit A Φ) := by
  have hRA : LipschitzWith 1 (reflectedOp (resolvent A 1)) :=
    isFirmlyNonexpansive_iff_lipschitzWith_one_reflectedOp.mp
      (hA.isFirmlyNonexpansive_resolvent zero_lt_one)
  have hRΦ := reflectedOp_resolvent_ofFun_lipschitzWith hα hΦ_str hΦ_lip
  have hcomp : LipschitzWith
      (Real.toNNReal (Real.sqrt ((1 - 2 * α + L ^ 2) / (1 + 2 * α + L ^ 2))))
      (reflectedOp (resolvent (ofFun Φ) 1) ∘ reflectedOp (resolvent A 1)) := by
    simpa only [mul_one] using hRΦ.comp hRA
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, drSplit_apply,
    drSplit_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hcomp_le :
      ‖reflectedOp (resolvent (ofFun Φ) 1) (reflectedOp (resolvent A 1) x) -
        reflectedOp (resolvent (ofFun Φ) 1) (reflectedOp (resolvent A 1) y)‖ ≤
      Real.sqrt ((1 - 2 * α + L ^ 2) / (1 + 2 * α + L ^ 2)) * ‖x - y‖ := by
    simpa only [Function.comp_apply, Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm] using
      hcomp.dist_le_mul x y
  have hsplit : (x + reflectedOp (resolvent (ofFun Φ) 1) (reflectedOp (resolvent A 1) x)) -
      (y + reflectedOp (resolvent (ofFun Φ) 1) (reflectedOp (resolvent A 1) y)) =
      (x - y) + (reflectedOp (resolvent (ofFun Φ) 1) (reflectedOp (resolvent A 1) x) -
        reflectedOp (resolvent (ofFun Φ) 1) (reflectedOp (resolvent A 1) y)) := by abel
  rw [hsplit]
  calc (1 / 2 : ℝ) * ‖(x - y) +
          (reflectedOp (resolvent (ofFun Φ) 1) (reflectedOp (resolvent A 1) x) -
            reflectedOp (resolvent (ofFun Φ) 1) (reflectedOp (resolvent A 1) y))‖
      ≤ (1 / 2 : ℝ) * (‖x - y‖ +
          ‖reflectedOp (resolvent (ofFun Φ) 1) (reflectedOp (resolvent A 1) x) -
            reflectedOp (resolvent (ofFun Φ) 1) (reflectedOp (resolvent A 1) y)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (‖x - y‖ +
          Real.sqrt ((1 - 2 * α + L ^ 2) / (1 + 2 * α + L ^ 2)) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hcomp_le _) (by norm_num)
    _ = (1 / 2 + 1 / 2 * Real.sqrt ((1 - 2 * α + L ^ 2) / (1 + 2 * α + L ^ 2))) * ‖x - y‖ := by
        ring

/-- Strict contraction inequality
$\frac{1}{2} + \frac{1}{2}\sqrt{\frac{1 - 2\alpha + L^2}{1 + 2\alpha + L^2}} < 1$ for
$\alpha > 0$. -/
theorem drSplit_contraction_lt_one {α L : ℝ} (hα : 0 < α) :
    1 / 2 + 1 / 2 * Real.sqrt ((1 - 2 * α + L ^ 2) / (1 + 2 * α + L ^ 2)) < 1 := by
  linarith [reflectedOp_resolvent_ofFun_factor_lt_one (L := L) hα]

/-- `ContractingWith` bundle for Douglas–Rachford splitting `drSplit A Φ`. -/
theorem contractingWith_drSplit {A : H → Set H} (hA : IsMaximalMonotone A) {Φ : H → H} {α L : ℝ}
    (hα : 0 < α) (hΦ_str : IsStronglyMonotoneOperator α Φ)
    (hΦ_lip : ∀ x y : H, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖) :
    ContractingWith
      (Real.toNNReal (1 / 2 + 1 / 2 * Real.sqrt ((1 - 2 * α + L ^ 2) / (1 + 2 * α + L ^ 2))))
      (drSplit A Φ) :=
  ⟨by
    change ((Real.toNNReal
      (1 / 2 + 1 / 2 * Real.sqrt ((1 - 2 * α + L ^ 2) / (1 + 2 * α + L ^ 2))) : ℝ≥0) : ℝ) < 1
    rw [Real.coe_toNNReal _ (by positivity)]
    exact drSplit_contraction_lt_one hα,
    lipschitzWith_drSplit hA hα hΦ_str hΦ_lip⟩

end DouglasRachfordHilbert

end DouglasRachford

/-! ### Davis–Yin Three-Operator Splitting -/

section DavisYin

section DavisYinDef

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Davis–Yin three-operator splitting operator
$T_\gamma(x) = x - J_{\gamma B}(x) + J_{\gamma A}\bigl(2 J_{\gamma B}(x) - x -
\gamma \Psi(J_{\gamma B}(x))\bigr)$. -/
noncomputable def davisYinSplit (A B : H → Set H) (Ψ : H → H) (γ : ℝ) (x : H) : H :=
  x - resolvent B γ x + resolvent A γ ((2 : ℝ) • resolvent B γ x - x - γ • Ψ (resolvent B γ x))

/-- Definitional unfolding of `PaperLib.MonotoneOperator.davisYinSplit`. -/
theorem davisYinSplit_def (A B : H → Set H) (Ψ : H → H) (γ : ℝ) :
    davisYinSplit A B Ψ γ =
      fun x ↦ x - resolvent B γ x +
        resolvent A γ ((2 : ℝ) • resolvent B γ x - x - γ • Ψ (resolvent B γ x)) := by rfl

/-- Pointwise evaluation formula for `PaperLib.MonotoneOperator.davisYinSplit`. -/
@[simp, grind =]
theorem davisYinSplit_apply (A B : H → Set H) (Ψ : H → H) (γ : ℝ) (x : H) :
    davisYinSplit A B Ψ γ x =
      x - resolvent B γ x +
        resolvent A γ ((2 : ℝ) • resolvent B γ x - x - γ • Ψ (resolvent B γ x)) := by rfl

end DavisYinDef

section DavisYinHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If $x$ is a fixed point of `davisYinSplit A B Ψ γ` for maximally monotone $A, B$ and
$\gamma > 0$, then $J_{\gamma B}(x) \in \mathrm{zer}(A + B + \Psi)$. -/
theorem resolvent_right_mem_zeroSet_of_isFixedPt_davisYinSplit {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {Ψ : H → H} {γ : ℝ} (hγ : 0 < γ)
    {x : H} (hx : Function.IsFixedPt (davisYinSplit A B Ψ γ) x) :
    resolvent B γ x ∈ zeroSet (opAdd (opAdd A B) (ofFun Ψ)) := by
  let u : H := resolvent B γ x
  let z : H := resolvent A γ ((2 : ℝ) • u - x - γ • Ψ u)
  have hx_eq : x - u + z = x := by simpa only [Function.IsFixedPt, davisYinSplit_apply] using hx
  have hzu : z = u := by
    calc z = (x - u + z) - (x - u) := by abel
      _ = x - (x - u) := by rw [hx_eq]
      _ = u := by abel
  have hb : γ⁻¹ • (x - u) ∈ B u := hB.sub_resolvent_mem hγ x
  have ha : γ⁻¹ • (((2 : ℝ) • u - x - γ • Ψ u) - u) ∈ A u := by
    simpa [z, hzu] using hA.sub_resolvent_mem hγ ((2 : ℝ) • u - x - γ • Ψ u)
  have ha_eq : γ⁻¹ • (((2 : ℝ) • u - x - γ • Ψ u) - u) = -(γ⁻¹ • (x - u)) - Ψ u := by
    have hdiff : ((2 : ℝ) • u - x - γ • Ψ u) - u = -(x - u) - γ • Ψ u := by
      rw [two_smul]; abel
    rw [hdiff, smul_sub, smul_neg, inv_smul_smul₀ hγ.ne']
  rw [ha_eq] at ha
  refine ⟨-(γ⁻¹ • (x - u)) - Ψ u + γ⁻¹ • (x - u),
    ⟨-(γ⁻¹ • (x - u)) - Ψ u, ha, γ⁻¹ • (x - u), hb, rfl⟩, Ψ u, rfl, ?_⟩
  abel

/-- Every zero $u \in \mathrm{zer}(A + B + \Psi)$ lifts to a fixed point $x$ of
`davisYinSplit A B Ψ γ` satisfying $J_{\gamma B}(x) = u$. -/
theorem exists_isFixedPt_davisYinSplit_of_mem_zeroSet {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (Ψ : H → H) {γ : ℝ} (hγ : 0 < γ)
    {u : H} (hu : u ∈ zeroSet (opAdd (opAdd A B) (ofFun Ψ))) :
    ∃ x : H, Function.IsFixedPt (davisYinSplit A B Ψ γ) x ∧ resolvent B γ x = u := by
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, _, rfl, hsum⟩ := hu
  let x : H := u + γ • b
  have hresB : u = resolvent B γ x := by
    rw [hB.eq_resolvent_iff_mem hγ]
    simpa [x, add_sub_cancel_left, inv_smul_smul₀ hγ.ne'] using hb
  have ha_eq : a = -b - Ψ u := by
    calc a = (a + b + Ψ u) - b - Ψ u := by abel
      _ = 0 - b - Ψ u := by rw [hsum]
      _ = -b - Ψ u := by abel
  have hresA : u = resolvent A γ ((2 : ℝ) • u - x - γ • Ψ u) := by
    rw [hA.eq_resolvent_iff_mem hγ]
    have harg : ((2 : ℝ) • u - x - γ • Ψ u) - u = γ • (-b - Ψ u) := by
      simp only [x, two_smul, smul_sub, smul_neg]
      abel
    rw [harg, inv_smul_smul₀ hγ.ne', ← ha_eq]
    exact ha
  refine ⟨x, ?_, hresB.symm⟩
  change davisYinSplit A B Ψ γ x = x
  rw [davisYinSplit_apply, ← hresB, ← hresA]
  abel

/-- Transportation formula for Davis–Yin three-operator splitting:
$J_{\gamma B}(\mathrm{Fix}(T_\gamma)) = \mathrm{zer}(A + B + \Psi)$. -/
theorem image_resolvent_right_fixedPoints_davisYinSplit {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (Ψ : H → H) {γ : ℝ} (hγ : 0 < γ) :
    resolvent B γ '' Function.fixedPoints (davisYinSplit A B Ψ γ) =
      zeroSet (opAdd (opAdd A B) (ofFun Ψ)) := by
  ext u
  refine ⟨?_, fun hu ↦ exists_isFixedPt_davisYinSplit_of_mem_zeroSet hA hB Ψ hγ hu⟩
  rintro ⟨x, hx, rfl⟩
  exact resolvent_right_mem_zeroSet_of_isFixedPt_davisYinSplit hA hB hγ hx

private lemma davisYinSplit_norm_sq_add_le {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (Ψ : H → H) {γ : ℝ} (hγ : 0 < γ) (x y : H) :
    ‖davisYinSplit A B Ψ γ x - davisYinSplit A B Ψ γ y‖ ^ 2 +
        (2 * γ * ⟪Ψ (resolvent B γ x) - Ψ (resolvent B γ y),
          resolvent B γ x - resolvent B γ y⟫_ℝ -
          γ ^ 2 * ‖Ψ (resolvent B γ x) - Ψ (resolvent B γ y)‖ ^ 2) ≤
      ‖x - y‖ ^ 2 := by
  let u₁ : H := resolvent B γ x
  let u₂ : H := resolvent B γ y
  let w₁ : H := (2 : ℝ) • u₁ - x - γ • Ψ u₁
  let w₂ : H := (2 : ℝ) • u₂ - y - γ • Ψ u₂
  let z₁ : H := resolvent A γ w₁
  let z₂ : H := resolvent A γ w₂
  let dx : H := x - y
  let du : H := u₁ - u₂
  let dz : H := z₁ - z₂
  let dΨ : H := Ψ u₁ - Ψ u₂
  have hB_firm : 0 ≤ ⟪dx - du, du⟫_ℝ := by
    have hf := (isCocoercive_iff.mp
      (isFirmlyNonexpansive_iff_isCocoercive_one.mp (hB.isFirmlyNonexpansive_resolvent hγ))) x y
    rw [one_mul, real_inner_comm] at hf
    change ‖du‖ ^ 2 ≤ ⟪dx, du⟫_ℝ at hf
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  have hA_firm : 0 ≤ ⟪(2 : ℝ) • du - dx - γ • dΨ - dz, dz⟫_ℝ := by
    have hf := (isCocoercive_iff.mp
      (isFirmlyNonexpansive_iff_isCocoercive_one.mp (hA.isFirmlyNonexpansive_resolvent hγ))) w₁ w₂
    rw [one_mul, real_inner_comm] at hf
    have hw : w₁ - w₂ = (2 : ℝ) • du - dx - γ • dΨ := by
      simp only [w₁, w₂, du, dx, dΨ, smul_sub]
      abel
    rw [hw] at hf
    change ‖dz‖ ^ 2 ≤ ⟪(2 : ℝ) • du - dx - γ • dΨ, dz⟫_ℝ at hf
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  have hdT : davisYinSplit A B Ψ γ x - davisYinSplit A B Ψ γ y = dx - du + dz := by
    simp only [davisYinSplit_apply]
    change (x - u₁ + z₁) - (y - u₂ + z₂) = (x - y) - (u₁ - u₂) + (z₁ - z₂)
    abel
  have hid :
      ‖dx‖ ^ 2 - ‖dx - du + dz‖ ^ 2 =
        2 * ⟪dx - du, du⟫_ℝ + 2 * ⟪(2 : ℝ) • du - dx - γ • dΨ - dz, dz⟫_ℝ +
          ‖du - dz - γ • dΨ‖ ^ 2 + (2 * γ * ⟪dΨ, du⟫_ℝ - γ ^ 2 * ‖dΨ‖ ^ 2) := by
    have h1 : ‖dx - du + dz‖ ^ 2 =
        ‖dx‖ ^ 2 - 2 * ⟪dx, du⟫_ℝ + 2 * ⟪dx, dz⟫_ℝ + ‖du‖ ^ 2 - 2 * ⟪du, dz⟫_ℝ + ‖dz‖ ^ 2 := by
      rw [show dx - du + dz = dx - (du - dz) by abel, norm_sub_sq_real dx (du - dz),
        inner_sub_right, norm_sub_sq_real du dz]
      ring
    have h2 : ⟪dx - du, du⟫_ℝ = ⟪dx, du⟫_ℝ - ‖du‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have h3 : ⟪(2 : ℝ) • du - dx - γ • dΨ - dz, dz⟫_ℝ =
        2 * ⟪du, dz⟫_ℝ - ⟪dx, dz⟫_ℝ - γ * ⟪dΨ, dz⟫_ℝ - ‖dz‖ ^ 2 := by
      rw [inner_sub_left, inner_sub_left, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h4 : ‖du - dz - γ • dΨ‖ ^ 2 =
        ‖du‖ ^ 2 - 2 * ⟪du, dz⟫_ℝ + ‖dz‖ ^ 2 - 2 * γ * ⟪du, dΨ⟫_ℝ +
          2 * γ * ⟪dz, dΨ⟫_ℝ + γ ^ 2 * ‖dΨ‖ ^ 2 := by
      rw [norm_sub_sq_real (du - dz) (γ • dΨ), norm_sub_sq_real du dz, real_inner_smul_right,
        inner_sub_left du dz dΨ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [h1, h2, h3, h4, real_inner_comm du dΨ, real_inner_comm dz dΨ]
    ring
  rw [hdT]
  have hsq_nn : 0 ≤ ‖du - dz - γ • dΨ‖ ^ 2 := sq_nonneg _
  linarith

/-- Residual-descent squared-norm inequality for `davisYinSplit A B Ψ γ` when $\Psi$ is
$\nu$-cocoercive and $\gamma > 0$. -/
theorem norm_davisYinSplit_sub_sq_add_le_of_isCocoercive {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {Ψ : H → H} {ν γ : ℝ}
    (hΨ : IsCocoercive ν Ψ) (hγ : 0 < γ) (x y : H) :
    ‖davisYinSplit A B Ψ γ x - davisYinSplit A B Ψ γ y‖ ^ 2 +
        γ * (2 * ν - γ) * ‖Ψ (resolvent B γ x) - Ψ (resolvent B γ y)‖ ^ 2 ≤
      ‖x - y‖ ^ 2 := by
  have hid := davisYinSplit_norm_sq_add_le hA hB Ψ hγ x y
  have hcoc := hΨ (resolvent B γ x) (resolvent B γ y)
  have hmul : 2 * γ * (ν * ‖Ψ (resolvent B γ x) - Ψ (resolvent B γ y)‖ ^ 2) ≤
      2 * γ * ⟪Ψ (resolvent B γ x) - Ψ (resolvent B γ y),
        resolvent B γ x - resolvent B γ y⟫_ℝ :=
    mul_le_mul_of_nonneg_left hcoc (by linarith)
  linarith

/-- Nonexpansiveness squared-norm bound for `davisYinSplit A B Ψ γ` when $\Psi$ is
$\nu$-cocoercive and $0 < \gamma \le 2\nu$. -/
theorem norm_davisYinSplit_sub_sq_le_of_isCocoercive {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {Ψ : H → H} {ν γ : ℝ}
    (hΨ : IsCocoercive ν Ψ) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 2 * ν) (x y : H) :
    ‖davisYinSplit A B Ψ γ x - davisYinSplit A B Ψ γ y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have hdesc := norm_davisYinSplit_sub_sq_add_le_of_isCocoercive hA hB hΨ hγ_pos x y
  have hterm_nn :
      0 ≤ γ * (2 * ν - γ) * ‖Ψ (resolvent B γ x) - Ψ (resolvent B γ y)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hγ_pos.le (sub_nonneg.mpr hγ_le)) (sq_nonneg _)
  linarith

/-- If $A, B$ are maximally monotone, $\Psi$ is $\nu$-cocoercive, and $0 < \gamma \le 2\nu$,
then `davisYinSplit A B Ψ γ` is $1$-Lipschitz. -/
theorem lipschitzWith_one_davisYinSplit {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {Ψ : H → H} {ν γ : ℝ} (hΨ : IsCocoercive ν Ψ)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 2 * ν) :
    LipschitzWith 1 (davisYinSplit A B Ψ γ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hsq := norm_davisYinSplit_sub_sq_le_of_isCocoercive hA hB hΨ hγ_pos hγ_le x y
  nlinarith [norm_nonneg (davisYinSplit A B Ψ γ x - davisYinSplit A B Ψ γ y), norm_nonneg (x - y)]

/-- Contraction squared-norm estimate for `davisYinSplit A (ofFun B₀) Ψ γ` when $B_0$ is monotone
and $L_B$-Lipschitz ($L_B \ge 0$), $\Psi$ is $\alpha$-strongly monotone ($\alpha > 0$) and
$L_\Psi$-Lipschitz ($L_\Psi \ge \alpha$), $\eta \in (0, 1)$, and
$0 < \gamma \le 2\eta\alpha / L_\Psi^2$. -/
theorem norm_davisYinSplit_sub_sq_le_of_lipschitz {A : H → Set H} (hA : IsMaximalMonotone A)
    {B₀ Ψ : H → H} {L_B α L_Ψ η γ : ℝ} (hB₀_mono : IsMonotoneOperator B₀)
    (hB₀_lip : ∀ x y : H, ‖B₀ x - B₀ y‖ ≤ L_B * ‖x - y‖) (hLB : 0 ≤ L_B)
    (hΨ_str : IsStronglyMonotoneOperator α Ψ)
    (hΨ_lip : ∀ x y : H, ‖Ψ x - Ψ y‖ ≤ L_Ψ * ‖x - y‖) (hα : 0 < α) (hαL : α ≤ L_Ψ)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 2 * η * (α / L_Ψ ^ 2))
    (x y : H) :
    ‖davisYinSplit A (ofFun B₀) Ψ γ x - davisYinSplit A (ofFun B₀) Ψ γ y‖ ^ 2 ≤
      (1 - 2 * γ * α * (1 - η) / (1 + γ * L_B) ^ 2) * ‖x - y‖ ^ 2 := by
  have hB : IsMaximalMonotone (ofFun B₀) :=
    isMaximalMonotone_ofFun_of_continuous hB₀_mono (continuous_of_norm_sub_le hB₀_lip)
  let u₁ : H := resolvent (ofFun B₀) γ x
  let u₂ : H := resolvent (ofFun B₀) γ y
  have hid := davisYinSplit_norm_sq_add_le hA hB Ψ hγ_pos x y
  change ‖davisYinSplit A (ofFun B₀) Ψ γ x - davisYinSplit A (ofFun B₀) Ψ γ y‖ ^ 2 +
      (2 * γ * ⟪Ψ u₁ - Ψ u₂, u₁ - u₂⟫_ℝ - γ ^ 2 * ‖Ψ u₁ - Ψ u₂‖ ^ 2) ≤ ‖x - y‖ ^ 2 at hid
  have hLΨ_pos : 0 < L_Ψ := hα.trans_le hαL
  have hstr : α * ‖u₁ - u₂‖ ^ 2 ≤ ⟪Ψ u₁ - Ψ u₂, u₁ - u₂⟫_ℝ := hΨ_str u₁ u₂
  have hcoc : (α / L_Ψ ^ 2) * ‖Ψ u₁ - Ψ u₂‖ ^ 2 ≤ ⟪Ψ u₁ - Ψ u₂, u₁ - u₂⟫_ℝ := by
    have hnorm := hΨ_lip u₁ u₂
    have hsq : ‖Ψ u₁ - Ψ u₂‖ ^ 2 ≤ L_Ψ ^ 2 * ‖u₁ - u₂‖ ^ 2 := by
      have h0 := norm_nonneg (Ψ u₁ - Ψ u₂)
      nlinarith
    have hdiv : ‖Ψ u₁ - Ψ u₂‖ ^ 2 / L_Ψ ^ 2 ≤ ‖u₁ - u₂‖ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hLΨ_pos)).mpr (by linarith)
    calc (α / L_Ψ ^ 2) * ‖Ψ u₁ - Ψ u₂‖ ^ 2
        = α * (‖Ψ u₁ - Ψ u₂‖ ^ 2 / L_Ψ ^ 2) := by ring
      _ ≤ α * ‖u₁ - u₂‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv hα.le
      _ ≤ ⟪Ψ u₁ - Ψ u₂, u₁ - u₂⟫_ℝ := hstr
  have hsplit : 2 * γ * ⟪Ψ u₁ - Ψ u₂, u₁ - u₂⟫_ℝ - γ ^ 2 * ‖Ψ u₁ - Ψ u₂‖ ^ 2 ≥
      2 * γ * α * (1 - η) * ‖u₁ - u₂‖ ^ 2 := by
    have h1 : 2 * γ * (1 - η) * (α * ‖u₁ - u₂‖ ^ 2) ≤
        2 * γ * (1 - η) * ⟪Ψ u₁ - Ψ u₂, u₁ - u₂⟫_ℝ :=
      mul_le_mul_of_nonneg_left hstr (mul_nonneg (mul_nonneg zero_le_two hγ_pos.le)
        (sub_nonneg.mpr hη.2.le))
    have h2 : 2 * γ * η * ((α / L_Ψ ^ 2) * ‖Ψ u₁ - Ψ u₂‖ ^ 2) ≤
        2 * γ * η * ⟪Ψ u₁ - Ψ u₂, u₁ - u₂⟫_ℝ :=
      mul_le_mul_of_nonneg_left hcoc (mul_nonneg (mul_nonneg zero_le_two hγ_pos.le) hη.1.le)
    have h3 : 0 ≤ γ * (2 * η * (α / L_Ψ ^ 2) - γ) * ‖Ψ u₁ - Ψ u₂‖ ^ 2 :=
      mul_nonneg (mul_nonneg hγ_pos.le (sub_nonneg.mpr hγ_le)) (sq_nonneg _)
    linarith
  have hx_eq : x = u₁ + γ • B₀ u₁ := by
    have hm := hB.sub_resolvent_mem hγ_pos x
    rw [mem_ofFun_iff] at hm
    have heq := congrArg (γ • ·) hm
    rw [smul_inv_smul₀ hγ_pos.ne'] at heq
    exact eq_add_of_sub_eq' heq
  have hy_eq : y = u₂ + γ • B₀ u₂ := by
    have hm := hB.sub_resolvent_mem hγ_pos y
    rw [mem_ofFun_iff] at hm
    have heq := congrArg (γ • ·) hm
    rw [smul_inv_smul₀ hγ_pos.ne'] at heq
    exact eq_add_of_sub_eq' heq
  have hdx_le : ‖x - y‖ ≤ (1 + γ * L_B) * ‖u₁ - u₂‖ := by
    calc ‖x - y‖ = ‖(u₁ - u₂) + γ • (B₀ u₁ - B₀ u₂)‖ := by
          rw [hx_eq, hy_eq, smul_sub]; congr 1; abel
      _ ≤ ‖u₁ - u₂‖ + ‖γ • (B₀ u₁ - B₀ u₂)‖ := norm_add_le _ _
      _ = ‖u₁ - u₂‖ + γ * ‖B₀ u₁ - B₀ u₂‖ := by
          rw [norm_smul, Real.norm_of_nonneg hγ_pos.le]
      _ ≤ ‖u₁ - u₂‖ + γ * (L_B * ‖u₁ - u₂‖) :=
          add_le_add_right (mul_le_mul_of_nonneg_left (hB₀_lip u₁ u₂) hγ_pos.le) _
      _ = (1 + γ * L_B) * ‖u₁ - u₂‖ := by ring
  have hden_pos : 0 < 1 + γ * L_B := by positivity
  have hdx_sq : ‖x - y‖ ^ 2 ≤ (1 + γ * L_B) ^ 2 * ‖u₁ - u₂‖ ^ 2 := by
    calc ‖x - y‖ ^ 2 ≤ ((1 + γ * L_B) * ‖u₁ - u₂‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdx_le 2
      _ = (1 + γ * L_B) ^ 2 * ‖u₁ - u₂‖ ^ 2 := by ring
  have hdu_ge : ‖x - y‖ ^ 2 / (1 + γ * L_B) ^ 2 ≤ ‖u₁ - u₂‖ ^ 2 :=
    (div_le_iff₀' (sq_pos_of_pos hden_pos)).mpr hdx_sq
  have hcoef_nn : 0 ≤ 2 * γ * α * (1 - η) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hγ_pos.le) hα.le) (sub_nonneg.mpr hη.2.le)
  have hlow : (2 * γ * α * (1 - η) / (1 + γ * L_B) ^ 2) * ‖x - y‖ ^ 2 ≤
      2 * γ * α * (1 - η) * ‖u₁ - u₂‖ ^ 2 := by
    calc (2 * γ * α * (1 - η) / (1 + γ * L_B) ^ 2) * ‖x - y‖ ^ 2
        = (2 * γ * α * (1 - η)) * (‖x - y‖ ^ 2 / (1 + γ * L_B) ^ 2) := by ring
      _ ≤ (2 * γ * α * (1 - η)) * ‖u₁ - u₂‖ ^ 2 := mul_le_mul_of_nonneg_left hdu_ge hcoef_nn
  linarith

/-- Lipschitz bound for `davisYinSplit A (ofFun B₀) Ψ γ` under Lipschitz monotonicity of $B_0$
and strong monotonicity and Lipschitz continuity of $\Psi$. -/
theorem lipschitzWith_davisYinSplit_of_lipschitz {A : H → Set H} (hA : IsMaximalMonotone A)
    {B₀ Ψ : H → H} {L_B α L_Ψ η γ : ℝ} (hB₀_mono : IsMonotoneOperator B₀)
    (hB₀_lip : ∀ x y : H, ‖B₀ x - B₀ y‖ ≤ L_B * ‖x - y‖) (hLB : 0 ≤ L_B)
    (hΨ_str : IsStronglyMonotoneOperator α Ψ)
    (hΨ_lip : ∀ x y : H, ‖Ψ x - Ψ y‖ ≤ L_Ψ * ‖x - y‖) (hα : 0 < α) (hαL : α ≤ L_Ψ)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 2 * η * (α / L_Ψ ^ 2)) :
    LipschitzWith
      (Real.toNNReal (Real.sqrt (1 - 2 * γ * α * (1 - η) / (1 + γ * L_B) ^ 2)))
      (davisYinSplit A (ofFun B₀) Ψ γ) :=
  lipschitzWith_of_norm_sub_sq_le
    (norm_davisYinSplit_sub_sq_le_of_lipschitz hA hB₀_mono hB₀_lip hLB hΨ_str hΨ_lip hα hαL hη
      hγ_pos hγ_le)

/-- Strict contraction factor bound
$\sqrt{1 - \frac{2\gamma\alpha(1 - \eta)}{(1 + \gamma L_B)^2}} < 1$ whenever
$\gamma > 0$, $\alpha > 0$, $L_B \ge 0$, and $\eta \in (0, 1)$. -/
theorem davisYinSplit_contraction_lt_one {L_B α η γ : ℝ} (hLB : 0 ≤ L_B) (hα : 0 < α)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hγ_pos : 0 < γ) :
    Real.sqrt (1 - 2 * γ * α * (1 - η) / (1 + γ * L_B) ^ 2) < 1 := by
  have hden_pos : 0 < (1 + γ * L_B) ^ 2 := sq_pos_of_pos (by positivity)
  have hq_pos : 0 < 2 * γ * α * (1 - η) / (1 + γ * L_B) ^ 2 :=
    div_pos (mul_pos (mul_pos (mul_pos zero_lt_two hγ_pos) hα) (sub_pos.mpr hη.2)) hden_pos
  have hr_lt : 1 - 2 * γ * α * (1 - η) / (1 + γ * L_B) ^ 2 < 1 := by linarith
  rcases le_or_gt (1 - 2 * γ * α * (1 - η) / (1 + γ * L_B) ^ 2) 0 with hr0 | hrpos
  · rw [Real.sqrt_eq_zero_of_nonpos hr0]; exact zero_lt_one
  · calc Real.sqrt (1 - 2 * γ * α * (1 - η) / (1 + γ * L_B) ^ 2) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt hrpos.le hr_lt
      _ = 1 := Real.sqrt_one

/-- For $0 < \gamma < 2 \eta (\alpha / L_\Psi^2)$ with $0 < \alpha \le L_\Psi$, $L_B \ge 0$, and
$\eta \in (0, 1)$, the Davis–Yin squared-contraction reduction
$q = \frac{2\gamma\alpha(1 - \eta)}{(1 + \gamma L_B)^2}$ satisfies $q \in (0, 1)$. -/
theorem davisYinSplit_rate_mem_Ioo {L_B α L_Ψ η γ : ℝ} (hLB : 0 ≤ L_B) (hα : 0 < α)
    (hαL : α ≤ L_Ψ) (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hγ_pos : 0 < γ)
    (hγ_lt : γ < 2 * η * (α / L_Ψ ^ 2)) :
    2 * γ * α * (1 - η) / (1 + γ * L_B) ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hLΨ_pos : 0 < L_Ψ := hα.trans_le hαL
  have hden_ge : 1 ≤ (1 + γ * L_B) ^ 2 := by
    have h1 : 1 ≤ 1 + γ * L_B := le_add_of_nonneg_right (mul_nonneg hγ_pos.le hLB)
    nlinarith
  have hden_pos : 0 < (1 + γ * L_B) ^ 2 := by positivity
  have hq_pos : 0 < 2 * γ * α * (1 - η) / (1 + γ * L_B) ^ 2 :=
    div_pos (mul_pos (mul_pos (mul_pos zero_lt_two hγ_pos) hα) (sub_pos.mpr hη.2)) hden_pos
  have hnum_lt : 2 * γ * α * (1 - η) < 1 := by
    have hmul_pos : 0 < 2 * α * (1 - η) :=
      mul_pos (mul_pos zero_lt_two hα) (sub_pos.mpr hη.2)
    have hstep1 : 2 * γ * α * (1 - η) < 2 * (2 * η * (α / L_Ψ ^ 2)) * α * (1 - η) := by
      nlinarith
    have hαL_sq : α ^ 2 / L_Ψ ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hLΨ_pos)]
      nlinarith
    have h4η : 4 * η * (1 - η) ≤ 1 := by nlinarith [sq_nonneg (2 * η - 1)]
    have hstep2 : 2 * (2 * η * (α / L_Ψ ^ 2)) * α * (1 - η) =
        (4 * η * (1 - η)) * (α ^ 2 / L_Ψ ^ 2) := by ring
    have hstep3 : (4 * η * (1 - η)) * (α ^ 2 / L_Ψ ^ 2) ≤ 1 := by
      have h4η_nn : 0 ≤ 4 * η * (1 - η) :=
        mul_nonneg (mul_nonneg (by norm_num) hη.1.le) (sub_nonneg.mpr hη.2.le)
      exact (mul_le_mul_of_nonneg_left hαL_sq h4η_nn).trans (by simpa using h4η)
    linarith
  exact ⟨hq_pos, (div_lt_one hden_pos).mpr (hnum_lt.trans_le hden_ge)⟩

/-- `ContractingWith` bundle for `davisYinSplit A (ofFun B₀) Ψ γ`. -/
theorem contractingWith_davisYinSplit_of_lipschitz {A : H → Set H} (hA : IsMaximalMonotone A)
    {B₀ Ψ : H → H} {L_B α L_Ψ η γ : ℝ} (hB₀_mono : IsMonotoneOperator B₀)
    (hB₀_lip : ∀ x y : H, ‖B₀ x - B₀ y‖ ≤ L_B * ‖x - y‖) (hLB : 0 ≤ L_B)
    (hΨ_str : IsStronglyMonotoneOperator α Ψ)
    (hΨ_lip : ∀ x y : H, ‖Ψ x - Ψ y‖ ≤ L_Ψ * ‖x - y‖) (hα : 0 < α) (hαL : α ≤ L_Ψ)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 2 * η * (α / L_Ψ ^ 2)) :
    ContractingWith
      (Real.toNNReal (Real.sqrt (1 - 2 * γ * α * (1 - η) / (1 + γ * L_B) ^ 2)))
      (davisYinSplit A (ofFun B₀) Ψ γ) :=
  ⟨by
    change ((Real.toNNReal
      (Real.sqrt (1 - 2 * γ * α * (1 - η) / (1 + γ * L_B) ^ 2)) : ℝ≥0) : ℝ) < 1
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact davisYinSplit_contraction_lt_one hLB hα hη hγ_pos,
    lipschitzWith_davisYinSplit_of_lipschitz hA hB₀_mono hB₀_lip hLB hΨ_str hΨ_lip hα hαL hη
      hγ_pos hγ_le⟩

end DavisYinHilbert

end DavisYin

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma isMaximalMonotone_convexNormalCone_Ici_one :
    IsMaximalMonotone (VariationalAnalysis.convexNormalCone (Set.Ici (1 : ℝ))) :=
  isMaximalMonotone_convexNormalCone ⟨1, Set.self_mem_Ici⟩ isClosed_Ici (convex_Ici 1)

private lemma zeroSet_convexNormalCone_Ici_one_smul {c : ℝ} (hc : 0 < c) :
    zeroSet (opAdd (VariationalAnalysis.convexNormalCone (Set.Ici (1 : ℝ)))
      (ofFun fun x : ℝ ↦ c * x)) = {1} := by
  ext u
  simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, _, rfl, hsum⟩
    have ha_eq : a = -(c * u) := eq_neg_of_add_eq_zero_left hsum
    rw [VariationalAnalysis.mem_convexNormalCone_iff] at ha
    have hu1 : 1 ≤ u := ha.1
    have hle := ha.2 1 Set.self_mem_Ici
    rw [ha_eq, RCLike.inner_apply, conj_trivial] at hle
    have hprod : c * u * (u - 1) ≤ 0 := by
      rw [show c * u * (u - 1) = (1 - u) * -(c * u) by ring]
      exact hle
    have hcu_pos : 0 < c * u := mul_pos hc (by linarith)
    have hsub_nonpos : u - 1 ≤ 0 := by nlinarith [hprod, hcu_pos]
    linarith
  · rintro rfl
    refine ⟨-(c * 1), ?_, c * 1, rfl, neg_add_cancel _⟩
    rw [VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨Set.self_mem_Ici, fun y hy ↦ ?_⟩
    rw [RCLike.inner_apply, conj_trivial]
    have hy0 : 0 ≤ y - 1 := sub_nonneg.mpr (Set.mem_Ici.mp hy)
    nlinarith

/-- Non-vacuity witness for `regAuxOp` and `regAuxSol` on `ℝ` with
$M = N_{[1, \infty)}$, $G = \mathrm{Id}$, $\alpha = \beta = 1$, and $w = 0$, giving the unique
nonzero solution `1 ∈ effectiveDomain M`. -/
private theorem regAuxSol_Ici_one_witness :
    let M := VariationalAnalysis.convexNormalCone (Set.Ici (1 : ℝ))
    IsMaximalMonotone (regAuxOp M (id : ℝ → ℝ) 1 1 0) ∧
      regAuxSol M (id : ℝ → ℝ) 1 1 0 = 1 ∧
      (1 : ℝ) ∈ zeroSet (regAuxOp M (id : ℝ → ℝ) 1 1 0) ∧
      (1 : ℝ) ∈ effectiveDomain M := by
  let M := VariationalAnalysis.convexNormalCone (Set.Ici (1 : ℝ))
  have hM := isMaximalMonotone_convexNormalCone_Ici_one
  have hid_mono : IsMonotoneOperator (id : ℝ → ℝ) := fun x y ↦ by
    simp only [id_eq, real_inner_self_eq_norm_sq]; exact sq_nonneg _
  have hid_lip : LipschitzWith 1 (id : ℝ → ℝ) := LipschitzWith.id
  have hmax := isMaximalMonotone_regAuxOp hM hid_mono hid_lip zero_le_one zero_le_one (0 : ℝ)
  have h1_mem : (1 : ℝ) ∈ zeroSet (regAuxOp M (id : ℝ → ℝ) 1 1 0) := by
    simp only [mem_zeroSet_iff, mem_regAuxOp_iff, id_eq, one_smul, sub_zero, zero_sub]
    rw [VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨Set.self_mem_Ici, fun y hy ↦ ?_⟩
    rw [RCLike.inner_apply, conj_trivial]
    have hy0 : 0 ≤ y - 1 := sub_nonneg.mpr (Set.mem_Ici.mp hy)
    linarith
  have hsol_eq : regAuxSol M (id : ℝ → ℝ) 1 1 0 = 1 :=
    ((mem_zeroSet_regAuxOp_iff_eq_regAuxSol hM hid_mono hid_lip zero_lt_one zero_le_one).mp
      h1_mem).symm
  have hdom : (1 : ℝ) ∈ effectiveDomain M := by
    rw [← hsol_eq]
    exact regAuxSol_mem_effectiveDomain hM hid_mono hid_lip zero_lt_one zero_le_one 0
  exact ⟨hmax, hsol_eq, h1_mem, hdom⟩

/-- Non-vacuity witness for `fbSplit` on `ℝ`: with $A = N_{[1, \infty)}$, $\Phi = \mathrm{Id}$,
and $\gamma = 1/2$, `fbSplit A id (1 / 2)` is a strict `1/2`-contraction with fixed-point set
`{1} = zeroSet (opAdd A (ofFun id))`. -/
private theorem fbSplit_Ici_one_witness :
    let A := VariationalAnalysis.convexNormalCone (Set.Ici (1 : ℝ))
    ContractingWith (1 / 2 : ℝ≥0) (fbSplit A (id : ℝ → ℝ) (1 / 2)) ∧
      Function.fixedPoints (fbSplit A (id : ℝ → ℝ) (1 / 2)) = {1} ∧
      zeroSet (opAdd A (ofFun (id : ℝ → ℝ))) = {1} := by
  let A := VariationalAnalysis.convexNormalCone (Set.Ici (1 : ℝ))
  have hA := isMaximalMonotone_convexNormalCone_Ici_one
  have hid_str : IsStronglyMonotoneOperator 1 (id : ℝ → ℝ) := fun x y ↦ by
    simp only [id_eq, one_mul, real_inner_self_eq_norm_sq, le_refl]
  have hid_lip : ∀ x y : ℝ, ‖(id : ℝ → ℝ) x - id y‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by
    simp only [id_eq, one_mul, le_refl]
  have hcon := contractingWith_fbSplit hA hid_str hid_lip (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) * 1 ^ 2 < 2 * 1)
  have hq : Real.toNNReal (Real.sqrt (1 - 2 * (1 / 2 : ℝ) * 1 + (1 / 2) ^ 2 * 1 ^ 2)) =
      (1 / 2 : ℝ≥0) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hq] at hcon
  have hzer : zeroSet (opAdd A (ofFun (id : ℝ → ℝ))) = {1} := by
    have hid_fun : (id : ℝ → ℝ) = fun x : ℝ ↦ (1 : ℝ) * x := funext fun x ↦ (one_mul x).symm
    rw [hid_fun]
    exact zeroSet_convexNormalCone_Ici_one_smul zero_lt_one
  have hfix : Function.fixedPoints (fbSplit A (id : ℝ → ℝ) (1 / 2)) = {1} := by
    rw [fixedPoints_fbSplit hA id (by norm_num : (0 : ℝ) < 1 / 2), hzer]
  exact ⟨hcon, hfix, hzer⟩

/-- Non-vacuity witness for `bfSplit` on `ℝ`: with $A = N_{[1, \infty)}$, $\Phi = \mathrm{Id}$,
and $\gamma = 1/2$, `bfSplit A id (1 / 2)` is a strict `1/2`-contraction whose fixed-point set
transports via $J_{(1/2) A}$ to `{1} = zeroSet (opAdd A (ofFun id))`. -/
private theorem bfSplit_Ici_one_witness :
    let A := VariationalAnalysis.convexNormalCone (Set.Ici (1 : ℝ))
    ContractingWith (1 / 2 : ℝ≥0) (bfSplit A (id : ℝ → ℝ) (1 / 2)) ∧
      resolvent A (1 / 2) '' Function.fixedPoints (bfSplit A (id : ℝ → ℝ) (1 / 2)) = {1} ∧
      zeroSet (opAdd A (ofFun (id : ℝ → ℝ))) = {1} := by
  let A := VariationalAnalysis.convexNormalCone (Set.Ici (1 : ℝ))
  have hA := isMaximalMonotone_convexNormalCone_Ici_one
  have hid_str : IsStronglyMonotoneOperator 1 (id : ℝ → ℝ) := fun x y ↦ by
    simp only [id_eq, one_mul, real_inner_self_eq_norm_sq, le_refl]
  have hid_lip : ∀ x y : ℝ, ‖(id : ℝ → ℝ) x - id y‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by
    simp only [id_eq, one_mul, le_refl]
  have hcon := contractingWith_bfSplit hA hid_str hid_lip (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) * 1 ^ 2 < 2 * 1)
  have hq : Real.toNNReal (Real.sqrt (1 - 2 * (1 / 2 : ℝ) * 1 + (1 / 2) ^ 2 * 1 ^ 2)) =
      (1 / 2 : ℝ≥0) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hq] at hcon
  have hzer : zeroSet (opAdd A (ofFun (id : ℝ → ℝ))) = {1} := by
    have hid_fun : (id : ℝ → ℝ) = fun x : ℝ ↦ (1 : ℝ) * x := funext fun x ↦ (one_mul x).symm
    rw [hid_fun]
    exact zeroSet_convexNormalCone_Ici_one_smul zero_lt_one
  have him :
      resolvent A (1 / 2) '' Function.fixedPoints (bfSplit A (id : ℝ → ℝ) (1 / 2)) = {1} := by
    rw [image_resolvent_fixedPoints_bfSplit hA id (by norm_num : (0 : ℝ) < 1 / 2), hzer]
  exact ⟨hcon, him, hzer⟩

/-- Non-vacuity witness for `drSplit` on `ℝ`: with $A = N_{[1, \infty)}$ and
$\Phi(x) = \frac{1}{2} x$, the reflected resolvent $R_\Phi$ is a strict `(1 / 3)`-contraction,
`drSplit A Φ` is a strict `(2 / 3)`-contraction, and $J_A(\mathrm{Fix}(T_{\mathrm{DR}})) =
\{1\} = \mathrm{zer}(A + \Phi)$. -/
private theorem drSplit_Ici_one_witness :
    let A := VariationalAnalysis.convexNormalCone (Set.Ici (1 : ℝ))
    let Φ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
    LipschitzWith (1 / 3 : ℝ≥0) (reflectedOp (resolvent (ofFun Φ) 1)) ∧
      ContractingWith (2 / 3 : ℝ≥0) (drSplit A Φ) ∧
      resolvent A 1 '' Function.fixedPoints (drSplit A Φ) = {1} ∧
      zeroSet (opAdd A (ofFun Φ)) = {1} := by
  let A := VariationalAnalysis.convexNormalCone (Set.Ici (1 : ℝ))
  let Φ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
  have hA := isMaximalMonotone_convexNormalCone_Ici_one
  have hΦ_str : IsStronglyMonotoneOperator (1 / 2 : ℝ) Φ := fun x y ↦ by
    simp only [Φ, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    linarith
  have hΦ_lip : ∀ x y : ℝ, ‖Φ x - Φ y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := fun x y ↦ by
    simp only [Φ, ← mul_sub, Real.norm_eq_abs, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hR := reflectedOp_resolvent_ofFun_lipschitzWith (by norm_num : (0 : ℝ) < 1 / 2)
    hΦ_str hΦ_lip
  have hcon := contractingWith_drSplit hA (by norm_num : (0 : ℝ) < 1 / 2) hΦ_str hΦ_lip
  have hqR : Real.toNNReal
      (Real.sqrt ((1 - 2 * (1 / 2 : ℝ) + (1 / 2) ^ 2) / (1 + 2 * (1 / 2) + (1 / 2) ^ 2))) =
      (1 / 3 : ℝ≥0) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hqDR : Real.toNNReal (1 / 2 + 1 / 2 *
      Real.sqrt ((1 - 2 * (1 / 2 : ℝ) + (1 / 2) ^ 2) / (1 + 2 * (1 / 2) + (1 / 2) ^ 2))) =
      (2 / 3 : ℝ≥0) := by
    apply NNReal.eq
    have hsqrt : Real.sqrt
        ((1 - 2 * (1 / 2 : ℝ) + (1 / 2) ^ 2) / (1 + 2 * (1 / 2) + (1 / 2) ^ 2)) = 1 / 3 := by
      norm_num
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [Real.coe_toNNReal _
        (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))),
      hsqrt]
    norm_num
  rw [hqR] at hR
  rw [hqDR] at hcon
  have hΦ_max : IsMaximalMonotone (ofFun Φ) :=
    isMaximalMonotone_ofFun_of_strong_lip (by norm_num : (0 : ℝ) < 1 / 2) hΦ_str hΦ_lip
  have hzer : zeroSet (opAdd A (ofFun Φ)) = {1} :=
    zeroSet_convexNormalCone_Ici_one_smul (by norm_num : (0 : ℝ) < 1 / 2)
  have him : resolvent A 1 '' Function.fixedPoints (drSplit A Φ) = {1} := by
    rw [image_resolvent_fixedPoints_drSplit hA hΦ_max, hzer]
  exact ⟨hR, hcon, him, hzer⟩

/-- Non-vacuity witness for `davisYinSplit` on `ℝ`: with $A = N_{[1, \infty)}$,
$B_0 = \Psi = \mathrm{Id}$, $\eta = 1/2$, and $\gamma = 1/2$, `davisYinSplit A (ofFun id) id (1/2)`
is a strict $\frac{\sqrt{7}}{3}$-contraction whose fixed points transport via $J_{(1/2)B}$ to
`{1} = zeroSet (opAdd (opAdd A (ofFun id)) (ofFun id))`. -/
private theorem davisYinSplit_Ici_one_witness :
    let A := VariationalAnalysis.convexNormalCone (Set.Ici (1 : ℝ))
    ContractingWith (Real.toNNReal (Real.sqrt 7 / 3))
        (davisYinSplit A (ofFun (id : ℝ → ℝ)) (id : ℝ → ℝ) (1 / 2)) ∧
      resolvent (ofFun (id : ℝ → ℝ)) (1 / 2) ''
        Function.fixedPoints (davisYinSplit A (ofFun (id : ℝ → ℝ)) (id : ℝ → ℝ) (1 / 2)) = {1} ∧
      zeroSet (opAdd (opAdd A (ofFun (id : ℝ → ℝ))) (ofFun (id : ℝ → ℝ))) = {1} := by
  let A := VariationalAnalysis.convexNormalCone (Set.Ici (1 : ℝ))
  have hA := isMaximalMonotone_convexNormalCone_Ici_one
  have hid_mono : IsMonotoneOperator (id : ℝ → ℝ) := fun x y ↦ by
    simp only [id_eq, real_inner_self_eq_norm_sq]; exact sq_nonneg _
  have hid_str : IsStronglyMonotoneOperator 1 (id : ℝ → ℝ) := fun x y ↦ by
    simp only [id_eq, one_mul, real_inner_self_eq_norm_sq, le_refl]
  have hid_lip : ∀ x y : ℝ, ‖(id : ℝ → ℝ) x - id y‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by
    simp only [id_eq, one_mul, le_refl]
  have hcon := contractingWith_davisYinSplit_of_lipschitz hA hid_mono hid_lip zero_le_one
    hid_str hid_lip zero_lt_one le_rfl (η := 1 / 2) ⟨by norm_num, by norm_num⟩
    (γ := 1 / 2) (by norm_num) (by norm_num)
  have hq : Real.toNNReal
      (Real.sqrt (1 - 2 * (1 / 2 : ℝ) * 1 * (1 - 1 / 2) / (1 + 1 / 2 * 1) ^ 2)) =
      Real.toNNReal (Real.sqrt 7 / 3) := by
    congr 1
    have heq : 1 - 2 * (1 / 2 : ℝ) * 1 * (1 - 1 / 2) / (1 + 1 / 2 * 1) ^ 2 = 7 / 9 := by norm_num
    rw [heq, Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hq] at hcon
  have hid_max : IsMaximalMonotone (ofFun (id : ℝ → ℝ)) :=
    isMaximalMonotone_ofFun_of_continuous hid_mono continuous_id
  have hzer : zeroSet (opAdd (opAdd A (ofFun (id : ℝ → ℝ))) (ofFun (id : ℝ → ℝ))) = {1} := by
    have hop : opAdd (opAdd A (ofFun (id : ℝ → ℝ))) (ofFun (id : ℝ → ℝ)) =
        opAdd A (ofFun fun x : ℝ ↦ (2 : ℝ) * x) := by
      rw [opAdd_assoc, opAdd_ofFun]
      congr 1
      funext x
      simp only [ofFun_def, id_eq]
      ring_nf
    rw [hop]
    exact zeroSet_convexNormalCone_Ici_one_smul (by norm_num : (0 : ℝ) < 2)
  have him : resolvent (ofFun (id : ℝ → ℝ)) (1 / 2) ''
      Function.fixedPoints (davisYinSplit A (ofFun (id : ℝ → ℝ)) (id : ℝ → ℝ) (1 / 2)) = {1} := by
    rw [image_resolvent_right_fixedPoints_davisYinSplit hA hid_max id
      (by norm_num : (0 : ℝ) < 1 / 2), hzer]
  exact ⟨hcon, him, hzer⟩

/-- **Sharpness witness for Davis–Yin splitting**: when $\gamma = 3 > 2\nu$ (with $\nu = 1$,
$A = B = \mathrm{ofFun}\,0$, and $\Psi = \mathrm{Id}$ on `ℝ`), `davisYinSplit` evaluates to
$x \mapsto -2x$ and fails nonexpansiveness ($1$-Lipschitz continuity). -/
private theorem not_lipschitzWith_one_davisYinSplit_three :
    IsMaximalMonotone (ofFun (0 : ℝ → ℝ)) ∧
      IsCocoercive 1 (id : ℝ → ℝ) ∧
      davisYinSplit (ofFun (0 : ℝ → ℝ)) (ofFun (0 : ℝ → ℝ)) (id : ℝ → ℝ) 3 1 = -2 ∧
      davisYinSplit (ofFun (0 : ℝ → ℝ)) (ofFun (0 : ℝ → ℝ)) (id : ℝ → ℝ) 3 0 = 0 ∧
      ¬ LipschitzWith 1 (davisYinSplit (ofFun (0 : ℝ → ℝ)) (ofFun (0 : ℝ → ℝ)) (id : ℝ → ℝ) 3) := by
  have h0_max : IsMaximalMonotone (ofFun (0 : ℝ → ℝ)) := isMaximalMonotone_zero
  have hcoc : IsCocoercive 1 (id : ℝ → ℝ) := fun x y ↦ by
    simp only [id_eq, one_mul, real_inner_self_eq_norm_sq, le_refl]
  have hres0 : ∀ y : ℝ, resolvent (ofFun (0 : ℝ → ℝ)) 3 y = y := fun y ↦ by
    symm
    rw [h0_max.eq_resolvent_iff (by norm_num : (0 : ℝ) < 3)]
    exact ⟨0, rfl, by simp⟩
  have hval1 : davisYinSplit (ofFun (0 : ℝ → ℝ)) (ofFun (0 : ℝ → ℝ)) (id : ℝ → ℝ) 3 1 = -2 := by
    rw [davisYinSplit_apply, hres0, hres0]
    norm_num
  have hval0 : davisYinSplit (ofFun (0 : ℝ → ℝ)) (ofFun (0 : ℝ → ℝ)) (id : ℝ → ℝ) 3 0 = 0 := by
    rw [davisYinSplit_apply, hres0, hres0]
    norm_num
  have hnot :
      ¬ LipschitzWith 1 (davisYinSplit (ofFun (0 : ℝ → ℝ)) (ofFun (0 : ℝ → ℝ)) (id : ℝ → ℝ) 3) := by
    intro h
    have hle := h.dist_le_mul (1 : ℝ) 0
    simp only [NNReal.coe_one, one_mul, hval1, hval0, dist_eq_norm, sub_zero,
      Real.norm_eq_abs] at hle
    norm_num at hle
  exact ⟨h0_max, hcoc, hval1, hval0, hnot⟩

end Witnesses

end PaperLib.MonotoneOperator
