module

public import PaperLib.Dynamics.QuadraticStochastic.DiscreteOperators

/-!
# Finite and Infinite-Dimensional Volterra Surjectivity and Orthogonality Preservation

This module establishes the global surjectivity theory of Volterra and permuted-Volterra discrete
quadratic stochastic operators (DQSOs) on the $\ell^1(E)$ probability simplex
`Dynamics.lpSimplex E`, together with basis-permutation rigidity on arbitrary sets, the
finite-dimensional three-way equivalence, the infinite-dimensional countable-state equivalence
under basis permutation, sufficient Volterra-subsequence surjectivity, and infinite-dimensional
separation counterexamples:

* Necessary diagonal unit witnesses (`Dynamics.HereditaryMatrix.exists_diag_eq_one_of_surjOn`),
  basis-permutation rigidity via
  `Dynamics.HereditaryMatrix.isPermVolterraFor_symm_of_surjOn_of_eval_lpStdBasis`,
  `Dynamics.HereditaryMatrix.IsPermVolterraFor.eq_symm_of_eval_lpStdBasis`, and
  `Dynamics.HereditaryMatrix.isPermVolterraFor_symm_of_isOrthogonalityPreserving_of_eval_lpStdBasis`
  together with global rigidity of surjective orthogonality-preserving DQSOs on arbitrary sets
  (`Dynamics.HereditaryMatrix.isPermVolterra_of_surjOn_of_isOrthogonalityPreserving`).
* Finite-dimensional surjectivity of Volterra and permuted-Volterra DQSOs and the three-way
  equivalence between orthogonality preservation, surjectivity on `Dynamics.lpSimplex E`, and
  permuted-Volterra structure (`Dynamics.HereditaryMatrix.tfae_finite`).
* Infinite-dimensional surjectivity of Volterra and permuted-Volterra DQSOs on countable state
  spaces (`Dynamics.HereditaryMatrix.surjOn_lpSimplex_of_isVolterra`,
  `Dynamics.HereditaryMatrix.surjOn_lpSimplex_of_isPermVolterra`), proved via finite-face Brouwer
  approximations, sequential compactness in $[0, 1]^{\mathbb{N}}$, and skew-symmetric partial-sum
  conservation (`Dynamics.HereditaryMatrix.IsVolterra.sum_eval_le`) preventing escape of mass.
* Four-way equivalence for basis-permuting DQSOs on countable state spaces
  (`Dynamics.HereditaryMatrix.tfae_of_eval_lpStdBasis`), a $3$-cycle witness separating
  $\pi^{-1}$-Volterra from $\pi$-Volterra
  (`Dynamics.exists_basisPerm_surjOn_not_isPermVolterraFor_self`), sufficient Volterra-subsequence
  surjectivity (`Dynamics.HereditaryMatrix.surjOn_lpSimplex_of_subseq_volterra`), and
  dyadic-splitting and one-sided shift DQSOs on $\mathbb{N}$ separating orthogonality preservation
  and surjectivity (`Dynamics.exists_isOrthogonalityPreserving_not_surjOn_nat`,
  `Dynamics.exists_surjOn_not_isOrthogonalityPreserving_nat`).

## Main declarations

* `Dynamics.HereditaryMatrix.exists_diag_eq_one_of_surjOn`,
  `Dynamics.HereditaryMatrix.isPermVolterraFor_symm_of_surjOn_of_eval_lpStdBasis`,
  `Dynamics.HereditaryMatrix.IsPermVolterraFor.eq_symm_of_eval_lpStdBasis`,
  `Dynamics.HereditaryMatrix.isPermVolterra_of_surjOn_of_isOrthogonalityPreserving`, and
  `Dynamics.HereditaryMatrix.isPermVolterraFor_symm_of_isOrthogonalityPreserving_of_eval_lpStdBasis`
  establishing diagonal unit witnesses and basis-permutation rigidity on arbitrary state spaces.
* `Dynamics.HereditaryMatrix.surjOn_lpSimplex_of_isVolterra_finite`,
  `Dynamics.HereditaryMatrix.surjOn_lpSimplex_of_isPermVolterra_finite`,
  `Dynamics.HereditaryMatrix.tfae_finite`,
  `Dynamics.HereditaryMatrix.isOrthogonalityPreserving_iff_surjOn_finite`,
  `Dynamics.HereditaryMatrix.surjOn_iff_isPermVolterra_finite`,
  `Dynamics.HereditaryMatrix.isOrthogonalityPreserving_iff_isPermVolterra_finite`:
  finite-dimensional surjectivity and three-way equivalence.
* `Dynamics.HereditaryMatrix.IsVolterra.sum_eval_le`,
  `Dynamics.HereditaryMatrix.surjOn_lpSimplex_of_isVolterra`,
  `Dynamics.HereditaryMatrix.surjOn_lpSimplex_of_isPermVolterra`: skew-symmetric finite-face bound
  and countable-state Volterra and permuted-Volterra surjectivity.
* `Dynamics.HereditaryMatrix.tfae_of_eval_lpStdBasis`,
  `Dynamics.exists_basisPerm_surjOn_not_isPermVolterraFor_self`,
  `Dynamics.HereditaryMatrix.coeff_subseq_diag_eq_one`,
  `Dynamics.HereditaryMatrix.injective_of_pullback_isVolterra`,
  `Dynamics.HereditaryMatrix.surjOn_lpSimplex_of_subseq_volterra`,
  `Dynamics.exists_isOrthogonalityPreserving_not_surjOn_nat`,
  `Dynamics.exists_surjOn_not_isOrthogonalityPreserving_nat`: countable basis-permuting
  equivalence, Volterra-subsequence surjectivity, and infinite-dimensional separations on
  $\mathbb{N}$.
-/

public section

open Filter Finset Function Set
open scoped ENNReal Topology

namespace Dynamics

/-! ### 1. Necessary diagonal witnesses and basis-permutation rigidity -/

private lemma exists_pos_of_mem_lpSimplex {E : Type*} {x : lp (fun _ : E ↦ ℝ) 1}
    (hx : x ∈ lpSimplex E) : ∃ j : E, 0 < x j := by
  rw [mem_lpSimplex_iff] at hx
  by_contra hno
  push Not at hno
  have hzero : ∀ i : E, x i = 0 := fun i ↦ le_antisymm (hno i) (hx.1 i)
  have hsum := hx.2
  simp [hzero] at hsum

private lemma midpoint_mem_lpSimplex {E : Type*} (i j : E) :
    (1 / 2 : ℝ) • lpStdBasis E i + (1 / 2 : ℝ) • lpStdBasis E j ∈ lpSimplex E :=
  convex_lpSimplex E (lpStdBasis_mem_lpSimplex i) (lpStdBasis_mem_lpSimplex j)
    (by norm_num) (by norm_num) (by norm_num)

namespace HereditaryMatrix

private lemma summable_prod_of_mem_lpSimplex {E : Type*} (P : HereditaryMatrix E)
    {x : lp (fun _ : E ↦ ℝ) 1} (hx : x ∈ lpSimplex E) (k : E) :
    Summable (fun p : E × E ↦ P.coeff p.1 p.2 k * x p.1 * x p.2) := by
  rw [mem_lpSimplex_iff] at hx
  refine ((summable_lp_one x).mul_of_nonneg (summable_lp_one x) hx.1 hx.1).of_nonneg_of_le
    (fun p ↦ mul_nonneg (mul_nonneg (P.nonneg p.1 p.2 k) (hx.1 p.1)) (hx.1 p.2)) fun p ↦ ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (hx.1 p.1) (hx.1 p.2)) (P.coeff_le_one p.1 p.2 k)

private lemma coeff_mul_le_eval {E : Type*} (P : HereditaryMatrix E)
    {x : lp (fun _ : E ↦ ℝ) 1} (hx : x ∈ lpSimplex E) (i j k : E) :
    P.coeff i j k * x i * x j ≤ P.eval x k := by
  have hx_nn := (mem_lpSimplex_iff.mp hx).1
  rw [P.eval_eq_tsum_prod x k]
  exact (P.summable_prod_of_mem_lpSimplex hx k).le_tsum (i, j) fun p _ ↦
    mul_nonneg (mul_nonneg (P.nonneg p.1 p.2 k) (hx_nn p.1)) (hx_nn p.2)

private lemma coeff_le_four_mul_eval_midpoint {E : Type*} (P : HereditaryMatrix E) (i j k : E) :
    P.coeff i j k ≤
      4 * P.eval ((1 / 2 : ℝ) • lpStdBasis E i + (1 / 2 : ℝ) • lpStdBasis E j) k := by
  let x : lp (fun _ : E ↦ ℝ) 1 := (1 / 2 : ℝ) • lpStdBasis E i + (1 / 2 : ℝ) • lpStdBasis E j
  have hxi : (1 / 2 : ℝ) ≤ x i := by
    simp only [x, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lpStdBasis_apply_self, mul_one]
    linarith [lpStdBasis_nonneg j i]
  have hxj : (1 / 2 : ℝ) ≤ x j := by
    simp only [x, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lpStdBasis_apply_self, mul_one]
    linarith [lpStdBasis_nonneg i j]
  have hmul : P.coeff i j k * (1 / 4 : ℝ) ≤ P.coeff i j k * x i * x j := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (P.nonneg i j k)
  linarith [P.coeff_mul_le_eval (midpoint_mem_lpSimplex i j) i j k]

private lemma eval_lpStdBasis_eq_of_coeff_diag_eq_one {E : Type*} {P : HereditaryMatrix E}
    {j k : E} (h : P.coeff j j k = 1) :
    P.eval (lpStdBasis E j) = lpStdBasis E k := by
  classical
  ext l
  rw [P.eval_lpStdBasis_apply]
  by_cases hlk : l = k
  · subst hlk; rw [h, lpStdBasis_apply_self]
  · rw [lpStdBasis_apply_of_ne hlk]
    have hpair : P.coeff j j k + P.coeff j j l ≤ 1 := by
      simpa [Finset.sum_pair (Ne.symm hlk)] using
        ((P.summable j j).sum_le_tsum ({k, l} : Finset E) fun m _ ↦ P.nonneg j j m).trans_eq
          (P.tsum_eq_one j j)
    linarith [P.nonneg j j l]

/-- If a DQSO is surjective on `lpSimplex E`, then every output coordinate `k : E` admits a
diagonal hereditary entry `P.coeff j j k = 1`. -/
theorem exists_diag_eq_one_of_surjOn {E : Type*} {P : HereditaryMatrix E}
    (hsurj : Set.SurjOn P.eval (lpSimplex E) (lpSimplex E)) (k : E) :
    ∃ j : E, P.coeff j j k = 1 := by
  obtain ⟨x, hx, hPx⟩ := hsurj (lpStdBasis_mem_lpSimplex k)
  obtain ⟨j, hxj⟩ := exists_pos_of_mem_lpSimplex hx
  rw [mem_lpSimplex_iff] at hx
  have hdom : Summable (fun p : E × E ↦ x p.1 * x p.2) :=
    (summable_lp_one x).mul_of_nonneg (summable_lp_one x) hx.1 hx.1
  have hdom_tsum : (∑' p : E × E, x p.1 * x p.2) = 1 := by
    rw [← (summable_lp_one x).tsum_mul_tsum (summable_lp_one x) hdom, hx.2, mul_one]
  have hfP : Summable (fun p : E × E ↦ P.coeff p.1 p.2 k * x p.1 * x p.2) :=
    P.summable_prod_of_mem_lpSimplex (mem_lpSimplex_iff.mpr hx) k
  have hfP_tsum : (∑' p : E × E, P.coeff p.1 p.2 k * x p.1 * x p.2) = 1 := by
    rw [← P.eval_eq_tsum_prod x k, hPx, lpStdBasis_apply_self]
  let g : E × E → ℝ := fun p ↦ (1 - P.coeff p.1 p.2 k) * x p.1 * x p.2
  have hg_eq : g = fun p ↦ x p.1 * x p.2 - P.coeff p.1 p.2 k * x p.1 * x p.2 := by
    ext p; simp only [g]; ring
  have hg_sum : Summable g := hg_eq ▸ hdom.sub hfP
  have hg_nn : ∀ p : E × E, 0 ≤ g p := fun p ↦
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (P.coeff_le_one p.1 p.2 k)) (hx.1 p.1)) (hx.1 p.2)
  have hg_tsum : ∑' p : E × E, g p = 0 := by
    rw [hg_eq, hdom.tsum_sub hfP, hdom_tsum, hfP_tsum, sub_self]
  have hjj : g (j, j) = 0 :=
    le_antisymm ((hg_sum.le_tsum (j, j) fun p _ ↦ hg_nn p).trans_eq hg_tsum) (hg_nn (j, j))
  rcases mul_eq_zero.mp (show (1 - P.coeff j j k) * (x j * x j) = 0 by
    simpa only [g, mul_assoc] using hjj) with h1 | hx0
  · exact ⟨j, by linarith⟩
  · exfalso; nlinarith

/-- If a DQSO preserves support orthogonality on `lpSimplex E` and permutes the standard basis via
`π : Equiv.Perm E`, then it is `π.symm`-Volterra. -/
theorem isPermVolterraFor_symm_of_isOrthogonalityPreserving_of_eval_lpStdBasis {E : Type*}
    {P : HereditaryMatrix E} {π : Equiv.Perm E}
    (hop : P.IsOrthogonalityPreserving)
    (hbasis : ∀ i : E, P.eval (lpStdBasis E i) = lpStdBasis E (π i)) :
    P.IsPermVolterraFor π.symm := by
  rw [P.isOrthogonalityPreserving_iff] at hop
  rw [P.isPermVolterraFor_iff]
  intro a b k hka hkb
  let m : E := π.symm k
  let x : lp (fun _ : E ↦ ℝ) 1 := (1 / 2 : ℝ) • lpStdBasis E a + (1 / 2 : ℝ) • lpStdBasis E b
  have horth : AreSupportOrthogonal x (lpStdBasis E m) := by
    rw [areSupportOrthogonal_iff_forall_mul_eq_zero]
    intro l
    by_cases hlm : l = m
    · subst hlm
      simp only [x, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rw [lpStdBasis_apply_of_ne (show m ≠ a from hka),
        lpStdBasis_apply_of_ne (show m ≠ b from hkb)]
      ring
    · rw [lpStdBasis_apply_of_ne hlm, mul_zero]
  have hPorth := hop (midpoint_mem_lpSimplex a b) (lpStdBasis_mem_lpSimplex m) horth
  rw [hbasis m, show π m = k from π.apply_symm_apply k,
    areSupportOrthogonal_iff_forall_mul_eq_zero] at hPorth
  have hPxk : P.eval x k = 0 := by simpa only [lpStdBasis_apply_self, mul_one] using hPorth k
  linarith [P.coeff_le_four_mul_eval_midpoint a b k, P.nonneg a b k]

/-- If a DQSO is surjective on `lpSimplex E` and permutes the standard basis via `π : Equiv.Perm E`,
then it is `π.symm`-Volterra. -/
theorem isPermVolterraFor_symm_of_surjOn_of_eval_lpStdBasis {E : Type*}
    {P : HereditaryMatrix E} {π : Equiv.Perm E}
    (hsurj : Set.SurjOn P.eval (lpSimplex E) (lpSimplex E))
    (hbasis : ∀ i : E, P.eval (lpStdBasis E i) = lpStdBasis E (π i)) :
    P.IsPermVolterraFor π.symm := by
  have hdiag : ∀ c l : E, P.coeff c c l = lpStdBasis E (π c) l := fun c l ↦ by
    rw [← P.eval_lpStdBasis_apply c l, hbasis c]
  rw [P.isPermVolterraFor_iff]
  intro a b k hka hkb
  have hk_ne_a : k ≠ π a := fun h ↦ hka (π.symm_apply_eq.mpr h)
  have hk_ne_b : k ≠ π b := fun h ↦ hkb (π.symm_apply_eq.mpr h)
  by_cases hab : a = b
  · subst hab; rw [hdiag a k, lpStdBasis_apply_of_ne hk_ne_a]
  · have hπab : π a ≠ π b := π.injective.ne hab
    let y : lp (fun _ : E ↦ ℝ) 1 :=
      (1 / 2 : ℝ) • lpStdBasis E (π a) + (1 / 2 : ℝ) • lpStdBasis E (π b)
    obtain ⟨x, hx, hPx⟩ := hsurj (midpoint_mem_lpSimplex (π a) (π b))
    change P.eval x = y at hPx
    have hx_nn := (mem_lpSimplex_iff.mp hx).1
    have hxc_zero : ∀ c : E, c ≠ a → c ≠ b → x c = 0 := fun c hca hcb ↦ by
      have hyc : y (π c) = 0 := by
        simp only [y, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          lpStdBasis_apply_of_ne (π.injective.ne hca),
          lpStdBasis_apply_of_ne (π.injective.ne hcb), mul_zero, add_zero]
      have hcc := P.coeff_mul_le_eval hx c c (π c)
      rw [hPx, hyc, hdiag c (π c), lpStdBasis_apply_self, one_mul] at hcc
      nlinarith
    have hsupp_ne : ∀ u v : E, u ≠ v → 0 < y (π u) →
        (∀ c : E, c ≠ u → c ≠ v → x c = 0) → x u ≠ 0 := by
      intro u v huv hyu_pos hsupp hxu0
      have hother : ∀ l : E, l ≠ v → x l = 0 := fun l hlv ↦ by
        by_cases hlu : l = u
        · exact hlu ▸ hxu0
        · exact hsupp l hlu hlv
      have hxv1 : x v = 1 := by
        have hsum := (mem_lpSimplex_iff.mp hx).2
        rwa [tsum_eq_single v hother] at hsum
      have hxeq : x = lpStdBasis E v := by
        ext l
        by_cases hlv : l = v
        · subst hlv; rw [hxv1, lpStdBasis_apply_self]
        · rw [hother l hlv, lpStdBasis_apply_of_ne hlv]
      have hyu : y (π u) = lpStdBasis E (π v) (π u) := by rw [← hPx, hxeq, hbasis v]
      rw [lpStdBasis_apply_of_ne (π.injective.ne huv)] at hyu
      linarith
    have hya_pos : 0 < y (π a) := by
      simp only [y, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lpStdBasis_apply_self, lpStdBasis_apply_of_ne hπab]
      norm_num
    have hyb_pos : 0 < y (π b) := by
      simp only [y, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lpStdBasis_apply_of_ne (Ne.symm hπab), lpStdBasis_apply_self]
      norm_num
    have hxa_pos : 0 < x a := lt_of_le_of_ne (hx_nn a) (Ne.symm (hsupp_ne a b hab hya_pos hxc_zero))
    have hxb_pos : 0 < x b := lt_of_le_of_ne (hx_nn b)
      (Ne.symm (hsupp_ne b a (Ne.symm hab) hyb_pos fun c hcb hca ↦ hxc_zero c hca hcb))
    have hyk : y k = 0 := by
      simp only [y, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lpStdBasis_apply_of_ne hk_ne_a, lpStdBasis_apply_of_ne hk_ne_b, mul_zero, add_zero]
    have hab_le := P.coeff_mul_le_eval hx a b k
    rw [hPx, hyk] at hab_le
    have hab_zero : P.coeff a b k * (x a * x b) = 0 :=
      le_antisymm (by linarith) (mul_nonneg (P.nonneg a b k) (mul_nonneg hxa_pos.le hxb_pos.le))
    rcases mul_eq_zero.mp hab_zero with h0 | hxy0
    · exact h0
    · exfalso; nlinarith

/-- If a `σ`-Volterra DQSO permutes the standard basis via `π : Equiv.Perm E`, then `σ = π.symm`. -/
theorem IsPermVolterraFor.eq_symm_of_eval_lpStdBasis {E : Type*}
    {P : HereditaryMatrix E} {σ π : Equiv.Perm E}
    (hσ : P.IsPermVolterraFor σ)
    (hbasis : ∀ i : E, P.eval (lpStdBasis E i) = lpStdBasis E (π i)) :
    σ = π.symm := by
  ext k
  apply π.injective
  rw [Equiv.apply_symm_apply]
  exact lpStdBasis_injective E ((hbasis (σ k)).symm.trans
    ((hσ.eval_lpStdBasis (σ k)).trans (congrArg (lpStdBasis E) (σ.symm_apply_apply k))))

/-- On any state space `E`, every DQSO that is both surjective on `lpSimplex E` and orthogonality
preserving on `lpSimplex E` is permuted-Volterra. -/
theorem isPermVolterra_of_surjOn_of_isOrthogonalityPreserving {E : Type*}
    {P : HereditaryMatrix E}
    (hsurj : Set.SurjOn P.eval (lpSimplex E) (lpSimplex E))
    (hop : P.IsOrthogonalityPreserving) :
    P.IsPermVolterra := by
  have hop_fn := P.isOrthogonalityPreserving_iff.mp hop
  let invFun : E → E := fun k ↦ (P.exists_diag_eq_one_of_surjOn hsurj k).choose
  have hinv_eval : ∀ k : E, P.eval (lpStdBasis E (invFun k)) = lpStdBasis E k := fun k ↦
    eval_lpStdBasis_eq_of_coeff_diag_eq_one (P.exists_diag_eq_one_of_surjOn hsurj k).choose_spec
  let fwdFun : E → E := fun i ↦
    (exists_pos_of_mem_lpSimplex (P.mapsTo_lpSimplex (lpStdBasis_mem_lpSimplex i))).choose
  have hfwd_pos : ∀ i : E, 0 < P.eval (lpStdBasis E i) (fwdFun i) := fun i ↦
    (exists_pos_of_mem_lpSimplex (P.mapsTo_lpSimplex (lpStdBasis_mem_lpSimplex i))).choose_spec
  have hleft : Function.LeftInverse invFun fwdFun := fun i ↦ by
    by_contra hne
    have horth := hop_fn (lpStdBasis_mem_lpSimplex (invFun (fwdFun i)))
      (lpStdBasis_mem_lpSimplex i) (areSupportOrthogonal_lpStdBasis_iff.mpr hne)
    rw [hinv_eval (fwdFun i), areSupportOrthogonal_iff_forall_mul_eq_zero] at horth
    have hprod := horth (fwdFun i)
    rw [lpStdBasis_apply_self, one_mul] at hprod
    linarith [hfwd_pos i]
  have hright : Function.RightInverse invFun fwdFun := fun k ↦ by
    by_contra hne
    have hpos := hfwd_pos (invFun k)
    rw [hinv_eval k, lpStdBasis_apply_of_ne hne] at hpos
    exact lt_irrefl 0 hpos
  let π : Equiv.Perm E := ⟨fwdFun, invFun, hleft, hright⟩
  have hbasis : ∀ i : E, P.eval (lpStdBasis E i) = lpStdBasis E (π i) := fun i ↦
    (congrArg (fun j ↦ P.eval (lpStdBasis E j)) (hleft i).symm).trans (hinv_eval (fwdFun i))
  exact P.isPermVolterra_iff.mpr
    ⟨π.symm, P.isPermVolterraFor_symm_of_isOrthogonalityPreserving_of_eval_lpStdBasis hop hbasis⟩

/-! ### 2. Finite-dimensional three-way equivalence -/

private lemma surjOn_of_reindexOut_surjOn {E : Type*} {P : HereditaryMatrix E}
    {σ : Equiv.Perm E}
    (hsurj : Set.SurjOn (P.reindexOut σ).eval (lpSimplex E) (lpSimplex E)) :
    Set.SurjOn P.eval (lpSimplex E) (lpSimplex E) := by
  intro y hy
  obtain ⟨x, hx, hPx⟩ := hsurj (lpPushforward_mapsTo_lpSimplex σ.injective hy)
  refine ⟨x, hx, ?_⟩
  ext k
  have hk := congrArg (fun z : lp (fun _ : E ↦ ℝ) 1 ↦ z (σ k)) hPx
  simpa only [P.reindexOut_eval σ x (σ k), Equiv.symm_apply_apply,
    lpPushforward_apply_self σ.injective y k] using hk

/-- Every Volterra DQSO on a finite state space `E` is surjective onto `lpSimplex E`. -/
theorem surjOn_lpSimplex_of_isVolterra_finite {E : Type*} [Finite E]
    {P : HereditaryMatrix E} (hP : P.IsVolterra) :
    Set.SurjOn P.eval (lpSimplex E) (lpSimplex E) := by
  refine surjOn_lpSimplex_of_support_subset P.continuous_eval.continuousOn P.mapsTo_lpSimplex ?_
  intro x hx k hxk
  by_contra hne
  exact (P.isVolterra_iff_support_subset.mp hP x hx hne) hxk

/-- Every permuted-Volterra DQSO on a finite state space `E` is surjective onto `lpSimplex E`. -/
theorem surjOn_lpSimplex_of_isPermVolterra_finite {E : Type*} [Finite E]
    {P : HereditaryMatrix E} (hP : P.IsPermVolterra) :
    Set.SurjOn P.eval (lpSimplex E) (lpSimplex E) := by
  obtain ⟨σ, hσ⟩ := P.isPermVolterra_iff.mp hP
  exact surjOn_of_reindexOut_surjOn
    (surjOn_lpSimplex_of_isVolterra_finite ((P.reindexOut_isVolterra_iff σ).mpr hσ))

/-- On a finite state space `E`, orthogonality preservation on `lpSimplex E`, surjectivity on
`lpSimplex E`, and permuted-Volterra structure are mutually equivalent for any DQSO. -/
theorem tfae_finite {E : Type*} [Finite E] (P : HereditaryMatrix E) :
    List.TFAE
      [ P.IsOrthogonalityPreserving,
        Set.SurjOn P.eval (lpSimplex E) (lpSimplex E),
        P.IsPermVolterra ] := by
  tfae_have 3 → 1 := fun hP ↦ hP.isOrthogonalityPreserving
  tfae_have 3 → 2 := fun hP ↦ surjOn_lpSimplex_of_isPermVolterra_finite hP
  tfae_have 1 → 3 := by
    intro hop
    have hop_fn := P.isOrthogonalityPreserving_iff.mp hop
    let g : E → E := fun i ↦
      (exists_pos_of_mem_lpSimplex (P.mapsTo_lpSimplex (lpStdBasis_mem_lpSimplex i))).choose
    have hg : ∀ i : E, 0 < P.eval (lpStdBasis E i) (g i) := fun i ↦
      (exists_pos_of_mem_lpSimplex (P.mapsTo_lpSimplex (lpStdBasis_mem_lpSimplex i))).choose_spec
    have hg_inj : Function.Injective g := by
      intro i j hij
      by_contra hne
      have horth := hop_fn (lpStdBasis_mem_lpSimplex i) (lpStdBasis_mem_lpSimplex j)
        (areSupportOrthogonal_lpStdBasis_iff.mpr hne)
      rw [areSupportOrthogonal_iff_forall_mul_eq_zero] at horth
      have hgj : 0 < P.eval (lpStdBasis E j) (g i) := hij ▸ hg j
      nlinarith [horth (g i), hg i]
    let π : Equiv.Perm E := Equiv.ofBijective g ⟨hg_inj, Finite.surjective_of_injective hg_inj⟩
    have hπ_apply : ∀ i : E, π i = g i := fun _ ↦ rfl
    have hzero_ne : ∀ (i k : E), k ≠ π i → P.eval (lpStdBasis E i) k = 0 := fun i k hk ↦ by
      let m : E := π.symm k
      have hm_ne : m ≠ i := fun hmi ↦ hk (by rw [← hmi, π.apply_symm_apply])
      have horth := hop_fn (lpStdBasis_mem_lpSimplex i) (lpStdBasis_mem_lpSimplex m)
        (areSupportOrthogonal_lpStdBasis_iff.mpr hm_ne.symm)
      rw [areSupportOrthogonal_iff_forall_mul_eq_zero] at horth
      have hpos_m : 0 < P.eval (lpStdBasis E m) k := by
        simpa only [m, ← hπ_apply, Equiv.apply_symm_apply] using hg m
      rcases mul_eq_zero.mp (horth k) with h0 | hm0
      · exact h0
      · linarith
    have hbasis : ∀ i : E, P.eval (lpStdBasis E i) = lpStdBasis E (π i) := fun i ↦ by
      have hsum := (mem_lpSimplex_iff.mp (P.mapsTo_lpSimplex (lpStdBasis_mem_lpSimplex i))).2
      rw [tsum_eq_single (π i) (fun k hk ↦ hzero_ne i k hk), P.eval_lpStdBasis_apply] at hsum
      exact eval_lpStdBasis_eq_of_coeff_diag_eq_one hsum
    exact P.isPermVolterra_iff.mpr
      ⟨π.symm, P.isPermVolterraFor_symm_of_isOrthogonalityPreserving_of_eval_lpStdBasis hop hbasis⟩
  tfae_have 2 → 3 := by
    intro hsurj
    let invFun : E → E := fun k ↦ (P.exists_diag_eq_one_of_surjOn hsurj k).choose
    have hinv_eval : ∀ k : E, P.eval (lpStdBasis E (invFun k)) = lpStdBasis E k := fun k ↦
      eval_lpStdBasis_eq_of_coeff_diag_eq_one (P.exists_diag_eq_one_of_surjOn hsurj k).choose_spec
    have hinv_inj : Function.Injective invFun := fun k₁ k₂ hk ↦
      lpStdBasis_injective E ((hinv_eval k₁).symm.trans
        ((congrArg (fun j ↦ P.eval (lpStdBasis E j)) hk).trans (hinv_eval k₂)))
    let σ : Equiv.Perm E :=
      Equiv.ofBijective invFun ⟨hinv_inj, Finite.surjective_of_injective hinv_inj⟩
    have hbasis : ∀ i : E, P.eval (lpStdBasis E i) = lpStdBasis E (σ.symm i) := fun i ↦
      (congrArg (fun j ↦ P.eval (lpStdBasis E j)) (σ.apply_symm_apply i).symm).trans
        (hinv_eval (σ.symm i))
    exact P.isPermVolterra_iff.mpr
      ⟨σ.symm.symm, P.isPermVolterraFor_symm_of_surjOn_of_eval_lpStdBasis hsurj hbasis⟩
  tfae_finish

/-- On a finite state space `E`, a DQSO is orthogonality preserving on `lpSimplex E` if and only if
it is surjective on `lpSimplex E`. -/
theorem isOrthogonalityPreserving_iff_surjOn_finite {E : Type*} [Finite E]
    (P : HereditaryMatrix E) :
    P.IsOrthogonalityPreserving ↔ Set.SurjOn P.eval (lpSimplex E) (lpSimplex E) :=
  (P.tfae_finite).out 1 2

/-- On a finite state space `E`, a DQSO is surjective on `lpSimplex E` if and only if it is
permuted-Volterra. -/
theorem surjOn_iff_isPermVolterra_finite {E : Type*} [Finite E] (P : HereditaryMatrix E) :
    Set.SurjOn P.eval (lpSimplex E) (lpSimplex E) ↔ P.IsPermVolterra :=
  (P.tfae_finite).out 2 3

/-- On a finite state space `E`, a DQSO is orthogonality preserving on `lpSimplex E` if and only if
it is permuted-Volterra. -/
theorem isOrthogonalityPreserving_iff_isPermVolterra_finite {E : Type*} [Finite E]
    (P : HereditaryMatrix E) :
    P.IsOrthogonalityPreserving ↔ P.IsPermVolterra :=
  (P.tfae_finite).out 1 3

/-! ### 3. Infinite-dimensional Volterra surjectivity on countable state spaces -/

private lemma summable_and_tsum_compl_finset {E : Type*} {f : E → ℝ} (hf : Summable f)
    (F : Finset E) [DecidablePred (· ∈ F)] :
    Summable (fun i : E ↦ if i ∈ F then 0 else f i) ∧
      (∑' i : E, f i) = (∑ i ∈ F, f i) + ∑' i : E, if i ∈ F then 0 else f i := by
  have hin : Summable (fun i : E ↦ if i ∈ F then f i else 0) :=
    summable_of_ne_finset_zero (s := F) fun i hi ↦ by split_ifs; rfl
  have hout : Summable (fun i : E ↦ if i ∈ F then 0 else f i) := by
    have heq : (fun i : E ↦ if i ∈ F then 0 else f i) = fun i ↦ f i - if i ∈ F then f i else 0 := by
      ext i; split_ifs <;> ring
    exact heq ▸ hf.sub hin
  refine ⟨hout, ?_⟩
  have hadd : ∀ i : E, f i = (if i ∈ F then f i else 0) + if i ∈ F then 0 else f i :=
    fun i ↦ by split_ifs <;> ring
  rw [tsum_congr hadd, hin.tsum_add hout, tsum_eq_sum (s := F) fun i hi ↦ by split_ifs; rfl]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by split_ifs; rfl

/-- Skew-symmetric partial-sum bound for a Volterra DQSO on `lpSimplex E`: for every finite subset
`F : Finset E` and `u ∈ lpSimplex E`,
`∑ k ∈ F, P.eval u k ≤ (∑ k ∈ F, u k) * (2 - ∑ k ∈ F, u k)`. -/
theorem IsVolterra.sum_eval_le {E : Type*} {P : HereditaryMatrix E} (hP : P.IsVolterra)
    {u : lp (fun _ : E ↦ ℝ) 1} (hu : u ∈ lpSimplex E) (F : Finset E) :
    ∑ k ∈ F, P.eval u k ≤ (∑ k ∈ F, u k) * (2 - ∑ k ∈ F, u k) := by
  classical
  have hP_refl : P.IsPermVolterraFor (Equiv.refl E) := P.isPermVolterraFor_refl_iff.mpr hP
  have hu_simp := mem_lpSimplex_iff.mp hu
  obtain ⟨hu_out_sum, hu_split⟩ := summable_and_tsum_compl_finset (summable_lp_one u) F
  have hu_out_tsum : (∑' i : E, if i ∈ F then 0 else u i) = 1 - ∑ i ∈ F, u i := by
    linarith [hu_split, hu_simp.2]
  have hcoord : ∀ k ∈ F,
      P.eval u k ≤
        u k * (2 - ∑ i ∈ F, u i) + ∑ i ∈ F, P.volterraSkew k i * u k * u i := by
    intro k _
    have hskew := hP_refl.eval_eq_skew hu k
    simp only [Equiv.refl_apply, permVolterraSkew_refl] at hskew
    have hax_sum : Summable (fun i : E ↦ P.volterraSkew k i * u i) :=
      ((summable_abs_lp_one u).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun i ↦ by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg (u i)) (P.abs_volterraSkew_le_one k i)).of_abs
    obtain ⟨hax_out_sum, hax_split⟩ := summable_and_tsum_compl_finset hax_sum F
    have hax_out_le :
        (∑' i : E, if i ∈ F then 0 else P.volterraSkew k i * u i) ≤ 1 - ∑ i ∈ F, u i := by
      rw [← hu_out_tsum]
      refine hax_out_sum.tsum_le_tsum (fun i ↦ ?_) hu_out_sum
      split_ifs
      · exact le_rfl
      · exact mul_le_of_le_one_left (hu_simp.1 i)
          ((le_abs_self _).trans (P.abs_volterraSkew_le_one k i))
    rw [hskew]
    calc
      u k * (1 + ∑' i : E, P.volterraSkew k i * u i)
        ≤ u k * ((2 - ∑ i ∈ F, u i) + ∑ i ∈ F, P.volterraSkew k i * u i) :=
          mul_le_mul_of_nonneg_left (by linarith [hax_split, hax_out_le]) (hu_simp.1 k)
      _ = u k * (2 - ∑ i ∈ F, u i) + ∑ i ∈ F, P.volterraSkew k i * u k * u i := by
          rw [mul_add, Finset.mul_sum]
          exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hskew_cancel : (∑ k ∈ F, ∑ i ∈ F, P.volterraSkew k i * u k * u i) = 0 := by
    have hanti :
        (∑ k ∈ F, ∑ i ∈ F, P.volterraSkew k i * u k * u i) =
          - ∑ k ∈ F, ∑ i ∈ F, P.volterraSkew k i * u k * u i := by
      calc
        ∑ k ∈ F, ∑ i ∈ F, P.volterraSkew k i * u k * u i
          = ∑ i ∈ F, ∑ k ∈ F, P.volterraSkew k i * u k * u i := Finset.sum_comm
        _ = ∑ k ∈ F, ∑ i ∈ F, (- P.volterraSkew k i * u k * u i) :=
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
              have hsw := hP_refl.permVolterraSkew_swap i k
              simp only [permVolterraSkew_refl] at hsw
              rw [hsw]; ring
        _ = - ∑ k ∈ F, ∑ i ∈ F, P.volterraSkew k i * u k * u i := by
            simp [Finset.sum_neg_distrib]
    linarith
  calc
    ∑ k ∈ F, P.eval u k
      ≤ ∑ k ∈ F, (u k * (2 - ∑ i ∈ F, u i) + ∑ i ∈ F, P.volterraSkew k i * u k * u i) :=
        Finset.sum_le_sum hcoord
    _ = (∑ k ∈ F, u k) * (2 - ∑ k ∈ F, u k) +
          ∑ k ∈ F, ∑ i ∈ F, P.volterraSkew k i * u k * u i := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = (∑ k ∈ F, u k) * (2 - ∑ k ∈ F, u k) := by rw [hskew_cancel, add_zero]

private noncomputable def truncNat {P : HereditaryMatrix ℕ} (hP : P.IsVolterra) (n : ℕ) :
    HereditaryMatrix (Fin (n + 1)) where
  coeff i j k := P.coeff i.1 j.1 k.1
  nonneg i j k := P.nonneg i.1 j.1 k.1
  symm i j k := P.symm i.1 j.1 k.1
  summable _ _ := (hasSum_fintype _).summable
  tsum_eq_one i j := by
    have hP_fn := P.isVolterra_iff.mp hP
    rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun k ↦ P.coeff i.1 j.1 k) (n + 1)]
    have hsum := P.tsum_eq_one i.1 j.1
    rw [tsum_eq_sum (s := Finset.range (n + 1))] at hsum
    · exact hsum
    · intro m hm
      rw [Finset.mem_range, not_lt] at hm
      exact hP_fn i.1 j.1 m (by omega) (by omega)

private lemma truncNat_isVolterra {P : HereditaryMatrix ℕ} (hP : P.IsVolterra) (n : ℕ) :
    (truncNat hP n).IsVolterra :=
  (truncNat hP n).isVolterra_iff.mpr fun i j k hki hkj ↦
    (P.isVolterra_iff.mp hP) i.1 j.1 k.1 (Fin.val_injective.ne hki) (Fin.val_injective.ne hkj)

private lemma eval_lpPushforward_truncNat {P : HereditaryMatrix ℕ} (hP : P.IsVolterra)
    (n : ℕ) {z : lp (fun _ : Fin (n + 1) ↦ ℝ) 1} (hz : z ∈ lpSimplex (Fin (n + 1))) :
    P.eval (lpPushforward Fin.val_injective z) =
      lpPushforward Fin.val_injective ((truncNat hP n).eval z) := by
  let x : lp (fun _ : ℕ ↦ ℝ) 1 := lpPushforward Fin.val_injective z
  have hx : x ∈ lpSimplex ℕ := lpPushforward_mapsTo_lpSimplex Fin.val_injective hz
  ext m
  by_cases hm : m < n + 1
  · let k : Fin (n + 1) := ⟨m, hm⟩
    change P.eval x k.1 = lpPushforward Fin.val_injective ((truncNat hP n).eval z) k.1
    rw [lpPushforward_apply_self, P.eval_eq_tsum_prod, (truncNat hP n).eval_eq_tsum_prod]
    let α2 : Fin (n + 1) × Fin (n + 1) → ℕ × ℕ := Prod.map Fin.val Fin.val
    have hα2 : Function.Injective α2 := Fin.val_injective.prodMap Fin.val_injective
    have hfun : (fun p : ℕ × ℕ ↦ P.coeff p.1 p.2 k.1 * x p.1 * x p.2) =
        Function.extend α2
          (fun q : Fin (n + 1) × Fin (n + 1) ↦ P.coeff q.1.1 q.2.1 k.1 * z q.1 * z q.2) 0 := by
      ext ⟨a, b⟩
      by_cases hp : (a, b) ∈ Set.range α2
      · obtain ⟨⟨i, j⟩, hij⟩ := hp
        cases hij
        change P.coeff i.1 j.1 k.1 * lpPushforward Fin.val_injective z i.1 *
            lpPushforward Fin.val_injective z j.1 =
          Function.extend α2
            (fun q : Fin (n + 1) × Fin (n + 1) ↦ P.coeff q.1.1 q.2.1 k.1 * z q.1 * z q.2) 0
            (α2 (i, j))
        rw [hα2.extend_apply, lpPushforward_apply_self, lpPushforward_apply_self]
      · rw [Function.extend_apply' _ _ _ hp, Pi.zero_apply]
        by_cases ha : a ∈ Set.range (Fin.val : Fin (n + 1) → ℕ)
        · obtain ⟨i, rfl⟩ := ha
          have hb : b ∉ Set.range (Fin.val : Fin (n + 1) → ℕ) :=
            fun ⟨j, hj⟩ ↦ hp ⟨(i, j), by simp [α2, hj]⟩
          rw [lpPushforward_apply_of_not_mem_range Fin.val_injective z hb, mul_zero]
        · rw [lpPushforward_apply_of_not_mem_range Fin.val_injective z ha, mul_zero, zero_mul]
    rw [hfun, tsum_extend_zero hα2]
    rfl
  · have hm_not : m ∉ Set.range (Fin.val : Fin (n + 1) → ℕ) := fun ⟨k, hk⟩ ↦ hm (hk ▸ k.2)
    rw [lpPushforward_apply_of_not_mem_range Fin.val_injective _ hm_not]
    by_contra hne
    exact (P.isVolterra_iff_support_subset.mp hP x hx hne)
      (lpPushforward_apply_of_not_mem_range Fin.val_injective z hm_not)

private lemma surjOn_lpSimplex_of_isVolterra_nat {P : HereditaryMatrix ℕ} (hP : P.IsVolterra) :
    Set.SurjOn P.eval (lpSimplex ℕ) (lpSimplex ℕ) := by
  intro y hy
  obtain ⟨m₀, hym₀⟩ := exists_pos_of_mem_lpSimplex hy
  have hy_simp := mem_lpSimplex_iff.mp hy
  let N : ℕ → ℕ := fun m ↦ m + m₀
  let s : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range (N m + 1), y k
  have hs_pos : ∀ m : ℕ, 0 < s m := fun m ↦
    lt_of_lt_of_le hym₀ (Finset.single_le_sum (fun k _ ↦ hy_simp.1 k)
      (Finset.mem_range.mpr (by dsimp [N]; omega)))
  have hs_tendsto : Tendsto s atTop (𝓝 1) := by
    have hhas : HasSum (y : ℕ → ℝ) 1 := hy_simp.2 ▸ (summable_lp_one y).hasSum
    exact hhas.tendsto_sum_nat.comp
      (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun m hm ↦ by dsimp [N]; omega⟩)
  let w : ∀ m : ℕ, lp (fun _ : Fin (N m + 1) ↦ ℝ) 1 := fun m ↦
    ⟨fun k ↦ (s m)⁻¹ * y k.1, (memℓp_zero (Set.toFinite _)).of_exponent_ge zero_le⟩
  have hw_mem : ∀ m : ℕ, w m ∈ lpSimplex (Fin (N m + 1)) := fun m ↦ by
    rw [mem_lpSimplex_iff, tsum_fintype]
    refine ⟨fun k ↦ mul_nonneg (inv_nonneg.mpr (hs_pos m).le) (hy_simp.1 k.1), ?_⟩
    change ∑ k : Fin (N m + 1), (s m)⁻¹ * y k.1 = 1
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ y k) (N m + 1)]
    exact inv_mul_cancel₀ (hs_pos m).ne'
  have hz_ex : ∀ m : ℕ, ∃ z ∈ lpSimplex (Fin (N m + 1)), (truncNat hP (N m)).eval z = w m :=
    fun m ↦ surjOn_lpSimplex_of_isVolterra_finite (truncNat_isVolterra hP (N m)) (hw_mem m)
  let z : ∀ m : ℕ, lp (fun _ : Fin (N m + 1) ↦ ℝ) 1 := fun m ↦ (hz_ex m).choose
  have hz_mem : ∀ m : ℕ, z m ∈ lpSimplex (Fin (N m + 1)) := fun m ↦ (hz_ex m).choose_spec.1
  let xSeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun m ↦ lpPushforward Fin.val_injective (z m)
  let ySeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun m ↦ lpPushforward Fin.val_injective (w m)
  have hxSeq_mem : ∀ m : ℕ, xSeq m ∈ lpSimplex ℕ :=
    fun m ↦ lpPushforward_mapsTo_lpSimplex Fin.val_injective (hz_mem m)
  have hySeq_mem : ∀ m : ℕ, ySeq m ∈ lpSimplex ℕ :=
    fun m ↦ lpPushforward_mapsTo_lpSimplex Fin.val_injective (hw_mem m)
  have hPxSeq : ∀ m : ℕ, P.eval (xSeq m) = ySeq m := fun m ↦ by
    dsimp only [xSeq, ySeq]
    rw [eval_lpPushforward_truncNat hP (N m) (hz_mem m), (hz_ex m).choose_spec.2]
  have hySeq_tendsto : Tendsto ySeq atTop (𝓝 y) := by
    refine (tendsto_lpSimplex_iff_forall_tendsto hySeq_mem hy).mpr fun k ↦ ?_
    have hev : ∀ᶠ m : ℕ in atTop, ySeq m k = (s m)⁻¹ * y k :=
      eventually_atTop.mpr ⟨k, fun m hm ↦
        lpPushforward_apply_self Fin.val_injective (w m) ⟨k, by dsimp [N]; omega⟩⟩
    have hlim : Tendsto (fun m : ℕ ↦ (s m)⁻¹ * y k) atTop (𝓝 (y k)) := by
      simpa using (hs_tendsto.inv₀ one_ne_zero).mul_const (y k)
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  obtain ⟨xLim, hxLim_K, φ, hφ, hxLim_conv⟩ :=
    (isCompact_univ_pi fun _ : ℕ ↦ isCompact_Icc).tendsto_subseq
      (x := fun m : ℕ ↦ (xSeq m : ℕ → ℝ)) fun m k _ ↦
        ⟨(mem_lpSimplex_iff.mp (hxSeq_mem m)).1 k, apply_le_one_of_mem_lpSimplex (hxSeq_mem m) k⟩
  have hx_coord : ∀ k : ℕ, Tendsto (fun m ↦ xSeq (φ m) k) atTop (𝓝 (xLim k)) :=
    tendsto_pi_nhds.mp hxLim_conv
  have hxLim_nn : ∀ k : ℕ, 0 ≤ xLim k := fun k ↦ (hxLim_K k (Set.mem_univ k)).1
  have hxLim_sum_le : ∀ F : Finset ℕ, ∑ k ∈ F, xLim k ≤ 1 := fun F ↦
    le_of_tendsto' (tendsto_finsetSum F fun k _ ↦ hx_coord k) fun m ↦
      ((summable_lp_one (xSeq (φ m))).sum_le_tsum F
        fun k _ ↦ (mem_lpSimplex_iff.mp (hxSeq_mem (φ m))).1 k).trans_eq
        (mem_lpSimplex_iff.mp (hxSeq_mem (φ m))).2
  let x : lp (fun _ : ℕ ↦ ℝ) 1 := ⟨xLim, memℓp_gen' (C := 1) fun F ↦ by
    simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (hxLim_nn _)] using hxLim_sum_le F⟩
  let stot : ℝ := ∑' k : ℕ, x k
  have hstot_le : stot ≤ 1 := (summable_lp_one x).tsum_le_of_sum_le hxLim_sum_le
  have hy_coord : ∀ k : ℕ, Tendsto (fun m ↦ ySeq (φ m) k) atTop (𝓝 (y k)) :=
    fun k ↦ ((tendsto_lpSimplex_iff_forall_tendsto hySeq_mem hy).mp hySeq_tendsto k).comp
      hφ.tendsto_atTop
  have hy_part_le : ∀ K : ℕ, ∑ k ∈ Finset.range K, y k ≤ stot * (2 - stot) := fun K ↦ by
    have hlhs := tendsto_finsetSum (Finset.range K) fun k _ ↦ hy_coord k
    have hrhs_sum : Tendsto (fun m ↦ ∑ k ∈ Finset.range K, xSeq (φ m) k)
        atTop (𝓝 (∑ k ∈ Finset.range K, x k)) :=
      tendsto_finsetSum (Finset.range K) fun k _ ↦ hx_coord k
    have hrhs := hrhs_sum.mul ((tendsto_const_nhds (x := (2 : ℝ))).sub hrhs_sum)
    have hstep_m : ∀ m : ℕ, ∑ k ∈ Finset.range K, ySeq (φ m) k ≤
        (∑ k ∈ Finset.range K, xSeq (φ m) k) * (2 - ∑ k ∈ Finset.range K, xSeq (φ m) k) :=
      fun m ↦ by rw [← hPxSeq (φ m)]; exact hP.sum_eval_le (hxSeq_mem (φ m)) (Finset.range K)
    have hstep := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep_m)
    have hF_le : ∑ k ∈ Finset.range K, x k ≤ stot :=
      (summable_lp_one x).sum_le_tsum (Finset.range K) fun k _ ↦ hxLim_nn k
    have hF_nn : 0 ≤ ∑ k ∈ Finset.range K, x k :=
      Finset.sum_nonneg fun k _ ↦ hxLim_nn k
    nlinarith
  have hy_has : HasSum (y : ℕ → ℝ) 1 := hy_simp.2 ▸ (summable_lp_one y).hasSum
  have hstot_ge : 1 ≤ stot * (2 - stot) := le_of_tendsto' hy_has.tendsto_sum_nat hy_part_le
  have hx_mem : x ∈ lpSimplex ℕ := mem_lpSimplex_iff.mpr ⟨hxLim_nn, by nlinarith⟩
  have hx_tendsto : Tendsto (xSeq ∘ φ) atTop (𝓝 x) :=
    (tendsto_lpSimplex_iff_forall_tendsto (fun m ↦ hxSeq_mem (φ m)) hx_mem).mpr hx_coord
  have hPx_tendsto : Tendsto (fun m ↦ P.eval (xSeq (φ m))) atTop (𝓝 (P.eval x)) :=
    (P.continuous_eval.tendsto x).comp hx_tendsto
  have hy_subseq : Tendsto (fun m ↦ P.eval (xSeq (φ m))) atTop (𝓝 y) := by
    simpa only [Function.comp_def, hPxSeq] using hySeq_tendsto.comp hφ.tendsto_atTop
  exact ⟨x, hx_mem, tendsto_nhds_unique hPx_tendsto hy_subseq⟩

private noncomputable def reindexEquiv {E F : Type*} (P : HereditaryMatrix E) (e : E ≃ F) :
    HereditaryMatrix F where
  coeff a b c := P.coeff (e.symm a) (e.symm b) (e.symm c)
  nonneg a b c := P.nonneg (e.symm a) (e.symm b) (e.symm c)
  symm a b c := P.symm (e.symm a) (e.symm b) (e.symm c)
  summable a b := (P.summable (e.symm a) (e.symm b)).comp_injective e.symm.injective
  tsum_eq_one a b :=
    (e.symm.tsum_eq (P.coeff (e.symm a) (e.symm b))).trans (P.tsum_eq_one (e.symm a) (e.symm b))

private lemma reindexEquiv_isVolterra {E F : Type*} {P : HereditaryMatrix E}
    (hP : P.IsVolterra) (e : E ≃ F) :
    (P.reindexEquiv e).IsVolterra :=
  (P.reindexEquiv e).isVolterra_iff.mpr fun a b c hca hcb ↦
    (P.isVolterra_iff.mp hP) (e.symm a) (e.symm b) (e.symm c)
      (e.symm.injective.ne hca) (e.symm.injective.ne hcb)

private lemma eval_reindexEquiv {E F : Type*} (P : HereditaryMatrix E) (e : E ≃ F)
    (u : lp (fun _ : F ↦ ℝ) 1) (k : E) :
    P.eval (lpPushforward e.symm.injective u) k = (P.reindexEquiv e).eval u (e k) := by
  rw [P.eval_eq_tsum_prod, (P.reindexEquiv e).eval_eq_tsum_prod,
    ← (e.symm.prodCongr e.symm).tsum_eq]
  exact tsum_congr fun ⟨a, b⟩ ↦ by
    simp only [Equiv.prodCongr_apply, Prod.map_apply, reindexEquiv, Equiv.symm_apply_apply,
      lpPushforward_apply_self]

/-- Every Volterra DQSO on a countable state space `E` (finite or countably infinite) is surjective
onto `lpSimplex E`. -/
theorem surjOn_lpSimplex_of_isVolterra {E : Type*} [Countable E]
    {P : HereditaryMatrix E} (hP : P.IsVolterra) :
    Set.SurjOn P.eval (lpSimplex E) (lpSimplex E) := by
  rcases finite_or_infinite E with hfin | hinf
  · exact surjOn_lpSimplex_of_isVolterra_finite hP
  · obtain ⟨e⟩ : Nonempty (E ≃ ℕ) := nonempty_equiv_of_countable
    have hsurj_nat := surjOn_lpSimplex_of_isVolterra_nat (reindexEquiv_isVolterra hP e)
    intro y hy
    obtain ⟨u, hu, hPu⟩ := hsurj_nat (lpPushforward_mapsTo_lpSimplex e.injective hy)
    refine ⟨lpPushforward e.symm.injective u,
      lpPushforward_mapsTo_lpSimplex e.symm.injective hu, ?_⟩
    ext k
    rw [eval_reindexEquiv P e u k]
    simpa only [lpPushforward_apply_self e.injective y k] using
      congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 1 ↦ z (e k)) hPu

/-- Every permuted-Volterra DQSO on a countable state space `E` (finite or countably infinite) is
surjective onto `lpSimplex E`. -/
theorem surjOn_lpSimplex_of_isPermVolterra {E : Type*} [Countable E]
    {P : HereditaryMatrix E} (hP : P.IsPermVolterra) :
    Set.SurjOn P.eval (lpSimplex E) (lpSimplex E) := by
  obtain ⟨σ, hσ⟩ := P.isPermVolterra_iff.mp hP
  exact surjOn_of_reindexOut_surjOn
    (surjOn_lpSimplex_of_isVolterra ((P.reindexOut_isVolterra_iff σ).mpr hσ))

/-! ### 4. Basis-permutation equivalence, Volterra subsequences, and separations -/

/-- Four-way equivalence for a DQSO on a countable state space `E` that permutes the standard basis
via `π : Equiv.Perm E`: surjectivity on `lpSimplex E`, orthogonality preservation on `lpSimplex E`,
`π.symm`-Volterra structure, and permuted-Volterra structure are mutually equivalent. -/
theorem tfae_of_eval_lpStdBasis {E : Type*} [Countable E] {P : HereditaryMatrix E}
    {π : Equiv.Perm E} (hbasis : ∀ i : E, P.eval (lpStdBasis E i) = lpStdBasis E (π i)) :
    List.TFAE
      [ Set.SurjOn P.eval (lpSimplex E) (lpSimplex E),
        P.IsOrthogonalityPreserving,
        P.IsPermVolterraFor π.symm,
        P.IsPermVolterra ] := by
  tfae_have 1 → 3 := fun hsurj ↦ P.isPermVolterraFor_symm_of_surjOn_of_eval_lpStdBasis hsurj hbasis
  tfae_have 2 → 3 := fun hop ↦
    P.isPermVolterraFor_symm_of_isOrthogonalityPreserving_of_eval_lpStdBasis hop hbasis
  tfae_have 3 → 4 := fun hP ↦ P.isPermVolterra_iff.mpr ⟨π.symm, hP⟩
  tfae_have 4 → 3 := by
    intro hP
    obtain ⟨σ, hσ⟩ := P.isPermVolterra_iff.mp hP
    rwa [hσ.eq_symm_of_eval_lpStdBasis hbasis] at hσ
  tfae_have 3 → 2 := fun hP ↦ hP.isOrthogonalityPreserving
  tfae_have 3 → 1 := fun hP ↦
    surjOn_lpSimplex_of_isPermVolterra (P.isPermVolterra_iff.mpr ⟨π.symm, hP⟩)
  tfae_finish

/-- For a DQSO on a countable state space `E` permuting the standard basis via `π`, surjectivity on
`lpSimplex E` is equivalent to orthogonality preservation on `lpSimplex E`. -/
theorem surjOn_iff_isOrthogonalityPreserving_of_eval_lpStdBasis {E : Type*} [Countable E]
    {P : HereditaryMatrix E} {π : Equiv.Perm E}
    (hbasis : ∀ i : E, P.eval (lpStdBasis E i) = lpStdBasis E (π i)) :
    Set.SurjOn P.eval (lpSimplex E) (lpSimplex E) ↔ P.IsOrthogonalityPreserving :=
  (P.tfae_of_eval_lpStdBasis hbasis).out 1 2

/-- For a DQSO on a countable state space `E` permuting the standard basis via `π`, surjectivity on
`lpSimplex E` is equivalent to `π.symm`-Volterra structure. -/
theorem surjOn_iff_isPermVolterraFor_symm_of_eval_lpStdBasis {E : Type*} [Countable E]
    {P : HereditaryMatrix E} {π : Equiv.Perm E}
    (hbasis : ∀ i : E, P.eval (lpStdBasis E i) = lpStdBasis E (π i)) :
    Set.SurjOn P.eval (lpSimplex E) (lpSimplex E) ↔ P.IsPermVolterraFor π.symm :=
  (P.tfae_of_eval_lpStdBasis hbasis).out 1 3

/-- For a DQSO on a countable state space `E` permuting the standard basis via `π`, surjectivity on
`lpSimplex E` is equivalent to permuted-Volterra structure. -/
theorem surjOn_iff_isPermVolterra_of_eval_lpStdBasis {E : Type*} [Countable E]
    {P : HereditaryMatrix E} {π : Equiv.Perm E}
    (hbasis : ∀ i : E, P.eval (lpStdBasis E i) = lpStdBasis E (π i)) :
    Set.SurjOn P.eval (lpSimplex E) (lpSimplex E) ↔ P.IsPermVolterra :=
  (P.tfae_of_eval_lpStdBasis hbasis).out 1 4

/-- For a DQSO on a countable state space `E` permuting the standard basis via `π`, orthogonality
preservation on `lpSimplex E` is equivalent to permuted-Volterra structure. -/
theorem isOrthogonalityPreserving_iff_isPermVolterra_of_eval_lpStdBasis {E : Type*} [Countable E]
    {P : HereditaryMatrix E} {π : Equiv.Perm E}
    (hbasis : ∀ i : E, P.eval (lpStdBasis E i) = lpStdBasis E (π i)) :
    P.IsOrthogonalityPreserving ↔ P.IsPermVolterra :=
  (P.tfae_of_eval_lpStdBasis hbasis).out 2 4

/-- Under the Volterra-subsequence condition `P.coeff (α n) (α m) k = 0` for `k ∉ {n, m}`, every
diagonal entry `P.coeff (α n) (α n) n` equals `1`. -/
theorem coeff_subseq_diag_eq_one {E : Type*} (P : HereditaryMatrix E) {α : E → E}
    (h : ∀ n m k : E, k ≠ n → k ≠ m → P.coeff (α n) (α m) k = 0) (n : E) :
    P.coeff (α n) (α n) n = 1 := by
  have hPv : (P.pullback α).IsPermVolterraFor (Equiv.refl E) :=
    ((P.pullback α).isPermVolterraFor_iff (Equiv.refl E)).mpr fun a b k hka hkb ↦ by
      rw [P.pullback_coeff]; exact h a b k hka hkb
  simpa only [Equiv.refl_apply, P.pullback_coeff] using hPv.coeff_diag_eq_one n

/-- Any map `α : E → E` along which `P.pullback α` is Volterra (`P.coeff (α n) (α m) k = 0` for
`k ≠ n` and `k ≠ m`) is automatically injective. -/
theorem injective_of_pullback_isVolterra {E : Type*} (P : HereditaryMatrix E) {α : E → E}
    (h : ∀ n m k : E, k ≠ n → k ≠ m → P.coeff (α n) (α m) k = 0) :
    Function.Injective α := by
  intro n m hnm
  by_contra hne
  have h0 : P.coeff (α n) (α n) m = 0 := h n n m (Ne.symm hne) (Ne.symm hne)
  have h1 : P.coeff (α m) (α m) m = 1 := P.coeff_subseq_diag_eq_one h m
  rw [hnm] at h0
  exact one_ne_zero (h1.symm.trans h0)

/-- On a countable state space `E`, if `P` admits a map `α : E → E` satisfying the
Volterra-subsequence condition `P.coeff (α n) (α m) k = 0` whenever `k ≠ n` and `k ≠ m`, then `P`
is surjective onto `lpSimplex E`. -/
theorem surjOn_lpSimplex_of_subseq_volterra {E : Type*} [Countable E]
    {P : HereditaryMatrix E} {α : E → E}
    (h : ∀ n m k : E, k ≠ n → k ≠ m → P.coeff (α n) (α m) k = 0) :
    Set.SurjOn P.eval (lpSimplex E) (lpSimplex E) := by
  have hα : Function.Injective α := P.injective_of_pullback_isVolterra h
  have hPv : (P.pullback α).IsVolterra := (P.pullback α).isVolterra_iff.mpr fun a b k hka hkb ↦ by
    rw [P.pullback_coeff]; exact h a b k hka hkb
  intro y hy
  obtain ⟨u, hu, hPu⟩ := surjOn_lpSimplex_of_isVolterra hPv hy
  exact ⟨lpPushforward hα u, lpPushforward_mapsTo_lpSimplex hα hu,
    (P.eval_lpPushforward hα u).trans hPu⟩

end HereditaryMatrix

private noncomputable def mapHereditaryNat (τ : ℕ → ℕ) : HereditaryMatrix ℕ where
  coeff i j k := (if k = τ i then (1 / 2 : ℝ) else 0) + (if k = τ j then (1 / 2 : ℝ) else 0)
  nonneg _ _ _ := by split_ifs <;> norm_num
  symm _ _ _ := by ring
  summable i j :=
    ((hasSum_ite_eq (τ i) (1 / 2 : ℝ)).add (hasSum_ite_eq (τ j) (1 / 2 : ℝ))).summable
  tsum_eq_one i j := by
    have h := (hasSum_ite_eq (τ i) (1 / 2 : ℝ)).add (hasSum_ite_eq (τ j) (1 / 2 : ℝ))
    norm_num at h
    exact h.tsum_eq

private noncomputable def dyadicHereditaryNat : HereditaryMatrix ℕ where
  coeff i j k :=
    (if k = 2 * i then (1 / 4 : ℝ) else 0) + (if k = 2 * i + 1 then (1 / 4 : ℝ) else 0) +
      (if k = 2 * j then (1 / 4 : ℝ) else 0) + (if k = 2 * j + 1 then (1 / 4 : ℝ) else 0)
  nonneg _ _ _ := by split_ifs <;> norm_num
  symm _ _ _ := by ring
  summable i j :=
    ((((hasSum_ite_eq (2 * i) (1 / 4 : ℝ)).add (hasSum_ite_eq (2 * i + 1) (1 / 4 : ℝ))).add
      (hasSum_ite_eq (2 * j) (1 / 4 : ℝ))).add (hasSum_ite_eq (2 * j + 1) (1 / 4 : ℝ))).summable
  tsum_eq_one i j := by
    have h := (((hasSum_ite_eq (2 * i) (1 / 4 : ℝ)).add
      (hasSum_ite_eq (2 * i + 1) (1 / 4 : ℝ))).add
      (hasSum_ite_eq (2 * j) (1 / 4 : ℝ))).add (hasSum_ite_eq (2 * j + 1) (1 / 4 : ℝ))
    norm_num at h
    exact h.tsum_eq

private lemma dyadicHereditaryNat_coeff (i j k : ℕ) :
    dyadicHereditaryNat.coeff i j k =
      (if i = k / 2 then (1 / 4 : ℝ) else 0) + (if j = k / 2 then (1 / 4 : ℝ) else 0) := by
  have hpair : ∀ a : ℕ,
      (if k = 2 * a then (1 / 4 : ℝ) else 0) + (if k = 2 * a + 1 then (1 / 4 : ℝ) else 0) =
        if a = k / 2 then (1 / 4 : ℝ) else 0 := fun a ↦ by split_ifs <;> first | omega | norm_num
  have hgroup : dyadicHereditaryNat.coeff i j k =
      ((if k = 2 * i then (1 / 4 : ℝ) else 0) + (if k = 2 * i + 1 then (1 / 4 : ℝ) else 0)) +
        ((if k = 2 * j then (1 / 4 : ℝ) else 0) + (if k = 2 * j + 1 then (1 / 4 : ℝ) else 0)) := by
    dsimp [dyadicHereditaryNat]; ring
  rw [hgroup, hpair i, hpair j]

private lemma dyadicHereditaryNat_eval_apply {x : lp (fun _ : ℕ ↦ ℝ) 1}
    (hx : x ∈ lpSimplex ℕ) (k : ℕ) :
    dyadicHereditaryNat.eval x k = (1 / 2 : ℝ) * x (k / 2) := by
  have hx_sum : HasSum (x : ℕ → ℝ) 1 :=
    (mem_lpSimplex_iff.mp hx).2 ▸ (summable_lp_one x).hasSum
  have hinner : ∀ i : ℕ,
      (∑' j : ℕ, dyadicHereditaryNat.coeff i j k * x i * x j) =
        (if i = k / 2 then (1 / 4 : ℝ) * x (k / 2) else 0) +
          ((1 / 4 : ℝ) * x (k / 2)) * x i := fun i ↦ by
    have hadd := (hx_sum.mul_left (if i = k / 2 then (1 / 4 : ℝ) * x (k / 2) else 0)).add
      (hasSum_ite_eq (k / 2) ((1 / 4 : ℝ) * x i * x (k / 2)))
    have hcongr : (fun j : ℕ ↦ dyadicHereditaryNat.coeff i j k * x i * x j) =
        fun j : ℕ ↦ (if i = k / 2 then (1 / 4 : ℝ) * x (k / 2) else 0) * x j +
          if j = k / 2 then (1 / 4 : ℝ) * x i * x (k / 2) else 0 := by
      ext j; rw [dyadicHereditaryNat_coeff]
      by_cases hi : i = k / 2 <;> by_cases hj : j = k / 2
      · subst hi; subst hj; simp; ring
      · subst hi; simp [hj]
      · subst hj; simp [hi]
      · simp [hi, hj]
    rw [hcongr, hadd.tsum_eq]; ring
  rw [dyadicHereditaryNat.eval_apply x k, tsum_congr hinner]
  have hout := (hasSum_ite_eq (k / 2) ((1 / 4 : ℝ) * x (k / 2))).add
    (hx_sum.mul_left ((1 / 4 : ℝ) * x (k / 2)))
  rw [hout.tsum_eq]; ring

/-- Three-cycle sharpness witness for `Dynamics.HereditaryMatrix.tfae_of_eval_lpStdBasis`: there
exist a permutation `π : Equiv.Perm ℕ` and a DQSO `P` on `ℕ` permuting the standard basis via `π`
such that `P` is surjective, orthogonality preserving, and `π.symm`-Volterra, yet not
`π`-Volterra. -/
theorem exists_basisPerm_surjOn_not_isPermVolterraFor_self :
    ∃ (π : Equiv.Perm ℕ) (P : HereditaryMatrix ℕ),
      (∀ i : ℕ, P.eval (lpStdBasis ℕ i) = lpStdBasis ℕ (π i)) ∧
      Set.SurjOn P.eval (lpSimplex ℕ) (lpSimplex ℕ) ∧
      P.IsOrthogonalityPreserving ∧
      P.IsPermVolterraFor π.symm ∧
      ¬ P.IsPermVolterraFor π := by
  classical
  let π : Equiv.Perm ℕ := Equiv.swap 0 1 * Equiv.swap 1 2
  let P : HereditaryMatrix ℕ := mapHereditaryNat π
  have hPv : P.IsPermVolterraFor π.symm :=
    (P.isPermVolterraFor_iff π.symm).mpr fun i j k hki hkj ↦ by
    have h1 : k ≠ π i := fun h ↦ hki (π.symm_apply_eq.mpr h)
    have h2 : k ≠ π j := fun h ↦ hkj (π.symm_apply_eq.mpr h)
    simp [P, mapHereditaryNat, h1, h2]
  have hbasis : ∀ i : ℕ, P.eval (lpStdBasis ℕ i) = lpStdBasis ℕ (π i) := fun i ↦ by
    simpa only [Equiv.symm_symm] using hPv.eval_lpStdBasis i
  have hPv_ex : P.IsPermVolterra := P.isPermVolterra_iff.mpr ⟨π.symm, hPv⟩
  refine ⟨π, P, hbasis, P.surjOn_lpSimplex_of_isPermVolterra hPv_ex,
    hPv.isOrthogonalityPreserving, hPv, fun hπ ↦ ?_⟩
  have hπ1 : π 1 ≠ 0 := by decide
  have hzero := (P.isPermVolterraFor_iff π).mp hπ 0 0 1 hπ1 hπ1
  have hπ0 : π 0 = 1 := by decide
  have hone : P.coeff 0 0 1 = 1 := by simp only [P, mapHereditaryNat, hπ0, ↓reduceIte]; norm_num
  exact one_ne_zero (hone.symm.trans hzero)

/-- Infinite-dimensional separation witness (dyadic splitting DQSO on `ℕ`): there exists a DQSO on
`ℕ` that is orthogonality preserving on `lpSimplex ℕ`, yet is neither surjective on `lpSimplex ℕ`
nor permuted-Volterra. -/
theorem exists_isOrthogonalityPreserving_not_surjOn_nat :
    ∃ P : HereditaryMatrix ℕ,
      P.IsOrthogonalityPreserving ∧
      ¬ Set.SurjOn P.eval (lpSimplex ℕ) (lpSimplex ℕ) ∧
      ¬ P.IsPermVolterra := by
  have hnot_surj : ¬ Set.SurjOn dyadicHereditaryNat.eval (lpSimplex ℕ) (lpSimplex ℕ) := by
    intro hsurj
    obtain ⟨x, hx, hPx⟩ := hsurj (lpStdBasis_mem_lpSimplex 0)
    have hval := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 1 ↦ z 0) hPx
    rw [dyadicHereditaryNat_eval_apply hx 0, Nat.zero_div, lpStdBasis_apply_self] at hval
    linarith [apply_le_one_of_mem_lpSimplex hx 0]
  refine ⟨dyadicHereditaryNat, ?_, hnot_surj,
    fun hPv ↦ hnot_surj (dyadicHereditaryNat.surjOn_lpSimplex_of_isPermVolterra hPv)⟩
  rw [dyadicHereditaryNat.isOrthogonalityPreserving_iff]
  intro x y hx hy horth
  rw [areSupportOrthogonal_iff_forall_mul_eq_zero] at horth ⊢
  intro k
  rw [dyadicHereditaryNat_eval_apply hx k, dyadicHereditaryNat_eval_apply hy k]
  linear_combination (1 / 4 : ℝ) * horth (k / 2)

private def shiftPred : ℕ → ℕ
  | 0 => 0
  | n + 1 => n

/-- Infinite-dimensional separation witness (one-sided shift DQSO with `0`-absorption on `ℕ`): there
exists a DQSO on `ℕ` that is surjective on `lpSimplex ℕ` (via an embedded Volterra subsequence), yet
is neither orthogonality preserving on `lpSimplex ℕ` nor permuted-Volterra. -/
theorem exists_surjOn_not_isOrthogonalityPreserving_nat :
    ∃ P : HereditaryMatrix ℕ,
      Set.SurjOn P.eval (lpSimplex ℕ) (lpSimplex ℕ) ∧
      ¬ P.IsOrthogonalityPreserving ∧
      ¬ P.IsPermVolterra := by
  let P : HereditaryMatrix ℕ := mapHereditaryNat shiftPred
  have hsurj : Set.SurjOn P.eval (lpSimplex ℕ) (lpSimplex ℕ) :=
    P.surjOn_lpSimplex_of_subseq_volterra (α := fun n ↦ n + 1) fun n m k hkn hkm ↦ by
      simp [P, mapHereditaryNat, shiftPred, hkn, hkm]
  have hnot_op : ¬ P.IsOrthogonalityPreserving := by
    intro hop
    have horth := (P.isOrthogonalityPreserving_iff.mp hop) (lpStdBasis_mem_lpSimplex 0)
      (lpStdBasis_mem_lpSimplex 1) (areSupportOrthogonal_lpStdBasis_iff.mpr (by decide))
    rw [areSupportOrthogonal_iff_forall_mul_eq_zero] at horth
    have h0 := horth 0
    rw [P.eval_lpStdBasis_apply 0 0, P.eval_lpStdBasis_apply 1 0] at h0
    simp [P, mapHereditaryNat, shiftPred] at h0
  exact ⟨P, hsurj, hnot_op, fun hPv ↦ hnot_op hPv.isOrthogonalityPreserving⟩

end Dynamics
