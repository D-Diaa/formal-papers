module

public import PaperLib.RingTheory.MvFormalGroup.FunctionalEquation.Congruence

import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Hazewinkel's Multivariate Functional Equation Lemma: Integrality & Formal Group Laws

This module proves parts (1)–(4) of Hazewinkel's multivariate functional equation lemma in full
generality over mixed-characteristic functional equation data `(K, R, I, π, σ, q, s)` on top of
the denominator bounds and congruence liftings in
`PaperLib.RingTheory.MvFormalGroup.FunctionalEquation.Congruence`.

## Main declarations

- `MvFormalGroup.existsUnique_formalCoordInv_feqSolution`: formal inverse `L_g⁻¹` of `L_g` over `K`
  when `J(g) ∈ GL_n(R)`, with `J(L_g⁻¹) = J(g)⁻¹` and integral Jacobian entries.
- `MvFormalGroup.satisfiesFeq_substComp_of_coeff_mem`,
  `MvFormalGroup.coeff_formalCoordInv_feqSolution_substComp_mem`,
  `MvFormalGroup.satisfiesFeq_substComp_iff`: permanence of the functional equation under
  composition (`L_g ∘ h`), integrality of `L_g⁻¹ ∘ L_h`, and the two-way equivalence
  `coeff d h ∈ R ↔ SatisfiesFeq q σ s R (L_g ∘ h)`.
- `MvFormalGroup.feqFormalGroupSeries`, `MvFormalGroup.coeff_feqFormalGroupSeries_mem`,
  `MvFormalGroup.feqFormalGroup`, `MvFormalGroup.instIsCommFeqFormalGroup`,
  `MvFormalGroup.substComp_feqFormalGroup_evalPair`: integrality of
  `F_g(X, Y) = L_g⁻¹(L_g(X) + L_g(Y))` and construction of the induced commutative formal group law
  over `R` together with its base-change logarithm identity `L_g(F_g(X, Y)) = L_g(X) + L_g(Y)`.
- `MvFormalGroup.feq_congruence_iff`: congruence equivalence
  `γ ≡ δ (mod π ^ m * R) ↔ L_g(γ) ≡ L_g(δ) (mod π ^ m * R)` for `m ≥ 1`.
-/

public section

open MvPowerSeries

namespace MvFormalGroup

/-! ### Hazewinkel's multivariate functional equation lemma -/

section MainTheorem

variable {K : Type*} [CommRing K]

private lemma two_le_of_prime_pow {p q : ℕ} (hp : p.Prime)
    (hq : ∃ r : ℕ, 1 ≤ r ∧ q = p ^ r) : 2 ≤ q := by
  obtain ⟨r, hr, rfl⟩ := hq
  calc 2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr

private lemma isUnit_det_of_subring_unit {ν : Type*} [Fintype ν] [DecidableEq ν]
    {R : Subring K} {A : Matrix ν ν K} (hA : ∀ i j, A i j ∈ R)
    (hdet : IsUnit (Matrix.of fun i j ↦ (⟨A i j, hA i j⟩ : R)).det) :
    IsUnit A.det := by
  let AR : Matrix ν ν R := Matrix.of fun i j ↦ ⟨A i j, hA i j⟩
  have hmap : R.subtype.mapMatrix AR = A := by ext i j; simp [AR]
  rw [← hmap, ← RingHom.map_det R.subtype AR]
  exact hdet.map R.subtype

private lemma inv_entry_mem_of_subring_unit {ν : Type*} [Fintype ν] [DecidableEq ν]
    {R : Subring K} {A : Matrix ν ν K} (hA : ∀ i j, A i j ∈ R)
    (hdet : IsUnit (Matrix.of fun i j ↦ (⟨A i j, hA i j⟩ : R)).det) (i j : ν) :
    A⁻¹ i j ∈ R := by
  let AR : Matrix ν ν R := Matrix.of fun i j ↦ ⟨A i j, hA i j⟩
  have hmap : AR.map R.subtype = A := by ext a b; simp [AR]
  have hmul : AR * AR⁻¹ = 1 := Matrix.mul_nonsing_inv AR hdet
  have hmulK : A * (AR⁻¹.map R.subtype) = 1 := by
    rw [← hmap, ← Matrix.map_mul]
    simpa using congrArg (Matrix.map · R.subtype) hmul
  have hinv_eq : A⁻¹ = AR⁻¹.map R.subtype := by
    have hdetK : IsUnit A.det := isUnit_det_of_subring_unit hA hdet
    rw [← Matrix.one_mul (AR⁻¹.map R.subtype), ← Matrix.nonsing_inv_mul A hdetK,
      Matrix.mul_assoc, hmulK, Matrix.mul_one]
  rw [hinv_eq]
  exact (AR⁻¹ i j).2

private lemma isUnit_det_originJacobian_feqSolution {ν : Type*} [Fintype ν] [DecidableEq ν]
    {R : Subring K} {p q : ℕ} [NeZero q] (hp : p.Prime) (hq : ∃ r : ℕ, 1 ≤ r ∧ q = p ^ r)
    (σ : K →+* K) (s : ℕ → Matrix ν ν K)
    {g : ν → MvPowerSeries ν K} (hgR : ∀ i d, coeff d (g i) ∈ R)
    (hdet : IsUnit (Matrix.of fun i j ↦ (⟨originJacobian g i j, by
      rw [originJacobian_eq_coeff_single]; exact hgR i _⟩ : R)).det) :
    IsUnit (originJacobian (feqSolution q σ s g)).det := by
  have hq2 : 2 ≤ q := two_le_of_prime_pow hp hq
  rw [originJacobian_feqSolution q hq2 σ s g]
  exact isUnit_det_of_subring_unit (fun a b ↦ by
    rw [originJacobian_eq_coeff_single]; exact hgR a _) hdet

/-- **Formal inverse of `L_g`** (Theorem part (1)): if `g` is constant-free with coefficients in
`R` and `J(g) ∈ GL_n(R)`, then `L_g = feqSolution q σ s g` admits a unique constant-free
two-sided compositional inverse `formalCoordInv (feqSolution q σ s g)` over `K`, whose origin
Jacobian equals `J(g)⁻¹` and has entries in `R`. -/
theorem existsUnique_formalCoordInv_feqSolution {ν : Type*} [Fintype ν] [DecidableEq ν]
    {R : Subring K} {q : ℕ} [NeZero q] (hq : 2 ≤ q) (σ : K →+* K) (s : ℕ → Matrix ν ν K)
    {g : ν → MvPowerSeries ν K} (hg₀ : ∀ i, constantCoeff (g i) = 0)
    (hgR : ∀ i d, coeff d (g i) ∈ R)
    (hdet : IsUnit (Matrix.of fun i j ↦ (⟨originJacobian g i j, by
      rw [originJacobian_eq_coeff_single]; exact hgR i _⟩ : R)).det) :
    (∃! h : ν → MvPowerSeries ν K, (∀ i, constantCoeff (h i) = 0) ∧
      substComp (feqSolution q σ s g) h = X ∧ substComp h (feqSolution q σ s g) = X) ∧
      originJacobian (formalCoordInv (feqSolution q σ s g)) = (originJacobian g)⁻¹ ∧
      ∀ i j, originJacobian (formalCoordInv (feqSolution q σ s g)) i j ∈ R := by
  have hgJ : ∀ i j, originJacobian g i j ∈ R := fun i j ↦ by
    rw [originJacobian_eq_coeff_single]; exact hgR i _
  have hdetK : IsUnit (originJacobian (feqSolution q σ s g)).det := by
    rw [originJacobian_feqSolution q hq σ s g]
    exact isUnit_det_of_subring_unit hgJ hdet
  have hL₀ : ∀ i, constantCoeff (feqSolution q σ s g i) = 0 :=
    coeff_feqSolution_zero q σ s hg₀
  refine ⟨existsUnique_formalCoordInv hL₀ hdetK, ?_, ?_⟩
  · rw [originJacobian_formalCoordInv hL₀ hdetK, originJacobian_feqSolution q hq σ s g]
  · intro i j
    rw [originJacobian_formalCoordInv hL₀ hdetK, originJacobian_feqSolution q hq σ s g]
    exact inv_entry_mem_of_subring_unit hgJ hdet i j

private lemma substComp_map_sigma_eq_map_sigma {ν τ : Type*} [Finite ν]
    (φ : K →+* K) (f : ν → MvPowerSeries ν K) {h : ν → MvPowerSeries τ K}
    (hh₀ : ∀ i, constantCoeff (h i) = 0) :
    substComp (fun i ↦ MvPowerSeries.map φ (f i)) (fun i ↦ MvPowerSeries.map φ (h i)) =
      fun i ↦ MvPowerSeries.map φ (substComp f h i) := by
  funext i
  rw [substComp_apply, substComp_apply, map_subst (hasSubst_of_constantCoeff_zero hh₀)]

private lemma coeff_subst_expand_eq {ν τ : Type*} [Finite ν]
    (f : ν → MvPowerSeries ν K) {h : ν → MvPowerSeries τ K}
    (hh₀ : ∀ i, constantCoeff (h i) = 0) (k : ℕ) (hk : k ≠ 0) (i : ν) :
    expand k hk (substComp f h i) = substComp f (fun j ↦ expand k hk (h j)) i := by
  rw [substComp_apply, substComp_apply, expand_subst k hk (hasSubst_of_constantCoeff_zero hh₀)]

private lemma coeff_subst_eq_sum_degree {ν τ : Type*} [Finite ν]
    (f : MvPowerSeries ν K) {h : ν → MvPowerSeries τ K}
    (hh₀ : ∀ a, constantCoeff (h a) = 0) (D : τ →₀ ℕ) :
    coeff D (subst h f) = ∑ d ∈ (Finsupp.finite_of_degree_le (σ := ν) D.degree).toFinset,
      coeff d f * coeff D (d.prod fun a m ↦ h a ^ m) := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hh₀), finsum_eq_sum_of_support_subset _
    (s := (Finsupp.finite_of_degree_le (σ := ν) D.degree).toFinset)]
  · simp [smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support, ne_eq, SetLike.mem_coe, Set.Finite.mem_toFinset] at hd ⊢
    change d.degree ≤ D.degree
    by_contra hdeg
    have hlt : D.degree < d.degree := Nat.lt_of_not_le hdeg
    apply hd
    rw [coeff_of_lt_order ((Nat.cast_lt.mpr hlt).trans_le (degree_le_order_prod_pow hh₀ d)),
      smul_zero]

private lemma coeff_feqOp_substComp_eq {ν τ : Type*} [Fintype ν]
    {q : ℕ} [NeZero q] (σ : K →+* K) (s : ℕ → Matrix ν ν K)
    (f : ν → MvPowerSeries ν K) (h : ν → MvPowerSeries τ K)
    (hh₀ : ∀ i, constantCoeff (h i) = 0) (i : ν) (D : τ →₀ ℕ) :
    coeff D (feqOp q σ s (substComp f h) i) =
      ∑ k ∈ Finset.Icc 1 D.degree, ∑ j : ν, s k i j * coeff D
        (substComp (fun a ↦ MvPowerSeries.map (σ ^ k) (f a))
          (fun a ↦ expand (q ^ k) (pow_ne_zero k (NeZero.ne q))
            (MvPowerSeries.map (σ ^ k) (h a))) j) := by
  rw [coeff_feqOp]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hk0 : q ^ k ≠ 0 := pow_ne_zero k (NeZero.ne q)
  have hhσ₀ : ∀ a, constantCoeff (MvPowerSeries.map (σ ^ k) (h a)) = 0 := fun a ↦ by
    rw [constantCoeff_map, hh₀, map_zero]
  have hmap_eq : MvPowerSeries.map (σ ^ k) (substComp f h j) =
      substComp (fun a ↦ MvPowerSeries.map (σ ^ k) (f a))
        (fun a ↦ MvPowerSeries.map (σ ^ k) (h a)) j := by
    rw [substComp_map_sigma_eq_map_sigma (σ ^ k) f hh₀]
  rw [hmap_eq, coeff_subst_expand_eq (fun a ↦ MvPowerSeries.map (σ ^ k) (f a)) hhσ₀ (q ^ k) hk0 j]

/-- **Permanence of the functional equation under integral substitution** (Theorem part (3)(a),
forward direction): for `g ∈ R⟦X⟧^n` and constant-free `h ∈ R⟦Y⟧^m`, `L_g ∘ h` satisfies the
functional equation relative to `R`. -/
theorem satisfiesFeq_substComp_of_coeff_mem {ν τ : Type*} [Fintype ν]
    {R : Subring K} {π : K} (hπ : π ∈ R)
    {p q : ℕ} [NeZero q] (hp : p.Prime) (hq : ∃ r : ℕ, 1 ≤ r ∧ q = p ^ r)
    (hpI : ∃ c ∈ R, (p : K) = c * π) (σ : K →+* K) (hσR : Set.MapsTo σ R R)
    (hσFrob : ∀ a ∈ R, ∃ b ∈ R, σ a - a ^ q = π * b)
    (hσπ : ∃ u : Rˣ, σ π = (u : K) * π)
    {s : ℕ → Matrix ν ν K} (hs : ∀ k i j, π * s k i j ∈ R)
    {g : ν → MvPowerSeries ν K} (hg₀ : ∀ i, constantCoeff (g i) = 0)
    (hgR : ∀ i d, coeff d (g i) ∈ R)
    {h : ν → MvPowerSeries τ K} (hh₀ : ∀ j, constantCoeff (h j) = 0)
    (hhR : ∀ j d, coeff d (h j) ∈ R) :
    SatisfiesFeq q σ s R (substComp (feqSolution q σ s g) h) := by
  have hq2 : 2 ≤ q := two_le_of_prime_pow hp hq
  rw [satisfiesFeq_iff]
  intro i D
  set L := feqSolution q σ s g
  have hL₀ : ∀ a, constantCoeff (L a) = 0 := coeff_feqSolution_zero q σ s hg₀
  have hhs : HasSubst h := hasSubst_of_constantCoeff_zero hh₀
  have hsub_eq : substComp L h i = subst h (g i) + subst h (feqOp q σ s L i) := by
    have hL_eq : L i = g i + feqOp q σ s L i :=
      eq_add_of_sub_eq (feqSolution_sub_feqOp q hq2 σ s g i)
    rw [substComp_apply, hL_eq, subst_add hhs]
  have hT1 : coeff D (subst h (g i)) ∈ R := by
    let hR : ν → MvPowerSeries τ R := fun a ↦ (h a).toSubring R (hhR a)
    let gR : MvPowerSeries ν R := (g i).toSubring R (hgR i)
    have hhRs : HasSubst hR := hasSubst_of_constantCoeff_zero fun a ↦ by
      rw [← Subtype.coe_inj, ZeroMemClass.coe_zero, constantCoeff_toSubring, hh₀]
    have hmap : MvPowerSeries.map R.subtype (subst hR gR) = subst h (g i) := by
      rw [map_subst hhRs]; simp only [hR, gR, map_toSubring]
    rw [← hmap, coeff_map]
    exact (coeff D (subst hR gR)).2
  have hT2 : coeff D (subst h (feqOp q σ s L i)) =
      ∑ k ∈ Finset.Icc 1 D.degree, ∑ j : ν, s k i j * coeff D
        (substComp (fun a ↦ MvPowerSeries.map (σ ^ k) (L a)) (fun a ↦ h a ^ q ^ k) j) := by
    rw [coeff_subst_eq_sum_degree (feqOp q σ s L i) hh₀ D]
    have hfeq_expand : ∀ d : ν →₀ ℕ, d.degree ≤ D.degree →
        coeff d (feqOp q σ s L i) = ∑ k ∈ Finset.Icc 1 D.degree, ∑ j : ν,
          s k i j * coeff d (expand (q ^ k) (pow_ne_zero k (NeZero.ne q))
            (MvPowerSeries.map (σ ^ k) (L j))) := fun d hd ↦ by
      rw [coeff_feqOp]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hd) fun k hk hnk ↦ ?_
      rw [Finset.mem_Icc] at hk hnk
      have hdk : d.degree < k := by omega
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hord_exp : ((q ^ k : ℕ) : ℕ∞) ≤
          (expand (q ^ k) (pow_ne_zero k (NeZero.ne q))
            (MvPowerSeries.map (σ ^ k) (L j))).order := by
        rw [order_expand]
        have h1 : (1 : ℕ∞) ≤ (MvPowerSeries.map (σ ^ k) (L j)).order :=
          one_le_order_iff_constCoeff_eq_zero.mpr (by rw [constantCoeff_map, hL₀, map_zero])
        simpa using nsmul_le_nsmul_right h1 (q ^ k)
      have hlt_pow : d.degree < q ^ k := hdk.trans (Nat.lt_pow_self hq2)
      rw [coeff_of_lt_order ((Nat.cast_lt.mpr hlt_pow).trans_le hord_exp), mul_zero]
    have hcongr_sum : ∑ d ∈ (Finsupp.finite_of_degree_le (σ := ν) D.degree).toFinset,
        coeff d (feqOp q σ s L i) * coeff D (d.prod fun a m ↦ h a ^ m) =
        ∑ d ∈ (Finsupp.finite_of_degree_le (σ := ν) D.degree).toFinset,
          (∑ k ∈ Finset.Icc 1 D.degree, ∑ j : ν,
            s k i j * coeff d (expand (q ^ k) (pow_ne_zero k (NeZero.ne q))
              (MvPowerSeries.map (σ ^ k) (L j)))) *
            coeff D (d.prod fun a m ↦ h a ^ m) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [hfeq_expand d (by simpa using hd)]
    rw [hcongr_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [← coeff_subst_eq_sum_degree (expand (q ^ k) (pow_ne_zero k (NeZero.ne q))
      (MvPowerSeries.map (σ ^ k) (L j))) hh₀ D, substComp_apply]
    congr 1
    have hexp_sub : expand (q ^ k) (pow_ne_zero k (NeZero.ne q)) (MvPowerSeries.map (σ ^ k) (L j)) =
        subst (fun a : ν ↦ (X a : MvPowerSeries ν K) ^ q ^ k)
          (MvPowerSeries.map (σ ^ k) (L j)) := by
      simp [expand, substAlgHom_apply]
    rw [hexp_sub, subst_comp_subst_apply (HasSubst.X_pow (pow_ne_zero k (NeZero.ne q))) hhs]
    congr 1; funext a; rw [subst_pow hhs, subst_X hhs]
  have hT3 := coeff_feqOp_substComp_eq (q := q) σ s L h hh₀ i D
  rw [map_sub, hsub_eq, map_add, hT2, hT3]
  have hreorg : coeff D (subst h (g i)) +
      ∑ k ∈ Finset.Icc 1 D.degree, ∑ j : ν, s k i j * coeff D
        (substComp (fun a ↦ MvPowerSeries.map (σ ^ k) (L a)) (fun a ↦ h a ^ q ^ k) j) -
      ∑ k ∈ Finset.Icc 1 D.degree, ∑ j : ν, s k i j * coeff D
        (substComp (fun a ↦ MvPowerSeries.map (σ ^ k) (L a))
          (fun a ↦ expand (q ^ k) (pow_ne_zero k (NeZero.ne q))
            (MvPowerSeries.map (σ ^ k) (h a))) j) =
      coeff D (subst h (g i)) +
      ∑ k ∈ Finset.Icc 1 D.degree, ∑ j : ν, s k i j * coeff D
        (substComp (fun a ↦ MvPowerSeries.map (σ ^ k) (L a)) (fun a ↦ h a ^ q ^ k) j -
         substComp (fun a ↦ MvPowerSeries.map (σ ^ k) (L a))
          (fun a ↦ expand (q ^ k) (pow_ne_zero k (NeZero.ne q))
            (MvPowerSeries.map (σ ^ k) (h a))) j) := by
    rw [add_sub_assoc]; congr 1
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, ← map_sub]
  rw [hreorg]
  refine add_mem hT1 (Subring.sum_mem _ fun k hk ↦ Subring.sum_mem _ fun j _ ↦ ?_)
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hpow_mem : ∀ a : ν, ∃ w : MvPowerSeries τ K, (∀ d, coeff d w ∈ R) ∧
      (expand (q ^ k) (pow_ne_zero k (NeZero.ne q)) (MvPowerSeries.map (σ ^ k) (h a)) -
        h a ^ q ^ k) = C π * w := fun a ↦
    expand_map_sub_pow_mem_ideal hπ hp hq hpI σ hσR hσFrob (h a) (hhR a) k hk1
  have hcong : ∀ a d, ∃ r0 ∈ R,
      coeff d ((h a ^ q ^ k) -
        expand (q ^ k) (pow_ne_zero k (NeZero.ne q)) (MvPowerSeries.map (σ ^ k) (h a))) =
        π ^ 1 * r0 := fun a d ↦ by
    obtain ⟨w, hwR, hw_eq⟩ := hpow_mem a
    refine ⟨-coeff d w, neg_mem (hwR d), ?_⟩
    have hcd := congrArg (coeff d) hw_eq
    rw [coeff_C_mul, map_sub] at hcd
    rw [map_sub, ← neg_sub, hcd, pow_one]; ring
  have hγ₀ : ∀ a, constantCoeff (h a ^ q ^ k) = 0 := fun a ↦ by
    rw [map_pow, hh₀, zero_pow (pow_ne_zero k (NeZero.ne q))]
  have hδ₀ : ∀ a, constantCoeff (expand (q ^ k) (pow_ne_zero k (NeZero.ne q))
      (MvPowerSeries.map (σ ^ k) (h a))) = 0 := fun a ↦ by
    rw [constantCoeff_expand, constantCoeff_map, hh₀, map_zero]
  have hγR : ∀ a d, coeff d (h a ^ q ^ k) ∈ R := fun a d ↦ by
    let hR : MvPowerSeries τ R := (h a).toSubring R (hhR a)
    have hmap : MvPowerSeries.map R.subtype (hR ^ q ^ k) = h a ^ q ^ k := by
      rw [map_pow, map_toSubring]
    rw [← hmap, coeff_map]; exact (coeff d (hR ^ q ^ k)).2
  obtain ⟨w, hwR, hw_eq⟩ := substComp_sigma_feqSolution_sub_mem hπ hp hq hpI σ hσR hσπ hs hgR
    hγ₀ hδ₀ hγR (n := 1) le_rfl hcong k j D
  rw [pow_one] at hw_eq; rw [hw_eq]
  have hmul_eq : s k i j * (π * w) = (π * s k i j) * w := by ring
  rw [hmul_eq]; exact mul_mem (hs k i j) hwR

/-- **Integrality of `L_g⁻¹ ∘ φ` when `φ` satisfies the functional equation**: if `g ∈ R⟦X⟧^n` has
`J(g) ∈ GL_n(R)` and constant-free `φ : ν → MvPowerSeries τ K` satisfies `SatisfiesFeq q σ s R φ`,
then `L_g⁻¹ ∘ φ` has all coefficients in `R`. -/
theorem coeff_formalCoordInv_feqSolution_substComp_mem_of_satisfiesFeq
    {ν τ : Type*} [Fintype ν] [DecidableEq ν] [Finite τ]
    {R : Subring K} {π : K} (hπ : π ∈ R)
    {p q : ℕ} [NeZero q] (hp : p.Prime) (hq : ∃ r : ℕ, 1 ≤ r ∧ q = p ^ r)
    (hpI : ∃ c ∈ R, (p : K) = c * π) (σ : K →+* K) (hσR : Set.MapsTo σ R R)
    (hσFrob : ∀ a ∈ R, ∃ b ∈ R, σ a - a ^ q = π * b)
    (hσπ : ∃ u : Rˣ, σ π = (u : K) * π)
    {s : ℕ → Matrix ν ν K} (hs : ∀ k i j, π * s k i j ∈ R)
    {g : ν → MvPowerSeries ν K} (hg₀ : ∀ i, constantCoeff (g i) = 0)
    (hgR : ∀ i d, coeff d (g i) ∈ R)
    (hdet : IsUnit (Matrix.of fun i j ↦ (⟨originJacobian g i j, by
      rw [originJacobian_eq_coeff_single]; exact hgR i _⟩ : R)).det)
    {φ : ν → MvPowerSeries τ K} (hφ₀ : ∀ j, constantCoeff (φ j) = 0)
    (hφ : SatisfiesFeq q σ s R φ)
    (i : ν) (D : τ →₀ ℕ) :
    coeff D (substComp (formalCoordInv (feqSolution q σ s g)) φ i) ∈ R := by
  have hq2 : 2 ≤ q := two_le_of_prime_pow hp hq
  have hgJ : ∀ a b, originJacobian g a b ∈ R := fun a b ↦ by
    rw [originJacobian_eq_coeff_single]; exact hgR a _
  have hdetK : IsUnit (originJacobian (feqSolution q σ s g)).det :=
    isUnit_det_originJacobian_feqSolution hp hq σ s hgR hdet
  have hL₀ : ∀ a, constantCoeff (feqSolution q σ s g a) = 0 := coeff_feqSolution_zero q σ s hg₀
  have hinv_mem : ∀ a b, (originJacobian g)⁻¹ a b ∈ R := fun a b ↦
    inv_entry_mem_of_subring_unit hgJ hdet a b
  have hinv₀ : ∀ a, constantCoeff (formalCoordInv (feqSolution q σ s g) a) = 0 :=
    constantCoeff_formalCoordInv hL₀ hdetK
  set L := feqSolution q σ s g
  set ψ := substComp (formalCoordInv L) φ
  have hψ₀ : ∀ a, constantCoeff (ψ a) = 0 := fun a ↦ by
    rw [constantCoeff_substComp _ hφ₀, hinv₀]
  have hLψ : substComp L ψ = φ := by
    rw [← substComp_assoc L hinv₀ hφ₀, substComp_formalCoordInv_right hL₀ hdetK, X_substComp hφ₀]
  suffices hall : ∀ N : ℕ, ∀ e : τ →₀ ℕ, e.degree ≤ N → ∀ a : ν, coeff e (ψ a) ∈ R from
    hall D.degree D le_rfl i
  intro N
  induction N with
  | zero =>
    intro e he a
    have he0 : e = 0 := (Finsupp.degree_eq_zero_iff e).mp (Nat.eq_zero_of_le_zero he)
    subst he0; rw [coeff_zero_eq_constantCoeff_apply, hψ₀]; exact zero_mem R
  | succ N ih =>
    intro e he a
    rcases lt_or_eq_of_le he with hlt | hdeg_eq
    · exact ih e (by omega) a
    · set Sfin := (Finsupp.finite_of_degree_le (σ := τ) N).toFinset
      let ψtrunc : ν → MvPowerSeries τ K := fun b ↦ truncFinset K Sfin (ψ b)
      have hψt₀ : ∀ b, constantCoeff (ψtrunc b) = 0 := fun b ↦ by
        rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
          coeff_truncFinset_of_mem _ (by simp [Sfin]), coeff_zero_eq_constantCoeff_apply, hψ₀]
      have hψtR : ∀ b d, coeff d (ψtrunc b) ∈ R := fun b d ↦ by
        classical
        rw [MvPolynomial.coeff_coe, coeff_truncFinset]
        split_ifs with hd
        · exact ih d (by simpa [Sfin] using hd) b
        · exact zero_mem R
      have hsat_t : SatisfiesFeq q σ s R (substComp L ψtrunc) :=
        satisfiesFeq_substComp_of_coeff_mem hπ hp hq hpI σ hσR hσFrob hσπ hs hg₀ hgR hψt₀ hψtR
      have hΔ_ord : ∀ b, ((N + 1 : ℕ) : ℕ∞) ≤ (ψ b - ψtrunc b).order := fun b ↦
        nat_le_order fun d hd ↦ by
          have hdN : d ∈ Sfin := by simp [Sfin]; omega
          rw [map_sub, MvPolynomial.coeff_coe, coeff_truncFinset_of_mem _ hdN, sub_self]
      have hdiff_feq : ∀ b, coeff e (φ b - substComp L ψtrunc b) ∈ R := fun b ↦ by
        have hsat_diff : SatisfiesFeq q σ s R (φ - substComp L ψtrunc) := hφ.sub hsat_t
        have hfeq_van : coeff e (feqOp q σ s (φ - substComp L ψtrunc) b) = 0 := by
          rw [coeff_feqOp]
          refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun c _ ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hLc_ord : ((1 : ℕ) : ℕ∞) ≤ (L c).order := by
            simpa using one_le_order_iff_constCoeff_eq_zero.mpr (hL₀ c)
          have hord_diff : ((N + 1 : ℕ) : ℕ∞) ≤ ((φ - substComp L ψtrunc) c).order := by
            rw [← hLψ, Pi.sub_apply, substComp_apply, substComp_apply]
            simpa using le_order_subst_sub_subst (n := N + 1) (k := 1) hLc_ord
              (hasSubst_of_constantCoeff_zero hψ₀) (hasSubst_of_constantCoeff_zero hψt₀)
              hψ₀ hψt₀ hΔ_ord
          have hord_map : ((N + 1 : ℕ) : ℕ∞) ≤
              (MvPowerSeries.map (σ ^ k) ((φ - substComp L ψtrunc) c)).order :=
            hord_diff.trans (le_order_map _)
          have hord_exp : (((q ^ k * (N + 1) : ℕ) : ℕ∞)) ≤
              (expand (q ^ k) (pow_ne_zero k (NeZero.ne q))
                (MvPowerSeries.map (σ ^ k) ((φ - substComp L ψtrunc) c))).order := by
            rw [order_expand]
            exact (nsmul_le_nsmul_right hord_map (q ^ k)).trans' (by norm_cast)
          have hqpow : 2 ≤ q ^ k := calc
            2 ≤ q := hq2
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk1
          have he_lt : e.degree < q ^ k * (N + 1) := by nlinarith
          rw [coeff_of_lt_order ((Nat.cast_lt.mpr he_lt).trans_le hord_exp), mul_zero]
        have hm := (satisfiesFeq_iff q σ s R (φ - substComp L ψtrunc)).mp hsat_diff b e
        rwa [Pi.sub_apply, map_sub, hfeq_van, sub_zero] at hm
      have hlin_diff : ∀ b, coeff e (φ b - substComp L ψtrunc b) =
          ∑ c : ν, originJacobian g b c * coeff e (ψ c) := fun b ↦ by
        rw [← hLψ, substComp_apply, substComp_apply,
          coeff_subst_sub_subst_of_degree_le (L b) hψ₀ hψt₀ hΔ_ord he]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have htrunc_e : coeff e (ψtrunc c) = 0 := by
          rw [MvPolynomial.coeff_coe, coeff_truncFinset_eq_zero]
          simp [Sfin, hdeg_eq]
        have hJ_eq : coeff (Finsupp.single c 1) (L b) = originJacobian g b c := by
          rw [← originJacobian_eq_coeff_single, originJacobian_feqSolution q hq2 σ s g]
        rw [hJ_eq, map_sub, htrunc_e, sub_zero]
      have hsolve : coeff e (ψ a) =
          ∑ b : ν, (originJacobian g)⁻¹ a b * coeff e (φ b - substComp L ψtrunc b) := by
        simp_rw [hlin_diff, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [← mul_assoc, ← Finset.sum_mul]
        have hinv_mul : (originJacobian g)⁻¹ * originJacobian g = 1 :=
          Matrix.nonsing_inv_mul _ (isUnit_det_of_subring_unit hgJ hdet)
        have hentry : ∀ c : ν, (∑ b : ν, (originJacobian g)⁻¹ a b * originJacobian g b c) =
            if a = c then 1 else 0 := fun c ↦ by
          simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hinv_mul a) c
        simp_rw [hentry, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
      rw [hsolve]
      exact Subring.sum_mem _ fun b _ ↦ mul_mem (hinv_mem a b) (hdiff_feq b)

/-- **Two-way permanence of the functional equation under composition** (Theorem part (3)(a)):
assuming `g ∈ R⟦X⟧^n` is constant-free with `J(g) ∈ GL_n(R)`, a constant-free tuple
`h : ν → MvPowerSeries τ K` has all coefficients in `R` if and only if `L_g ∘ h` satisfies the
functional equation relative to `R`. -/
theorem satisfiesFeq_substComp_iff {ν τ : Type*} [Fintype ν] [DecidableEq ν] [Finite τ]
    {R : Subring K} {π : K} (hπ : π ∈ R)
    {p q : ℕ} [NeZero q] (hp : p.Prime) (hq : ∃ r : ℕ, 1 ≤ r ∧ q = p ^ r)
    (hpI : ∃ c ∈ R, (p : K) = c * π) (σ : K →+* K) (hσR : Set.MapsTo σ R R)
    (hσFrob : ∀ a ∈ R, ∃ b ∈ R, σ a - a ^ q = π * b)
    (hσπ : ∃ u : Rˣ, σ π = (u : K) * π)
    {s : ℕ → Matrix ν ν K} (hs : ∀ k i j, π * s k i j ∈ R)
    {g : ν → MvPowerSeries ν K} (hg₀ : ∀ i, constantCoeff (g i) = 0)
    (hgR : ∀ i d, coeff d (g i) ∈ R)
    (hdet : IsUnit (Matrix.of fun i j ↦ (⟨originJacobian g i j, by
      rw [originJacobian_eq_coeff_single]; exact hgR i _⟩ : R)).det)
    {h : ν → MvPowerSeries τ K} (hh₀ : ∀ j, constantCoeff (h j) = 0) :
    (∀ j d, coeff d (h j) ∈ R) ↔ SatisfiesFeq q σ s R (substComp (feqSolution q σ s g) h) := by
  refine ⟨fun hhR ↦ satisfiesFeq_substComp_of_coeff_mem hπ hp hq hpI σ hσR hσFrob hσπ hs hg₀ hgR
    hh₀ hhR, fun hsat j d ↦ ?_⟩
  have hdetK := isUnit_det_originJacobian_feqSolution hp hq σ s hgR hdet
  have hL₀ : ∀ a, constantCoeff (feqSolution q σ s g a) = 0 := coeff_feqSolution_zero q σ s hg₀
  set L := feqSolution q σ s g
  have hφ₀ : ∀ a, constantCoeff (substComp L h a) = 0 := fun a ↦ by
    rw [constantCoeff_substComp L hh₀, hL₀]
  have hmem := coeff_formalCoordInv_feqSolution_substComp_mem_of_satisfiesFeq hπ hp hq hpI σ hσR
    hσFrob hσπ hs hg₀ hgR hdet hφ₀ hsat j d
  have hid : substComp (formalCoordInv L) (substComp L h) = h := by
    rw [← substComp_assoc (formalCoordInv L) hL₀ hh₀, substComp_formalCoordInv_left hL₀ hdetK,
      X_substComp hh₀]
  rwa [hid] at hmem

/-- **Integrality of `L_g⁻¹ ∘ L_h`** (Theorem part (3)(b)): for `g ∈ R⟦X⟧^n` with `J(g) ∈ GL_n(R)`
and constant-free `h ∈ R⟦Y⟧^m`, the composite `L_g⁻¹ ∘ L_h` has all coefficients in `R`. -/
theorem coeff_formalCoordInv_feqSolution_substComp_mem
    {ν τ : Type*} [Fintype ν] [DecidableEq ν] [Finite τ]
    {R : Subring K} {π : K} (hπ : π ∈ R)
    {p q : ℕ} [NeZero q] (hp : p.Prime) (hq : ∃ r : ℕ, 1 ≤ r ∧ q = p ^ r)
    (hpI : ∃ c ∈ R, (p : K) = c * π) (σ : K →+* K) (hσR : Set.MapsTo σ R R)
    (hσFrob : ∀ a ∈ R, ∃ b ∈ R, σ a - a ^ q = π * b)
    (hσπ : ∃ u : Rˣ, σ π = (u : K) * π)
    {s : ℕ → Matrix ν ν K} (hs : ∀ k i j, π * s k i j ∈ R)
    {g : ν → MvPowerSeries ν K} (hg₀ : ∀ i, constantCoeff (g i) = 0)
    (hgR : ∀ i d, coeff d (g i) ∈ R)
    (hdet : IsUnit (Matrix.of fun i j ↦ (⟨originJacobian g i j, by
      rw [originJacobian_eq_coeff_single]; exact hgR i _⟩ : R)).det)
    {h : ν → MvPowerSeries τ K} (hh₀ : ∀ j, constantCoeff (h j) = 0)
    (hhR : ∀ j d, coeff d (h j) ∈ R)
    (i : ν) (D : τ →₀ ℕ) :
    coeff D (substComp (formalCoordInv (feqSolution q σ s g))
      (feqSolution q σ s h) i) ∈ R := by
  have hq2 : 2 ≤ q := two_le_of_prime_pow hp hq
  exact coeff_formalCoordInv_feqSolution_substComp_mem_of_satisfiesFeq hπ hp hq hpI σ hσR hσFrob
    hσπ hs hg₀ hgR hdet (coeff_feqSolution_zero q σ s hh₀)
    (satisfiesFeq_feqSolution q hq2 σ s R hhR) i D

/-! ### Induced formal group law `F_g` and congruence equivalence -/

/-- The underlying formal power series tuple `L_g⁻¹(L_g(X) + L_g(Y))` over `K` in variables
`ν ⊕ ν`. -/
noncomputable def feqFormalGroupSeries {ν : Type*} [Fintype ν] [DecidableEq ν]
    (q : ℕ) (σ : K →+* K) (s : ℕ → Matrix ν ν K)
    (g : ν → MvPowerSeries ν K) : ν → MvPowerSeries (ν ⊕ ν) K :=
  let L := feqSolution q σ s g
  let L_X : ν → MvPowerSeries (ν ⊕ ν) K := fun i ↦ MvPowerSeries.rename Sum.inl (L i)
  let L_Y : ν → MvPowerSeries (ν ⊕ ν) K := fun i ↦ MvPowerSeries.rename Sum.inr (L i)
  substComp (formalCoordInv L) (L_X + L_Y)

/-- **Integrality of `F_g`** (Theorem part (2)): all coefficients of `feqFormalGroupSeries` lie in
the subring `R`. -/
theorem coeff_feqFormalGroupSeries_mem {ν : Type*} [Fintype ν] [DecidableEq ν]
    {R : Subring K} {π : K} (hπ : π ∈ R)
    {p q : ℕ} [NeZero q] (hp : p.Prime) (hq : ∃ r : ℕ, 1 ≤ r ∧ q = p ^ r)
    (hpI : ∃ c ∈ R, (p : K) = c * π) (σ : K →+* K) (hσR : Set.MapsTo σ R R)
    (hσFrob : ∀ a ∈ R, ∃ b ∈ R, σ a - a ^ q = π * b)
    (hσπ : ∃ u : Rˣ, σ π = (u : K) * π)
    {s : ℕ → Matrix ν ν K} (hs : ∀ k i j, π * s k i j ∈ R)
    {g : ν → MvPowerSeries ν K} (hg₀ : ∀ i, constantCoeff (g i) = 0)
    (hgR : ∀ i d, coeff d (g i) ∈ R)
    (hdet : IsUnit (Matrix.of fun i j ↦ (⟨originJacobian g i j, by
      rw [originJacobian_eq_coeff_single]; exact hgR i _⟩ : R)).det)
    (i : ν) (D : ν ⊕ ν →₀ ℕ) :
    coeff D (feqFormalGroupSeries q σ s g i) ∈ R := by
  set L := feqSolution q σ s g
  let L_X : ν → MvPowerSeries (ν ⊕ ν) K := fun a ↦ MvPowerSeries.rename Sum.inl (L a)
  let L_Y : ν → MvPowerSeries (ν ⊕ ν) K := fun a ↦ MvPowerSeries.rename Sum.inr (L a)
  have hL₀ : ∀ a, constantCoeff (L a) = 0 := coeff_feqSolution_zero q σ s hg₀
  have hLX₀ : ∀ a, constantCoeff (L_X a) = 0 := fun a ↦ by
    dsimp [L_X]; rw [constantCoeff_rename, hL₀]
  have hLY₀ : ∀ a, constantCoeff (L_Y a) = 0 := fun a ↦ by
    dsimp [L_Y]; rw [constantCoeff_rename, hL₀]
  have hLXY₀ : ∀ a, constantCoeff ((L_X + L_Y) a) = 0 := fun a ↦ by
    rw [Pi.add_apply, map_add, hLX₀, hLY₀, add_zero]
  have hsat_X : SatisfiesFeq q σ s R L_X := by
    have hsat := satisfiesFeq_substComp_of_coeff_mem hπ hp hq hpI σ hσR hσFrob hσπ hs hg₀ hgR
      (h := fun a : ν ↦ (X (Sum.inl a) : MvPowerSeries (ν ⊕ ν) K))
      (fun _ ↦ constantCoeff_X _) (fun a d ↦ by
        rw [coeff_X]; split_ifs <;> simp [zero_mem, one_mem])
    have heq : substComp L (fun a : ν ↦ (X (Sum.inl a) : MvPowerSeries (ν ⊕ ν) K)) = L_X := by
      funext a
      rw [substComp_apply]; exact (MvPowerSeries.rename_eq_subst Sum.inl (L a)).symm
    rw [heq] at hsat; exact hsat
  have hsat_Y : SatisfiesFeq q σ s R L_Y := by
    have hsat := satisfiesFeq_substComp_of_coeff_mem hπ hp hq hpI σ hσR hσFrob hσπ hs hg₀ hgR
      (h := fun a : ν ↦ (X (Sum.inr a) : MvPowerSeries (ν ⊕ ν) K))
      (fun _ ↦ constantCoeff_X _) (fun a d ↦ by
        rw [coeff_X]; split_ifs <;> simp [zero_mem, one_mem])
    have heq : substComp L (fun a : ν ↦ (X (Sum.inr a) : MvPowerSeries (ν ⊕ ν) K)) = L_Y := by
      funext a
      rw [substComp_apply]; exact (MvPowerSeries.rename_eq_subst Sum.inr (L a)).symm
    rw [heq] at hsat; exact hsat
  exact coeff_formalCoordInv_feqSolution_substComp_mem_of_satisfiesFeq hπ hp hq hpI σ hσR hσFrob
    hσπ hs hg₀ hgR hdet hLXY₀ (hsat_X.add hsat_Y) i D

private lemma substComp_assoc_cancel_of_feqSolution {ν τ : Type*} [Fintype ν] [DecidableEq ν]
    (L : ν → MvPowerSeries ν K) (hL₀ : ∀ a, constantCoeff (L a) = 0)
    (hdet : IsUnit (originJacobian L).det) {f g : ν → MvPowerSeries τ K}
    (hf₀ : ∀ a, constantCoeff (f a) = 0) (hg₀ : ∀ a, constantCoeff (g a) = 0)
    (hEq : substComp L f = substComp L g) : f = g := by
  have heq' := congrArg (substComp (formalCoordInv L)) hEq
  rwa [← substComp_assoc (formalCoordInv L) hL₀ hf₀,
    ← substComp_assoc (formalCoordInv L) hL₀ hg₀,
    substComp_formalCoordInv_left hL₀ hdet, X_substComp hf₀, X_substComp hg₀] at heq'

private lemma map_substComp_subring {ν τ υ : Type*} [Finite τ]
    {R : Subring K} (f : ν → MvPowerSeries τ R) {h : τ → MvPowerSeries υ R}
    (hh₀ : ∀ a, constantCoeff (h a) = 0) :
    (fun i ↦ MvPowerSeries.map R.subtype (substComp f h i)) =
      substComp (fun i ↦ MvPowerSeries.map R.subtype (f i))
        (fun j ↦ MvPowerSeries.map R.subtype (h j)) := by
  funext i
  rw [substComp_apply, substComp_apply, map_subst (hasSubst_of_constantCoeff_zero hh₀)]

/-- The `R`-valued formal group law `F_g(X, Y) = L_g⁻¹(L_g(X) + L_g(Y))` constructed from
Hazewinkel's functional equation lemma (Theorem part (2)). -/
noncomputable def feqFormalGroup {ν : Type*} [Fintype ν] [DecidableEq ν]
    {R : Subring K} {π : K} (hπ : π ∈ R)
    {p q : ℕ} [NeZero q] (hp : p.Prime) (hq : ∃ r : ℕ, 1 ≤ r ∧ q = p ^ r)
    (hpI : ∃ c ∈ R, (p : K) = c * π) (σ : K →+* K) (hσR : Set.MapsTo σ R R)
    (hσFrob : ∀ a ∈ R, ∃ b ∈ R, σ a - a ^ q = π * b)
    (hσπ : ∃ u : Rˣ, σ π = (u : K) * π)
    {s : ℕ → Matrix ν ν K} (hs : ∀ k i j, π * s k i j ∈ R)
    {g : ν → MvPowerSeries ν K} (hg₀ : ∀ i, constantCoeff (g i) = 0)
    (hgR : ∀ i d, coeff d (g i) ∈ R)
    (hdet : IsUnit (Matrix.of fun i j ↦ (⟨originJacobian g i j, by
      rw [originJacobian_eq_coeff_single]; exact hgR i _⟩ : R)).det) :
    MvFormalGroup ν R :=
  let Fser := feqFormalGroupSeries q σ s g
  have hFR : ∀ i D, coeff D (Fser i) ∈ R := fun i D ↦
    coeff_feqFormalGroupSeries_mem hπ hp hq hpI σ hσR hσFrob hσπ hs hg₀ hgR hdet i D
  let L := feqSolution q σ s g
  have hL₀ : ∀ a, constantCoeff (L a) = 0 := coeff_feqSolution_zero q σ s hg₀
  have hdetK : IsUnit (originJacobian L).det :=
    isUnit_det_originJacobian_feqSolution hp hq σ s hgR hdet
  have hinv₀ : ∀ a, constantCoeff (formalCoordInv L a) = 0 :=
    constantCoeff_formalCoordInv hL₀ hdetK
  let L_X : ν → MvPowerSeries (ν ⊕ ν) K := fun i ↦ MvPowerSeries.rename Sum.inl (L i)
  let L_Y : ν → MvPowerSeries (ν ⊕ ν) K := fun i ↦ MvPowerSeries.rename Sum.inr (L i)
  have hLX₀ : ∀ a, constantCoeff (L_X a) = 0 := fun a ↦ by
    dsimp [L_X]; rw [constantCoeff_rename, hL₀]
  have hLY₀ : ∀ a, constantCoeff (L_Y a) = 0 := fun a ↦ by
    dsimp [L_Y]; rw [constantCoeff_rename, hL₀]
  have hLXY₀ : ∀ a, constantCoeff ((L_X + L_Y) a) = 0 := fun a ↦ by
    rw [Pi.add_apply, map_add, hLX₀, hLY₀, add_zero]
  have hF₀ : ∀ a, constantCoeff (Fser a) = 0 := fun a ↦ by
    dsimp [Fser, feqFormalGroupSeries]
    rw [constantCoeff_substComp _ hLXY₀, hinv₀]
  have hLF : substComp L Fser = L_X + L_Y := by
    dsimp [Fser, feqFormalGroupSeries]
    rw [← substComp_assoc L hinv₀ hLXY₀, substComp_formalCoordInv_right hL₀ hdetK,
      X_substComp hLXY₀]
  have hLF_lin : originJacobian Fser =
      Matrix.of fun i s ↦ Sum.elim (fun j ↦ if i = j then 1 else 0)
        (fun j ↦ if i = j then 1 else 0) s := by
    have hJ : originJacobian (substComp L Fser) =
        originJacobian L * originJacobian Fser := originJacobian_substComp L hF₀
    have hJ_sum : originJacobian (L_X + L_Y) = originJacobian L_X + originJacobian L_Y := by
      ext i t; simp
    have hJX : originJacobian L_X = originJacobian L *
        Matrix.of fun (a : ν) (t : ν ⊕ ν) ↦ if Sum.inl a = t then (1 : K) else 0 := by
      have hLX_eq : L_X = substComp L (fun a : ν ↦ (X (Sum.inl a) : MvPowerSeries (ν ⊕ ν) K)) := by
        funext a; rw [substComp_apply]; exact MvPowerSeries.rename_eq_subst Sum.inl (L a)
      rw [hLX_eq, originJacobian_substComp L (fun _ ↦ constantCoeff_X _)]
      refine congrArg (originJacobian L * ·) (Matrix.ext fun a t ↦ ?_)
      rw [Matrix.of_apply, originJacobian_eq_coeff_single, coeff_X]
      split_ifs with h1 h2 <;> simp_all [Finsupp.single_left_inj (one_ne_zero (α := ℕ))]
    have hJY : originJacobian L_Y = originJacobian L *
        Matrix.of fun (a : ν) (t : ν ⊕ ν) ↦ if Sum.inr a = t then (1 : K) else 0 := by
      have hLY_eq : L_Y = substComp L (fun a : ν ↦ (X (Sum.inr a) : MvPowerSeries (ν ⊕ ν) K)) := by
        funext a; rw [substComp_apply]; exact MvPowerSeries.rename_eq_subst Sum.inr (L a)
      rw [hLY_eq, originJacobian_substComp L (fun _ ↦ constantCoeff_X _)]
      refine congrArg (originJacobian L * ·) (Matrix.ext fun a t ↦ ?_)
      rw [Matrix.of_apply, originJacobian_eq_coeff_single, coeff_X]
      split_ifs with h1 h2 <;> simp_all [Finsupp.single_left_inj (one_ne_zero (α := ℕ))]
    rw [hLF, hJ_sum, hJX, hJY, ← Matrix.mul_add] at hJ
    have hmul_eq : (originJacobian L)⁻¹ * (originJacobian L * originJacobian Fser) =
        (originJacobian L)⁻¹ * (originJacobian L *
          ((Matrix.of fun (a : ν) (t : ν ⊕ ν) ↦ if Sum.inl a = t then (1 : K) else 0) +
           Matrix.of fun (a : ν) (t : ν ⊕ ν) ↦ if Sum.inr a = t then (1 : K) else 0)) :=
      congrArg ((originJacobian L)⁻¹ * ·) hJ.symm
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetK,
      Matrix.one_mul, Matrix.one_mul] at hmul_eq
    rw [hmul_eq]
    ext i s; rcases s with j | j <;> simp [eq_comm]
  { toSeries := fun i ↦ (Fser i).toSubring R (hFR i)
    zero_constantCoeff := fun i ↦ by
      rw [← Subtype.coe_inj, ZeroMemClass.coe_zero, constantCoeff_toSubring, hF₀]
    lin_coeff_left := fun i j ↦ by
      rw [← Subtype.coe_inj, coeff_toSubring]
      have h := congrFun (congrFun hLF_lin i) (Sum.inl j)
      rw [originJacobian_eq_coeff_single] at h
      simp only [Matrix.of_apply, Sum.elim_inl] at h
      rw [h]; split_ifs <;> simp
    lin_coeff_right := fun i j ↦ by
      rw [← Subtype.coe_inj, coeff_toSubring]
      have h := congrFun (congrFun hLF_lin i) (Sum.inr j)
      rw [originJacobian_eq_coeff_single] at h
      simp only [Matrix.of_apply, Sum.elim_inr] at h
      rw [h]; split_ifs <;> simp
    assoc := by
      let FR : ν → MvPowerSeries (ν ⊕ ν) R := fun i ↦ (Fser i).toSubring R (hFR i)
      let xR : ν → MvPowerSeries ((ν ⊕ ν) ⊕ ν) R := fun a ↦ X (Sum.inl (Sum.inl a))
      let yR : ν → MvPowerSeries ((ν ⊕ ν) ⊕ ν) R := fun a ↦ X (Sum.inl (Sum.inr a))
      let zR : ν → MvPowerSeries ((ν ⊕ ν) ⊕ ν) R := fun a ↦ X (Sum.inr a)
      let AR : ν ⊕ ν → MvPowerSeries ((ν ⊕ ν) ⊕ ν) R := Sum.elim (substComp FR (Sum.elim xR yR)) zR
      let BR : ν ⊕ ν → MvPowerSeries ((ν ⊕ ν) ⊕ ν) R := Sum.elim xR (substComp FR (Sum.elim yR zR))
      have hxy₀ : ∀ s : ν ⊕ ν, constantCoeff (Sum.elim xR yR s) = 0 := by
        rintro (a | a) <;> exact constantCoeff_X _
      have hyz₀ : ∀ s : ν ⊕ ν, constantCoeff (Sum.elim yR zR s) = 0 := by
        rintro (a | a) <;> exact constantCoeff_X _
      have hAR₀ : ∀ s : ν ⊕ ν, constantCoeff (AR s) = 0 := by
        rintro (a | a)
        · dsimp [AR]
          rw [constantCoeff_substComp FR hxy₀, ← Subtype.coe_inj,
            ZeroMemClass.coe_zero, constantCoeff_toSubring, hF₀]
        · exact constantCoeff_X _
      have hBR₀ : ∀ s : ν ⊕ ν, constantCoeff (BR s) = 0 := by
        rintro (a | a)
        · exact constantCoeff_X _
        · dsimp [BR]
          rw [constantCoeff_substComp FR hyz₀, ← Subtype.coe_inj,
            ZeroMemClass.coe_zero, constantCoeff_toSubring, hF₀]
      have hmap_F : (fun i ↦ MvPowerSeries.map R.subtype (FR i)) = Fser := funext fun i ↦
        map_toSubring _ _ _
      have hL_assoc :
          substComp L (fun i ↦ MvPowerSeries.map R.subtype (substComp FR AR i)) =
          substComp L (fun i ↦ MvPowerSeries.map R.subtype (substComp FR BR i)) := by
        have hLHS_map : (fun i ↦ MvPowerSeries.map R.subtype (substComp FR AR i)) =
            substComp Fser (fun s ↦ MvPowerSeries.map R.subtype (AR s)) := by
          rw [map_substComp_subring FR hAR₀, hmap_F]
        have hRHS_map : (fun i ↦ MvPowerSeries.map R.subtype (substComp FR BR i)) =
            substComp Fser (fun s ↦ MvPowerSeries.map R.subtype (BR s)) := by
          rw [map_substComp_subring FR hBR₀, hmap_F]
        have hAR_K : (fun s : ν ⊕ ν ↦ MvPowerSeries.map R.subtype (AR s)) =
            Sum.elim (substComp Fser (Sum.elim (fun a ↦ X (Sum.inl (Sum.inl a)))
              (fun a ↦ X (Sum.inl (Sum.inr a))))) (fun a ↦ X (Sum.inr a)) := by
          funext s; rcases s with a | a
          · simp only [AR, Sum.elim_inl, substComp_apply,
              map_subst (hasSubst_of_constantCoeff_zero hxy₀)]
            rw [congrFun hmap_F a]
            congr 1; funext u; rcases u with b | b <;> simp [xR, yR, map_X]
          · simp [AR, zR, map_X]
        have hBR_K : (fun s : ν ⊕ ν ↦ MvPowerSeries.map R.subtype (BR s)) =
            Sum.elim (fun a ↦ X (Sum.inl (Sum.inl a)))
              (substComp Fser (Sum.elim (fun a ↦ X (Sum.inl (Sum.inr a)))
                (fun a ↦ X (Sum.inr a)))) := by
          funext s; rcases s with a | a
          · simp [BR, xR, map_X]
          · simp only [BR, Sum.elim_inr, substComp_apply,
              map_subst (hasSubst_of_constantCoeff_zero hyz₀)]
            rw [congrFun hmap_F a]
            congr 1; funext u; rcases u with b | b <;> simp [yR, zR, map_X]
        have hsum_F_assoc : ∀ (u v : ν → MvPowerSeries ((ν ⊕ ν) ⊕ ν) K)
            (hu₀ : ∀ a, constantCoeff (u a) = 0) (hv₀ : ∀ a, constantCoeff (v a) = 0),
            substComp L (substComp Fser (Sum.elim u v)) = substComp L u + substComp L v :=
          fun u v hu₀ hv₀ ↦ by
            have huv₀ : ∀ s : ν ⊕ ν, constantCoeff (Sum.elim u v s) = 0 := by
              rintro (a | a) <;> simp [hu₀, hv₀]
            rw [← substComp_assoc L hF₀ huv₀, hLF]
            funext a
            rw [substComp_apply, Pi.add_apply, Pi.add_apply,
              subst_add (hasSubst_of_constantCoeff_zero huv₀)]
            have hLX_eq : L_X a = subst (X ∘ Sum.inl : ν → MvPowerSeries (ν ⊕ ν) K) (L a) :=
              MvPowerSeries.rename_eq_subst Sum.inl (L a)
            have hLY_eq : L_Y a = subst (X ∘ Sum.inr : ν → MvPowerSeries (ν ⊕ ν) K) (L a) :=
              MvPowerSeries.rename_eq_subst Sum.inr (L a)
            rw [hLX_eq, hLY_eq, subst_comp_subst_apply (HasSubst.X_comp _)
              (hasSubst_of_constantCoeff_zero huv₀),
              subst_comp_subst_apply (HasSubst.X_comp _) (hasSubst_of_constantCoeff_zero huv₀),
              substComp_apply, substComp_apply]
            have hu_eq : (fun s ↦ subst (Sum.elim u v)
                ((X ∘ Sum.inl : ν → MvPowerSeries (ν ⊕ ν) K) s)) = u := funext fun b ↦ by
              dsimp only [Function.comp_apply]
              rw [MvPowerSeries.subst_X (R := K) (hasSubst_of_constantCoeff_zero huv₀),
                Sum.elim_inl]
            have hv_eq : (fun s ↦ subst (Sum.elim u v)
                ((X ∘ Sum.inr : ν → MvPowerSeries (ν ⊕ ν) K) s)) = v := funext fun b ↦ by
              dsimp only [Function.comp_apply]
              rw [MvPowerSeries.subst_X (R := K) (hasSubst_of_constantCoeff_zero huv₀),
                Sum.elim_inr]
            rw [hu_eq, hv_eq]
        have hFxy₀ : ∀ a, constantCoeff (substComp Fser (Sum.elim
            (fun b ↦ (X (Sum.inl (Sum.inl b)) : MvPowerSeries ((ν ⊕ ν) ⊕ ν) K))
            (fun b ↦ X (Sum.inl (Sum.inr b)))) a) = 0 := fun a ↦ by
          rw [constantCoeff_substComp Fser (by rintro (b | b) <;> simp), hF₀]
        have hFyz₀ : ∀ a, constantCoeff (substComp Fser (Sum.elim
            (fun b ↦ (X (Sum.inl (Sum.inr b)) : MvPowerSeries ((ν ⊕ ν) ⊕ ν) K))
            (fun b ↦ X (Sum.inr b))) a) = 0 := fun a ↦ by
          rw [constantCoeff_substComp Fser (by rintro (b | b) <;> simp), hF₀]
        rw [hLHS_map, hRHS_map, hAR_K, hBR_K,
          hsum_F_assoc _ _ hFxy₀ (fun _ ↦ constantCoeff_X _),
          hsum_F_assoc _ _ (fun _ ↦ constantCoeff_X _) (fun _ ↦ constantCoeff_X _),
          hsum_F_assoc _ _ (fun _ ↦ constantCoeff_X _) hFyz₀,
          hsum_F_assoc _ _ (fun _ ↦ constantCoeff_X _) (fun _ ↦ constantCoeff_X _),
          add_assoc]
      have hK_eq := substComp_assoc_cancel_of_feqSolution L hL₀ hdetK
        (fun a ↦ by
          rw [constantCoeff_map, constantCoeff_substComp FR hAR₀, ← constantCoeff_map,
            map_toSubring, hF₀])
        (fun a ↦ by
          rw [constantCoeff_map, constantCoeff_substComp FR hBR₀, ← constantCoeff_map,
            map_toSubring, hF₀]) hL_assoc
      funext i; apply MvPowerSeries.ext; intro D
      rw [← Subtype.coe_inj]
      have hD := congrArg (coeff D) (congrFun hK_eq i)
      simpa [coeff_map] using hD }

/-- `feqFormalGroup` is a commutative formal group law (Theorem part (2)). -/
instance instIsCommFeqFormalGroup {ν : Type*} [Fintype ν] [DecidableEq ν]
    {R : Subring K} {π : K} (hπ : π ∈ R)
    {p q : ℕ} [NeZero q] (hp : p.Prime) (hq : ∃ r : ℕ, 1 ≤ r ∧ q = p ^ r)
    (hpI : ∃ c ∈ R, (p : K) = c * π) (σ : K →+* K) (hσR : Set.MapsTo σ R R)
    (hσFrob : ∀ a ∈ R, ∃ b ∈ R, σ a - a ^ q = π * b)
    (hσπ : ∃ u : Rˣ, σ π = (u : K) * π)
    {s : ℕ → Matrix ν ν K} (hs : ∀ k i j, π * s k i j ∈ R)
    {g : ν → MvPowerSeries ν K} (hg₀ : ∀ i, constantCoeff (g i) = 0)
    (hgR : ∀ i d, coeff d (g i) ∈ R)
    (hdet : IsUnit (Matrix.of fun i j ↦ (⟨originJacobian g i j, by
      rw [originJacobian_eq_coeff_single]; exact hgR i _⟩ : R)).det) :
    (feqFormalGroup hπ hp hq hpI σ hσR hσFrob hσπ hs hg₀ hgR hdet).IsComm := by
  refine ⟨?_⟩
  let F := feqFormalGroup hπ hp hq hpI σ hσR hσFrob hσπ hs hg₀ hgR hdet
  let L := feqSolution q σ s g
  have hL₀ : ∀ a, constantCoeff (L a) = 0 := coeff_feqSolution_zero q σ s hg₀
  have hdetK : IsUnit (originJacobian L).det :=
    isUnit_det_originJacobian_feqSolution hp hq σ s hgR hdet
  have hinv₀ : ∀ a, constantCoeff (formalCoordInv L a) = 0 :=
    constantCoeff_formalCoordInv hL₀ hdetK
  let xR : ν → MvPowerSeries (ν ⊕ ν) R := fun a ↦ X (Sum.inl a)
  let yR : ν → MvPowerSeries (ν ⊕ ν) R := fun a ↦ X (Sum.inr a)
  have hx₀ : ∀ a, constantCoeff (xR a) = 0 := fun _ ↦ constantCoeff_X _
  have hy₀ : ∀ a, constantCoeff (yR a) = 0 := fun _ ↦ constantCoeff_X _
  have hsw₀ : ∀ s : ν ⊕ ν, constantCoeff (Sum.elim yR xR s) = 0 := by
    rintro (a | a) <;> exact constantCoeff_X _
  have hF_toSeries : (fun i ↦ MvPowerSeries.map R.subtype (F.toSeries i)) =
      feqFormalGroupSeries q σ s g := funext fun i ↦ map_toSubring _ _ _
  have hL_comm :
      substComp L (fun i ↦ MvPowerSeries.map R.subtype (F.evalPair yR xR i)) =
      substComp L (fun i ↦ MvPowerSeries.map R.subtype (F.toSeries i)) := by
    have hmap_sw : (fun i ↦ MvPowerSeries.map R.subtype (F.evalPair yR xR i)) =
        substComp (feqFormalGroupSeries q σ s g)
          (Sum.elim (fun a ↦ (X (Sum.inr a) : MvPowerSeries (ν ⊕ ν) K))
            (fun a ↦ X (Sum.inl a))) := by
      funext i
      rw [evalPair_apply, map_subst (hasSubst_of_constantCoeff_zero hsw₀)]
      rw [substComp_apply, congrFun hF_toSeries i]
      congr 1; funext s; rcases s with a | a <;> simp [xR, yR, map_X]
    have hswK₀ : ∀ s : ν ⊕ ν, constantCoeff (Sum.elim
        (fun a : ν ↦ (X (Sum.inr a) : MvPowerSeries (ν ⊕ ν) K))
        (fun a ↦ X (Sum.inl a)) s) = 0 := by rintro (a | a) <;> simp
    let L_X : ν → MvPowerSeries (ν ⊕ ν) K := fun i ↦ MvPowerSeries.rename Sum.inl (L i)
    let L_Y : ν → MvPowerSeries (ν ⊕ ν) K := fun i ↦ MvPowerSeries.rename Sum.inr (L i)
    have hLX₀ : ∀ a, constantCoeff (L_X a) = 0 := fun a ↦ by
      dsimp [L_X]; rw [constantCoeff_rename, hL₀]
    have hLY₀ : ∀ a, constantCoeff (L_Y a) = 0 := fun a ↦ by
      dsimp [L_Y]; rw [constantCoeff_rename, hL₀]
    have hLXY₀ : ∀ a, constantCoeff ((L_X + L_Y) a) = 0 := fun a ↦ by
      rw [Pi.add_apply, map_add, hLX₀, hLY₀, add_zero]
    have hLF : substComp L (feqFormalGroupSeries q σ s g) = L_X + L_Y := by
      dsimp [feqFormalGroupSeries]
      rw [← substComp_assoc L hinv₀ hLXY₀, substComp_formalCoordInv_right hL₀ hdetK,
        X_substComp hLXY₀]
    rw [hmap_sw, hF_toSeries, hLF, ← substComp_assoc L (fun a ↦ by
      dsimp [feqFormalGroupSeries]; rw [constantCoeff_substComp _ hLXY₀, hinv₀]) hswK₀, hLF]
    funext i
    rw [substComp_apply, Pi.add_apply, subst_add (hasSubst_of_constantCoeff_zero hswK₀)]
    have hLX_eq : L_X i = subst (X ∘ Sum.inl : ν → MvPowerSeries (ν ⊕ ν) K) (L i) :=
      MvPowerSeries.rename_eq_subst Sum.inl (L i)
    have hLY_eq : L_Y i = subst (X ∘ Sum.inr : ν → MvPowerSeries (ν ⊕ ν) K) (L i) :=
      MvPowerSeries.rename_eq_subst Sum.inr (L i)
    rw [hLX_eq, hLY_eq, subst_comp_subst_apply (HasSubst.X_comp _)
      (hasSubst_of_constantCoeff_zero hswK₀),
      subst_comp_subst_apply (HasSubst.X_comp _) (hasSubst_of_constantCoeff_zero hswK₀)]
    have h1 : (fun b ↦ subst (Sum.elim (fun a ↦ (X (Sum.inr a) : MvPowerSeries (ν ⊕ ν) K))
        (fun a ↦ X (Sum.inl a))) ((X ∘ Sum.inl : ν → MvPowerSeries (ν ⊕ ν) K) b)) =
        fun a ↦ X (Sum.inr a) :=
      funext fun b ↦ by
        dsimp only [Function.comp_apply]
        rw [MvPowerSeries.subst_X (R := K) (hasSubst_of_constantCoeff_zero hswK₀), Sum.elim_inl]
    have h2 : (fun b ↦ subst (Sum.elim (fun a ↦ (X (Sum.inr a) : MvPowerSeries (ν ⊕ ν) K))
        (fun a ↦ X (Sum.inl a))) ((X ∘ Sum.inr : ν → MvPowerSeries (ν ⊕ ν) K) b)) =
        fun a ↦ X (Sum.inl a) :=
      funext fun b ↦ by
        dsimp only [Function.comp_apply]
        rw [MvPowerSeries.subst_X (R := K) (hasSubst_of_constantCoeff_zero hswK₀), Sum.elim_inr]
    rw [h1, h2, add_comm]; rfl
  have hK_eq := substComp_assoc_cancel_of_feqSolution L hL₀ hdetK
    (fun a ↦ by rw [constantCoeff_map, F.constantCoeff_evalPair hy₀ hx₀, map_zero])
    (fun a ↦ by rw [constantCoeff_map, F.zero_constantCoeff, map_zero]) hL_comm
  funext i; apply MvPowerSeries.ext; intro D
  rw [← Subtype.coe_inj]
  have hD := congrArg (coeff D) (congrFun hK_eq i)
  simpa [coeff_map] using hD

/-- Base-change logarithm identity `L_g(F_g(f, h)) = L_g(f) + L_g(h)` for `R`-valued
constant-free tuples `f, h` (Theorem part (2)). -/
theorem substComp_feqFormalGroup_evalPair {ν τ : Type*} [Fintype ν] [DecidableEq ν]
    {R : Subring K} {π : K} (hπ : π ∈ R)
    {p q : ℕ} [NeZero q] (hp : p.Prime) (hq : ∃ r : ℕ, 1 ≤ r ∧ q = p ^ r)
    (hpI : ∃ c ∈ R, (p : K) = c * π) (σ : K →+* K) (hσR : Set.MapsTo σ R R)
    (hσFrob : ∀ a ∈ R, ∃ b ∈ R, σ a - a ^ q = π * b)
    (hσπ : ∃ u : Rˣ, σ π = (u : K) * π)
    {s : ℕ → Matrix ν ν K} (hs : ∀ k i j, π * s k i j ∈ R)
    {g : ν → MvPowerSeries ν K} (hg₀ : ∀ i, constantCoeff (g i) = 0)
    (hgR : ∀ i d, coeff d (g i) ∈ R)
    (hdet : IsUnit (Matrix.of fun i j ↦ (⟨originJacobian g i j, by
      rw [originJacobian_eq_coeff_single]; exact hgR i _⟩ : R)).det)
    {f h : ν → MvPowerSeries τ R} (hf₀ : ∀ i, constantCoeff (f i) = 0)
    (hh₀ : ∀ i, constantCoeff (h i) = 0) :
    let F := feqFormalGroup hπ hp hq hpI σ hσR hσFrob hσπ hs hg₀ hgR hdet
    substComp (feqSolution q σ s g)
        (fun i ↦ MvPowerSeries.map R.subtype (F.evalPair f h i)) =
      substComp (feqSolution q σ s g) (fun i ↦ MvPowerSeries.map R.subtype (f i)) +
        substComp (feqSolution q σ s g) (fun i ↦ MvPowerSeries.map R.subtype (h i)) := by
  have hdetK := isUnit_det_originJacobian_feqSolution hp hq σ s hgR hdet
  have hL₀ : ∀ a, constantCoeff (feqSolution q σ s g a) = 0 := coeff_feqSolution_zero q σ s hg₀
  set F := feqFormalGroup hπ hp hq hpI σ hσR hσFrob hσπ hs hg₀ hgR hdet
  set L := feqSolution q σ s g
  have hinv₀ : ∀ a, constantCoeff (formalCoordInv L a) = 0 :=
    constantCoeff_formalCoordInv hL₀ hdetK
  let L_X : ν → MvPowerSeries (ν ⊕ ν) K := fun i ↦ MvPowerSeries.rename Sum.inl (L i)
  let L_Y : ν → MvPowerSeries (ν ⊕ ν) K := fun i ↦ MvPowerSeries.rename Sum.inr (L i)
  have hLX₀ : ∀ a, constantCoeff (L_X a) = 0 := fun a ↦ by
    dsimp [L_X]; rw [constantCoeff_rename, hL₀]
  have hLY₀ : ∀ a, constantCoeff (L_Y a) = 0 := fun a ↦ by
    dsimp [L_Y]; rw [constantCoeff_rename, hL₀]
  have hLXY₀ : ∀ a, constantCoeff ((L_X + L_Y) a) = 0 := fun a ↦ by
    rw [Pi.add_apply, map_add, hLX₀, hLY₀, add_zero]
  have hFser₀ : ∀ a, constantCoeff (feqFormalGroupSeries q σ s g a) = 0 := fun a ↦ by
    dsimp [feqFormalGroupSeries]; rw [constantCoeff_substComp _ hLXY₀, hinv₀]
  have hLF : substComp L (feqFormalGroupSeries q σ s g) = L_X + L_Y := by
    dsimp [feqFormalGroupSeries]
    rw [← substComp_assoc L hinv₀ hLXY₀, substComp_formalCoordInv_right hL₀ hdetK,
      X_substComp hLXY₀]
  have hfh₀ : ∀ s : ν ⊕ ν, constantCoeff (Sum.elim f h s) = 0 := by
    rintro (a | a) <;> simp [hf₀, hh₀]
  let fK : ν → MvPowerSeries τ K := fun i ↦ MvPowerSeries.map R.subtype (f i)
  let hK : ν → MvPowerSeries τ K := fun i ↦ MvPowerSeries.map R.subtype (h i)
  have hfhK₀ : ∀ s : ν ⊕ ν, constantCoeff (Sum.elim fK hK s) = 0 := by
    rintro (a | a) <;> simp [fK, hK, hf₀, hh₀]
  have hmap_ev : (fun i ↦ MvPowerSeries.map R.subtype (F.evalPair f h i)) =
      substComp (feqFormalGroupSeries q σ s g) (Sum.elim fK hK) := by
    funext i
    rw [evalPair_apply, map_subst (hasSubst_of_constantCoeff_zero hfh₀), substComp_apply]
    have hF_toSeries : (fun a ↦ MvPowerSeries.map R.subtype (F.toSeries a)) =
        feqFormalGroupSeries q σ s g := funext fun a ↦ map_toSubring _ _ _
    rw [congrFun hF_toSeries i]
    congr 1; funext s; rcases s with a | a <;> rfl
  have hLX_eq : ∀ i, L_X i = subst (X ∘ Sum.inl : ν → MvPowerSeries (ν ⊕ ν) K) (L i) := fun i ↦
    MvPowerSeries.rename_eq_subst Sum.inl (L i)
  have hLY_eq : ∀ i, L_Y i = subst (X ∘ Sum.inr : ν → MvPowerSeries (ν ⊕ ν) K) (L i) := fun i ↦
    MvPowerSeries.rename_eq_subst Sum.inr (L i)
  change substComp L (fun i ↦ MvPowerSeries.map R.subtype (F.evalPair f h i)) =
    substComp L fK + substComp L hK
  rw [hmap_ev, ← substComp_assoc L hFser₀ hfhK₀, hLF]
  funext i
  rw [substComp_apply, Pi.add_apply, Pi.add_apply, subst_add (hasSubst_of_constantCoeff_zero hfhK₀),
    hLX_eq i, hLY_eq i,
    subst_comp_subst_apply (HasSubst.X_comp _) (hasSubst_of_constantCoeff_zero hfhK₀),
    subst_comp_subst_apply (HasSubst.X_comp _) (hasSubst_of_constantCoeff_zero hfhK₀)]
  have h1 : (fun b ↦ subst (Sum.elim fK hK) ((X ∘ Sum.inl : ν → MvPowerSeries (ν ⊕ ν) K) b)) =
      fK := funext fun b ↦ by
    rw [Function.comp_apply, MvPowerSeries.subst_X (hasSubst_of_constantCoeff_zero hfhK₀),
      Sum.elim_inl]
  have h2 : (fun b ↦ subst (Sum.elim fK hK) ((X ∘ Sum.inr : ν → MvPowerSeries (ν ⊕ ν) K) b)) =
      hK := funext fun b ↦ by
    rw [Function.comp_apply, MvPowerSeries.subst_X (hasSubst_of_constantCoeff_zero hfhK₀),
      Sum.elim_inr]
  rw [h1, h2, substComp_apply, substComp_apply]

/-- **Congruence equivalence** (Theorem part (4)): for constant-free integral tuples
`γ, δ : ν → MvPowerSeries τ K` and any `m ≥ 1`, `γ ≡ δ (mod π ^ m * R)` if and only if
`L_g(γ) ≡ L_g(δ) (mod π ^ m * R)`. -/
theorem feq_congruence_iff {ν τ : Type*} [Fintype ν] [DecidableEq ν] [Finite τ]
    {R : Subring K} {π : K} (hπ : π ∈ R)
    {p q : ℕ} [NeZero q] (hp : p.Prime) (hq : ∃ r : ℕ, 1 ≤ r ∧ q = p ^ r)
    (hpI : ∃ c ∈ R, (p : K) = c * π) (σ : K →+* K) (hσR : Set.MapsTo σ R R)
    (hσFrob : ∀ a ∈ R, ∃ b ∈ R, σ a - a ^ q = π * b)
    (hσπ : ∃ u : Rˣ, σ π = (u : K) * π)
    {s : ℕ → Matrix ν ν K} (hs : ∀ k i j, π * s k i j ∈ R)
    {g : ν → MvPowerSeries ν K} (hg₀ : ∀ i, constantCoeff (g i) = 0)
    (hgR : ∀ i d, coeff d (g i) ∈ R)
    (hdet : IsUnit (Matrix.of fun i j ↦ (⟨originJacobian g i j, by
      rw [originJacobian_eq_coeff_single]; exact hgR i _⟩ : R)).det)
    {γ δ : ν → MvPowerSeries τ K}
    (hγ₀ : ∀ i, constantCoeff (γ i) = 0) (hδ₀ : ∀ i, constantCoeff (δ i) = 0)
    (hγR : ∀ i d, coeff d (γ i) ∈ R) (hδR : ∀ i d, coeff d (δ i) ∈ R)
    {m : ℕ} (hm : 1 ≤ m) :
    (∀ i d, ∃ r0 ∈ R, coeff d (γ i - δ i) = π ^ m * r0) ↔
      (∀ i d, ∃ r0 ∈ R,
        coeff d (substComp (feqSolution q σ s g) γ i -
          substComp (feqSolution q σ s g) δ i) = π ^ m * r0) := by
  have hq2 : 2 ≤ q := two_le_of_prime_pow hp hq
  set L := feqSolution q σ s g
  have hL₀ : ∀ a, constantCoeff (L a) = 0 := coeff_feqSolution_zero q σ s hg₀
  have hL_inst : (fun a ↦ MvPowerSeries.map (σ ^ 0) (feqSolution q σ s g a)) = L := by
    funext a
    rw [pow_zero, show (1 : K →+* K) = RingHom.id K from rfl, MvPowerSeries.map_id]
    rfl
  constructor
  · intro hcong i D
    have hsub := substComp_sigma_feqSolution_sub_mem hπ hp hq hpI σ hσR hσπ hs hgR
      hγ₀ hδ₀ hγR hm hcong 0 i D
    rwa [hL_inst] at hsub
  · intro hLcong
    let F := feqFormalGroup hπ hp hq hpI σ hσR hσFrob hσπ hs hg₀ hgR hdet
    have : F.IsComm := instIsCommFeqFormalGroup hπ hp hq hpI σ hσR hσFrob hσπ hs hg₀ hgR hdet
    let γR : ν → MvPowerSeries τ R := fun i ↦ (γ i).toSubring R (hγR i)
    let δR : ν → MvPowerSeries τ R := fun i ↦ (δ i).toSubring R (hδR i)
    have hγR₀ : ∀ i, constantCoeff (γR i) = 0 := fun i ↦ by
      rw [← Subtype.coe_inj, ZeroMemClass.coe_zero, constantCoeff_toSubring, hγ₀]
    have hδR₀ : ∀ i, constantCoeff (δR i) = 0 := fun i ↦ by
      rw [← Subtype.coe_inj, ZeroMemClass.coe_zero, constantCoeff_toSubring, hδ₀]
    let ιδR : ν → MvPowerSeries τ R := substComp F.invSeries δR
    have hι₀ : ∀ i, constantCoeff (ιδR i) = 0 := fun i ↦ by
      rw [constantCoeff_substComp _ hδR₀, F.constantCoeff_invSeries i]
    let ψR : ν → MvPowerSeries τ R := F.evalPair γR ιδR
    have hψR₀ : ∀ i, constantCoeff (ψR i) = 0 := fun i ↦ F.constantCoeff_evalPair hγR₀ hι₀ i
    have hF_ι : F.evalPair δR ιδR = 0 := by
      have hss : (substComp (F.evalPair X F.invSeries) δR) = F.evalPair δR ιδR := by
        rw [F.substComp_evalPair (fun _ ↦ constantCoeff_X _) (fun _ ↦ F.constantCoeff_invSeries _)
          hδR₀, X_substComp hδR₀]
      rw [← hss, F.evalPair_invSeries_right]
      funext i; rw [substComp_apply, Pi.zero_apply, ← substAlgHom_apply
        (hasSubst_of_constantCoeff_zero hδR₀), map_zero, Pi.zero_apply]
    have hF_δψ : F.evalPair δR ψR = γR := by
      dsimp [ψR]
      rw [F.evalPair_comm hι₀ hγR₀, ← F.evalPair_assoc hδR₀ hι₀ hγR₀, hF_ι,
        F.evalPair_zero_left' hγR₀]
    have hL_ψ : substComp L (fun i ↦ MvPowerSeries.map R.subtype (ψR i)) =
        substComp L γ - substComp L δ := by
      have h1 := substComp_feqFormalGroup_evalPair hπ hp hq hpI σ hσR hσFrob hσπ hs hg₀ hgR hdet
        hγR₀ hι₀
      have h2 := substComp_feqFormalGroup_evalPair hπ hp hq hpI σ hσR hσFrob hσπ hs hg₀ hgR hdet
        hδR₀ hι₀
      have h0 : substComp L (fun i ↦ MvPowerSeries.map R.subtype ((0 : ν → MvPowerSeries τ R) i)) =
          0 := by
        funext a; rw [substComp_apply]; change subst (fun _ ↦ 0) (L a) = 0
        exact subst_zero_of_constantCoeff_zero (hL₀ a)
      have h2' : substComp L (fun i ↦ MvPowerSeries.map R.subtype (δR i)) +
          substComp L (fun i ↦ MvPowerSeries.map R.subtype (ιδR i)) = 0 := by
        rw [← h2]
        convert h0 using 2
        funext i
        rw [congrFun hF_ι i]
      have hι_neg : substComp L (fun i ↦ MvPowerSeries.map R.subtype (ιδR i)) =
          -substComp L (fun i ↦ MvPowerSeries.map R.subtype (δR i)) :=
        eq_neg_of_add_eq_zero_right h2'
      change substComp L (fun i ↦ MvPowerSeries.map R.subtype (F.evalPair γR ιδR i)) = _
      rw [h1, hι_neg, ← sub_eq_add_neg]
      have hmap_γ : (fun i ↦ MvPowerSeries.map R.subtype (γR i)) = γ := funext fun a ↦
        map_toSubring _ _ _
      have hmap_δ : (fun i ↦ MvPowerSeries.map R.subtype (δR i)) = δ := funext fun a ↦
        map_toSubring _ _ _
      rw [hmap_γ, hmap_δ]
    let ψK : ν → MvPowerSeries τ K := fun i ↦ MvPowerSeries.map R.subtype (ψR i)
    have hψK₀ : ∀ a, constantCoeff (ψK a) = 0 := fun a ↦ by
      change constantCoeff (MvPowerSeries.map R.subtype (ψR a)) = 0
      rw [constantCoeff_map, hψR₀ a, map_zero]
    have hψK_cong : ∀ i D, ∃ r0 ∈ R, coeff D (ψK i) = π ^ m * r0 := by
      suffices hall : ∀ N : ℕ, ∀ e : τ →₀ ℕ, e.degree ≤ N → ∀ a : ν,
          ∃ r0 ∈ R, coeff e (ψK a) = π ^ m * r0 from fun i D ↦ hall D.degree D le_rfl i
      intro N
      induction N with
      | zero =>
        intro e he a
        have he0 : e = 0 := (Finsupp.degree_eq_zero_iff e).mp (Nat.eq_zero_of_le_zero he)
        subst he0; exact ⟨0, zero_mem R, by simp [coeff_zero_eq_constantCoeff_apply, hψK₀]⟩
      | succ N ih =>
        intro e he a
        rcases lt_or_eq_of_le he with hlt | hdeg_eq
        · exact ih e (by omega) a
        · set Sfin := (Finsupp.finite_of_degree_le (σ := τ) N).toFinset
          let ψtrunc : ν → MvPowerSeries τ K := fun b ↦ truncFinset K Sfin (ψK b)
          have hψt₀ : ∀ b, constantCoeff (ψtrunc b) = 0 := fun b ↦ by
            rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
              coeff_truncFinset_of_mem _ (by simp [Sfin]), coeff_zero_eq_constantCoeff_apply, hψK₀]
          have hψtR : ∀ b d, coeff d (ψtrunc b) ∈ R := fun b d ↦ by
            classical
            rw [MvPolynomial.coeff_coe, coeff_truncFinset]
            split_ifs with hd
            · obtain ⟨r0, hr0, heq⟩ := ih d (by simpa [Sfin] using hd) b
              rw [heq]; exact mul_mem (pow_mem hπ m) hr0
            · exact zero_mem R
          have hψt_cong : ∀ b d, ∃ r0 ∈ R, coeff d (ψtrunc b - 0) = π ^ m * r0 := fun b d ↦ by
            classical
            rw [sub_zero, MvPolynomial.coeff_coe, coeff_truncFinset]
            split_ifs with hd
            · exact ih d (by simpa [Sfin] using hd) b
            · exact ⟨0, zero_mem R, by simp⟩
          have hLt_cong : ∀ b d, ∃ r0 ∈ R, coeff d (substComp L ψtrunc b) = π ^ m * r0 := by
            intro b d
            have hsub := substComp_sigma_feqSolution_sub_mem hπ hp hq hpI σ hσR hσπ hs hgR
              hψt₀ (fun _ ↦ rfl) hψtR hm hψt_cong 0 b d
            rw [hL_inst] at hsub
            have hL0 : subst (fun _ : ν ↦ (0 : MvPowerSeries τ K)) (L b) = 0 :=
              subst_zero_of_constantCoeff_zero (hL₀ b)
            simpa [hL0] using hsub
          have hΔ_ord : ∀ b, ((N + 1 : ℕ) : ℕ∞) ≤ (ψK b - ψtrunc b).order := fun b ↦
            nat_le_order fun d hd ↦ by
              have hdN : d ∈ Sfin := by simp [Sfin]; omega
              rw [map_sub, MvPolynomial.coeff_coe, coeff_truncFinset_of_mem _ hdN, sub_self]
          have hdiff_cong : ∀ b, ∃ r0 ∈ R,
              coeff e (substComp L ψK b - substComp L ψtrunc b) = π ^ m * r0 := fun b ↦ by
            obtain ⟨r1, hr1, hr1_eq⟩ := hLcong b e
            obtain ⟨r2, hr2, hr2_eq⟩ := hLt_cong b e
            refine ⟨r1 - r2, sub_mem hr1 hr2, ?_⟩
            rw [map_sub, show substComp L ψK = substComp L γ - substComp L δ from hL_ψ,
              Pi.sub_apply, hr1_eq, hr2_eq, mul_sub]
          have hlin_diff : ∀ b, coeff e (substComp L ψK b - substComp L ψtrunc b) =
              ∑ c : ν, originJacobian g b c * coeff e (ψK c) := fun b ↦ by
            rw [substComp_apply, substComp_apply,
              coeff_subst_sub_subst_of_degree_le (L b) hψK₀ hψt₀ hΔ_ord he]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            have htrunc_e : coeff e (ψtrunc c) = 0 := by
              rw [MvPolynomial.coeff_coe, coeff_truncFinset_eq_zero]; simp [Sfin, hdeg_eq]
            have hJ_eq : coeff (Finsupp.single c 1) (L b) = originJacobian g b c := by
              rw [← originJacobian_eq_coeff_single, originJacobian_feqSolution q hq2 σ s g]
            rw [hJ_eq, map_sub, htrunc_e, sub_zero]
          have hgJ : ∀ a b, originJacobian g a b ∈ R := fun a b ↦ by
            rw [originJacobian_eq_coeff_single]; exact hgR a _
          have hinv_mem : ∀ a b, (originJacobian g)⁻¹ a b ∈ R := fun a b ↦
            inv_entry_mem_of_subring_unit hgJ hdet a b
          have hsolve : coeff e (ψK a) =
              ∑ b : ν, (originJacobian g)⁻¹ a b *
                coeff e (substComp L ψK b - substComp L ψtrunc b) := by
            simp_rw [hlin_diff, Finset.mul_sum]
            rw [Finset.sum_comm]; simp_rw [← mul_assoc, ← Finset.sum_mul]
            have hinv_mul : (originJacobian g)⁻¹ * originJacobian g = 1 :=
              Matrix.nonsing_inv_mul _ (isUnit_det_of_subring_unit hgJ hdet)
            have hentry : ∀ c : ν, (∑ b : ν, (originJacobian g)⁻¹ a b * originJacobian g b c) =
                if a = c then 1 else 0 := fun c ↦ by
              simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hinv_mul a) c
            simp_rw [hentry, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
              ite_true]
          choose r_b hr_b hr_eq using hdiff_cong
          refine ⟨∑ b : ν, (originJacobian g)⁻¹ a b * r_b b,
            Subring.sum_mem _ fun b _ ↦ mul_mem (hinv_mem a b) (hr_b b), ?_⟩
          rw [hsolve, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hr_eq b]; ring
    intro i D
    let J : Ideal R := Ideal.span {(⟨π, hπ⟩ : R) ^ m}
    have hψ_quot : ∀ b, MvPowerSeries.map (Ideal.Quotient.mk J) (ψR b) = 0 := fun b ↦ by
      ext d
      rw [coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      obtain ⟨r0, hr0, heq⟩ := hψK_cong b d
      refine ⟨⟨r0, hr0⟩, Subtype.ext ?_⟩
      simpa [ψK] using heq
    have hdiff_mem : coeff D (γR i - δR i) ∈ J := by
      have hdiff_eq : γR i - δR i = F.evalPair δR ψR i - F.evalPair δR 0 i := by
        rw [hF_δψ, F.evalPair_zero_right' hδR₀]
      rw [hdiff_eq, ← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, map_sub]
      rw [evalPair_apply, evalPair_apply,
        map_subst (hasSubst_of_constantCoeff_zero (by rintro (a | a) <;> simp [hδR₀, hψR₀])),
        map_subst (hasSubst_of_constantCoeff_zero (by rintro (a | a) <;> simp [hδR₀]))]
      have harg : (fun s : ν ⊕ ν ↦ MvPowerSeries.map (Ideal.Quotient.mk J) (Sum.elim δR ψR s)) =
          fun s ↦ MvPowerSeries.map (Ideal.Quotient.mk J) (Sum.elim δR 0 s) := by
        funext s; rcases s with a | a <;> simp [hψ_quot]
      rw [harg, sub_self, map_zero]
    rw [Ideal.mem_span_singleton] at hdiff_mem
    obtain ⟨⟨r0, hr0⟩, hr0_eq⟩ := hdiff_mem
    refine ⟨r0, hr0, ?_⟩
    have hval := congrArg Subtype.val hr0_eq
    simpa [γR, δR] using hval

end MainTheorem

end MvFormalGroup
