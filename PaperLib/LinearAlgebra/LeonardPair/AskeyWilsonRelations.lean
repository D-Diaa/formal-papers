module

public import PaperLib.LinearAlgebra.LeonardPair.TridiagonalRelations

/-!
# Askey–Wilson Operator Relations for Leonard Pairs

Spectral characterization, existence, uniqueness, and closed-form scalar identities for the
Askey–Wilson operator relations of Leonard pairs $(A, A^*)$:

- Spectral equivalence characterizing `IsAskeyWilsonRelation` and `IsAskeyWilsonRelationPair` in
  terms of $P_{\beta, \gamma, \varrho}(\theta_{i-1}, \theta_i) = 0$ and the diagonal quadratic
  equations $a^*_i P_{\beta, \gamma, \varrho}(\theta_i, \theta_i) =
  \gamma^* \theta_i^2 + \omega \theta_i + \eta$.
- Existence of a scalar $8$-tuple $(\beta, \gamma, \gamma^*, \varrho, \varrho^*, \omega, \eta,
  \eta^*) \in K^8$ satisfying both Askey–Wilson relations for every Leonard pair, uniqueness for
  $d \ge 3$, and closed-form eigenvalue/diagonal formulas for $\omega, \eta, \eta^*$.

## Main declarations

- `Module.End.isAskeyWilsonRelation_iff_spectral`,
  `Module.End.isAskeyWilsonRelationPair_iff_spectral`.
- `Module.End.FormsLeonardPair.exists_isAskeyWilsonRelationPair`,
  `Module.End.FormsLeonardPair.eq_of_isAskeyWilsonRelationPair`,
  `Module.End.FormsLeonardPair.existsUnique_isAskeyWilsonRelationPair`.
- `Module.End.IsAskeyWilsonRelationPair.eta_eq`,
  `Module.End.IsAskeyWilsonRelationPair.eta_star_eq`,
  `Module.End.IsAskeyWilsonRelationPair.omega_eq`,
  `Module.End.IsAskeyWilsonRelationPair.omega_dual_eq`.
-/

open Finset Polynomial

namespace Module.End

section AskeyWilsonCharacterization

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma sandwich_quadratic_rhs {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (γstar ω η : K) (i j : Fin (d + 1)) :
    basisIdempotent A b i *
        (γstar • A ^ 2 + ω • A + algebraMap K (Module.End K V) η) *
        basisIdempotent A b j =
      if i = j then
        (γstar * (basisDiag A b i) ^ 2 + ω * basisDiag A b i + η) •
          basisIdempotent A b i
      else 0 := by
  have hθ := injective_basisDiag_of_isLeonardBasis hb hbstar
  have hact := apply_basis_of_isLeonardBasis hb
  have hEij : basisIdempotent A b i * basisIdempotent A b j =
      if i = j then basisIdempotent A b i else 0 := by
    rw [basisIdempotent_def, basisIdempotent_def]
    exact primitiveIdempotent_mul_primitiveIdempotent hθ hact i j
  have hEA : basisIdempotent A b i * A = basisDiag A b i • basisIdempotent A b i :=
    primitiveIdempotent_mul hθ hact i
  have hEA2 : basisIdempotent A b i * A ^ 2 =
      (basisDiag A b i) ^ 2 • basisIdempotent A b i := by
    rw [sq, ← mul_assoc, hEA, Algebra.smul_mul_assoc, hEA, smul_smul, ← sq]
  have halg : algebraMap K (Module.End K V) η = η • 1 := Algebra.algebraMap_eq_smul_one η
  rw [halg]
  simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
    hEA2, hEA, hEij, smul_smul]
  split_ifs with hij
  · simp only [← add_smul]
  · simp

/-- Spectral characterization of the single Askey–Wilson relation:
`IsAskeyWilsonRelation A Astar β γ ϱ γstar ω η` holds if and only if $P(\theta_{i-1}, \theta_i) = 0$
for $1 \le i \le d$ and $a^*_i P(\theta_i, \theta_i) = \gamma^* \theta_i^2 + \omega \theta_i + \eta$
for $0 \le i \le d$. -/
public theorem isAskeyWilsonRelation_iff_spectral {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (β γ ϱ γstar ω η : K) :
    IsAskeyWilsonRelation A Astar β γ ϱ γstar ω η ↔
      (∀ i : Fin d,
        askeyWilsonPoly β γ ϱ (basisDiag A b i.castSucc) (basisDiag A b i.succ) = 0) ∧
      (∀ i : Fin (d + 1),
        basisDiag Astar b i * askeyWilsonPoly β γ ϱ (basisDiag A b i) (basisDiag A b i) =
          γstar * (basisDiag A b i) ^ 2 + ω * basisDiag A b i + η) := by
  have hθ := injective_basisDiag_of_isLeonardBasis hb hbstar
  have hact := apply_basis_of_isLeonardBasis hb
  constructor
  · intro hAW
    have htri := hAW.isTridiagonalRelation
    have hcond1 := (isTridiagonalRelation_iff_askeyWilsonPoly_eq_zero hb hbstar β γ ϱ).mp htri
    refine ⟨hcond1, fun i ↦ ?_⟩
    have hdiag_eq := congr_arg
      (fun T ↦ basisIdempotent A b i * T * basisIdempotent A b i)
      (isAskeyWilsonRelation_def A Astar β γ ϱ γstar ω η |>.mp hAW)
    rw [sandwich_tridiagonalExpr hb hbstar, dual_basisIdempotent_mul_self_eq_smul hb hbstar,
      smul_smul, sandwich_quadratic_rhs hb hbstar, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      at hdiag_eq
    have hsub :
        (basisDiag Astar b i * askeyWilsonPoly β γ ϱ (basisDiag A b i) (basisDiag A b i) -
          (γstar * (basisDiag A b i) ^ 2 + ω * basisDiag A b i + η)) •
          basisIdempotent A b i = 0 := by
      rw [sub_smul, mul_comm (basisDiag Astar b i), hdiag_eq, sub_self]
    have hEne : basisIdempotent A b i ≠ 0 :=
      primitiveIdempotent_ne_zero hθ hact i
    have hsc0 := (smul_eq_zero.mp hsub).resolve_right hEne
    linear_combination hsc0
  · rintro ⟨hcond1, hcond2⟩
    rw [isAskeyWilsonRelation_def]
    rw [eq_sum_sandwich_basisIdempotent hb hbstar (tridiagonalExpr A Astar β γ ϱ),
      eq_sum_sandwich_basisIdempotent hb hbstar
        (γstar • A ^ 2 + ω • A + algebraMap K (Module.End K V) η)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sandwich_tridiagonalExpr hb hbstar, sandwich_quadratic_rhs hb hbstar]
    split_ifs with hij
    · subst hij
      rw [dual_basisIdempotent_mul_self_eq_smul hb hbstar, smul_smul,
        mul_comm _ (basisDiag Astar b i), hcond2 i]
    · by_cases hdist : 1 < |(i : ℤ) - (j : ℤ)|
      · rw [dual_basisIdempotent_mul_eq_zero_of_dist_gt_one hb hbstar hdist, smul_zero]
      · rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hi_lt : (i : ℕ) < d := by
            have := j.isLt; have : (i : ℕ) < j := hlt; omega
          let idx : Fin d := ⟨i, hi_lt⟩
          have hic : idx.castSucc = i := Fin.ext rfl
          have his : idx.succ = j := by
            apply Fin.ext
            have : (i : ℕ) < j := hlt
            rw [abs_of_neg (by omega)] at hdist
            simp [idx, Fin.succ]; omega
          rw [← hic, ← his, hcond1 idx, zero_smul]
        · have hj_lt : (j : ℕ) < d := by
            have := i.isLt; have : (j : ℕ) < i := hgt; omega
          let idx : Fin d := ⟨j, hj_lt⟩
          have hjc : idx.castSucc = j := Fin.ext rfl
          have hjs : idx.succ = i := by
            apply Fin.ext
            have : (j : ℕ) < i := hgt
            rw [abs_of_nonneg (by omega)] at hdist
            simp [idx, Fin.succ]; omega
          rw [← hjc, ← hjs, askeyWilsonPoly_comm, hcond1 idx, zero_smul]

/-- Paired spectral characterization of `IsAskeyWilsonRelationPair` in terms of the adjacent
vanishing and diagonal quadratic equations for both $(\theta_i, a^*_i)$ and
$(\theta^*_i, a_i)$. -/
public theorem isAskeyWilsonRelationPair_iff_spectral {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (β γ γstar ϱ ϱstar ω η ηstar : K) :
    IsAskeyWilsonRelationPair A Astar β γ γstar ϱ ϱstar ω η ηstar ↔
      (∀ i : Fin d,
        askeyWilsonPoly β γ ϱ (basisDiag A b i.castSucc) (basisDiag A b i.succ) = 0 ∧
        askeyWilsonPoly β γstar ϱstar
          (basisDiag Astar bstar i.castSucc) (basisDiag Astar bstar i.succ) = 0) ∧
      (∀ i : Fin (d + 1),
        basisDiag Astar b i *
          askeyWilsonPoly β γ ϱ (basisDiag A b i) (basisDiag A b i) =
            γstar * (basisDiag A b i) ^ 2 + ω * basisDiag A b i + η ∧
        basisDiag A bstar i *
          askeyWilsonPoly β γstar ϱstar
            (basisDiag Astar bstar i) (basisDiag Astar bstar i) =
            γ * (basisDiag Astar bstar i) ^ 2 + ω * basisDiag Astar bstar i + ηstar) := by
  rw [isAskeyWilsonRelationPair_def,
    isAskeyWilsonRelation_iff_spectral hb hbstar,
    isAskeyWilsonRelation_iff_spectral hbstar hb]
  simp only [forall_and]
  tauto

end AskeyWilsonCharacterization

section MainTheorem

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma exists_quadratic_poly_of_tridiagonal {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {β γ ϱ : K} (htri1 : IsTridiagonalRelation A Astar β γ ϱ) :
    ∃ c₂ c₁ c₀ : K,
      tridiagonalExpr A Astar β γ ϱ =
        c₂ • A ^ 2 + c₁ • A + algebraMap K (Module.End K V) c₀ := by
  have hθ := injective_basisDiag_of_isLeonardBasis hb hbstar
  have hact := apply_basis_of_isLeonardBasis hb
  let U := tridiagonalExpr A Astar β γ ϱ
  have hcomm : Commute A U := isTridiagonalRelation_iff_commute.mp htri1
  have hU_mem : U ∈ Algebra.adjoin K ({A} : Set (Module.End K V)) :=
    (commute_iff_mem_adjoin hθ hact).mp hcomm
  rcases exists_poly_degree_le_of_mem_adjoin hθ hact hU_mem with ⟨f, hf_deg, hfU⟩
  have hf_sum : ∀ N : ℕ, f.natDegree < N →
      Polynomial.aeval A f = ∑ m ∈ Finset.range N, f.coeff m • A ^ m := by
    intro N hN
    conv_lhs => rw [as_sum_range' f N hN]
    simp only [map_sum, aeval_monomial, Algebra.smul_def]
  have hdeg_le2 : f.natDegree ≤ 2 := by
    by_contra hh_gt
    have hh_le_d : f.natDegree ≤ d := natDegree_le_of_degree_le hf_deg
    have hf_ne : f ≠ 0 := by
      intro hf0; rw [hf0, natDegree_zero] at hh_gt; omega
    let hf_idx : Fin (d + 1) := ⟨f.natDegree, by omega⟩
    have hLHS : basisIdempotent Astar bstar hf_idx * U *
        basisIdempotent Astar bstar 0 = 0 := by
      dsimp only [U]
      rw [tridiagonalExpr_def]
      have z20 : basisIdempotent Astar bstar hf_idx * (A ^ 2 * Astar) *
          basisIdempotent Astar bstar 0 = 0 := by
        simpa [mul_assoc] using basisIdempotent_pow_mul_pow_eq_zero_of_gt hb hbstar
          (r := 2) (s := 0) (i := hf_idx) (j := 0) (by simp [hf_idx]; omega)
      have z11 : basisIdempotent Astar bstar hf_idx * (A * Astar * A) *
          basisIdempotent Astar bstar 0 = 0 := by
        simpa [mul_assoc] using basisIdempotent_pow_mul_pow_eq_zero_of_gt hb hbstar
          (r := 1) (s := 1) (i := hf_idx) (j := 0) (by simp [hf_idx]; omega)
      have z02 : basisIdempotent Astar bstar hf_idx * (Astar * A ^ 2) *
          basisIdempotent Astar bstar 0 = 0 := by
        simpa [mul_assoc] using basisIdempotent_pow_mul_pow_eq_zero_of_gt hb hbstar
          (r := 0) (s := 2) (i := hf_idx) (j := 0) (by simp [hf_idx]; omega)
      have z10 : basisIdempotent Astar bstar hf_idx * (A * Astar) *
          basisIdempotent Astar bstar 0 = 0 := by
        simpa [mul_assoc] using basisIdempotent_pow_mul_pow_eq_zero_of_gt hb hbstar
          (r := 1) (s := 0) (i := hf_idx) (j := 0) (by simp [hf_idx]; omega)
      have z01 : basisIdempotent Astar bstar hf_idx * (Astar * A) *
          basisIdempotent Astar bstar 0 = 0 := by
        simpa [mul_assoc] using basisIdempotent_pow_mul_pow_eq_zero_of_gt hb hbstar
          (r := 0) (s := 1) (i := hf_idx) (j := 0) (by simp [hf_idx]; omega)
      have z00 : basisIdempotent Astar bstar hf_idx * Astar *
          basisIdempotent Astar bstar 0 = 0 := by
        simpa [mul_assoc] using basisIdempotent_pow_mul_pow_eq_zero_of_gt hb hbstar
          (r := 0) (s := 0) (i := hf_idx) (j := 0) (by simp [hf_idx]; omega)
      simp only [mul_sub, sub_mul, mul_add, add_mul, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, z20, z11, z02, z10, z01, z00, smul_zero, add_zero, sub_self]
    have hRHS : basisIdempotent Astar bstar hf_idx * Polynomial.aeval A f *
        basisIdempotent Astar bstar 0 =
        f.coeff f.natDegree •
          (basisIdempotent Astar bstar hf_idx * A ^ f.natDegree *
            basisIdempotent Astar bstar 0) := by
      rw [hf_sum (f.natDegree + 1) (Nat.lt_succ_self _), Finset.mul_sum, Finset.sum_mul,
        Finset.sum_eq_single f.natDegree]
      · simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      · intro m hm hmf
        have hmlt : (m : ℤ) < |(hf_idx : ℤ) - ((0 : Fin (d + 1)) : ℤ)| := by
          have := Finset.mem_range.mp hm; simp [hf_idx]; omega
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          basisIdempotent_pow_eq_zero_of_lt hb hbstar hmlt, smul_zero]
      · simp
    rw [← hfU, hRHS] at hLHS
    have hpow_ne : basisIdempotent Astar bstar hf_idx * A ^ f.natDegree *
        basisIdempotent Astar bstar 0 ≠ 0 :=
      basisIdempotent_pow_ne_zero_of_eq hb hbstar (by simp [hf_idx])
    exact leadingCoeff_ne_zero.mpr hf_ne ((smul_eq_zero.mp hLHS).resolve_right hpow_ne)
  refine ⟨f.coeff 2, f.coeff 1, f.coeff 0, ?_⟩
  have hexp := hf_sum 3 (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    ← Algebra.algebraMap_eq_smul_one] at hexp
  change U = _
  rw [← hfU, hexp]
  abel

private lemma exists_quadratic_of_tridiagonal {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {β γ γstar ϱ ϱstar : K}
    (htri : IsTridiagonalRelationPair A Astar β γ γstar ϱ ϱstar) :
    ∃ ω η : K, IsAskeyWilsonRelation A Astar β γ ϱ γstar ω η := by
  let U := tridiagonalExpr A Astar β γ ϱ
  rcases exists_quadratic_poly_of_tridiagonal hb hbstar htri.1 with ⟨c₂, c₁, c₀, hU_quad'⟩
  have hU_quad : U = c₂ • A ^ 2 + c₁ • A + algebraMap K (Module.End K V) c₀ := hU_quad'
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · let θ₀ := basisDiag A b 0
    have hA_eq : A = algebraMap K (Module.End K V) θ₀ := by
      apply b.ext; intro k; fin_cases k
      rw [apply_basis_of_isLeonardBasis hb, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, one_apply_eq_self]
      rfl
    refine ⟨0, c₂ * θ₀ ^ 2 + c₁ * θ₀ + c₀ - γstar * θ₀ ^ 2, ?_⟩
    rw [isAskeyWilsonRelation_def]
    change U = _
    rw [hU_quad, zero_smul, add_zero, hA_eq]
    simp only [Algebra.algebraMap_eq_smul_one, smul_pow, one_pow, smul_smul, ← add_smul]
    congr 1
    ring
  · by_cases hd1 : d = 1
    · subst hd1
      let θ₀ := basisDiag A b 0
      let θ₁ := basisDiag A b 1
      have hA2_dep : A ^ 2 = (θ₀ + θ₁) • A - algebraMap K (Module.End K V) (θ₀ * θ₁) := by
        apply b.ext
        intro k
        fin_cases k <;>
          simp only [Fin.zero_eta, Fin.mk_one, sq, mul_apply_eq_comp, LinearMap.sub_apply,
            LinearMap.smul_apply, Algebra.algebraMap_eq_smul_one, one_apply_eq_self,
            apply_basis_of_isLeonardBasis hb, map_smul, smul_smul, θ₀, θ₁] <;>
          module
      let δ := c₂ - γstar
      refine ⟨c₁ + δ * (θ₀ + θ₁), c₀ - δ * (θ₀ * θ₁), ?_⟩
      rw [isAskeyWilsonRelation_def]
      change U = _
      have hc2 : c₂ • A ^ 2 = γstar • A ^ 2 + δ • A ^ 2 := by
        simp only [δ, sub_smul]; abel
      rw [hU_quad, hc2, hA2_dep]
      simp only [Algebra.algebraMap_eq_smul_one]
      module
    · have hd2 : 2 ≤ d := by omega
      let f2 : Fin (d + 1) := ⟨2, by omega⟩
      have hLHS : basisIdempotent Astar bstar f2 * U * basisIdempotent Astar bstar 0 =
          (basisDiag Astar bstar ⟨0, by omega⟩ -
            β * basisDiag Astar bstar ⟨1, by omega⟩ +
            basisDiag Astar bstar ⟨2, by omega⟩) •
            (basisIdempotent Astar bstar f2 * A ^ 2 * basisIdempotent Astar bstar 0) := by
        dsimp only [U]
        rw [tridiagonalExpr_def]
        have s20 := basisIdempotent_pow_mul_pow_of_sub_eq hb hbstar (r := 2) (s := 0)
          (i := f2) (j := 0) (by simp [f2])
        have s11 := basisIdempotent_pow_mul_pow_of_sub_eq hb hbstar (r := 1) (s := 1)
          (i := f2) (j := 0) (by simp [f2])
        have s02 := basisIdempotent_pow_mul_pow_of_sub_eq hb hbstar (r := 0) (s := 2)
          (i := f2) (j := 0) (by simp [f2])
        have z10 : basisIdempotent Astar bstar f2 * (A * Astar) *
            basisIdempotent Astar bstar 0 = 0 := by
          simpa [mul_assoc] using basisIdempotent_pow_mul_pow_eq_zero_of_gt hb hbstar
            (r := 1) (s := 0) (i := f2) (j := 0) (by simp [f2])
        have z01 : basisIdempotent Astar bstar f2 * (Astar * A) *
            basisIdempotent Astar bstar 0 = 0 := by
          simpa [mul_assoc] using basisIdempotent_pow_mul_pow_eq_zero_of_gt hb hbstar
            (r := 0) (s := 1) (i := f2) (j := 0) (by simp [f2])
        have z00 : basisIdempotent Astar bstar f2 * Astar *
            basisIdempotent Astar bstar 0 = 0 := by
          simpa [mul_assoc] using basisIdempotent_pow_mul_pow_eq_zero_of_gt hb hbstar
            (r := 0) (s := 0) (i := f2) (j := 0) (by simp [f2])
        simp only [pow_zero, mul_one, pow_one] at s20 s11 s02
        have s20' : basisIdempotent Astar bstar f2 * (A ^ 2 * Astar) *
            basisIdempotent Astar bstar 0 =
            basisDiag Astar bstar ⟨0, by omega⟩ •
              (basisIdempotent Astar bstar f2 * A ^ 2 * basisIdempotent Astar bstar 0) := by
          simpa [mul_assoc] using s20
        have s11' : basisIdempotent Astar bstar f2 * (A * Astar * A) *
            basisIdempotent Astar bstar 0 =
            basisDiag Astar bstar ⟨1, by omega⟩ •
              (basisIdempotent Astar bstar f2 * A ^ 2 * basisIdempotent Astar bstar 0) := by
          simpa [mul_assoc] using s11
        have s02' : basisIdempotent Astar bstar f2 * (Astar * A ^ 2) *
            basisIdempotent Astar bstar 0 =
            basisDiag Astar bstar ⟨2, by omega⟩ •
              (basisIdempotent Astar bstar f2 * A ^ 2 * basisIdempotent Astar bstar 0) := by
          simpa [mul_assoc] using s02
        simp only [mul_sub, sub_mul, mul_add, add_mul, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, s20', s11', s02', z10, z01, z00, smul_zero, add_zero, sub_zero,
          smul_smul, ← sub_smul, ← add_smul]
      have hRHS : basisIdempotent Astar bstar f2 * U * basisIdempotent Astar bstar 0 =
          c₂ •
            (basisIdempotent Astar bstar f2 * A ^ 2 * basisIdempotent Astar bstar 0) := by
        rw [hU_quad]
        have z1 : basisIdempotent Astar bstar f2 * A * basisIdempotent Astar bstar 0 = 0 := by
          simpa using basisIdempotent_pow_eq_zero_of_lt hb hbstar (r := 1) (i := f2) (j := 0)
            (by simp [f2])
        have z0 : basisIdempotent Astar bstar f2 * 1 * basisIdempotent Astar bstar 0 = 0 := by
          simpa using basisIdempotent_pow_eq_zero_of_lt hb hbstar (r := 0) (i := f2) (j := 0)
            (by simp [f2])
        rw [Algebra.algebraMap_eq_smul_one]
        simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, z1, z0,
          smul_zero, add_zero]
      have heq_smul := hLHS.symm.trans hRHS
      have hpow_ne : basisIdempotent Astar bstar f2 * A ^ 2 *
          basisIdempotent Astar bstar 0 ≠ 0 :=
        basisIdempotent_pow_ne_zero_of_eq hb hbstar (by simp [f2])
      have hsub0 : (c₂ - (basisDiag Astar bstar ⟨0, by omega⟩ -
          β * basisDiag Astar bstar ⟨1, by omega⟩ +
          basisDiag Astar bstar ⟨2, by omega⟩)) •
          (basisIdempotent Astar bstar f2 * A ^ 2 * basisIdempotent Astar bstar 0) = 0 := by
        rw [sub_smul, heq_smul, sub_self]
      have hcoeff_eq : c₂ = γstar := by
        have h1 := (smul_eq_zero.mp hsub0).resolve_right hpow_ne
        have h2 := htri.gamma_star_eq hb hbstar 0 hd2
        linear_combination h1 - h2
      refine ⟨c₁, c₀, ?_⟩
      rw [isAskeyWilsonRelation_def]
      change U = _
      rw [hU_quad, hcoeff_eq]

private lemma commutator_ne_zero_of_pos {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (hd_pos : 0 < d) : A * Astar - Astar * A ≠ 0 := by
  intro h0
  let f1 : Fin (d + 1) := ⟨1, by omega⟩
  have hs := congr_arg
    (fun T ↦ basisIdempotent Astar bstar f1 * T * basisIdempotent Astar bstar 0) h0
  rw [mul_zero, zero_mul] at hs
  have h1 := basisIdempotent_pow_mul_pow_of_sub_eq hb hbstar (r := 1) (s := 0)
    (i := f1) (j := 0) (by simp [f1])
  have h2 := basisIdempotent_pow_mul_pow_of_sub_eq hb hbstar (r := 0) (s := 1)
    (i := f1) (j := 0) (by simp [f1])
  simp only [pow_zero, mul_one, pow_one] at h1 h2
  have h1' : basisIdempotent Astar bstar f1 * (A * Astar) *
      basisIdempotent Astar bstar 0 =
      basisDiag Astar bstar 0 •
        (basisIdempotent Astar bstar f1 * A * basisIdempotent Astar bstar 0) := by
    simpa [mul_assoc] using h1
  have h2' : basisIdempotent Astar bstar f1 * (Astar * A) *
      basisIdempotent Astar bstar 0 =
      basisDiag Astar bstar f1 •
        (basisIdempotent Astar bstar f1 * A * basisIdempotent Astar bstar 0) := by
    simpa [mul_assoc] using h2
  rw [mul_sub, sub_mul, h1', h2', ← sub_smul] at hs
  have heane : basisIdempotent Astar bstar f1 * A * basisIdempotent Astar bstar 0 ≠ 0 :=
    basisIdempotent_mul_ne_zero_of_dist_eq_one hb hbstar (by simp [f1])
  have hsc0 := (smul_eq_zero.mp hs).resolve_right heane
  have hθs := injective_basisDiag_of_isLeonardBasis hbstar hb
  exact sub_ne_zero.mpr (hθs.ne (by intro heq; have := congr_arg Fin.val heq; simp [f1] at this))
    hsc0

private lemma exists_askeyWilson_of_tridiagonal_of_pos {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (hd_pos : 0 < d) {β γ γstar ϱ ϱstar : K}
    (htri : IsTridiagonalRelationPair A Astar β γ γstar ϱ ϱstar) :
    ∃ ω η ηstar : K, IsAskeyWilsonRelationPair A Astar β γ γstar ϱ ϱstar ω η ηstar := by
  rcases exists_quadratic_of_tridiagonal hb hbstar htri with ⟨ω, η, hAW1⟩
  rcases exists_quadratic_of_tridiagonal hbstar hb htri.symm with ⟨ωstar, ηstar, hAW2⟩
  have homega_comm : (ω - ωstar) • (A * Astar - Astar * A) = 0 := by
    have c1 := congr_arg (fun T ↦ T * Astar - Astar * T)
      (isAskeyWilsonRelation_def A Astar β γ ϱ γstar ω η |>.mp hAW1)
    have c2 := congr_arg (fun T ↦ T * A - A * T)
      (isAskeyWilsonRelation_def Astar A β γstar ϱstar γ ωstar ηstar |>.mp hAW2)
    rw [tridiagonalExpr_def, Algebra.algebraMap_eq_smul_one] at c1 c2
    have hcancel :
        (ω - ωstar) • (A * Astar - Astar * A) =
        (((γstar • A ^ 2 + ω • A + η • 1) * Astar -
            Astar * (γstar • A ^ 2 + ω • A + η • 1)) +
          ((γ • Astar ^ 2 + ωstar • Astar + ηstar • 1) * A -
            A * (γ • Astar ^ 2 + ωstar • Astar + ηstar • 1))) -
        (((A ^ 2 * Astar - β • (A * Astar * A) + Astar * A ^ 2 -
              γ • (A * Astar + Astar * A) - ϱ • Astar) * Astar -
            Astar * (A ^ 2 * Astar - β • (A * Astar * A) + Astar * A ^ 2 -
              γ • (A * Astar + Astar * A) - ϱ • Astar)) +
          ((Astar ^ 2 * A - β • (Astar * A * Astar) + A * Astar ^ 2 -
              γstar • (Astar * A + A * Astar) - ϱstar • A) * A -
            A * (Astar ^ 2 * A - β • (Astar * A * Astar) + A * Astar ^ 2 -
              γstar • (Astar * A + A * Astar) - ϱstar • A))) := by
      simp only [sq, sub_mul, mul_sub, add_mul, mul_add, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, one_mul, mul_one, smul_add, smul_sub, sub_smul, mul_assoc]
      abel
    rw [hcancel, ← c1, ← c2, sub_self]
  have hω : ω = ωstar := sub_eq_zero.mp
    ((smul_eq_zero.mp homega_comm).resolve_right (commutator_ne_zero_of_pos hb hbstar hd_pos))
  subst hω
  exact ⟨ω, η, ηstar, hAW1, hAW2⟩

/-- For every Leonard pair `(A, Astar)` on `V`, there exists a sequence of scalars
$\beta, \gamma, \gamma^*, \varrho, \varrho^*, \omega, \eta, \eta^*$ satisfying both Askey–Wilson
relations. -/
public theorem FormsLeonardPair.exists_isAskeyWilsonRelationPair {A Astar : Module.End K V}
    (hLP : FormsLeonardPair A Astar) :
    ∃ β γ γstar ϱ ϱstar ω η ηstar : K,
      IsAskeyWilsonRelationPair A Astar β γ γstar ϱ ϱstar ω η ηstar := by
  rcases formsLeonardPair_iff_exists_isLeonardBasis.mp hLP with ⟨d, ⟨bstar, hbstar⟩, ⟨b, hb⟩⟩
  rcases hLP.exists_isTridiagonalRelationPair with ⟨β, γ, γstar, ϱ, ϱstar, htri⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · let θ₀ := basisDiag A b 0
    let θs₀ := basisDiag Astar bstar 0
    have hA_eq : A = algebraMap K (Module.End K V) θ₀ := by
      apply b.ext; intro k; fin_cases k
      rw [apply_basis_of_isLeonardBasis hb, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, one_apply_eq_self]
      rfl
    have hAs_eq : Astar = algebraMap K (Module.End K V) θs₀ := by
      apply bstar.ext; intro k; fin_cases k
      rw [apply_basis_of_isLeonardBasis hbstar, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, one_apply_eq_self]
      rfl
    refine ⟨β, γ, γstar, ϱ, ϱstar, 0,
      ((2 - β) * θ₀ ^ 2 - 2 * γ * θ₀ - ϱ) * θs₀ - γstar * θ₀ ^ 2,
      ((2 - β) * θs₀ ^ 2 - 2 * γstar * θs₀ - ϱstar) * θ₀ - γ * θs₀ ^ 2, ?_, ?_⟩
    · rw [isAskeyWilsonRelation_def, tridiagonalExpr_def, zero_smul, add_zero, hA_eq, hAs_eq]
      simp only [Algebra.algebraMap_eq_smul_one, smul_pow, one_pow, Algebra.mul_smul_comm,
        mul_one, smul_smul, ← add_smul, ← sub_smul]
      congr 1; ring
    · rw [isAskeyWilsonRelation_def, tridiagonalExpr_def, zero_smul, add_zero, hA_eq, hAs_eq]
      simp only [Algebra.algebraMap_eq_smul_one, smul_pow, one_pow, Algebra.mul_smul_comm,
        mul_one, smul_smul, ← add_smul, ← sub_smul]
      congr 1; ring
  · rcases exists_askeyWilson_of_tridiagonal_of_pos hb hbstar hd_pos htri with
      ⟨ω, η, ηstar, hAW⟩
    exact ⟨β, γ, γstar, ϱ, ϱstar, ω, η, ηstar, hAW⟩

/-- When $\dim_K V \ge 4$ (`(4 : Cardinal) ≤ Module.rank K V`), the 8-scalar Askey–Wilson
sequence is uniquely determined by `(A, Astar)`. -/
public theorem FormsLeonardPair.eq_of_isAskeyWilsonRelationPair {A Astar : Module.End K V}
    (hLP : FormsLeonardPair A Astar) (hrank : (4 : Cardinal) ≤ Module.rank K V)
    {β₁ γ₁ γstar₁ ϱ₁ ϱstar₁ ω₁ η₁ ηstar₁ β₂ γ₂ γstar₂ ϱ₂ ϱstar₂ ω₂ η₂ ηstar₂ : K}
    (h₁ : IsAskeyWilsonRelationPair A Astar β₁ γ₁ γstar₁ ϱ₁ ϱstar₁ ω₁ η₁ ηstar₁)
    (h₂ : IsAskeyWilsonRelationPair A Astar β₂ γ₂ γstar₂ ϱ₂ ϱstar₂ ω₂ η₂ ηstar₂) :
    β₁ = β₂ ∧ γ₁ = γ₂ ∧ γstar₁ = γstar₂ ∧ ϱ₁ = ϱ₂ ∧ ϱstar₁ = ϱstar₂ ∧
      ω₁ = ω₂ ∧ η₁ = η₂ ∧ ηstar₁ = ηstar₂ := by
  rcases hLP.eq_of_isTridiagonalRelationPair hrank
    h₁.isTridiagonalRelationPair h₂.isTridiagonalRelationPair with
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  rcases formsLeonardPair_iff_exists_isLeonardBasis.mp hLP with ⟨d, ⟨bstar, hbstar⟩, ⟨b, hb⟩⟩
  have hcard : Module.rank K V = ((d + 1 : ℕ) : Cardinal) := by
    have : Module.Finite K V := Module.Finite.of_basis b
    rw [← Module.finrank_eq_rank K V, Module.finrank_eq_card_basis b, Fintype.card_fin]
  rw [hcard] at hrank
  have hd4 : 4 ≤ d + 1 := by exact_mod_cast hrank
  have hθ := injective_basisDiag_of_isLeonardBasis hb hbstar
  have hspec1 := (isAskeyWilsonRelationPair_iff_spectral hb hbstar
    β₁ γ₁ γstar₁ ϱ₁ ϱstar₁ ω₁ η₁ ηstar₁).mp h₁
  have hspec2 := (isAskeyWilsonRelationPair_iff_spectral hb hbstar
    β₁ γ₁ γstar₁ ϱ₁ ϱstar₁ ω₂ η₂ ηstar₂).mp h₂
  have h0 := (hspec1.2 ⟨0, by omega⟩).1.symm.trans (hspec2.2 ⟨0, by omega⟩).1
  have h1 := (hspec1.2 ⟨1, by omega⟩).1.symm.trans (hspec2.2 ⟨1, by omega⟩).1
  have hdiff : (ω₁ - ω₂) * (basisDiag A b ⟨0, by omega⟩ - basisDiag A b ⟨1, by omega⟩) = 0 := by
    linear_combination h0 - h1
  have hne : basisDiag A b ⟨0, by omega⟩ - basisDiag A b ⟨1, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr (hθ.ne (by intro heq; have := congr_arg Fin.val heq; simp at this))
  have hω : ω₁ = ω₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne)
  subst hω
  have hη : η₁ = η₂ := by linear_combination h0
  have hs0 := (hspec1.2 ⟨0, by omega⟩).2.symm.trans (hspec2.2 ⟨0, by omega⟩).2
  have hηs : ηstar₁ = ηstar₂ := by linear_combination hs0
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hη, hηs⟩

/-- When `(4 : Cardinal) ≤ Module.rank K V`, there exist unique Askey–Wilson scalars
$(\beta, \gamma, \gamma^*, \varrho, \varrho^*, \omega, \eta, \eta^*)$ for any Leonard pair
`(A, Astar)`. -/
public theorem FormsLeonardPair.existsUnique_isAskeyWilsonRelationPair {A Astar : Module.End K V}
    (hLP : FormsLeonardPair A Astar) (hrank : (4 : Cardinal) ≤ Module.rank K V) :
    ∃! s : K × K × K × K × K × K × K × K,
      IsAskeyWilsonRelationPair A Astar s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1
        s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2 := by
  rcases hLP.exists_isAskeyWilsonRelationPair with
    ⟨β, γ, γstar, ϱ, ϱstar, ω, η, ηstar, hs⟩
  refine ⟨(β, γ, γstar, ϱ, ϱstar, ω, η, ηstar), hs, ?_⟩
  rintro ⟨β', γ', γstar', ϱ', ϱstar', ω', η', ηstar'⟩ hs'
  rcases hLP.eq_of_isAskeyWilsonRelationPair hrank hs' hs with
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

/-- Low-dimensional non-uniqueness example: on `Fin 2 → ℚ` ($\dim V = 2 < 4$), a Leonard pair
can admit distinct Askey–Wilson scalar sequences with different values of $\beta$. -/
public theorem exists_formsLeonardPair_fin_two_not_unique_askeyWilson :
    ∃ (A Astar : Module.End ℚ (Fin 2 → ℚ)),
      FormsLeonardPair A Astar ∧
      (∃ γ₁ γstar₁ ϱ₁ ϱstar₁ ω₁ η₁ ηstar₁ : ℚ,
        IsAskeyWilsonRelationPair A Astar 0 γ₁ γstar₁ ϱ₁ ϱstar₁ ω₁ η₁ ηstar₁) ∧
      (∃ γ₂ γstar₂ ϱ₂ ϱstar₂ ω₂ η₂ ηstar₂ : ℚ,
        IsAskeyWilsonRelationPair A Astar 1 γ₂ γstar₂ ϱ₂ ϱstar₂ ω₂ η₂ ηstar₂) := by
  rcases exists_formsLeonardPair_fin_two_not_unique_tridiagonal with
    ⟨A, Astar, hLP, ⟨γ₁, γs₁, ϱ₁, ϱs₁, ht₁⟩, ⟨γ₂, γs₂, ϱ₂, ϱs₂, ht₂⟩⟩
  rcases formsLeonardPair_iff_exists_isLeonardBasis.mp hLP with ⟨d, ⟨bstar, hbstar⟩, ⟨b, hb⟩⟩
  have hd_pos : 0 < d := by
    have hcard := b.indexEquiv (Pi.basisFun ℚ (Fin 2))
    have h2 : d + 1 = 2 :=
      Fintype.card_fin (d + 1) ▸ Fintype.card_fin 2 ▸ Fintype.card_congr hcard
    omega
  rcases exists_askeyWilson_of_tridiagonal_of_pos hb hbstar hd_pos ht₁ with
    ⟨ω₁, η₁, ηs₁, haw₁⟩
  rcases exists_askeyWilson_of_tridiagonal_of_pos hb hbstar hd_pos ht₂ with
    ⟨ω₂, η₂, ηs₂, haw₂⟩
  exact ⟨A, Astar, hLP, ⟨γ₁, γs₁, ϱ₁, ϱs₁, ω₁, η₁, ηs₁, haw₁⟩,
    ⟨γ₂, γs₂, ϱ₂, ϱs₂, ω₂, η₂, ηs₂, haw₂⟩⟩

end MainTheorem

section ParameterFormulas

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Canonical boundary extension of `basisDiag A b` (`Fin (d + 1) → K`) to `ℤ → K` defining
$\theta_{-1} = \beta \theta_0 - \theta_1 + \gamma$ and
$\theta_{d+1} = \beta \theta_d - \theta_{d-1} + \gamma$ when $d \ge 1$. -/
@[expose] public noncomputable def extendedBasisDiag {d : ℕ} (β γ : K) (A : Module.End K V)
    (b : Module.Basis (Fin (d + 1)) K V) (k : ℤ) : K :=
  if hk : 0 ≤ k ∧ k ≤ d then
    basisDiag A b ⟨k.toNat, by omega⟩
  else if k = -1 then
    if h1 : 1 ≤ d then
      β * basisDiag A b 0 - basisDiag A b ⟨1, by omega⟩ + γ
    else 0
  else if k = (d : ℤ) + 1 then
    if h1 : 1 ≤ d then
      β * basisDiag A b ⟨d, Nat.lt_succ_self d⟩ -
        basisDiag A b ⟨d - 1, by omega⟩ + γ
    else 0
  else 0

/-- Definitional expansion of `Module.End.extendedBasisDiag`. -/
public theorem extendedBasisDiag_def {d : ℕ} (β γ : K) (A : Module.End K V)
    (b : Module.Basis (Fin (d + 1)) K V) (k : ℤ) :
    extendedBasisDiag β γ A b k =
      if hk : 0 ≤ k ∧ k ≤ d then
        basisDiag A b ⟨k.toNat, by omega⟩
      else if k = -1 then
        if h1 : 1 ≤ d then β * basisDiag A b 0 - basisDiag A b ⟨1, by omega⟩ + γ else 0
      else if k = (d : ℤ) + 1 then
        if h1 : 1 ≤ d then
          β * basisDiag A b ⟨d, Nat.lt_succ_self d⟩ - basisDiag A b ⟨d - 1, by omega⟩ + γ
        else 0
      else 0 :=
  rfl

/-- `extendedBasisDiag` agrees with `basisDiag A b` on `0 ≤ i ≤ d`. -/
@[simp, grind =]
public theorem extendedBasisDiag_coe {d : ℕ} (β γ : K) (A : Module.End K V)
    (b : Module.Basis (Fin (d + 1)) K V) (i : Fin (d + 1)) :
    extendedBasisDiag β γ A b (i : ℤ) = basisDiag A b i := by
  have hi : 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ d := ⟨Int.natCast_nonneg i, by have := i.isLt; omega⟩
  simp [extendedBasisDiag_def, hi]

/-- Left boundary recurrence $\gamma = \theta_{-1} - \beta \theta_0 + \theta_1$ for
`extendedBasisDiag` when $1 \le d$. -/
public theorem extendedBasisDiag_recurrence_zero {d : ℕ} (hd : 1 ≤ d) (β γ : K)
    (A : Module.End K V) (b : Module.Basis (Fin (d + 1)) K V) :
    γ = extendedBasisDiag β γ A b (-1) - β * extendedBasisDiag β γ A b 0 +
      extendedBasisDiag β γ A b 1 := by
  have h0 : extendedBasisDiag β γ A b 0 = basisDiag A b 0 := extendedBasisDiag_coe β γ A b 0
  have h1 : extendedBasisDiag β γ A b 1 = basisDiag A b ⟨1, by omega⟩ :=
    extendedBasisDiag_coe β γ A b ⟨1, by omega⟩
  have hm1 : extendedBasisDiag β γ A b (-1) =
      β * basisDiag A b 0 - basisDiag A b ⟨1, by omega⟩ + γ := by
    rw [extendedBasisDiag_def]
    split_ifs <;> first | rfl | omega
  rw [hm1, h0, h1]
  ring

/-- Right boundary recurrence $\gamma = \theta_{d-1} - \beta \theta_d + \theta_{d+1}$ for
`extendedBasisDiag` when $1 \le d$. -/
public theorem extendedBasisDiag_recurrence_last {d : ℕ} (hd : 1 ≤ d) (β γ : K)
    (A : Module.End K V) (b : Module.Basis (Fin (d + 1)) K V) :
    γ = extendedBasisDiag β γ A b ((d : ℤ) - 1) - β * extendedBasisDiag β γ A b d +
      extendedBasisDiag β γ A b ((d : ℤ) + 1) := by
  have hdm1 : extendedBasisDiag β γ A b ((d : ℤ) - 1) = basisDiag A b ⟨d - 1, by omega⟩ := by
    have hcast : ((d : ℤ) - 1) = ((⟨d - 1, by omega⟩ : Fin (d + 1)) : ℤ) := by simp; omega
    rw [hcast, extendedBasisDiag_coe]
  have hd_eq : extendedBasisDiag β γ A b d = basisDiag A b ⟨d, Nat.lt_succ_self d⟩ :=
    extendedBasisDiag_coe β γ A b ⟨d, Nat.lt_succ_self d⟩
  have hdp1 : extendedBasisDiag β γ A b ((d : ℤ) + 1) =
      β * basisDiag A b ⟨d, Nat.lt_succ_self d⟩ - basisDiag A b ⟨d - 1, by omega⟩ + γ := by
    rw [extendedBasisDiag_def]
    split_ifs <;> first | rfl | omega
  rw [hdm1, hd_eq, hdp1]
  ring

/-- Diagonal polynomial factorization $P(\theta_i, \theta_i) =
(\theta_i - \theta_{i-1})(\theta_i - \theta_{i+1})$ for $0 \le i \le d$ when $1 \le d$. -/
public theorem IsAskeyWilsonRelationPair.askeyWilsonPoly_self_eq {d : ℕ} (hd : 1 ≤ d)
    {A Astar : Module.End K V} {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {β γ γstar ϱ ϱstar ω η ηstar : K}
    (hAW : IsAskeyWilsonRelationPair A Astar β γ γstar ϱ ϱstar ω η ηstar)
    {Θ : ℤ → K} (hΘ : ∀ k : Fin (d + 1), Θ (k : ℤ) = basisDiag A b k)
    (hΘ₀ : γ = Θ (-1) - β * Θ 0 + Θ 1)
    (hΘd : γ = Θ ((d : ℤ) - 1) - β * Θ d + Θ ((d : ℤ) + 1))
    (i : Fin (d + 1)) :
    askeyWilsonPoly β γ ϱ (basisDiag A b i) (basisDiag A b i) =
      (Θ (i : ℤ) - Θ ((i : ℤ) - 1)) * (Θ (i : ℤ) - Θ ((i : ℤ) + 1)) := by
  have htri := hAW.isTridiagonalRelationPair
  have hspec := (isAskeyWilsonRelationPair_iff_spectral hb hbstar
    β γ γstar ϱ ϱstar ω η ηstar).mp hAW
  have hrec_all : γ = Θ ((i : ℤ) - 1) - β * Θ (i : ℤ) + Θ ((i : ℤ) + 1) := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · simpa [hi0] using hΘ₀
    · by_cases hid : (i : ℕ) = d
      · simpa [hid] using hΘd
      · have hilt : (i : ℕ) < d := by have := i.isLt; omega
        have hg := htri.gamma_eq hb hbstar ((i : ℕ) - 1) (by omega)
        have c0 : Θ ((i : ℤ) - 1) = basisDiag A b ⟨(i : ℕ) - 1, by omega⟩ := by
          rw [← hΘ ⟨(i : ℕ) - 1, by omega⟩]; congr 1; simp; omega
        have c1 : Θ (i : ℤ) = basisDiag A b ⟨(i : ℕ) - 1 + 1, by omega⟩ := by
          rw [← hΘ ⟨(i : ℕ) - 1 + 1, by omega⟩]; congr 1; simp; omega
        have c2 : Θ ((i : ℤ) + 1) = basisDiag A b ⟨(i : ℕ) - 1 + 2, by omega⟩ := by
          rw [← hΘ ⟨(i : ℕ) - 1 + 2, by omega⟩]; congr 1; simp; omega
        rw [c0, c1, c2]
        exact hg
  rw [← hΘ i]
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · have hP01 := (hspec.1 ⟨0, hd⟩).1
    have c0 : basisDiag A b (⟨0, hd⟩ : Fin d).castSucc = Θ 0 := (hΘ 0).symm
    have c1 : basisDiag A b (⟨0, hd⟩ : Fin d).succ = Θ 1 := (hΘ ⟨1, by omega⟩).symm
    rw [c0, c1, askeyWilsonPoly_def] at hP01
    have hi_z : (i : ℤ) = 0 := by exact_mod_cast hi0
    rw [hi_z] at hrec_all ⊢
    rw [askeyWilsonPoly_def]
    simp only [zero_sub, zero_add] at hrec_all ⊢
    linear_combination hP01 - (Θ 0 - Θ 1) * hrec_all
  · let m : Fin d := ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
    have hPm := (hspec.1 m).1
    have cm0 : basisDiag A b m.castSucc = Θ ((i : ℤ) - 1) := by
      rw [← hΘ m.castSucc]; congr 1; simp [m, Fin.castSucc]; omega
    have cm1 : basisDiag A b m.succ = Θ (i : ℤ) := by
      rw [← hΘ m.succ]; congr 1; simp [m, Fin.succ]; omega
    rw [cm0, cm1, askeyWilsonPoly_def] at hPm
    rw [askeyWilsonPoly_def]
    linear_combination hPm - (Θ (i : ℤ) - Θ ((i : ℤ) - 1)) * hrec_all

/-- Spectral expression for $\eta$:
$\eta = a^*_i (\theta_i - \theta_{i-1})(\theta_i - \theta_{i+1}) - \gamma^* \theta_i^2 -
\omega \theta_i$ for $0 \le i \le d$ when $1 \le d$. -/
public theorem IsAskeyWilsonRelationPair.eta_eq {d : ℕ} (hd : 1 ≤ d)
    {A Astar : Module.End K V} {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {β γ γstar ϱ ϱstar ω η ηstar : K}
    (hAW : IsAskeyWilsonRelationPair A Astar β γ γstar ϱ ϱstar ω η ηstar)
    {Θ : ℤ → K} (hΘ : ∀ k : Fin (d + 1), Θ (k : ℤ) = basisDiag A b k)
    (hΘ₀ : γ = Θ (-1) - β * Θ 0 + Θ 1)
    (hΘd : γ = Θ ((d : ℤ) - 1) - β * Θ d + Θ ((d : ℤ) + 1))
    (i : Fin (d + 1)) :
    η = basisDiag Astar b i * (Θ (i : ℤ) - Θ ((i : ℤ) - 1)) *
        (Θ (i : ℤ) - Θ ((i : ℤ) + 1)) -
      γstar * (Θ (i : ℤ)) ^ 2 - ω * Θ (i : ℤ) := by
  have hcond := ((isAskeyWilsonRelationPair_iff_spectral hb hbstar
    β γ γstar ϱ ϱstar ω η ηstar).mp hAW).2 i |>.1
  rw [hAW.askeyWilsonPoly_self_eq hd hb hbstar hΘ hΘ₀ hΘd i, ← hΘ i] at hcond
  linear_combination -hcond

/-- Spectral expression for $\eta^*$:
$\eta^* = a_i (\theta^*_i - \theta^*_{i-1})(\theta^*_i - \theta^*_{i+1}) -
\gamma \theta^{*2}_i - \omega \theta^*_i$ for $0 \le i \le d$ when $1 \le d$. -/
theorem IsAskeyWilsonRelationPair.eta_star_eq {d : ℕ} (hd : 1 ≤ d)
    {A Astar : Module.End K V} {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {β γ γstar ϱ ϱstar ω η ηstar : K}
    (hAW : IsAskeyWilsonRelationPair A Astar β γ γstar ϱ ϱstar ω η ηstar)
    {Θstar : ℤ → K} (hΘs : ∀ k : Fin (d + 1), Θstar (k : ℤ) = basisDiag Astar bstar k)
    (hΘs₀ : γstar = Θstar (-1) - β * Θstar 0 + Θstar 1)
    (hΘsd : γstar = Θstar ((d : ℤ) - 1) - β * Θstar d + Θstar ((d : ℤ) + 1))
    (i : Fin (d + 1)) :
    ηstar = basisDiag A bstar i * (Θstar (i : ℤ) - Θstar ((i : ℤ) - 1)) *
        (Θstar (i : ℤ) - Θstar ((i : ℤ) + 1)) -
      γ * (Θstar (i : ℤ)) ^ 2 - ω * Θstar (i : ℤ) :=
  hAW.symm.eta_eq hd hbstar hb hΘs hΘs₀ hΘsd i

/-- Primary spectral expression for $\omega$:
$\omega = a^*_i (\theta_i - \theta_{i+1}) + a^*_{i-1}(\theta_{i-1} - \theta_{i-2}) -
\gamma^* (\theta_i + \theta_{i-1})$ for $1 \le i \le d$. -/
theorem IsAskeyWilsonRelationPair.omega_eq {d : ℕ}
    {A Astar : Module.End K V} {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {β γ γstar ϱ ϱstar ω η ηstar : K}
    (hAW : IsAskeyWilsonRelationPair A Astar β γ γstar ϱ ϱstar ω η ηstar)
    {Θ : ℤ → K} (hΘ : ∀ k : Fin (d + 1), Θ (k : ℤ) = basisDiag A b k)
    (hΘ₀ : γ = Θ (-1) - β * Θ 0 + Θ 1)
    (hΘd : γ = Θ ((d : ℤ) - 1) - β * Θ d + Θ ((d : ℤ) + 1))
    (i : Fin d) :
    ω = basisDiag Astar b i.succ * (Θ (i.succ : ℤ) - Θ ((i.succ : ℤ) + 1)) +
        basisDiag Astar b i.castSucc * (Θ (i.castSucc : ℤ) - Θ ((i.castSucc : ℤ) - 1)) -
        γstar * (Θ (i.succ : ℤ) + Θ (i.castSucc : ℤ)) := by
  have hd : 1 ≤ d := by have := i.isLt; omega
  have heta1 := hAW.eta_eq hd hb hbstar hΘ hΘ₀ hΘd i.castSucc
  have heta2 := hAW.eta_eq hd hb hbstar hΘ hΘ₀ hΘd i.succ
  have hstep1 : ((i.succ : ℤ) - 1) = (i.castSucc : ℤ) := by simp [Fin.succ, Fin.castSucc]
  have hstep2 : ((i.castSucc : ℤ) + 1) = (i.succ : ℤ) := by simp [Fin.succ, Fin.castSucc]
  rw [hstep1] at heta2
  rw [hstep2] at heta1
  have hθ := injective_basisDiag_of_isLeonardBasis hb hbstar
  have hdiff_ne : Θ (i.succ : ℤ) - Θ (i.castSucc : ℤ) ≠ 0 := by
    rw [hΘ i.succ, hΘ i.castSucc]
    exact sub_ne_zero.mpr (hθ.ne (by
      intro heq; have := congr_arg Fin.val heq; simp [Fin.succ, Fin.castSucc] at this))
  have hprod : (Θ (i.succ : ℤ) - Θ (i.castSucc : ℤ)) *
      (ω - (basisDiag Astar b i.succ * (Θ (i.succ : ℤ) - Θ ((i.succ : ℤ) + 1)) +
        basisDiag Astar b i.castSucc * (Θ (i.castSucc : ℤ) - Θ ((i.castSucc : ℤ) - 1)) -
        γstar * (Θ (i.succ : ℤ) + Θ (i.castSucc : ℤ)))) = 0 := by
    linear_combination heta2 - heta1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hdiff_ne)

/-- Dual spectral expression for $\omega$:
$\omega = a_i (\theta^*_i - \theta^*_{i+1}) + a_{i-1}(\theta^*_{i-1} - \theta^*_{i-2}) -
\gamma (\theta^*_i + \theta^*_{i-1})$ for $1 \le i \le d$. -/
theorem IsAskeyWilsonRelationPair.omega_dual_eq {d : ℕ}
    {A Astar : Module.End K V} {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {β γ γstar ϱ ϱstar ω η ηstar : K}
    (hAW : IsAskeyWilsonRelationPair A Astar β γ γstar ϱ ϱstar ω η ηstar)
    {Θstar : ℤ → K} (hΘs : ∀ k : Fin (d + 1), Θstar (k : ℤ) = basisDiag Astar bstar k)
    (hΘs₀ : γstar = Θstar (-1) - β * Θstar 0 + Θstar 1)
    (hΘsd : γstar = Θstar ((d : ℤ) - 1) - β * Θstar d + Θstar ((d : ℤ) + 1))
    (i : Fin d) :
    ω = basisDiag A bstar i.succ * (Θstar (i.succ : ℤ) - Θstar ((i.succ : ℤ) + 1)) +
        basisDiag A bstar i.castSucc *
          (Θstar (i.castSucc : ℤ) - Θstar ((i.castSucc : ℤ) - 1)) -
        γ * (Θstar (i.succ : ℤ) + Θstar (i.castSucc : ℤ)) :=
  hAW.symm.omega_eq hbstar hb hΘs hΘs₀ hΘsd i

end ParameterFormulas

end Module.End
