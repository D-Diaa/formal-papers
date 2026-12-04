module

public import PaperLib.LinearAlgebra.LeonardPair.SpectralIdempotents

/-!
# Commutator Span Identity, Spectral Tridiagonal Criterion, and Closed-Form Scalars

Commutator span identity for $\mathcal{D} = K[A]$, primitive-idempotent spectral characterization
of the tridiagonal relations, and closed-form eigenvalue formulas for Leonard pairs $(A, A^*)$.

For scalars $\beta, \gamma, \varrho \in K$, we write
- $U_{\beta, \gamma, \varrho}(A, A^*) = A^2 A^* - \beta A A^* A + A^* A^2
  - \gamma(A A^* + A^* A) - \varrho A^*$ (`tridiagonalExpr`),
- $T_{\beta, \gamma, \varrho}(A, A^*) = A U_{\beta, \gamma, \varrho}(A, A^*)
  - U_{\beta, \gamma, \varrho}(A, A^*) A$ (whose vanishing is `IsTridiagonalRelation`),
- $P_{\beta, \gamma, \varrho}(x, y) = x^2 - \beta x y + y^2 - \gamma(x + y) - \varrho$
  (`askeyWilsonPoly`).

Main results:
- Commutator span identity $\mathrm{span}_K\{X A^* Y - Y A^* X : X, Y \in \mathcal{D}\} =
  \{Z A^* - A^* Z : Z \in \mathcal{D}\}$.
- Primitive-idempotent sandwich identity for $U_{\beta, \gamma, \varrho}(A, A^*)$ and equivalence
  of $T_{\beta, \gamma, \varrho}(A, A^*) = 0$ with $P_{\beta, \gamma, \varrho}(\theta_{i-1},
  \theta_i) = 0$ for $1 \le i \le d$.
- Closed-form eigenvalue formulas for $\varrho, \varrho^*, \gamma, \gamma^*$, and $\beta + 1$.

## Main declarations

- `Module.End.sandwich_tridiagonalExpr`, `Module.End.eq_sum_sandwich_basisIdempotent`,
  `Module.End.span_skewMul_eq_commutator_adjoin`,
  `Module.End.exists_mem_adjoin_commutator_of_mem_adjoin`.
- `Module.End.isTridiagonalRelation_iff_askeyWilsonPoly_eq_zero`,
  `Module.End.isTridiagonalRelationPair_iff_askeyWilsonPoly_eq_zero`.
- `Module.End.IsTridiagonalRelationPair.rho_eq`,
  `Module.End.IsTridiagonalRelationPair.rho_star_eq`,
  `Module.End.IsTridiagonalRelationPair.gamma_eq`,
  `Module.End.IsTridiagonalRelationPair.gamma_star_eq`,
  `Module.End.IsTridiagonalRelationPair.ratio_basisDiag_eq`,
  `Module.End.IsTridiagonalRelationPair.ratio_dual_basisDiag_eq`.
-/

public section

open Finset

namespace Module.End

section CommutatorSpan

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma basisIdempotent_mul_A {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (i : Fin (d + 1)) :
    basisIdempotent A b i * A = basisDiag A b i • basisIdempotent A b i :=
  primitiveIdempotent_mul (injective_basisDiag_of_isLeonardBasis hb hbstar)
    (apply_basis_of_isLeonardBasis hb) i

private lemma A_mul_basisIdempotent {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (i : Fin (d + 1)) :
    A * basisIdempotent A b i = basisDiag A b i • basisIdempotent A b i :=
  mul_primitiveIdempotent (injective_basisDiag_of_isLeonardBasis hb hbstar)
    (apply_basis_of_isLeonardBasis hb) i

private lemma basisIdempotent_mul_A_sq {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (i : Fin (d + 1)) :
    basisIdempotent A b i * A ^ 2 = (basisDiag A b i) ^ 2 • basisIdempotent A b i := by
  rw [sq, ← mul_assoc, basisIdempotent_mul_A hb hbstar, Algebra.smul_mul_assoc,
    basisIdempotent_mul_A hb hbstar, smul_smul, ← sq]

private lemma A_sq_mul_basisIdempotent {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (i : Fin (d + 1)) :
    A ^ 2 * basisIdempotent A b i = (basisDiag A b i) ^ 2 • basisIdempotent A b i := by
  rw [sq, mul_assoc, A_mul_basisIdempotent hb hbstar, Algebra.mul_smul_comm,
    A_mul_basisIdempotent hb hbstar, smul_smul, ← sq]

/-- Fundamental primitive-idempotent sandwich identity
$E_i (A^2 A^* - \beta A A^* A + A^* A^2 - \gamma(A A^* + A^* A) - \varrho A^*) E_j =
  P(\theta_i, \theta_j) E_i A^* E_j$. -/
theorem sandwich_tridiagonalExpr {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (β γ ϱ : K) (i j : Fin (d + 1)) :
    basisIdempotent A b i * tridiagonalExpr A Astar β γ ϱ * basisIdempotent A b j =
      askeyWilsonPoly β γ ϱ (basisDiag A b i) (basisDiag A b j) •
        (basisIdempotent A b i * Astar * basisIdempotent A b j) := by
  rw [tridiagonalExpr_def, askeyWilsonPoly_def]
  have h1 : basisIdempotent A b i * (A ^ 2 * Astar) * basisIdempotent A b j =
      (basisDiag A b i) ^ 2 • (basisIdempotent A b i * Astar * basisIdempotent A b j) := by
    rw [← mul_assoc, basisIdempotent_mul_A_sq hb hbstar, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc]
  have h2 : basisIdempotent A b i * (β • (A * Astar * A)) * basisIdempotent A b j =
      (β * basisDiag A b i * basisDiag A b j) •
        (basisIdempotent A b i * Astar * basisIdempotent A b j) := by
    calc
      basisIdempotent A b i * (β • (A * Astar * A)) * basisIdempotent A b j
          = β • ((basisIdempotent A b i * A) * Astar * (A * basisIdempotent A b j)) := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
      _ = (β * basisDiag A b i * basisDiag A b j) •
            (basisIdempotent A b i * Astar * basisIdempotent A b j) := by
            rw [basisIdempotent_mul_A hb hbstar, A_mul_basisIdempotent hb hbstar]
            simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
            ring_nf
  have h3 : basisIdempotent A b i * (Astar * A ^ 2) * basisIdempotent A b j =
      (basisDiag A b j) ^ 2 • (basisIdempotent A b i * Astar * basisIdempotent A b j) := by
    calc
      basisIdempotent A b i * (Astar * A ^ 2) * basisIdempotent A b j
          = basisIdempotent A b i * Astar * (A ^ 2 * basisIdempotent A b j) := by
            simp only [mul_assoc]
      _ = (basisDiag A b j) ^ 2 •
            (basisIdempotent A b i * Astar * basisIdempotent A b j) := by
            rw [A_sq_mul_basisIdempotent hb hbstar, Algebra.mul_smul_comm]
  have h4 : basisIdempotent A b i * (γ • (A * Astar + Astar * A)) * basisIdempotent A b j =
      (γ * (basisDiag A b i + basisDiag A b j)) •
        (basisIdempotent A b i * Astar * basisIdempotent A b j) := by
    have h4a : basisIdempotent A b i * (A * Astar) * basisIdempotent A b j =
        basisDiag A b i • (basisIdempotent A b i * Astar * basisIdempotent A b j) := by
      rw [← mul_assoc, basisIdempotent_mul_A hb hbstar, Algebra.smul_mul_assoc,
        Algebra.smul_mul_assoc]
    have h4b : basisIdempotent A b i * (Astar * A) * basisIdempotent A b j =
        basisDiag A b j • (basisIdempotent A b i * Astar * basisIdempotent A b j) := by
      calc
        basisIdempotent A b i * (Astar * A) * basisIdempotent A b j
            = basisIdempotent A b i * Astar * (A * basisIdempotent A b j) := by
              simp only [mul_assoc]
        _ = basisDiag A b j • (basisIdempotent A b i * Astar * basisIdempotent A b j) := by
            rw [A_mul_basisIdempotent hb hbstar, Algebra.mul_smul_comm]
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul, h4a, h4b,
      ← add_smul, smul_smul]
  have h5 : basisIdempotent A b i * (ϱ • Astar) * basisIdempotent A b j =
      ϱ • (basisIdempotent A b i * Astar * basisIdempotent A b j) := by
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  simp only [mul_sub, sub_mul, mul_add, add_mul, h1, h2, h3, h4, h5]
  simp only [← sub_smul, ← add_smul]

/-- Double-resolution expansion $T = \sum_i \sum_j E_i T E_j$. -/
theorem eq_sum_sandwich_basisIdempotent {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (T : Module.End K V) :
    T = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      basisIdempotent A b i * T * basisIdempotent A b j := by
  have hone : ∑ i : Fin (d + 1), basisIdempotent A b i = 1 :=
    sum_primitiveIdempotent (injective_basisDiag_of_isLeonardBasis hb hbstar)
      (apply_basis_of_isLeonardBasis hb)
  calc
    T = 1 * T * 1 := by rw [one_mul, mul_one]
    _ = (∑ i : Fin (d + 1), basisIdempotent A b i) * T *
          (∑ j : Fin (d + 1), basisIdempotent A b j) := by rw [hone]
    _ = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          basisIdempotent A b i * T * basisIdempotent A b j := by
          rw [Finset.sum_mul, Finset.sum_mul]
          simp only [Finset.mul_sum]

private lemma prefixSum_commutator_eq {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (i : Fin (d + 1)) :
    let L := ∑ j ∈ Finset.univ.filter (· ≤ i), basisIdempotent A b j
    L * Astar - Astar * L =
      if hi : (i : ℕ) < d then
        basisIdempotent A b i * Astar * basisIdempotent A b ⟨(i : ℕ) + 1, by omega⟩ -
          basisIdempotent A b ⟨(i : ℕ) + 1, by omega⟩ * Astar * basisIdempotent A b i
      else 0 := by
  intro L
  have hone : ∑ k : Fin (d + 1), basisIdempotent A b k = 1 :=
    sum_primitiveIdempotent (injective_basisDiag_of_isLeonardBasis hb hbstar)
      (apply_basis_of_isLeonardBasis hb)
  have hLA : L * Astar =
      ∑ j ∈ Finset.univ.filter (· ≤ i), ∑ k : Fin (d + 1),
        basisIdempotent A b j * Astar * basisIdempotent A b k := by
    calc
      L * Astar = L * Astar * 1 := (mul_one _).symm
      _ = L * Astar * ∑ k : Fin (d + 1), basisIdempotent A b k := by rw [hone]
      _ = _ := by
          dsimp only [L]
          rw [Finset.sum_mul, Finset.sum_mul]
          simp only [Finset.mul_sum]
  have hAL : Astar * L =
      ∑ k : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· ≤ i),
        basisIdempotent A b k * Astar * basisIdempotent A b j := by
    calc
      Astar * L = 1 * Astar * L := by rw [one_mul]
      _ = (∑ k : Fin (d + 1), basisIdempotent A b k) * Astar * L := by rw [hone]
      _ = _ := by
          dsimp only [L]
          rw [Finset.sum_mul, Finset.sum_mul]
          simp only [Finset.mul_sum]
  rw [hLA, hAL]
  have hsplit1 :
      (∑ j ∈ Finset.univ.filter (· ≤ i), ∑ k : Fin (d + 1),
        basisIdempotent A b j * Astar * basisIdempotent A b k) =
      (∑ j ∈ Finset.univ.filter (· ≤ i), ∑ k ∈ Finset.univ.filter (· ≤ i),
        basisIdempotent A b j * Astar * basisIdempotent A b k) +
      (∑ j ∈ Finset.univ.filter (· ≤ i), ∑ k ∈ Finset.univ.filter (¬ · ≤ i),
        basisIdempotent A b j * Astar * basisIdempotent A b k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ i) _).symm
  have hsplit2 :
      (∑ k : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· ≤ i),
        basisIdempotent A b k * Astar * basisIdempotent A b j) =
      (∑ k ∈ Finset.univ.filter (· ≤ i), ∑ j ∈ Finset.univ.filter (· ≤ i),
        basisIdempotent A b k * Astar * basisIdempotent A b j) +
      (∑ k ∈ Finset.univ.filter (¬ · ≤ i), ∑ j ∈ Finset.univ.filter (· ≤ i),
        basisIdempotent A b k * Astar * basisIdempotent A b j) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ i) _).symm
  have hsame :
      (∑ k ∈ Finset.univ.filter (· ≤ i), ∑ j ∈ Finset.univ.filter (· ≤ i),
        basisIdempotent A b k * Astar * basisIdempotent A b j) =
      (∑ j ∈ Finset.univ.filter (· ≤ i), ∑ k ∈ Finset.univ.filter (· ≤ i),
        basisIdempotent A b j * Astar * basisIdempotent A b k) :=
    rfl
  rw [hsplit1, hsplit2, hsame, add_sub_add_left_eq_sub]
  split_ifs with hi
  · let ip1 : Fin (d + 1) := ⟨(i : ℕ) + 1, by omega⟩
    have hs1 :
        (∑ j ∈ Finset.univ.filter (· ≤ i), ∑ k ∈ Finset.univ.filter (¬ · ≤ i),
          basisIdempotent A b j * Astar * basisIdempotent A b k) =
        basisIdempotent A b i * Astar * basisIdempotent A b ip1 := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single ip1]
        · intro k hk hkip1
          have hkgt : (i : ℕ) < k := not_le.mp (Finset.mem_filter.mp hk).2
          have hdist : 1 < |(i : ℤ) - (k : ℤ)| := by
            have hkne : (k : ℕ) ≠ (i : ℕ) + 1 := fun heq ↦ hkip1 (Fin.ext heq)
            rw [abs_of_neg (by omega)]; omega
          exact dual_basisIdempotent_mul_eq_zero_of_dist_gt_one hb hbstar hdist
        · intro hmem
          exfalso
          apply hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le,
            ← Fin.val_fin_lt, ip1]
          omega
      · intro j hj hji
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hjle : (j : ℕ) ≤ i := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hj).2
        have hjlt : (j : ℕ) < i := lt_of_le_of_ne hjle (fun heq ↦ hji (Fin.ext heq))
        have hkgt : (i : ℕ) < k := not_le.mp (Finset.mem_filter.mp hk).2
        have hdist : 1 < |(j : ℤ) - (k : ℤ)| := by
          rw [abs_of_neg (by omega)]; omega
        exact dual_basisIdempotent_mul_eq_zero_of_dist_gt_one hb hbstar hdist
      · simp
    have hs2 :
        (∑ k ∈ Finset.univ.filter (¬ · ≤ i), ∑ j ∈ Finset.univ.filter (· ≤ i),
          basisIdempotent A b k * Astar * basisIdempotent A b j) =
        basisIdempotent A b ip1 * Astar * basisIdempotent A b i := by
      rw [Finset.sum_eq_single ip1]
      · rw [Finset.sum_eq_single i]
        · intro j hj hji
          have hjle : (j : ℕ) ≤ i := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hj).2
          have hjlt : (j : ℕ) < i := lt_of_le_of_ne hjle (fun heq ↦ hji (Fin.ext heq))
          have hdist : 1 < |(ip1 : ℤ) - (j : ℤ)| := by
            simp only [ip1]
            rw [abs_of_nonneg (by omega)]; omega
          exact dual_basisIdempotent_mul_eq_zero_of_dist_gt_one hb hbstar hdist
        · simp
      · intro k hk hkip1
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjle : (j : ℕ) ≤ i := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hj).2
        have hkgt : (i : ℕ) < k := not_le.mp (Finset.mem_filter.mp hk).2
        have hkne : (k : ℕ) ≠ (i : ℕ) + 1 := fun heq ↦ hkip1 (Fin.ext heq)
        have hdist : 1 < |(k : ℤ) - (j : ℤ)| := by
          rw [abs_of_nonneg (by omega)]; omega
        exact dual_basisIdempotent_mul_eq_zero_of_dist_gt_one hb hbstar hdist
      · intro hmem
        exfalso
        apply hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le,
          ← Fin.val_fin_lt, ip1]
        omega
    rw [hs1, hs2]
  · have hemp : Finset.univ.filter (fun k : Fin (d + 1) ↦ ¬ k ≤ i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _
      rw [not_not, Fin.le_iff_val_le_val]
      have := k.isLt; have := i.isLt; omega
    rw [hemp]
    simp

private lemma span_skewMul_subset_commutator_adjoin {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar) :
    let D := Algebra.adjoin K ({A} : Set (Module.End K V))
    (Submodule.span K {u : Module.End K V |
        ∃ X ∈ D, ∃ Y ∈ D, u = X * Astar * Y - Y * Astar * X} : Set (Module.End K V)) ⊆
      {u : Module.End K V | ∃ Z ∈ D, u = Z * Astar - Astar * Z} := by
  intro D u hu
  have hθ := injective_basisDiag_of_isLeonardBasis hb hbstar
  have hact := apply_basis_of_isLeonardBasis hb
  let commSub : Submodule K (Module.End K V) :=
    { carrier := {u | ∃ Z ∈ D, u = Z * Astar - Astar * Z}
      zero_mem' := ⟨0, D.zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨Z₁, hZ₁, rfl⟩ ⟨Z₂, hZ₂, rfl⟩
        refine ⟨Z₁ + Z₂, D.add_mem hZ₁ hZ₂, ?_⟩
        simp only [add_mul, mul_add]
        abel
      smul_mem' := by
        rintro c _ ⟨Z, hZ, rfl⟩
        refine ⟨c • Z, Subalgebra.smul_mem D hZ c, ?_⟩
        simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub] }
  have hL_mem : ∀ i : Fin (d + 1),
      (∑ j ∈ Finset.univ.filter (· ≤ i), basisIdempotent A b j) ∈ D := fun i ↦
    D.sum_mem fun j _ ↦ primitiveIdempotent_mem_adjoin A (basisDiag A b) j
  change u ∈ commSub
  refine Submodule.span_le.mpr ?_ hu
  rintro _ ⟨X, hX, Y, hY, rfl⟩
  rcases (mem_adjoin_iff_exists_sum_primitiveIdempotent hθ hact).mp hX with ⟨cx, rfl⟩
  rcases (mem_adjoin_iff_exists_sum_primitiveIdempotent hθ hact).mp hY with ⟨cy, rfl⟩
  simp_rw [← basisIdempotent_def]
  have hprod : ∀ (u v : Fin (d + 1) → K),
      (∑ i : Fin (d + 1), u i • basisIdempotent A b i) * Astar *
        (∑ j : Fin (d + 1), v j • basisIdempotent A b j) =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (u i * v j) • (basisIdempotent A b i * Astar * basisIdempotent A b j) := by
    intro u v
    rw [Finset.sum_mul, Finset.sum_mul]
    simp only [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (v j) (u i)]
  have hexp :
      (∑ i : Fin (d + 1), cx i • basisIdempotent A b i) * Astar *
        (∑ j : Fin (d + 1), cy j • basisIdempotent A b j) -
      (∑ j : Fin (d + 1), cy j • basisIdempotent A b j) * Astar *
        (∑ i : Fin (d + 1), cx i • basisIdempotent A b i) =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (cx i * cy j) •
          (basisIdempotent A b i * Astar * basisIdempotent A b j -
            basisIdempotent A b j * Astar * basisIdempotent A b i) := by
    rw [hprod cx cy, hprod cy cx, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i ↦ (cy j * cx i) •
        (basisIdempotent A b j * Astar * basisIdempotent A b i))]
    simp_rw [mul_comm (cy _) (cx _), ← Finset.sum_sub_distrib, ← smul_sub]
  change _ ∈ commSub
  rw [hexp]
  refine commSub.sum_mem fun i _ ↦ commSub.sum_mem fun j _ ↦ commSub.smul_mem _ ?_
  by_cases hij : i = j
  · subst hij
    rw [sub_self]
    exact commSub.zero_mem
  · by_cases hdist : 1 < |(i : ℤ) - (j : ℤ)|
    · have hdist' : 1 < |(j : ℤ) - (i : ℤ)| := by rw [abs_sub_comm]; exact hdist
      rw [dual_basisIdempotent_mul_eq_zero_of_dist_gt_one hb hbstar hdist,
        dual_basisIdempotent_mul_eq_zero_of_dist_gt_one hb hbstar hdist', sub_zero]
      exact commSub.zero_mem
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hi_lt : (i : ℕ) < d := by
          have := j.isLt; have : (i : ℕ) < j := hlt; omega
        have hj_eq : j = ⟨(i : ℕ) + 1, by omega⟩ := by
          apply Fin.ext
          dsimp only
          have : (i : ℕ) < j := hlt
          rw [abs_of_neg (by omega)] at hdist
          omega
        rw [hj_eq]
        refine ⟨∑ m ∈ Finset.univ.filter (· ≤ i), basisIdempotent A b m, hL_mem i, ?_⟩
        have hpref := prefixSum_commutator_eq hb hbstar i
        simpa [hi_lt] using hpref.symm
      · have hj_lt : (j : ℕ) < d := by
          have := i.isLt; have : (j : ℕ) < i := hgt; omega
        have hi_eq : i = ⟨(j : ℕ) + 1, by omega⟩ := by
          apply Fin.ext
          dsimp only
          have : (j : ℕ) < i := hgt
          rw [abs_of_nonneg (by omega)] at hdist
          omega
        rw [hi_eq]
        refine ⟨-(∑ m ∈ Finset.univ.filter (· ≤ j), basisIdempotent A b m),
          D.neg_mem (hL_mem j), ?_⟩
        have hpref := prefixSum_commutator_eq hb hbstar j
        simp only [hj_lt, ↓reduceDIte] at hpref
        exact (calc
          (-(∑ m ∈ Finset.univ.filter (· ≤ j), basisIdempotent A b m)) * Astar -
              Astar * (-(∑ m ∈ Finset.univ.filter (· ≤ j), basisIdempotent A b m))
              = -((∑ m ∈ Finset.univ.filter (· ≤ j), basisIdempotent A b m) * Astar -
                  Astar * (∑ m ∈ Finset.univ.filter (· ≤ j), basisIdempotent A b m)) := by
                simp only [neg_mul, mul_neg]
                abel
          _ = _ := by
              rw [hpref]
              abel_nf).symm

private lemma commutator_adjoin_subset_span_skewMul {A Astar : Module.End K V} :
    let D := Algebra.adjoin K ({A} : Set (Module.End K V))
    {u : Module.End K V | ∃ Z ∈ D, u = Z * Astar - Astar * Z} ⊆
      (Submodule.span K {u : Module.End K V |
        ∃ X ∈ D, ∃ Y ∈ D, u = X * Astar * Y - Y * Astar * X} : Set (Module.End K V)) := by
  intro D
  rintro _ ⟨Z, hZ, rfl⟩
  exact Submodule.subset_span ⟨Z, hZ, 1, D.one_mem, by rw [mul_one, one_mul]⟩

/-- Commutator span identity for $\mathcal{D} = K[A]$:
$\mathrm{Span}_K \{X A^* Y - Y A^* X \mid X, Y \in \mathcal{D}\} =
  \{Z A^* - A^* Z \mid Z \in \mathcal{D}\}$. -/
theorem span_skewMul_eq_commutator_adjoin {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar) :
    let D := Algebra.adjoin K ({A} : Set (Module.End K V))
    (Submodule.span K {u : Module.End K V |
        ∃ X ∈ D, ∃ Y ∈ D, u = X * Astar * Y - Y * Astar * X} : Set (Module.End K V)) =
      {u : Module.End K V | ∃ Z ∈ D, u = Z * Astar - Astar * Z} :=
  Set.Subset.antisymm (span_skewMul_subset_commutator_adjoin hb hbstar)
    commutator_adjoin_subset_span_skewMul

/-- For every $X, Y \in K[A]$, there exists $Z \in K[A]$ such that
$X A^* Y - Y A^* X = Z A^* - A^* Z$. -/
theorem exists_mem_adjoin_commutator_of_mem_adjoin {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {X Y : Module.End K V}
    (hX : X ∈ Algebra.adjoin K ({A} : Set (Module.End K V)))
    (hY : Y ∈ Algebra.adjoin K ({A} : Set (Module.End K V))) :
    ∃ Z ∈ Algebra.adjoin K ({A} : Set (Module.End K V)),
      X * Astar * Y - Y * Astar * X = Z * Astar - Astar * Z := by
  have hmem : X * Astar * Y - Y * Astar * X ∈
      (Submodule.span K {u : Module.End K V |
        ∃ X' ∈ Algebra.adjoin K ({A} : Set (Module.End K V)),
          ∃ Y' ∈ Algebra.adjoin K ({A} : Set (Module.End K V)),
            u = X' * Astar * Y' - Y' * Astar * X'} : Set (Module.End K V)) :=
    Submodule.subset_span ⟨X, hX, Y, hY, rfl⟩
  rw [span_skewMul_eq_commutator_adjoin hb hbstar] at hmem
  rcases hmem with ⟨Z, hZ, hEq⟩
  exact ⟨Z, hZ, hEq⟩

/-- Polynomial characterization of the single tridiagonal relation:
`IsTridiagonalRelation A Astar β γ ϱ` holds if and only if $P(\theta_{i-1}, \theta_i) = 0$ for all
$1 \le i \le d$. -/
theorem isTridiagonalRelation_iff_askeyWilsonPoly_eq_zero {d : ℕ}
    {A Astar : Module.End K V} {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (β γ ϱ : K) :
    IsTridiagonalRelation A Astar β γ ϱ ↔
      ∀ i : Fin d,
        askeyWilsonPoly β γ ϱ (basisDiag A b i.castSucc) (basisDiag A b i.succ) = 0 := by
  let C := A * tridiagonalExpr A Astar β γ ϱ - tridiagonalExpr A Astar β γ ϱ * A
  have hpiece : ∀ i j : Fin (d + 1),
      basisIdempotent A b i * C * basisIdempotent A b j =
        ((basisDiag A b i - basisDiag A b j) *
          askeyWilsonPoly β γ ϱ (basisDiag A b i) (basisDiag A b j)) •
          (basisIdempotent A b i * Astar * basisIdempotent A b j) := by
    intro i j
    dsimp only [C]
    rw [mul_sub, sub_mul]
    have hL : basisIdempotent A b i * (A * tridiagonalExpr A Astar β γ ϱ) *
        basisIdempotent A b j =
        (basisDiag A b i * askeyWilsonPoly β γ ϱ (basisDiag A b i) (basisDiag A b j)) •
          (basisIdempotent A b i * Astar * basisIdempotent A b j) := by
      rw [← mul_assoc, basisIdempotent_mul_A hb hbstar, Algebra.smul_mul_assoc,
        Algebra.smul_mul_assoc, sandwich_tridiagonalExpr hb hbstar, smul_smul]
    have hR : basisIdempotent A b i * (tridiagonalExpr A Astar β γ ϱ * A) *
        basisIdempotent A b j =
        (basisDiag A b j * askeyWilsonPoly β γ ϱ (basisDiag A b i) (basisDiag A b j)) •
          (basisIdempotent A b i * Astar * basisIdempotent A b j) := by
      calc
        basisIdempotent A b i * (tridiagonalExpr A Astar β γ ϱ * A) * basisIdempotent A b j
            = basisIdempotent A b i * tridiagonalExpr A Astar β γ ϱ *
                (A * basisIdempotent A b j) := by simp only [mul_assoc]
        _ = (basisDiag A b j * askeyWilsonPoly β γ ϱ (basisDiag A b i) (basisDiag A b j)) •
              (basisIdempotent A b i * Astar * basisIdempotent A b j) := by
              rw [A_mul_basisIdempotent hb hbstar, Algebra.mul_smul_comm,
                sandwich_tridiagonalExpr hb hbstar, smul_smul]
    rw [hL, hR, ← sub_smul, sub_mul]
  rw [isTridiagonalRelation_def]
  constructor
  · intro hC i
    have h0 : basisIdempotent A b i.castSucc * C * basisIdempotent A b i.succ = 0 := by
      dsimp only [C]; rw [hC, mul_zero, zero_mul]
    rw [hpiece] at h0
    have heane : basisIdempotent A b i.castSucc * Astar * basisIdempotent A b i.succ ≠ 0 := by
      apply dual_basisIdempotent_mul_ne_zero_of_dist_eq_one hb hbstar
      simp [Fin.castSucc, Fin.succ]
    have hscalar0 := (smul_eq_zero.mp h0).resolve_right heane
    have hθne : basisDiag A b i.castSucc - basisDiag A b i.succ ≠ 0 := by
      apply sub_ne_zero.mpr
      exact (injective_basisDiag_of_isLeonardBasis hb hbstar).ne (by
        intro heq
        have := congr_arg Fin.val heq
        simp [Fin.castSucc, Fin.succ] at this)
    exact (mul_eq_zero.mp hscalar0).resolve_left hθne
  · intro hP
    change C = 0
    rw [eq_sum_sandwich_basisIdempotent hb hbstar C]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hpiece]
    by_cases hij : i = j
    · subst hij
      simp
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
            simp only [idx, Fin.succ]; omega
          rw [← hic, ← his, hP idx, mul_zero, zero_smul]
        · have hj_lt : (j : ℕ) < d := by
            have := i.isLt; have : (j : ℕ) < i := hgt; omega
          let idx : Fin d := ⟨j, hj_lt⟩
          have hjc : idx.castSucc = j := Fin.ext rfl
          have hjs : idx.succ = i := by
            apply Fin.ext
            have : (j : ℕ) < i := hgt
            rw [abs_of_nonneg (by omega)] at hdist
            simp only [idx, Fin.succ]; omega
          rw [← hjc, ← hjs, askeyWilsonPoly_comm, hP idx, mul_zero, zero_smul]

/-- Paired polynomial characterization: a scalar sequence
$(\beta, \gamma, \gamma^*, \varrho, \varrho^*)$ satisfies both tridiagonal relations if and only
if $P(\theta_{i-1}, \theta_i) = 0$ and $P^*(\theta^*_{i-1}, \theta^*_i) = 0$ for all
$1 \le i \le d$. -/
theorem isTridiagonalRelationPair_iff_askeyWilsonPoly_eq_zero {d : ℕ}
    {A Astar : Module.End K V} {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (β γ γstar ϱ ϱstar : K) :
    IsTridiagonalRelationPair A Astar β γ γstar ϱ ϱstar ↔
      (∀ i : Fin d,
        askeyWilsonPoly β γ ϱ (basisDiag A b i.castSucc) (basisDiag A b i.succ) = 0) ∧
      (∀ i : Fin d,
        askeyWilsonPoly β γstar ϱstar
          (basisDiag Astar bstar i.castSucc) (basisDiag Astar bstar i.succ) = 0) := by
  rw [isTridiagonalRelationPair_def,
    isTridiagonalRelation_iff_askeyWilsonPoly_eq_zero hb hbstar,
    isTridiagonalRelation_iff_askeyWilsonPoly_eq_zero hbstar hb]

/-- Eigenvalue expression for $\varrho$ under a tridiagonal relation pair:
$\varrho = \theta_{i-1}^2 - \beta \theta_{i-1}\theta_i + \theta_i^2 -
  \gamma(\theta_{i-1} + \theta_i)$ for $1 \le i \le d$. -/
theorem IsTridiagonalRelationPair.rho_eq {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {β γ γstar ϱ ϱstar : K}
    (h : IsTridiagonalRelationPair A Astar β γ γstar ϱ ϱstar) (i : Fin d) :
    ϱ = (basisDiag A b i.castSucc) ^ 2 - β * basisDiag A b i.castSucc * basisDiag A b i.succ +
      (basisDiag A b i.succ) ^ 2 - γ * (basisDiag A b i.castSucc + basisDiag A b i.succ) := by
  have hP := ((isTridiagonalRelationPair_iff_askeyWilsonPoly_eq_zero hb hbstar
    β γ γstar ϱ ϱstar).mp h).1 i
  rw [askeyWilsonPoly_def] at hP
  linear_combination -hP

/-- Dual eigenvalue expression for $\varrho^*$ under a tridiagonal relation pair:
$\varrho^* = \theta^{*2}_{i-1} - \beta \theta^*_{i-1}\theta^*_i + \theta^{*2}_i -
  \gamma^*(\theta^*_{i-1} + \theta^*_i)$ for $1 \le i \le d$. -/
theorem IsTridiagonalRelationPair.rho_star_eq {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {β γ γstar ϱ ϱstar : K}
    (h : IsTridiagonalRelationPair A Astar β γ γstar ϱ ϱstar) (i : Fin d) :
    ϱstar =
      (basisDiag Astar bstar i.castSucc) ^ 2 -
        β * basisDiag Astar bstar i.castSucc * basisDiag Astar bstar i.succ +
      (basisDiag Astar bstar i.succ) ^ 2 -
        γstar * (basisDiag Astar bstar i.castSucc + basisDiag Astar bstar i.succ) :=
  h.symm.rho_eq hbstar hb i

/-- Three-term eigenvalue recurrence $\gamma = \theta_{i-1} - \beta \theta_i + \theta_{i+1}$
for $1 \le i \le d - 1$ under a tridiagonal relation pair. -/
theorem IsTridiagonalRelationPair.gamma_eq {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {β γ γstar ϱ ϱstar : K}
    (h : IsTridiagonalRelationPair A Astar β γ γstar ϱ ϱstar)
    (i : ℕ) (hi : i + 2 ≤ d) :
    γ = basisDiag A b ⟨i, by omega⟩ - β * basisDiag A b ⟨i + 1, by omega⟩ +
      basisDiag A b ⟨i + 2, by omega⟩ := by
  have hθ := injective_basisDiag_of_isLeonardBasis hb hbstar
  have hrec : IsBetaGammaRecurrent β γ (basisDiag A b) :=
    isBetaGammaRecurrent_of_askeyWilsonPoly_eq_zero
      ⟨ϱ, fun m ↦ (h.rho_eq hb hbstar m).symm⟩
      (fun m hm ↦ hθ.ne (by intro heq; have := congr_arg Fin.val heq; simp at this))
  exact (hrec i hi).symm

/-- Dual three-term eigenvalue recurrence
$\gamma^* = \theta^*_{i-1} - \beta \theta^*_i + \theta^*_{i+1}$ for $1 \le i \le d - 1$ under a
tridiagonal relation pair. -/
theorem IsTridiagonalRelationPair.gamma_star_eq {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {β γ γstar ϱ ϱstar : K}
    (h : IsTridiagonalRelationPair A Astar β γ γstar ϱ ϱstar)
    (i : ℕ) (hi : i + 2 ≤ d) :
    γstar = basisDiag Astar bstar ⟨i, by omega⟩ -
      β * basisDiag Astar bstar ⟨i + 1, by omega⟩ +
      basisDiag Astar bstar ⟨i + 2, by omega⟩ :=
  h.symm.gamma_eq hbstar hb i hi

/-- Primary eigenvalue difference ratio
$\frac{\theta_{i-2} - \theta_{i+1}}{\theta_{i-1} - \theta_i} = \beta + 1$ for $2 \le i \le d - 1$
under a tridiagonal relation pair. -/
theorem IsTridiagonalRelationPair.ratio_basisDiag_eq {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {β γ γstar ϱ ϱstar : K}
    (h : IsTridiagonalRelationPair A Astar β γ γstar ϱ ϱstar)
    (i : ℕ) (hi : i + 3 ≤ d) :
    (basisDiag A b ⟨i, by omega⟩ - basisDiag A b ⟨i + 3, by omega⟩) /
      (basisDiag A b ⟨i + 1, by omega⟩ - basisDiag A b ⟨i + 2, by omega⟩) = β + 1 := by
  have hθ := injective_basisDiag_of_isLeonardBasis hb hbstar
  have h1 := h.gamma_eq hb hbstar i (by omega)
  have h2 := h.gamma_eq hb hbstar (i + 1) (by omega)
  have hden : basisDiag A b ⟨i + 1, by omega⟩ - basisDiag A b ⟨i + 2, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr (hθ.ne (by intro heq; have := congr_arg Fin.val heq; simp at this))
  rw [div_eq_iff hden]
  linear_combination -h1 + h2

/-- Dual eigenvalue difference ratio
$\frac{\theta^*_{i-2} - \theta^*_{i+1}}{\theta^*_{i-1} - \theta^*_i} = \beta + 1$ for
$2 \le i \le d - 1$ under a tridiagonal relation pair. -/
theorem IsTridiagonalRelationPair.ratio_dual_basisDiag_eq {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {β γ γstar ϱ ϱstar : K}
    (h : IsTridiagonalRelationPair A Astar β γ γstar ϱ ϱstar)
    (i : ℕ) (hi : i + 3 ≤ d) :
    (basisDiag Astar bstar ⟨i, by omega⟩ - basisDiag Astar bstar ⟨i + 3, by omega⟩) /
      (basisDiag Astar bstar ⟨i + 1, by omega⟩ -
        basisDiag Astar bstar ⟨i + 2, by omega⟩) = β + 1 :=
  h.symm.ratio_basisDiag_eq hbstar hb i hi

end CommutatorSpan

end Module.End
