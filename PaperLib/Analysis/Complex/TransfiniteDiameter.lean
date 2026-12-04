module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Subadditive
public import Mathlib.LinearAlgebra.Vandermonde

import PaperLib.Analysis.Complex.CountableChebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Transfinite Diameter, Chebyshev Constant, and the Fekete–Szegő Theorem

This module develops Fekete products, $n$-th and limiting transfinite diameters, uniform
polynomial Chebyshev norms on subsets of $\mathbb{C}$, minimal monic polynomial deviations,
constants, and the Fekete–Szegő equality equating the transfinite diameter and Chebyshev constant
for every compact subset of $\mathbb{C}$:

1. **Fekete products and diameters**:
   `Complex.feketeProduct` forms the pairwise-distance product over strictly ordered pairs in
   `Fin n`, equal to `‖(Matrix.vandermonde z).det‖`
   (`Complex.feketeProduct_eq_norm_det_vandermonde`), and `Complex.feketeDiameter` takes the
   supremum over `n`-tuples in `K`, attained on nonempty compact sets via
   `IsCompact.exists_feketeProduct_eq_feketeDiameter`.
2. **Transfinite diameter and Fekete monotonicity**:
   `Complex.transfiniteDiameterNth` defines the normalized `n`-th root $d_n(K)$ for $n \ge 2$
   (and $0$ for $n \le 1$), proved antitone on `Set.Ici 2` for compact `K`
   (`Complex.transfiniteDiameterNth_antitone`) and convergent to `Complex.transfiniteDiameter K`
   (`Complex.tendsto_transfiniteDiameterNth`).
3. **Chebyshev uniform norms and Chebyshev constant**:
   `Complex.chebyshevInfNorm` and `Complex.chebyshevMin` satisfy submultiplicativity
   (`Complex.submultiplicative_chebyshevMin`), so Fekete's submultiplicative lemma yields
   convergence of `Complex.chebyshevConstantNth` to `Complex.chebyshevConstant`
   (`Complex.tendsto_chebyshevConstantNth`).
4. **Fekete–Szegő theorem and concrete witnesses**:
   `Complex.transfiniteDiameter_eq_chebyshevConstant` establishes
   `transfiniteDiameter K = chebyshevConstant K` for every compact `K : Set ℂ`, together with the
   exact closed-disc evaluations `Complex.transfiniteDiameter_closedBall` and
   `Complex.chebyshevConstant_closedBall` (using
   `Complex.exists_mem_sphere_pow_le_norm_eval_of_monic`) and the finite-set vanishing witnesses
   `Complex.transfiniteDiameter_finite` and `Complex.chebyshevConstant_finite`.

## Main declarations

* `Complex.feketeProduct`, `Complex.feketeProduct_eq_norm_det_vandermonde`,
  `Complex.feketeDiameter`, `IsCompact.exists_feketeProduct_eq_feketeDiameter`: Fekete products
  and extremal tuples.
* `Complex.transfiniteDiameterNth`, `Complex.transfiniteDiameter`,
  `Complex.transfiniteDiameterNth_antitone`, `Complex.tendsto_transfiniteDiameterNth`,
  `Complex.transfiniteDiameter_mono`, `Complex.feketeProduct_sq_le_of_transfiniteDiameterNth`:
  $n$-th and limiting transfinite diameters.
* `Complex.chebyshevInfNorm`, `Complex.chebyshevMin`, `Complex.submultiplicative_chebyshevMin`,
  `Complex.chebyshevConstantNth`, `Complex.chebyshevConstant`,
  `Complex.tendsto_chebyshevConstantNth`, `Complex.chebyshevConstant_le_of_monic_eval_le`:
  Chebyshev uniform norms, minimal deviations, and Chebyshev constant.
* `Complex.transfiniteDiameter_eq_chebyshevConstant`: the Fekete–Szegő theorem on compact sets.
* `Complex.transfiniteDiameter_closedBall`, `Complex.chebyshevConstant_closedBall`,
  `Complex.transfiniteDiameter_finite`, `Complex.chebyshevConstant_finite`: closed-disc and
  finite-set witnesses.
-/

public section

open Filter Metric Polynomial Set Topology

namespace Complex

/-! ### 1. Fekete products and extremal diameters -/

section FeketeProduct

/-- The Fekete product `∏_{i < j} ‖z i - z j‖` of pairwise Euclidean distances for an `n`-tuple
`z : Fin n → ℂ`. -/
noncomputable def feketeProduct (n : ℕ) (z : Fin n → ℂ) : ℝ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), ‖z p.1 - z p.2‖

/-- Definitional formula for `Complex.feketeProduct`. -/
theorem feketeProduct_def (n : ℕ) :
    feketeProduct n = fun z : Fin n → ℂ ↦
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), ‖z p.1 - z p.2‖ := by
  rfl

/-- Evaluation formula for `Complex.feketeProduct`. -/
theorem feketeProduct_apply (n : ℕ) (z : Fin n → ℂ) :
    feketeProduct n z =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), ‖z p.1 - z p.2‖ := by
  rfl

/-- Every Fekete product is nonnegative. -/
theorem feketeProduct_nonneg (n : ℕ) (z : Fin n → ℂ) : 0 ≤ feketeProduct n z := by
  rw [feketeProduct_apply]
  exact Finset.prod_nonneg fun _ _ ↦ norm_nonneg _

/-- The `0`-point Fekete product equals `1`. -/
@[simp]
theorem feketeProduct_zero (z : Fin 0 → ℂ) : feketeProduct 0 z = 1 := by
  rw [feketeProduct_apply]
  simp

/-- The `1`-point Fekete product equals `1`. -/
@[simp]
theorem feketeProduct_one (z : Fin 1 → ℂ) : feketeProduct 1 z = 1 := by
  rw [feketeProduct_apply]
  have h0 : Finset.univ.filter (fun p : Fin 1 × Fin 1 ↦ p.1 < p.2) = ∅ := by
    ext p
    simp [Fin.eq_zero p.1, Fin.eq_zero p.2]
  rw [h0, Finset.prod_empty]

/-- Continuity of `Complex.feketeProduct n` on `Fin n → ℂ`. -/
theorem continuous_feketeProduct (n : ℕ) : Continuous (feketeProduct n) := by
  rw [feketeProduct_def]
  refine continuous_finsetProd _ fun p _ ↦ ?_
  exact ((continuous_apply p.1).sub (continuous_apply p.2)).norm

private lemma feketeProduct_eq_prod_Ioi (n : ℕ) (z : Fin n → ℂ) :
    feketeProduct n z = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ := by
  rw [feketeProduct_apply]
  let f : (Σ _ : Fin n, Fin n) → ℝ := fun p ↦ ‖z p.2 - z p.1‖
  have hsig :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖) =
        ∏ p ∈ Finset.univ.sigma (fun i : Fin n ↦ Finset.Ioi i), f p :=
    (Finset.prod_sigma (Finset.univ : Finset (Fin n)) (fun i ↦ Finset.Ioi i) f).symm
  rw [hsig]
  refine Finset.prod_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ p.1, Finset.mem_Ioi.mpr hp⟩
  · intro a _ b _ hab
    cases a
    cases b
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at hab
    ext <;> simp [hab]
  · intro ⟨i, j⟩ hij
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hij
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
  · intro p _
    exact norm_sub_rev (z p.1) (z p.2)

/-- The Fekete product of an `n`-tuple equals the norm of its Vandermonde determinant. -/
theorem feketeProduct_eq_norm_det_vandermonde (n : ℕ) (z : Fin n → ℂ) :
    feketeProduct n z = ‖(Matrix.vandermonde z).det‖ := by
  rw [feketeProduct_eq_prod_Ioi, Matrix.det_vandermonde, norm_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [norm_prod]

private lemma feketeProduct_succ_cons (n : ℕ) (w : ℂ) (z : Fin n → ℂ) :
    feketeProduct (n + 1) (Fin.cons w z) = ‖∏ i : Fin n, (w - z i)‖ * feketeProduct n z := by
  rw [feketeProduct_eq_prod_Ioi, Fin.prod_univ_succ]
  congr 1
  · rw [Fin.Ioi_zero_eq_map, Finset.prod_map, norm_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [norm_sub_rev]
  · rw [feketeProduct_eq_prod_Ioi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fin.prod_Ioi_succ]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp

/-- The `n`-th Fekete diameter `V_n(K)` of a set `K ⊆ ℂ`, defined as the supremum of
`feketeProduct n z` over all `n`-tuples `z` taking values in `K`. -/
noncomputable def feketeDiameter (K : Set ℂ) (n : ℕ) : ℝ :=
  sSup ((fun z : Fin n → ℂ ↦ feketeProduct n z) '' {z | ∀ i, z i ∈ K})

/-- Definitional formula for `Complex.feketeDiameter`. -/
theorem feketeDiameter_def (K : Set ℂ) (n : ℕ) :
    feketeDiameter K n =
      sSup ((fun z : Fin n → ℂ ↦ feketeProduct n z) '' {z | ∀ i, z i ∈ K}) := by
  rfl

/-- Every Fekete diameter is nonnegative. -/
theorem feketeDiameter_nonneg (K : Set ℂ) (n : ℕ) : 0 ≤ feketeDiameter K n := by
  rw [feketeDiameter_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, -, rfl⟩
  exact feketeProduct_nonneg n z

/-- On a compact set `K ⊆ ℂ`, the set of Fekete products over `n`-tuples in `K` is bounded
above. -/
theorem bddAbove_feketeProduct_image {K : Set ℂ} (hK : IsCompact K) (n : ℕ) :
    BddAbove ((fun z : Fin n → ℂ ↦ feketeProduct n z) '' {z | ∀ i, z i ∈ K}) := by
  have hpi : IsCompact {z : Fin n → ℂ | ∀ i, z i ∈ K} := by
    rw [show {z : Fin n → ℂ | ∀ i, z i ∈ K} = Set.univ.pi (fun _ ↦ K) by ext; simp]
    exact isCompact_univ_pi fun _ : Fin n ↦ hK
  exact (hpi.image (continuous_feketeProduct n)).bddAbove

/-- Any `n`-tuple `z` in a compact set `K ⊆ ℂ` satisfies
`feketeProduct n z ≤ feketeDiameter K n`. -/
theorem feketeProduct_le_feketeDiameter {K : Set ℂ} (hK : IsCompact K) {n : ℕ}
    {z : Fin n → ℂ} (hz : ∀ i, z i ∈ K) : feketeProduct n z ≤ feketeDiameter K n := by
  rw [feketeDiameter_def]
  exact le_csSup (bddAbove_feketeProduct_image hK n) ⟨z, hz, rfl⟩

/-- Monotonicity of `Complex.feketeDiameter` under inclusion into a compact set. -/
theorem feketeDiameter_mono {K₁ K₂ : Set ℂ} (hsub : K₁ ⊆ K₂) (hK₂ : IsCompact K₂) (n : ℕ) :
    feketeDiameter K₁ n ≤ feketeDiameter K₂ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [feketeDiameter_def, feketeProduct_zero]
    have h1 : (fun _ : Fin 0 → ℂ ↦ (1 : ℝ)) '' {z | ∀ i, z i ∈ K₁} = {(1 : ℝ)} := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, h.symm⟩⟩
    have h2 : (fun _ : Fin 0 → ℂ ↦ (1 : ℝ)) '' {z | ∀ i, z i ∈ K₂} = {(1 : ℝ)} := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, h.symm⟩⟩
    rw [h1, h2]
  · rcases K₁.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · have hempty : {z : Fin n → ℂ | ∀ i, z i ∈ (∅ : Set ℂ)} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨⟨0, hn⟩, id⟩
      rw [feketeDiameter_def, hempty, Set.image_empty, Real.sSup_empty]
      exact feketeDiameter_nonneg K₂ n
    · rw [feketeDiameter_def, feketeDiameter_def]
      refine csSup_le_csSup (bddAbove_feketeProduct_image hK₂ n) ?_ ?_
      · exact ⟨feketeProduct n (fun _ ↦ w), ⟨fun _ ↦ w, fun _ ↦ hw, rfl⟩⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨z, fun i ↦ hsub (hz i), rfl⟩

/-- For `1 ≤ n`, the `n`-th Fekete diameter of the empty set is `0`. -/
@[simp]
theorem feketeDiameter_empty {n : ℕ} (hn : 1 ≤ n) : feketeDiameter ∅ n = 0 := by
  have hempty : {z : Fin n → ℂ | ∀ i, z i ∈ (∅ : Set ℂ)} = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨⟨0, hn⟩, id⟩
  rw [feketeDiameter_def, hempty, Set.image_empty, Real.sSup_empty]

end FeketeProduct

end Complex

namespace IsCompact

open Complex

/-- On a nonempty compact set `K ⊆ ℂ`, the Fekete product attains `Complex.feketeDiameter K n`
at some `n`-tuple taking values in `K`. -/
theorem exists_feketeProduct_eq_feketeDiameter {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (n : ℕ) : ∃ z : Fin n → ℂ, (∀ i, z i ∈ K) ∧ feketeProduct n z = feketeDiameter K n := by
  let S : Set (Fin n → ℂ) := {z | ∀ i, z i ∈ K}
  have hS_comp : IsCompact S := by
    rw [show S = Set.univ.pi (fun _ ↦ K) by ext; simp [S]]
    exact isCompact_univ_pi fun _ : Fin n ↦ hK
  obtain ⟨w, hw⟩ := hKne
  have hS_ne : S.Nonempty := ⟨fun _ ↦ w, fun _ ↦ hw⟩
  obtain ⟨z, hzS, hzmax⟩ :=
    hS_comp.exists_isMaxOn hS_ne (continuous_feketeProduct n).continuousOn
  refine ⟨z, hzS, le_antisymm (feketeProduct_le_feketeDiameter hK hzS) ?_⟩
  rw [feketeDiameter_def]
  refine csSup_le ⟨feketeProduct n z, ⟨z, hzS, rfl⟩⟩ ?_
  rintro _ ⟨y, hyS, rfl⟩
  exact hzmax hyS

end IsCompact

namespace Complex

/-! ### 2. Normalized `n`-th transfinite diameters and Fekete monotonicity -/

section TransfiniteDiameter

/-- The `n`-th transfinite diameter `d_n(K)` of `K ⊆ ℂ`, equal to `0` for `n ≤ 1` and
`V_n(K) ^ (2 / (n * (n - 1)))` for `n ≥ 2`. -/
noncomputable def transfiniteDiameterNth (K : Set ℂ) (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else (feketeDiameter K n) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))

/-- Definitional formula for `Complex.transfiniteDiameterNth`. -/
theorem transfiniteDiameterNth_def (K : Set ℂ) :
    transfiniteDiameterNth K = fun n : ℕ ↦
      if n ≤ 1 then 0 else (feketeDiameter K n) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by
  rfl

/-- Evaluation formula for `Complex.transfiniteDiameterNth`. -/
theorem transfiniteDiameterNth_apply (K : Set ℂ) (n : ℕ) :
    transfiniteDiameterNth K n =
      if n ≤ 1 then 0 else (feketeDiameter K n) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by
  rfl

/-- Every `n`-th transfinite diameter is nonnegative. -/
theorem transfiniteDiameterNth_nonneg (K : Set ℂ) (n : ℕ) : 0 ≤ transfiniteDiameterNth K n := by
  rw [transfiniteDiameterNth_apply]
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (feketeDiameter_nonneg K n) _

private lemma transfiniteDiameterNth_of_two_le (K : Set ℂ) {n : ℕ} (hn : 2 ≤ n) :
    transfiniteDiameterNth K n =
      (feketeDiameter K n) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by
  rw [transfiniteDiameterNth_apply, ite_eq_right_iff.mpr (by omega)]

private lemma transfiniteDiameterNth_pow_nat (K : Set ℂ) {n : ℕ} (hn : 2 ≤ n) :
    transfiniteDiameterNth K n ^ (n * (n - 1)) = feketeDiameter K n ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hprod_ne : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := (mul_pos hn_pos hn1_pos).ne'
  rw [transfiniteDiameterNth_of_two_le K hn, ← Real.rpow_natCast,
    ← Real.rpow_mul (feketeDiameter_nonneg K n)]
  have hcast : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast, div_mul_cancel₀ _ hprod_ne, Real.rpow_two]

/-- The transfinite diameter `d(K) = inf_{n ≥ 2} d_n(K)` of a subset `K ⊆ ℂ`. -/
noncomputable def transfiniteDiameter (K : Set ℂ) : ℝ :=
  sInf (transfiniteDiameterNth K '' Set.Ici 2)

/-- Definitional formula for `Complex.transfiniteDiameter`. -/
theorem transfiniteDiameter_def (K : Set ℂ) :
    transfiniteDiameter K = sInf (transfiniteDiameterNth K '' Set.Ici 2) := by
  rfl

/-- Every transfinite diameter is nonnegative. -/
theorem transfiniteDiameter_nonneg (K : Set ℂ) : 0 ≤ transfiniteDiameter K := by
  rw [transfiniteDiameter_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨n, -, rfl⟩
  exact transfiniteDiameterNth_nonneg K n

/-- The transfinite diameter is bounded above by every `n`-th transfinite diameter (`n ≥ 2`). -/
theorem transfiniteDiameter_le_transfiniteDiameterNth (K : Set ℂ) {n : ℕ} (hn : 2 ≤ n) :
    transfiniteDiameter K ≤ transfiniteDiameterNth K n := by
  rw [transfiniteDiameter_def]
  refine csInf_le ⟨0, ?_⟩ ⟨n, Set.mem_Ici.mpr hn, rfl⟩
  rintro _ ⟨m, -, rfl⟩
  exact transfiniteDiameterNth_nonneg K m

private lemma prod_feketeProduct_succAbove (n : ℕ) (z : Fin (n + 1) → ℂ) :
    ∏ k : Fin (n + 1), feketeProduct n (z ∘ k.succAbove) =
      feketeProduct (n + 1) z ^ (n - 1) := by
  let P : Finset (Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.filter (fun q : Fin (n + 1) × Fin (n + 1) ↦ q.1 < q.2)
  have hstep : ∀ k : Fin (n + 1),
      feketeProduct n (z ∘ k.succAbove) =
        ∏ q ∈ P, (if q.1 ≠ k ∧ q.2 ≠ k then ‖z q.1 - z q.2‖ else 1) := by
    intro k
    rw [feketeProduct_apply, ← Finset.prod_filter]
    refine Finset.prod_bij (fun p _ ↦ (k.succAbove p.1, k.succAbove p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · exact (Fin.strictMono_succAbove k) hp
      · exact ⟨Fin.succAbove_ne k p.1, Fin.succAbove_ne k p.2⟩
    · intro a _ b _ hab
      have h1 := congr_arg Prod.fst hab
      have h2 := congr_arg Prod.snd hab
      exact Prod.ext ((Fin.strictMono_succAbove k).injective h1)
        ((Fin.strictMono_succAbove k).injective h2)
    · intro q hq
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨p1, hp1⟩ := Fin.exists_succAbove_eq hq.2.1
      obtain ⟨p2, hp2⟩ := Fin.exists_succAbove_eq hq.2.2
      refine ⟨(p1, p2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hp1 hp2⟩
      rw [← (Fin.strictMono_succAbove k).lt_iff_lt, hp1, hp2]
      exact hq.1
    · intro p _
      rfl
  simp_rw [hstep]
  rw [Finset.prod_comm]
  have hinner : ∀ q ∈ P,
      (∏ k : Fin (n + 1), if q.1 ≠ k ∧ q.2 ≠ k then ‖z q.1 - z q.2‖ else 1) =
        ‖z q.1 - z q.2‖ ^ (n - 1) := by
    intro q hq
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    have hfilt :
        Finset.univ.filter (fun k : Fin (n + 1) ↦ q.1 ≠ k ∧ q.2 ≠ k) =
          Finset.univ \ {q.1, q.2} := by
      ext k
      simp [eq_comm]
    rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hq.ne]
    omega
  rw [Finset.prod_congr rfl hinner, Finset.prod_pow, ← feketeProduct_apply]

private lemma transfiniteDiameterNth_succ_le {K : Set ℂ} (hK : IsCompact K) {n : ℕ}
    (hn : 2 ≤ n) : transfiniteDiameterNth K (n + 1) ≤ transfiniteDiameterNth K n := by
  have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · have h1 : feketeDiameter ∅ (n + 1) = 0 := feketeDiameter_empty (by omega)
    have h2 : feketeDiameter ∅ n = 0 := feketeDiameter_empty (by omega)
    rw [transfiniteDiameterNth_of_two_le ∅ (by omega),
      transfiniteDiameterNth_of_two_le ∅ hn, h1, h2]
    have hexp1 : (2 : ℝ) / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) ≠ 0 := by
      have : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
      rw [this]
      positivity
    have hexp2 : (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≠ 0 := by positivity
    rw [Real.zero_rpow hexp1, Real.zero_rpow hexp2]
  · obtain ⟨z, hz, hzmax⟩ := hK.exists_feketeProduct_eq_feketeDiameter hKne (n + 1)
    have hpow : feketeDiameter K (n + 1) ^ (n - 1) ≤ feketeDiameter K n ^ (n + 1) := by
      calc
        feketeDiameter K (n + 1) ^ (n - 1)
            = feketeProduct (n + 1) z ^ (n - 1) := by rw [hzmax]
        _ = ∏ k : Fin (n + 1), feketeProduct n (z ∘ k.succAbove) :=
            (prod_feketeProduct_succAbove n z).symm
        _ ≤ ∏ _ : Fin (n + 1), feketeDiameter K n := by
            refine Finset.prod_le_prod₀ (fun k _ ↦ feketeProduct_nonneg n _) fun k _ ↦ ?_
            exact feketeProduct_le_feketeDiameter hK fun i ↦ hz (k.succAbove i)
        _ = feketeDiameter K n ^ (n + 1) := by rw [Finset.prod_const, Finset.card_fin]
    let e : ℝ := (2 : ℝ) / (((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1))
    have he_nonneg : 0 ≤ e := by positivity
    have hpow_r :
        (feketeDiameter K (n + 1) ^ ((n : ℝ) - 1)) ^ e ≤
          (feketeDiameter K n ^ ((n : ℝ) + 1)) ^ e := by
      refine Real.rpow_le_rpow (Real.rpow_nonneg (feketeDiameter_nonneg K (n + 1)) _) ?_ he_nonneg
      have hc1 : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hc2 : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hc1, hc2, Real.rpow_natCast, Real.rpow_natCast]
      exact hpow
    rw [← Real.rpow_mul (feketeDiameter_nonneg K (n + 1)),
      ← Real.rpow_mul (feketeDiameter_nonneg K n)] at hpow_r
    have hexp_lhs :
        ((n : ℝ) - 1) * e =
          (2 : ℝ) / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) := by
      dsimp only [e]
      push_cast
      field_simp [hn_pos.ne', hn1_pos.ne', hnp1_pos.ne']
      ring
    have hexp_rhs : ((n : ℝ) + 1) * e = (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      dsimp only [e]
      field_simp [hn_pos.ne', hn1_pos.ne', hnp1_pos.ne']
    rw [hexp_lhs, hexp_rhs] at hpow_r
    rw [transfiniteDiameterNth_of_two_le K (by omega), transfiniteDiameterNth_of_two_le K hn]
    exact hpow_r

/-- **Fekete monotonicity**: for any compact set `K ⊆ ℂ`, `n ↦ transfiniteDiameterNth K n` is
antitone on `Set.Ici 2`. -/
theorem transfiniteDiameterNth_antitone {K : Set ℂ} (hK : IsCompact K) :
    AntitoneOn (transfiniteDiameterNth K) (Set.Ici 2) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  clear hb
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (transfiniteDiameterNth_succ_le hK (ha.trans hm)).trans ih

/-- For any compact set `K ⊆ ℂ`, `transfiniteDiameterNth K n` converges to `transfiniteDiameter K`
as `n → ∞`. -/
theorem tendsto_transfiniteDiameterNth {K : Set ℂ} (hK : IsCompact K) :
    Tendsto (transfiniteDiameterNth K) atTop (𝓝 (transfiniteDiameter K)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    exact ha.trans_le (transfiniteDiameter_le_transfiniteDiameterNth K hn)
  · rw [transfiniteDiameter_def] at hb
    have hne : (transfiniteDiameterNth K '' Set.Ici 2).Nonempty :=
      ⟨transfiniteDiameterNth K 2, 2, Set.mem_Ici.mpr le_rfl, rfl⟩
    obtain ⟨_, ⟨N, hN, rfl⟩, hNb⟩ := exists_lt_of_csInf_lt hne hb
    refine (eventually_ge_atTop N).mono fun n hn ↦ ?_
    exact (transfiniteDiameterNth_antitone hK hN (Set.mem_Ici.mpr (hN.trans hn)) hn).trans_lt hNb

/-- Monotonicity of `Complex.transfiniteDiameter` under inclusion into a compact set. -/
theorem transfiniteDiameter_mono {K₁ K₂ : Set ℂ} (hsub : K₁ ⊆ K₂) (hK₂ : IsCompact K₂) :
    transfiniteDiameter K₁ ≤ transfiniteDiameter K₂ := by
  rw [transfiniteDiameter_def, transfiniteDiameter_def]
  have hne2 : (transfiniteDiameterNth K₂ '' Set.Ici 2).Nonempty :=
    ⟨transfiniteDiameterNth K₂ 2, 2, Set.mem_Ici.mpr le_rfl, rfl⟩
  refine le_csInf hne2 ?_
  rintro _ ⟨n, hn, rfl⟩
  rw [Set.mem_Ici] at hn
  have hle1 : sInf (transfiniteDiameterNth K₁ '' Set.Ici 2) ≤ transfiniteDiameterNth K₁ n := by
    refine csInf_le ⟨0, ?_⟩ ⟨n, Set.mem_Ici.mpr hn, rfl⟩
    rintro _ ⟨m, -, rfl⟩
    exact transfiniteDiameterNth_nonneg K₁ m
  refine hle1.trans ?_
  have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [transfiniteDiameterNth_of_two_le K₁ hn, transfiniteDiameterNth_of_two_le K₂ hn]
  exact Real.rpow_le_rpow (feketeDiameter_nonneg K₁ n) (feketeDiameter_mono hsub hK₂ n)
    (by positivity)

/-- Every `n`-tuple `z` in a compact set `K ⊆ ℂ` satisfies
`feketeProduct n z ^ 2 ≤ transfiniteDiameterNth K n ^ (n * (n - 1))`. -/
theorem feketeProduct_sq_le_of_transfiniteDiameterNth {K : Set ℂ} (hK : IsCompact K) (n : ℕ)
    {z : Fin n → ℂ} (hz : ∀ i, z i ∈ K) :
    feketeProduct n z ^ 2 ≤ transfiniteDiameterNth K n ^ (n * (n - 1)) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [feketeProduct_zero]
      simp
    · obtain rfl : n = 1 := by omega
      rw [feketeProduct_one]
      simp
  · calc
      feketeProduct n z ^ 2
          ≤ feketeDiameter K n ^ 2 := by
            gcongr
            · exact feketeProduct_nonneg n z
            · exact feketeProduct_le_feketeDiameter hK hz
      _ = transfiniteDiameterNth K n ^ (n * (n - 1)) :=
          (transfiniteDiameterNth_pow_nat K hn).symm

end TransfiniteDiameter

/-! ### 3. Chebyshev uniform norms, minimal deviations, and Chebyshev constant -/

section ChebyshevConstant

/-- The uniform supremum norm `‖P‖_K = sup_{z ∈ K} ‖P(z)‖` of a complex polynomial `P` on `K`. -/
noncomputable def chebyshevInfNorm (K : Set ℂ) (P : ℂ[X]) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖P.eval z‖) '' K)

/-- Definitional formula for `Complex.chebyshevInfNorm`. -/
theorem chebyshevInfNorm_def (K : Set ℂ) (P : ℂ[X]) :
    chebyshevInfNorm K P = sSup ((fun z : ℂ ↦ ‖P.eval z‖) '' K) := by
  rfl

/-- Every Chebyshev uniform norm is nonnegative. -/
theorem chebyshevInfNorm_nonneg (K : Set ℂ) (P : ℂ[X]) : 0 ≤ chebyshevInfNorm K P := by
  rw [chebyshevInfNorm_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, -, rfl⟩
  exact norm_nonneg _

/-- Upper bound on `Complex.chebyshevInfNorm K P` from a pointwise bound `‖P.eval z‖ ≤ C` on `K`
(`0 ≤ C`). -/
theorem chebyshevInfNorm_le_of_forall {K : Set ℂ} {P : ℂ[X]} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ K, ‖P.eval z‖ ≤ C) : chebyshevInfNorm K P ≤ C := by
  rw [chebyshevInfNorm_def]
  rcases K.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · simpa [Real.sSup_empty] using hC
  · refine csSup_le ⟨‖P.eval w‖, ⟨w, hw, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact h z hz

private lemma bddAbove_norm_eval_image {K : Set ℂ} (hK : IsCompact K) (P : ℂ[X]) :
    BddAbove ((fun z : ℂ ↦ ‖P.eval z‖) '' K) :=
  (hK.image P.continuous.norm).bddAbove

/-- On a compact set `K ⊆ ℂ`, the value `‖P.eval z‖` at any `z ∈ K` is bounded above by
`Complex.chebyshevInfNorm K P`. -/
theorem norm_eval_le_chebyshevInfNorm {K : Set ℂ} (hK : IsCompact K) (P : ℂ[X])
    {z : ℂ} (hz : z ∈ K) : ‖P.eval z‖ ≤ chebyshevInfNorm K P := by
  rw [chebyshevInfNorm_def]
  exact le_csSup (bddAbove_norm_eval_image hK P) ⟨z, hz, rfl⟩

/-- Submultiplicativity of `Complex.chebyshevInfNorm` under polynomial multiplication on a compact
set `K ⊆ ℂ`. -/
theorem chebyshevInfNorm_mul_le {K : Set ℂ} (hK : IsCompact K) (P Q : ℂ[X]) :
    chebyshevInfNorm K (P * Q) ≤ chebyshevInfNorm K P * chebyshevInfNorm K Q := by
  refine chebyshevInfNorm_le_of_forall
    (mul_nonneg (chebyshevInfNorm_nonneg K P) (chebyshevInfNorm_nonneg K Q)) fun z hz ↦ ?_
  rw [eval_mul, norm_mul]
  exact mul_le_mul (norm_eval_le_chebyshevInfNorm hK P hz) (norm_eval_le_chebyshevInfNorm hK Q hz)
    (norm_nonneg _) (chebyshevInfNorm_nonneg K P)

/-- The `n`-th minimal Chebyshev deviation `M_n(K)` on `K ⊆ ℂ`, defined as the infimum of
`chebyshevInfNorm K P` over monic polynomials `P : ℂ[X]` of degree `n`. -/
noncomputable def chebyshevMin (K : Set ℂ) (n : ℕ) : ℝ :=
  sInf ((fun P : ℂ[X] ↦ chebyshevInfNorm K P) '' {P : ℂ[X] | P.Monic ∧ P.natDegree = n})

/-- Definitional formula for `Complex.chebyshevMin`. -/
theorem chebyshevMin_def (K : Set ℂ) (n : ℕ) :
    chebyshevMin K n =
      sInf ((fun P : ℂ[X] ↦ chebyshevInfNorm K P) ''
        {P : ℂ[X] | P.Monic ∧ P.natDegree = n}) := by
  rfl

/-- Every Chebyshev minimal deviation is nonnegative. -/
theorem chebyshevMin_nonneg (K : Set ℂ) (n : ℕ) : 0 ≤ chebyshevMin K n := by
  rw [chebyshevMin_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨P, -, rfl⟩
  exact chebyshevInfNorm_nonneg K P

/-- The minimal Chebyshev deviation in degree `P.natDegree` is at most `chebyshevInfNorm K P`
for any monic polynomial `P : ℂ[X]`. -/
theorem chebyshevMin_le_chebyshevInfNorm {K : Set ℂ} {P : ℂ[X]} (hP : P.Monic) :
    chebyshevMin K P.natDegree ≤ chebyshevInfNorm K P := by
  rw [chebyshevMin_def]
  refine csInf_le ⟨0, ?_⟩ ⟨P, ⟨hP, rfl⟩, rfl⟩
  rintro _ ⟨Q, -, rfl⟩
  exact chebyshevInfNorm_nonneg K Q

/-- On every compact set `K ⊆ ℂ`, the sequence `n ↦ chebyshevMin K n` is submultiplicative on `ℕ`.
-/
theorem submultiplicative_chebyshevMin {K : Set ℂ} (hK : IsCompact K) :
    Submultiplicative (chebyshevMin K) := by
  intro m n
  have hmul : ∀ P Q : ℂ[X], P.Monic → P.natDegree = m → Q.Monic → Q.natDegree = n →
      chebyshevMin K (m + n) ≤ chebyshevInfNorm K P * chebyshevInfNorm K Q := by
    intro P Q hP hm hQ hn
    have hPQ_monic : (P * Q).Monic := hP.mul hQ
    have hPQ_deg : (P * Q).natDegree = m + n := by
      rw [hP.natDegree_mul' hQ.ne_zero, hm, hn]
    calc
      chebyshevMin K (m + n)
          ≤ chebyshevInfNorm K (P * Q) := by
            rw [← hPQ_deg]
            exact chebyshevMin_le_chebyshevInfNorm hPQ_monic
      _ ≤ chebyshevInfNorm K P * chebyshevInfNorm K Q := chebyshevInfNorm_mul_le hK P Q
  have hleft : ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
      chebyshevMin K (m + n) ≤ chebyshevMin K m * chebyshevInfNorm K Q := by
    intro Q hQ hn
    rcases (chebyshevInfNorm_nonneg K Q).eq_or_lt with hQ0 | hQpos
    · have h0 := hmul (X ^ m) Q (monic_X_pow m) (natDegree_X_pow m) hQ hn
      rw [← hQ0, mul_zero] at h0 ⊢
      exact h0
    · refine (div_le_iff₀ hQpos).mp ?_
      rw [chebyshevMin_def]
      have hne_m : ((fun P : ℂ[X] ↦ chebyshevInfNorm K P) ''
          {P : ℂ[X] | P.Monic ∧ P.natDegree = m}).Nonempty :=
        ⟨chebyshevInfNorm K (X ^ m), X ^ m, ⟨monic_X_pow m, natDegree_X_pow m⟩, rfl⟩
      refine le_csInf hne_m ?_
      rintro _ ⟨P, ⟨hP, hm⟩, rfl⟩
      exact (div_le_iff₀ hQpos).mpr (hmul P Q hP hm hQ hn)
  rcases (chebyshevMin_nonneg K m).eq_or_lt with hm0 | hmpos
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [← hm0, zero_mul, zero_add]
    set C : ℝ := chebyshevInfNorm K (X ^ n)
    have hC : 0 ≤ C := chebyshevInfNorm_nonneg K (X ^ n)
    have hlt : chebyshevMin K m < ε / (C + 1) := by
      rw [← hm0]
      positivity
    rw [chebyshevMin_def] at hlt
    have hne_m : ((fun P : ℂ[X] ↦ chebyshevInfNorm K P) ''
        {P : ℂ[X] | P.Monic ∧ P.natDegree = m}).Nonempty :=
      ⟨chebyshevInfNorm K (X ^ m), X ^ m, ⟨monic_X_pow m, natDegree_X_pow m⟩, rfl⟩
    obtain ⟨_, ⟨P, ⟨hP, hm⟩, rfl⟩, hP_lt⟩ := exists_lt_of_csInf_lt hne_m hlt
    have hbound := hmul P (X ^ n) hP hm (monic_X_pow n) (natDegree_X_pow n)
    calc
      chebyshevMin K (m + n) ≤ chebyshevInfNorm K P * C := hbound
      _ ≤ (ε / (C + 1)) * C := mul_le_mul_of_nonneg_right hP_lt.le hC
      _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
  · rw [← mul_comm (chebyshevMin K n)]
    refine (div_le_iff₀ hmpos).mp ?_
    rw [chebyshevMin_def]
    have hne_n : ((fun Q : ℂ[X] ↦ chebyshevInfNorm K Q) ''
        {Q : ℂ[X] | Q.Monic ∧ Q.natDegree = n}).Nonempty :=
      ⟨chebyshevInfNorm K (X ^ n), X ^ n, ⟨monic_X_pow n, natDegree_X_pow n⟩, rfl⟩
    refine le_csInf hne_n ?_
    rintro _ ⟨Q, ⟨hQ, hn⟩, rfl⟩
    exact (div_le_iff₀ hmpos).mpr ((hleft Q hQ hn).trans_eq (mul_comm _ _))

/-- The `n`-th Chebyshev constant `τ_n(K)` of `K ⊆ ℂ`, equal to `0` for `n = 0` and
`(chebyshevMin K n) ^ (n : ℝ)⁻¹` for `n ≥ 1`. -/
noncomputable def chebyshevConstantNth (K : Set ℂ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (chebyshevMin K n) ^ (n : ℝ)⁻¹

/-- Definitional formula for `Complex.chebyshevConstantNth`. -/
theorem chebyshevConstantNth_def (K : Set ℂ) :
    chebyshevConstantNth K =
      fun n : ℕ ↦ if n = 0 then 0 else (chebyshevMin K n) ^ (n : ℝ)⁻¹ := by
  rfl

/-- Evaluation formula for `Complex.chebyshevConstantNth`. -/
theorem chebyshevConstantNth_apply (K : Set ℂ) (n : ℕ) :
    chebyshevConstantNth K n = if n = 0 then 0 else (chebyshevMin K n) ^ (n : ℝ)⁻¹ := by
  rfl

/-- Every `n`-th Chebyshev constant is nonnegative. -/
theorem chebyshevConstantNth_nonneg (K : Set ℂ) (n : ℕ) : 0 ≤ chebyshevConstantNth K n := by
  rw [chebyshevConstantNth_apply]
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (chebyshevMin_nonneg K n) _

/-- The Chebyshev constant `τ(K) = inf_{n ≥ 1} τ_n(K)` of `K ⊆ ℂ`. -/
noncomputable def chebyshevConstant (K : Set ℂ) : ℝ :=
  sInf ((fun n : ℕ ↦ chebyshevConstantNth K n) '' Set.Ici 1)

/-- Definitional formula for `Complex.chebyshevConstant`. -/
theorem chebyshevConstant_def (K : Set ℂ) :
    chebyshevConstant K = sInf ((fun n : ℕ ↦ chebyshevConstantNth K n) '' Set.Ici 1) := by
  rfl

/-- Every Chebyshev constant is nonnegative. -/
theorem chebyshevConstant_nonneg (K : Set ℂ) : 0 ≤ chebyshevConstant K := by
  rw [chebyshevConstant_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨n, -, rfl⟩
  exact chebyshevConstantNth_nonneg K n

private lemma chebyshevConstant_eq_submultiplicative_lim {K : Set ℂ} (hK : IsCompact K) :
    chebyshevConstant K = (submultiplicative_chebyshevMin hK).lim := by
  rw [chebyshevConstant_def, Submultiplicative.lim]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_Ici]
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨n, hn, ?_⟩
    rw [chebyshevConstantNth_apply, ite_eq_right_iff.mpr (by omega)]
  · rintro ⟨n, hn, rfl⟩
    refine ⟨n, hn, ?_⟩
    rw [chebyshevConstantNth_apply, ite_eq_right_iff.mpr (by omega)]

/-- For every compact subset `K ⊆ ℂ`, `chebyshevConstantNth K n` converges to `chebyshevConstant K`
as `n → ∞`. -/
theorem tendsto_chebyshevConstantNth {K : Set ℂ} (hK : IsCompact K) :
    Tendsto (chebyshevConstantNth K) atTop (𝓝 (chebyshevConstant K)) := by
  rw [chebyshevConstant_eq_submultiplicative_lim hK]
  refine ((submultiplicative_chebyshevMin hK).tendsto_lim (chebyshevMin_nonneg K)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [chebyshevConstantNth_apply, ite_eq_right_iff.mpr (by omega)]

private lemma chebyshevConstant_le_of_monic {K : Set ℂ} {P : ℂ[X]} (hP : P.Monic)
    (hdeg : 0 < P.natDegree) :
    chebyshevConstant K ≤ chebyshevInfNorm K P ^ (P.natDegree : ℝ)⁻¹ := by
  have h1 : chebyshevConstant K ≤ chebyshevConstantNth K P.natDegree := by
    rw [chebyshevConstant_def]
    refine csInf_le ⟨0, ?_⟩ ⟨P.natDegree, hdeg, rfl⟩
    rintro _ ⟨n, -, rfl⟩
    exact chebyshevConstantNth_nonneg K n
  refine h1.trans ?_
  rw [chebyshevConstantNth_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hdeg.ne')]
  exact Real.rpow_le_rpow (chebyshevMin_nonneg K P.natDegree)
    (chebyshevMin_le_chebyshevInfNorm hP) (by positivity)

/-- Any monic polynomial `P : ℂ[X]` of positive degree satisfying `‖P.eval z‖ ≤ C` on `K`
(`0 ≤ C`) bounds the Chebyshev constant from above by `C ^ (P.natDegree : ℝ)⁻¹`. -/
theorem chebyshevConstant_le_of_monic_eval_le {K : Set ℂ} {P : ℂ[X]} {C : ℝ} (hP : P.Monic)
    (hdeg : 0 < P.natDegree) (hC : 0 ≤ C) (h : ∀ z ∈ K, ‖P.eval z‖ ≤ C) :
    chebyshevConstant K ≤ C ^ (P.natDegree : ℝ)⁻¹ :=
  (chebyshevConstant_le_of_monic hP hdeg).trans
    (Real.rpow_le_rpow (chebyshevInfNorm_nonneg K P) (chebyshevInfNorm_le_of_forall hC h)
      (by positivity))

end ChebyshevConstant

/-! ### 4. The Fekete–Szegő theorem (`transfiniteDiameter K = chebyshevConstant K`) -/

section FeketeSzegoTheorem

private lemma norm_det_le_factorial_mul_prod_col {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    {c : Fin n → ℝ} (hM : ∀ i j, ‖M i j‖ ≤ c j) :
    ‖M.det‖ ≤ (Nat.factorial n : ℝ) * ∏ j : Fin n, c j := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ σ : Equiv.Perm (Fin n), ‖Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i‖
        ≤ ∑ _ : Equiv.Perm (Fin n), ∏ j : Fin n, c j := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          rw [Units.smul_def, zsmul_eq_mul, norm_mul]
          have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsign, one_mul, norm_prod]
          exact Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hM (σ i) i
    _ = (Nat.factorial n : ℝ) * ∏ j : Fin n, c j := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]

private lemma tendsto_factorial_mul_rpow_one {K₀ : ℝ} (hK₀ : 0 < K₀) :
    Tendsto (fun n : ℕ ↦ ((Nat.factorial n : ℝ) * K₀) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))))
      atTop (𝓝 1) := by
  have hexp : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
        tendsto_natCast_atTop_atTop
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      nlinarith
    exact tendsto_const_nhds.div_atTop hden
  have hlower : Tendsto (fun n : ℕ ↦ K₀ ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))))
      atTop (𝓝 1) := by
    have ht := (Real.continuousAt_const_rpow hK₀.ne').tendsto.comp hexp
    simpa [Function.comp_def, Real.rpow_zero] using ht
  have hupper : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ ((2 : ℝ) / ((n : ℝ) - 1)) * K₀ ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))))
      atTop (𝓝 (1 * 1)) := by
    refine Tendsto.mul ?_ hlower
    have ht := (tendsto_rpow_div_mul_add (2 : ℝ) 1 (-1 : ℝ) (by norm_num)).comp
      tendsto_natCast_atTop_atTop
    refine ht.congr' ((eventually_ge_atTop 2).mono fun n _ ↦ ?_)
    simp [sub_eq_add_neg]
  rw [mul_one] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      linarith
    have hfac1 : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hle : K₀ ≤ (Nat.factorial n : ℝ) * K₀ := le_mul_of_one_le_left hK₀.le hfac1
    exact Real.rpow_le_rpow hK₀.le hle (by positivity)
  · refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      linarith
    have hfac : (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    rw [Real.mul_rpow (by positivity) hK₀.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hK₀.le _)
    have hle : (Nat.factorial n : ℝ) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ≤
        ((n : ℝ) ^ (n : ℝ)) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by
      rw [Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) hfac (by positivity)
    refine hle.trans_eq ?_
    rw [← Real.rpow_mul hn_pos.le]
    congr 1
    field_simp [hn_pos.ne', hn1_pos.ne']

private lemma transfiniteDiameter_le_chebyshevConstant {K : Set ℂ} (hK : IsCompact K)
    (hKne : K.Nonempty) : transfiniteDiameter K ≤ chebyshevConstant K := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  have hb_pos : 0 < b := (chebyshevConstant_nonneg K).trans_lt hb
  obtain ⟨N0, hN0⟩ :=
    eventually_atTop.mp ((tendsto_chebyshevConstantNth hK).eventually_lt_const hb)
  let N : ℕ := max N0 1
  have hN_ge : ∀ j, N ≤ j → chebyshevConstantNth K j < b :=
    fun j hj ↦ hN0 j ((le_max_left N0 1).trans hj)
  have hex_poly : ∀ j : ℕ, N ≤ j →
      ∃ T : ℂ[X], T.Monic ∧ T.natDegree = j ∧ chebyshevInfNorm K T ≤ b ^ j := by
    intro j hj
    have hj_pos : 0 < j := (le_max_right N0 1).trans hj
    have hlt1 : chebyshevMin K j ^ (j : ℝ)⁻¹ < b := by
      have h' := hN_ge j hj
      rwa [chebyshevConstantNth_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hj_pos.ne')] at h'
    have hlt2 : chebyshevMin K j < b ^ j := by
      have hr : (chebyshevMin K j ^ (j : ℝ)⁻¹) ^ (j : ℝ) < b ^ (j : ℝ) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg (chebyshevMin_nonneg K j) _) hlt1 (by positivity)
      rw [← Real.rpow_mul (chebyshevMin_nonneg K j), inv_mul_cancel₀ (by positivity),
        Real.rpow_one, Real.rpow_natCast] at hr
      exact hr
    rw [chebyshevMin_def] at hlt2
    have hne_j : ((fun P : ℂ[X] ↦ chebyshevInfNorm K P) ''
        {P : ℂ[X] | P.Monic ∧ P.natDegree = j}).Nonempty :=
      ⟨chebyshevInfNorm K (X ^ j), X ^ j, ⟨monic_X_pow j, natDegree_X_pow j⟩, rfl⟩
    obtain ⟨_, ⟨T, ⟨hT_monic, hT_deg⟩, rfl⟩, hT_lt⟩ := exists_lt_of_csInf_lt hne_j hlt2
    exact ⟨T, hT_monic, hT_deg, hT_lt.le⟩
  choose T_ge hT_ge_monic hT_ge_deg hT_ge_norm using hex_poly
  let T : ℕ → ℂ[X] := fun j ↦ if hj : N ≤ j then T_ge j hj else X ^ j
  have hT_monic : ∀ j, (T j).Monic := fun j ↦ by
    dsimp only [T]
    split_ifs with hj
    · exact hT_ge_monic j hj
    · exact monic_X_pow j
  have hT_deg : ∀ j, (T j).natDegree = j := fun j ↦ by
    dsimp only [T]
    split_ifs with hj
    · exact hT_ge_deg j hj
    · exact natDegree_X_pow j
  let A₀ : ℝ := ∏ j ∈ Finset.range N, (chebyshevInfNorm K (X ^ j) + 1)
  let B₀ : ℝ := ∏ j ∈ Finset.range N, b ^ j
  have hA₀ : 0 < A₀ :=
    Finset.prod_pos fun j _ ↦ add_pos_of_nonneg_of_pos (chebyshevInfNorm_nonneg K (X ^ j)) one_pos
  have hB₀ : 0 < B₀ := Finset.prod_pos fun j _ ↦ pow_pos hb_pos j
  let K₀ : ℝ := max 1 (A₀ / B₀)
  have hK₀ : 0 < K₀ := lt_of_lt_of_le one_pos (le_max_left 1 (A₀ / B₀))
  have hdiam_le : ∀ n : ℕ, max N 2 ≤ n →
      transfiniteDiameterNth K n ≤
        ((Nat.factorial n : ℝ) * K₀) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) * b := by
    intro n hn
    have hNn : N ≤ n := (le_max_left N 2).trans hn
    have h2n : 2 ≤ n := (le_max_right N 2).trans hn
    have hprod_bound :
        (∏ j : Fin n, chebyshevInfNorm K (T j.1)) ≤
          K₀ * b ^ (n * (n - 1) / 2) := by
      have hsplit :
          (∏ j : Fin n, chebyshevInfNorm K (T j.1)) =
            (∏ j ∈ Finset.range N, chebyshevInfNorm K (T j)) *
              ∏ j ∈ Finset.Ico N n, chebyshevInfNorm K (T j) := by
        rw [Fin.prod_univ_eq_prod_range (fun j ↦ chebyshevInfNorm K (T j)) n]
        rw [← Finset.prod_range_mul_prod_Ico _ hNn]
      have hhead : (∏ j ∈ Finset.range N, chebyshevInfNorm K (T j)) ≤ A₀ := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ chebyshevInfNorm_nonneg K (T j)) fun j hj ↦ ?_
        have hjlt : j < N := Finset.mem_range.mp hj
        have hnot : ¬ N ≤ j := not_le.mpr hjlt
        dsimp only [T]
        split_ifs
        linarith
      have htail : (∏ j ∈ Finset.Ico N n, chebyshevInfNorm K (T j)) ≤
          ∏ j ∈ Finset.Ico N n, b ^ j := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ chebyshevInfNorm_nonneg K (T j)) fun j hj ↦ ?_
        have hNj : N ≤ j := (Finset.mem_Ico.mp hj).1
        dsimp only [T]
        split_ifs
        exact hT_ge_norm j hNj
      have hhead2 : A₀ ≤ K₀ * B₀ := by
        calc
          A₀ = (A₀ / B₀) * B₀ := (div_mul_cancel₀ A₀ hB₀.ne').symm
          _ ≤ K₀ * B₀ := mul_le_mul_of_nonneg_right (le_max_right 1 (A₀ / B₀)) hB₀.le
      have hsum_id : ∑ j ∈ Finset.range n, j = n * (n - 1) / 2 := by
        rw [Finset.sum_range_id]
      rw [hsplit]
      calc
        (∏ j ∈ Finset.range N, chebyshevInfNorm K (T j)) *
            (∏ j ∈ Finset.Ico N n, chebyshevInfNorm K (T j))
            ≤ A₀ * (∏ j ∈ Finset.Ico N n, b ^ j) :=
              mul_le_mul hhead htail (Finset.prod_nonneg fun _ _ ↦ chebyshevInfNorm_nonneg K _)
                hA₀.le
        _ ≤ (K₀ * B₀) * (∏ j ∈ Finset.Ico N n, b ^ j) :=
              mul_le_mul_of_nonneg_right hhead2
                (Finset.prod_nonneg fun j _ ↦ pow_nonneg hb_pos.le j)
        _ = K₀ * (B₀ * ∏ j ∈ Finset.Ico N n, b ^ j) := by ring
        _ = K₀ * ∏ j ∈ Finset.range n, b ^ j := by
            dsimp only [B₀]
            rw [Finset.prod_range_mul_prod_Ico (fun j ↦ b ^ j) hNn]
        _ = K₀ * b ^ (∑ j ∈ Finset.range n, j) := by rw [Finset.prod_pow_eq_pow_sum]
        _ = K₀ * b ^ (n * (n - 1) / 2) := by rw [hsum_id]
    have hV : feketeDiameter K n ≤ (Nat.factorial n : ℝ) * K₀ * b ^ (n * (n - 1) / 2) := by
      rw [feketeDiameter_def]
      obtain ⟨w, hw⟩ := hKne
      refine csSup_le ⟨feketeProduct n (fun _ ↦ w), ⟨fun _ ↦ w, fun _ ↦ hw, rfl⟩⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      dsimp only
      rw [feketeProduct_eq_norm_det_vandermonde,
        Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde z (fun j : Fin n ↦ T j.1)
          (fun j ↦ hT_deg j.1) (fun j ↦ hT_monic j.1)]
      have hdet := norm_det_le_factorial_mul_prod_col
        (Matrix.of fun i (j : Fin n) ↦ (T j.1).eval (z i))
        (fun i j ↦ norm_eval_le_chebyshevInfNorm hK (T j.1) (hz i))
      refine hdet.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod_bound (Nat.cast_nonneg _)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr h2n
      linarith
    have hprod_ne : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := (mul_pos hn_pos hn1_pos).ne'
    let p : ℝ := (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))
    have hp_nonneg : 0 ≤ p := by positivity
    have hrpow := Real.rpow_le_rpow (feketeDiameter_nonneg K n) hV hp_nonneg
    rw [transfiniteDiameterNth_of_two_le K h2n]
    refine hrpow.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (pow_nonneg hb_pos.le _), ← Real.rpow_natCast b,
      ← Real.rpow_mul hb_pos.le]
    have heven : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n - 1), by rw [hk]; ring⟩
      · have hsub : n - 1 = 2 * k := by omega
        exact ⟨n * k, by rw [hsub]; ring⟩
    have hdiv_cast : ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      obtain ⟨m, hm⟩ := heven
      have hm_div : n * (n - 1) / 2 = m := by rw [hm, Nat.mul_div_right _ zero_lt_two]
      have hcast_eq : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      have hm_real : (n : ℝ) * ((n : ℝ) - 1) = 2 * (m : ℝ) := by
        rw [← hcast_eq, hm, Nat.cast_mul, Nat.cast_ofNat]
      rw [hm_div, hm_real]
      ring
    have hexp1 : ((n * (n - 1) / 2 : ℕ) : ℝ) * p = 1 := by
      dsimp only [p]
      rw [hdiv_cast]
      field_simp [hprod_ne]
    rw [hexp1, Real.rpow_one]
  refine le_of_tendsto_of_tendsto (tendsto_transfiniteDiameterNth hK) ?_
    ((eventually_ge_atTop (max N 2)).mono hdiam_le)
  simpa using (tendsto_factorial_mul_rpow_one hK₀).mul_const b

private lemma exists_monic_poly_vanishing_of_feketeDiameter_zero {K : Set ℂ} (hK : IsCompact K)
    {n : ℕ} (hV : feketeDiameter K n = 0) :
    ∃ P : ℂ[X], P.Monic ∧ P.natDegree = n ∧ ∀ w ∈ K, P.eval w = 0 := by
  have hnoinj : ¬ ∃ z : Fin n → ℂ, Function.Injective z ∧ ∀ i, z i ∈ K := by
    rintro ⟨z, hz_inj, hzK⟩
    have hpos : 0 < feketeProduct n z := by
      rw [feketeProduct_apply]
      refine Finset.prod_pos fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (hz_inj.ne hp.ne))
    have hle : feketeProduct n z ≤ feketeDiameter K n := feketeProduct_le_feketeDiameter hK hzK
    linarith
  have hKfin : K.Finite := by
    by_contra hKinf
    rw [Set.not_finite] at hKinf
    let emb : ℕ ↪ K := hKinf.natEmbedding
    refine hnoinj ⟨fun i : Fin n ↦ (emb i.1).1, ?_, fun i ↦ (emb i.1).2⟩
    intro i j hij
    exact Fin.ext (emb.injective (Subtype.ext hij))
  let S : Finset ℂ := hKfin.toFinset
  have hScard : S.card < n := by
    by_contra! hle
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hle
    let e : Fin n ≃ T := (T.equivFinOfCardEq hTcard).symm
    refine hnoinj ⟨fun i ↦ (e i).1, fun i j hij ↦ e.injective (Subtype.ext hij), fun i ↦ ?_⟩
    exact hKfin.mem_toFinset.mp (hTS (e i).2)
  let P : ℂ[X] := (∏ w ∈ S, (X - C w)) * X ^ (n - S.card)
  have hP1_monic : (∏ w ∈ S, (X - C w)).Monic :=
    monic_prod_of_monic _ _ fun w _ ↦ monic_X_sub_C w
  have hP2_monic : (X ^ (n - S.card) : ℂ[X]).Monic := monic_X_pow _
  refine ⟨P, hP1_monic.mul hP2_monic, ?_, fun w hw ↦ ?_⟩
  · rw [hP1_monic.natDegree_mul' hP2_monic.ne_zero,
      natDegree_prod_of_monic _ _ fun w _ ↦ monic_X_sub_C w]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, natDegree_X_pow]
    omega
  · have hwS : w ∈ S := hKfin.mem_toFinset.mpr hw
    dsimp only [P]
    rw [eval_mul, eval_prod, Finset.prod_eq_zero hwS (by simp), zero_mul]

private lemma chebyshevConstant_le_transfiniteDiameter {K : Set ℂ} (hK : IsCompact K)
    (hKne : K.Nonempty) : chebyshevConstant K ≤ transfiniteDiameter K := by
  have hstep : ∀ n : ℕ, 2 ≤ n → chebyshevConstantNth K n ≤ transfiniteDiameterNth K (n + 1) := by
    intro n hn
    have hn_pos : 0 < n := by omega
    rcases (feketeDiameter_nonneg K n).eq_or_lt with hV0 | hVpos
    · obtain ⟨P, hP_monic, hP_deg, hP_zero⟩ :=
        exists_monic_poly_vanishing_of_feketeDiameter_zero hK hV0.symm
      have hinf0 : chebyshevInfNorm K P = 0 :=
        le_antisymm (chebyshevInfNorm_le_of_forall le_rfl fun w hw ↦ by
          rw [hP_zero w hw, norm_zero]) (chebyshevInfNorm_nonneg K P)
      have hmin0 : chebyshevMin K n = 0 :=
        le_antisymm (hP_deg ▸ chebyshevMin_le_chebyshevInfNorm hP_monic |>.trans hinf0.le)
          (chebyshevMin_nonneg K n)
      rw [chebyshevConstantNth_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hn_pos.ne'), hmin0,
        Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hn_pos.ne'))]
      exact transfiniteDiameterNth_nonneg K (n + 1)
    · obtain ⟨z, hzK, hzmax⟩ := hK.exists_feketeProduct_eq_feketeDiameter hKne n
      let P : ℂ[X] := ∏ i : Fin n, (X - C (z i))
      have hP_monic : P.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (z i)
      have hP_deg : P.natDegree = n := by
        rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (z i)]
        simp
      have hVnp1_le : feketeDiameter K (n + 1) ≤
          transfiniteDiameterNth K (n + 1) ^ n * feketeDiameter K n := by
        refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
          (mul_nonneg (pow_nonneg (transfiniteDiameterNth_nonneg K (n + 1)) n)
            (feketeDiameter_nonneg K n)) ?_
        have hpow_np1 : feketeDiameter K (n + 1) ^ 2 =
            transfiniteDiameterNth K (n + 1) ^ ((n + 1) * n) := by
          simpa [Nat.add_sub_cancel] using
            (transfiniteDiameterNth_pow_nat K (n := n + 1) (by omega)).symm
        have hmul_eq : (n + 1) * n = 2 * n + n * (n - 1) := by
          rcases Nat.exists_eq_add_of_le hn with ⟨m, rfl⟩
          rw [show 2 + m - 1 = 1 + m by omega]
          ring
        have hant : transfiniteDiameterNth K (n + 1) ≤ transfiniteDiameterNth K n :=
          transfiniteDiameterNth_antitone hK (Set.mem_Ici.mpr (by omega))
            (Set.mem_Ici.mpr (by omega)) (by omega)
        calc
          feketeDiameter K (n + 1) ^ 2
              = transfiniteDiameterNth K (n + 1) ^ (2 * n + n * (n - 1)) := by
                rw [hpow_np1, hmul_eq]
          _ = (transfiniteDiameterNth K (n + 1) ^ n) ^ 2 *
                transfiniteDiameterNth K (n + 1) ^ (n * (n - 1)) := by
                rw [pow_add, pow_mul']
          _ ≤ (transfiniteDiameterNth K (n + 1) ^ n) ^ 2 *
                transfiniteDiameterNth K n ^ (n * (n - 1)) := by
                gcongr
                exact transfiniteDiameterNth_nonneg K (n + 1)
          _ = (transfiniteDiameterNth K (n + 1) ^ n) ^ 2 * feketeDiameter K n ^ 2 := by
                rw [transfiniteDiameterNth_pow_nat K hn]
          _ = (transfiniteDiameterNth K (n + 1) ^ n * feketeDiameter K n) ^ 2 := by ring
      have hP_eval_le : ∀ w ∈ K, ‖P.eval w‖ ≤ transfiniteDiameterNth K (n + 1) ^ n := by
        intro w hw
        have hmul_le : ‖P.eval w‖ * feketeDiameter K n ≤
            transfiniteDiameterNth K (n + 1) ^ n * feketeDiameter K n := by
          calc
            ‖P.eval w‖ * feketeDiameter K n
                = ‖∏ i : Fin n, (w - z i)‖ * feketeProduct n z := by
                  simp only [P, eval_prod, eval_sub, eval_X, eval_C, hzmax]
            _ = feketeProduct (n + 1) (Fin.cons w z) :=
                (feketeProduct_succ_cons n w z).symm
            _ ≤ feketeDiameter K (n + 1) :=
                feketeProduct_le_feketeDiameter hK (Fin.cases hw hzK)
            _ ≤ transfiniteDiameterNth K (n + 1) ^ n * feketeDiameter K n := hVnp1_le
        exact le_of_mul_le_mul_right hmul_le hVpos
      have hinf_le : chebyshevInfNorm K P ≤ transfiniteDiameterNth K (n + 1) ^ n :=
        chebyshevInfNorm_le_of_forall
          (pow_nonneg (transfiniteDiameterNth_nonneg K (n + 1)) n) hP_eval_le
      have hmin_le : chebyshevMin K n ≤ transfiniteDiameterNth K (n + 1) ^ n :=
        (hP_deg ▸ chebyshevMin_le_chebyshevInfNorm hP_monic).trans hinf_le
      rw [chebyshevConstantNth_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hn_pos.ne')]
      calc
        chebyshevMin K n ^ (n : ℝ)⁻¹
            ≤ (transfiniteDiameterNth K (n + 1) ^ n) ^ (n : ℝ)⁻¹ :=
              Real.rpow_le_rpow (chebyshevMin_nonneg K n) hmin_le (by positivity)
        _ = transfiniteDiameterNth K (n + 1) := by
            rw [← Real.rpow_natCast,
              ← Real.rpow_mul (transfiniteDiameterNth_nonneg K (n + 1)),
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne'), Real.rpow_one]
  refine le_of_tendsto_of_tendsto (tendsto_chebyshevConstantNth hK)
    ((tendsto_transfiniteDiameterNth hK).comp (tendsto_add_atTop_nat 1)) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact hstep n hn

/-- **Fekete–Szegő theorem**: for every compact set `K ⊆ ℂ`, the transfinite diameter equals the
Chebyshev constant. -/
theorem transfiniteDiameter_eq_chebyshevConstant {K : Set ℂ} (hK : IsCompact K) :
    transfiniteDiameter K = chebyshevConstant K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · have hd : transfiniteDiameter ∅ = 0 := by
      rw [transfiniteDiameter_def]
      refine le_antisymm ?_
        (by rw [← transfiniteDiameter_def]; exact transfiniteDiameter_nonneg ∅)
      refine csInf_le ⟨0, by rintro _ ⟨n, -, rfl⟩; exact transfiniteDiameterNth_nonneg ∅ n⟩ ?_
      refine ⟨2, Set.mem_Ici.mpr le_rfl, ?_⟩
      rw [transfiniteDiameterNth_of_two_le ∅ le_rfl, feketeDiameter_empty (by decide),
        Real.zero_rpow (by norm_num)]
    have hc : chebyshevConstant ∅ = 0 := by
      refine le_antisymm ?_ (chebyshevConstant_nonneg ∅)
      simpa [natDegree_X] using chebyshevConstant_le_of_monic_eval_le (K := ∅) (P := X)
        monic_X (by simp [natDegree_X]) le_rfl fun _ hz ↦ (Set.notMem_empty _ hz).elim
    rw [hd, hc]
  · exact le_antisymm (transfiniteDiameter_le_chebyshevConstant hK hKne)
      (chebyshevConstant_le_transfiniteDiameter hK hKne)

end FeketeSzegoTheorem

/-! ### 5. Concrete witnesses: closed discs and finite sets -/

section Witnesses

/-- The Chebyshev constant of a closed disc `Metric.closedBall (0 : ℂ) r` (`0 ≤ r`) equals `r`. -/
theorem chebyshevConstant_closedBall {r : ℝ} (hr : 0 ≤ r) :
    chebyshevConstant (Metric.closedBall (0 : ℂ) r) = r := by
  refine le_antisymm ?_ ?_
  · have hup := chebyshevConstant_le_of_monic_eval_le (K := Metric.closedBall (0 : ℂ) r)
      monic_X (by simp [natDegree_X]) hr fun z hz ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    simpa [natDegree_X] using hup
  · rcases hr.eq_or_lt with rfl | hr_pos
    · exact chebyshevConstant_nonneg _
    · rw [chebyshevConstant_def]
      have hne_c : ((fun n : ℕ ↦ chebyshevConstantNth (Metric.closedBall 0 r) n) ''
          Set.Ici 1).Nonempty :=
        ⟨chebyshevConstantNth (Metric.closedBall 0 r) 1, 1, Set.mem_Ici.mpr le_rfl, rfl⟩
      refine le_csInf hne_c ?_
      rintro _ ⟨n, hn, rfl⟩
      rw [Set.mem_Ici] at hn
      dsimp only
      have hmin_ge : r ^ n ≤ chebyshevMin (Metric.closedBall (0 : ℂ) r) n := by
        rw [chebyshevMin_def]
        have hne_m : ((fun P : ℂ[X] ↦ chebyshevInfNorm (Metric.closedBall 0 r) P) ''
            {P : ℂ[X] | P.Monic ∧ P.natDegree = n}).Nonempty :=
          ⟨chebyshevInfNorm (Metric.closedBall 0 r) (X ^ n), X ^ n,
            ⟨monic_X_pow n, natDegree_X_pow n⟩, rfl⟩
        refine le_csInf hne_m ?_
        rintro _ ⟨P, ⟨hP_monic, hP_deg⟩, rfl⟩
        obtain ⟨w, hw, hle⟩ := exists_mem_sphere_pow_le_norm_eval_of_monic hP_monic 0 hr_pos
        rw [hP_deg] at hle
        exact hle.trans (norm_eval_le_chebyshevInfNorm (isCompact_closedBall 0 r) P
          (Metric.sphere_subset_closedBall hw))
      rw [chebyshevConstantNth_apply, ite_eq_right_iff.mpr (by omega)]
      have hpow : (r ^ n) ^ (n : ℝ)⁻¹ = r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
      exact calc
        r = (r ^ n) ^ (n : ℝ)⁻¹ := hpow.symm
        _ ≤ chebyshevMin (Metric.closedBall (0 : ℂ) r) n ^ (n : ℝ)⁻¹ :=
            Real.rpow_le_rpow (pow_nonneg hr n) hmin_ge (by positivity)

/-- The transfinite diameter of a closed disc `Metric.closedBall (0 : ℂ) r` (`0 ≤ r`) equals
`r`. -/
theorem transfiniteDiameter_closedBall {r : ℝ} (hr : 0 ≤ r) :
    transfiniteDiameter (Metric.closedBall (0 : ℂ) r) = r := by
  rw [transfiniteDiameter_eq_chebyshevConstant (isCompact_closedBall 0 r),
    chebyshevConstant_closedBall hr]

/-- Monotonicity of `Complex.chebyshevConstant` under inclusion into a compact set. -/
theorem chebyshevConstant_mono {K₁ K₂ : Set ℂ} (hsub : K₁ ⊆ K₂) (hK₂ : IsCompact K₂) :
    chebyshevConstant K₁ ≤ chebyshevConstant K₂ := by
  rw [chebyshevConstant_def, chebyshevConstant_def]
  have hne2 : ((fun n : ℕ ↦ chebyshevConstantNth K₂ n) '' Set.Ici 1).Nonempty :=
    ⟨chebyshevConstantNth K₂ 1, 1, Set.mem_Ici.mpr le_rfl, rfl⟩
  refine le_csInf hne2 ?_
  rintro _ ⟨n, hn, rfl⟩
  rw [Set.mem_Ici] at hn
  have hle1 : sInf ((fun m : ℕ ↦ chebyshevConstantNth K₁ m) '' Set.Ici 1) ≤
      chebyshevConstantNth K₁ n := by
    refine csInf_le ⟨0, ?_⟩ ⟨n, Set.mem_Ici.mpr hn, rfl⟩
    rintro _ ⟨m, -, rfl⟩
    exact chebyshevConstantNth_nonneg K₁ m
  refine hle1.trans ?_
  dsimp only
  rw [chebyshevConstantNth_apply, ite_eq_right_iff.mpr (by omega),
    chebyshevConstantNth_apply, ite_eq_right_iff.mpr (by omega)]
  refine Real.rpow_le_rpow (chebyshevMin_nonneg K₁ n) ?_ (by positivity)
  rw [chebyshevMin_def, chebyshevMin_def]
  have hne_m2 : ((fun P : ℂ[X] ↦ chebyshevInfNorm K₂ P) ''
      {P : ℂ[X] | P.Monic ∧ P.natDegree = n}).Nonempty :=
    ⟨chebyshevInfNorm K₂ (X ^ n), X ^ n, ⟨monic_X_pow n, natDegree_X_pow n⟩, rfl⟩
  refine le_csInf hne_m2 ?_
  rintro _ ⟨P, hP, rfl⟩
  have hle_m1 : sInf ((fun Q : ℂ[X] ↦ chebyshevInfNorm K₁ Q) ''
      {Q : ℂ[X] | Q.Monic ∧ Q.natDegree = n}) ≤ chebyshevInfNorm K₁ P := by
    refine csInf_le ⟨0, ?_⟩ ⟨P, hP, rfl⟩
    rintro _ ⟨Q, -, rfl⟩
    exact chebyshevInfNorm_nonneg K₁ Q
  refine hle_m1.trans ?_
  rcases K₁.eq_empty_or_nonempty with rfl | _
  · exact chebyshevInfNorm_le_of_forall (chebyshevInfNorm_nonneg K₂ P)
      fun _ hz ↦ (Set.notMem_empty _ hz).elim
  · exact chebyshevInfNorm_le_of_forall (chebyshevInfNorm_nonneg K₂ P)
      fun z hz ↦ norm_eval_le_chebyshevInfNorm hK₂ P (hsub hz)

/-- The transfinite diameter of any finite set `K ⊆ ℂ` equals `0`. -/
theorem transfiniteDiameter_finite {K : Set ℂ} (hK : K.Finite) : transfiniteDiameter K = 0 := by
  refine le_antisymm ?_ (transfiniteDiameter_nonneg K)
  let N : ℕ := hK.toFinset.card + 2
  have hN2 : 2 ≤ N := by omega
  have hVN : feketeDiameter K N = 0 := by
    rw [feketeDiameter_def]
    refine le_antisymm ?_ (by rw [← feketeDiameter_def]; exact feketeDiameter_nonneg K N)
    rcases K.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · have hempty : {z : Fin N → ℂ | ∀ i, z i ∈ (∅ : Set ℂ)} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨⟨0, by omega⟩, id⟩
      rw [hempty, Set.image_empty, Real.sSup_empty]
    · refine csSup_le ⟨feketeProduct N (fun _ ↦ w), ⟨fun _ ↦ w, fun _ ↦ hw, rfl⟩⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      have hnotinj : ¬ Function.Injective z := by
        intro hinj
        have hle := Fintype.card_le_of_injective
          (fun i : Fin N ↦ (⟨z i, hK.mem_toFinset.mpr (hz i)⟩ : hK.toFinset))
          fun i j hij ↦ hinj (congr_arg Subtype.val hij)
        simp only [Fintype.card_fin, Fintype.card_coe] at hle
        omega
      rw [Function.not_injective_iff] at hnotinj
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
      dsimp only
      rw [feketeProduct_apply]
      rcases lt_or_gt_of_ne hij_ne with hij_lt | hij_gt
      · refine (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij_lt⟩)
          (by simp [hij_eq])).le
      · refine (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, i), hij_gt⟩)
          (by simp [hij_eq])).le
  calc
    transfiniteDiameter K
        ≤ transfiniteDiameterNth K N := transfiniteDiameter_le_transfiniteDiameterNth K hN2
    _ = 0 := by
        have hN_cast : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN2
        have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
        rw [transfiniteDiameterNth_of_two_le K hN2, hVN]
        have hexp : (2 : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) ≠ 0 := by positivity
        rw [Real.zero_rpow hexp]

/-- The Chebyshev constant of any finite set `K ⊆ ℂ` equals `0`. -/
theorem chebyshevConstant_finite {K : Set ℂ} (hK : K.Finite) : chebyshevConstant K = 0 := by
  rw [← transfiniteDiameter_eq_chebyshevConstant hK.isCompact, transfiniteDiameter_finite hK]

/-- The transfinite diameter of the empty set is `0`. -/
theorem transfiniteDiameter_empty : transfiniteDiameter ∅ = 0 :=
  transfiniteDiameter_finite Set.finite_empty

/-- The transfinite diameter of any singleton `{z₀}` in `ℂ` is `0`. -/
theorem transfiniteDiameter_singleton (z₀ : ℂ) : transfiniteDiameter {z₀} = 0 :=
  transfiniteDiameter_finite (Set.finite_singleton z₀)

end Witnesses

end Complex
