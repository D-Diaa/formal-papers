module

public import PaperLib.Analysis.PDE.KlainermanWave.NullFrame

/-!
# Lindblad--Rodnianski Null-Frame Bilinear Contraction Estimates

This module establishes the undifferentiated and differentiated null-frame bilinear contraction
estimates on flat `(1 + n)`-dimensional Minkowski space `Spacetime n` away from the spatial axis
`x = 0`, under standard Lean axioms:

* Radial and angular gradient projections `gradRadialComp` and `gradAngComp`, full and tangential
  gradient Euclidean norms `gradFullNorm` and `gradTangNorm`, and Minkowski-raised `2`-tensor
  coordinate and ingoing-null components `raisedTwoTensor`, `ingoingRaisedTwoTensor`, and
  `ingoingRaisedTwoTensor_eq_outgoingNull`.
* The undifferentiated Lindblad--Rodnianski null-frame bilinear contraction bound
  `nullFrame_bilinear_le` controlling both `∑_{α,β} H^{α β} ⟪u_α, u_β⟫` and
  `∑_α H^{L̄ α} ⟪u_α, u_0⟫` by `|H(L, L)| |u|² + |H|_p |∂̄ u|_p |u|`.
* The differentiated Lindblad--Rodnianski null-frame bilinear contraction bound
  `nullFrame_covDeriv_bilinear_le` controlling the divergence-type and time-derivative contractions
  of `covDeriv Hcov` against `u` by `(√(∑_μ |(∇_{e_μ} H)(L, L)|²) + |∂̄ H|_p) |u|² +
  |∇ H|_p |∂̄ u|_p |u|`.

## Main declarations

* `KlainermanWave.gradRadialComp`, `KlainermanWave.gradAngComp`,
  `KlainermanWave.gradFullNorm`, `KlainermanWave.gradTangNorm`
* `KlainermanWave.raisedTwoTensor`, `KlainermanWave.ingoingRaisedTwoTensor`,
  `KlainermanWave.ingoingRaisedTwoTensor_eq_outgoingNull`
* `KlainermanWave.nullFrame_bilinear_le`, `KlainermanWave.nullFrame_covDeriv_bilinear_le`
-/

public section

noncomputable section

universe u

open Finset
open scoped InnerProductSpace

namespace KlainermanWave

/-! ### 1. Gradient Projections, Tangential Gradient Norm, and Raised `2`-Tensor Components -/

private lemma abs_coord_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |x j| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j

private lemma abs_coord_div_norm_le_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |x j / ‖x‖| ≤ 1 := by
  rcases eq_or_ne ‖x‖ 0 with h0 | hne
  · simp [h0]
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) hne.symm
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]; exact abs_coord_le_norm x j

private lemma sum_fin_le {m : ℕ} {f : Fin m → ℝ} {B : ℝ} (hf : ∀ i, f i ≤ B) :
    ∑ i : Fin m, f i ≤ (m : ℝ) * B :=
  (Finset.sum_le_sum fun i _ ↦ hf i).trans_eq (by simp)

private lemma abs_sum_fin_le {m : ℕ} {f : Fin m → ℝ} {B C : ℝ}
    (hf : ∀ i, |f i| ≤ B) (hC : (m : ℝ) * B ≤ C) : |∑ i : Fin m, f i| ≤ C :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((sum_fin_le hf).trans hC)

private lemma abs_sum_sub_one_le {n : ℕ} {f : Fin (n - 1) → ℝ} {B C : ℝ} (hB0 : 0 ≤ B)
    (hf : ∀ A, |f A| ≤ B) (hC : (n : ℝ) * B ≤ C) : |∑ A : Fin (n - 1), f A| ≤ C :=
  abs_sum_fin_le hf ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hB0).trans hC)

private lemma abs_le_sqrt_sum_sq {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) :
    |f i| ≤ Real.sqrt (∑ j : ι, f j ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (f j)) (Finset.mem_univ i))

private lemma prod_le_pow_card {ι : Type*} (s : Finset ι) {f : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf : ∀ i ∈ s, f i ≤ c) :
    ∏ i ∈ s, f i ≤ c ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)) hc

private lemma euclNorm_le_two_of_l1 {n : ℕ} {v : Spacetime n} (h : |v.1| + ‖v.2‖ ≤ 2) :
    Real.sqrt (v.1 ^ 2 + ‖v.2‖ ^ 2) ≤ 2 := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [abs_nonneg v.1, norm_nonneg v.2, sq_abs v.1]

private lemma euclNorm_basisVec {n : ℕ} (ν : Fin (n + 1)) :
    Real.sqrt ((basisVec n ν).1 ^ 2 + ‖(basisVec n ν).2‖ ^ 2) = 1 :=
  Fin.cases (by simp) (fun _ ↦ by simp [PiLp.norm_single]) ν

private lemma euclNorm_basisVec_le {n : ℕ} (ν : Fin (n + 1)) :
    Real.sqrt ((basisVec n ν).1 ^ 2 + ‖(basisVec n ν).2‖ ^ 2) ≤ 2 := by
  rw [euclNorm_basisVec]; norm_num

private lemma radialDir_eq_sum_basisVec_succ {n : ℕ} (p : Spacetime n) :
    radialDir n p = ∑ j : Fin n, (p.2 j / ‖p.2‖) • basisVec n (Fin.succ j) := by
  conv_lhs => rw [← spacetime_eq_sum_coord_basisVec (radialDir n p), Fin.sum_univ_succ]
  simp [div_eq_inv_mul]

private lemma tensorNormSq_covDeriv_eq_sum {n k : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (T : TensorField n k F) (p : Spacetime n) :
    tensorNormSq (covDeriv T) p =
      ∑ μ : Fin (n + 1), tensorNormSq (covDerivDir (basisVec n μ) T) p := by
  rw [tensorNormSq_def]
  let eqv : Fin (n + 1) × (Fin k → Fin (n + 1)) ≃ (Fin (k + 1) → Fin (n + 1)) :=
    { toFun := fun x ↦ Fin.cons x.1 x.2
      invFun := fun β ↦ (β 0, Fin.tail β)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun β ↦ Fin.cons_self_tail β }
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [tensorNormSq_def]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hfun : (fun i ↦ basisVec n (eqv (μ, α) i)) =
      Fin.cons (basisVec n μ) (fun i ↦ basisVec n (α i)) := by
    ext i : 1; exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [hfun, covDeriv_apply, Fin.cons_zero, Fin.tail_cons, covDerivDir_apply]

private lemma tensorNorm_covDerivDir_basisVec_le {n k : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (T : TensorField n k F) (p : Spacetime n) (μ : Fin (n + 1)) :
    tensorNorm (covDerivDir (basisVec n μ) T) p ≤ tensorNorm (covDeriv T) p := by
  rw [tensorNorm_def, tensorNorm_def, tensorNormSq_covDeriv_eq_sum]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun ν ↦ tensorNormSq (covDerivDir (basisVec n ν) T) p)
    (fun _ _ ↦ tensorNormSq_nonneg _ p) (Finset.mem_univ μ))

private lemma tensorNorm_outgoingNull_le_tangGradNorm {n k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : TensorField n k F) (p : Spacetime n) :
    tensorNorm (covDerivDir (outgoingNull n p) T) p ≤ tangGradNorm T p := by
  have hfield : tensorNorm (fun q ↦ covDerivDir (outgoingNull n q) T q) p =
      tensorNorm (covDerivDir (outgoingNull n p) T) p := by
    simp only [tensorNorm_def, tensorNormSq_def, covDerivDir_apply]
  rw [← hfield, tensorNorm_def, tangGradNorm_def, tangGradNormSq_def]
  exact Real.sqrt_le_sqrt
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ tensorNormSq_nonneg _ p))

/-- Radial spatial projection `u_r = ∑_{j=1}^n (x^j / |x|) u_j` of an `(n + 1)`-component gradient
tuple `u : Fin (n + 1) → F` at spacetime point `p`. -/
def gradRadialComp {n : ℕ} {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (p : Spacetime n) (u : Fin (n + 1) → F) : F :=
  ∑ j : Fin n, (p.2 j / ‖p.2‖) • u (Fin.succ j)

theorem gradRadialComp_def {n : ℕ} {F : Type*} [AddCommMonoid F] [Module ℝ F] :
    gradRadialComp (n := n) (F := F) =
      fun p u ↦ ∑ j : Fin n, (p.2 j / ‖p.2‖) • u (Fin.succ j) := by rfl

@[simp]
theorem gradRadialComp_apply {n : ℕ} {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (p : Spacetime n) (u : Fin (n + 1) → F) :
    gradRadialComp p u = ∑ j : Fin n, (p.2 j / ‖p.2‖) • u (Fin.succ j) := by rfl

/-- Coordinate angular projection `u^\perp_i = u_i - (x^i / |x|) u_r` of `u : Fin (n + 1) → F` at
spacetime point `p`. -/
def gradAngComp {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : Spacetime n) (u : Fin (n + 1) → F) (i : Fin n) : F :=
  u (Fin.succ i) - (p.2 i / ‖p.2‖) • gradRadialComp p u

theorem gradAngComp_def {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F] :
    gradAngComp (n := n) (F := F) =
      fun p u i ↦ u (Fin.succ i) - (p.2 i / ‖p.2‖) • gradRadialComp p u := by rfl

@[simp]
theorem gradAngComp_apply {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : Spacetime n) (u : Fin (n + 1) → F) (i : Fin n) :
    gradAngComp p u i = u (Fin.succ i) - (p.2 i / ‖p.2‖) • gradRadialComp p u := by rfl

/-- Full Euclidean norm `√(∑_{μ=0}^n ‖u_μ‖²)` of an `(n + 1)`-component tuple `u`. -/
def gradFullNorm {n : ℕ} {F : Type*} [Norm F] (u : Fin (n + 1) → F) : ℝ :=
  Real.sqrt (∑ μ : Fin (n + 1), ‖u μ‖ ^ 2)

theorem gradFullNorm_def {n : ℕ} {F : Type*} [Norm F] :
    gradFullNorm (n := n) (F := F) = fun u ↦ Real.sqrt (∑ μ : Fin (n + 1), ‖u μ‖ ^ 2) := by rfl

@[simp]
theorem gradFullNorm_apply {n : ℕ} {F : Type*} [Norm F] (u : Fin (n + 1) → F) :
    gradFullNorm u = Real.sqrt (∑ μ : Fin (n + 1), ‖u μ‖ ^ 2) := by rfl

/-- Nonnegativity of `gradFullNorm`. -/
theorem gradFullNorm_nonneg {n : ℕ} {F : Type*} [Norm F] (u : Fin (n + 1) → F) :
    0 ≤ gradFullNorm u := Real.sqrt_nonneg _

/-- Squaring `gradFullNorm` recovers `∑_{μ=0}^n ‖u_μ‖²`. -/
theorem gradFullNorm_sq_eq {n : ℕ} {F : Type*} [Norm F] (u : Fin (n + 1) → F) :
    gradFullNorm u ^ 2 = ∑ μ : Fin (n + 1), ‖u μ‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Light-cone tangential Euclidean norm `√(‖u_0 + u_r‖² + ∑_{i=1}^n ‖u^\perp_i‖²)` of an
`(n + 1)`-component tuple `u` at spacetime point `p`. -/
def gradTangNorm {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : Spacetime n) (u : Fin (n + 1) → F) : ℝ :=
  Real.sqrt (‖u 0 + gradRadialComp p u‖ ^ 2 + ∑ i : Fin n, ‖gradAngComp p u i‖ ^ 2)

theorem gradTangNorm_def {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    gradTangNorm (n := n) (F := F) = fun p u ↦
      Real.sqrt (‖u 0 + gradRadialComp p u‖ ^ 2 + ∑ i : Fin n, ‖gradAngComp p u i‖ ^ 2) := by rfl

@[simp]
theorem gradTangNorm_apply {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : Spacetime n) (u : Fin (n + 1) → F) :
    gradTangNorm p u =
      Real.sqrt (‖u 0 + gradRadialComp p u‖ ^ 2 + ∑ i : Fin n, ‖gradAngComp p u i‖ ^ 2) := by rfl

/-- Nonnegativity of `gradTangNorm`. -/
theorem gradTangNorm_nonneg {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : Spacetime n) (u : Fin (n + 1) → F) : 0 ≤ gradTangNorm p u := Real.sqrt_nonneg _

/-- Squaring `gradTangNorm` recovers `‖u_0 + u_r‖² + ∑_{i=1}^n ‖u^\perp_i‖²`. -/
theorem gradTangNorm_sq_eq {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : Spacetime n) (u : Fin (n + 1) → F) :
    gradTangNorm p u ^ 2 =
      ‖u 0 + gradRadialComp p u‖ ^ 2 + ∑ i : Fin n, ‖gradAngComp p u i‖ ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Minkowski-raised coordinate components `H^{α β} = η_α η_β H(e_α, e_β)` of a `2`-covariant
scalar tensor field `Hcov`. -/
def raisedTwoTensor {n : ℕ} (Hcov : TensorField n 2 ℝ) (p : Spacetime n)
    (α β : Fin (n + 1)) : ℝ :=
  minkowskiSign n α * minkowskiSign n β * Hcov p ![basisVec n α, basisVec n β]

theorem raisedTwoTensor_def {n : ℕ} (Hcov : TensorField n 2 ℝ) :
    raisedTwoTensor Hcov = fun p α β ↦
      minkowskiSign n α * minkowskiSign n β * Hcov p ![basisVec n α, basisVec n β] := by rfl

@[simp]
theorem raisedTwoTensor_apply {n : ℕ} (Hcov : TensorField n 2 ℝ) (p : Spacetime n)
    (α β : Fin (n + 1)) :
    raisedTwoTensor Hcov p α β =
      minkowskiSign n α * minkowskiSign n β * Hcov p ![basisVec n α, basisVec n β] := by rfl

/-- Ingoing-null raised component `H^{L̄ α} = -(1/2) ∑_μ L^μ η_μ H^{μ α}` obtained from the
pairing `V^{L̄} = -(1/2) m(L, V)` on `Spacetime n`. -/
def ingoingRaisedTwoTensor {n : ℕ} (Hcov : TensorField n 2 ℝ) (p : Spacetime n)
    (α : Fin (n + 1)) : ℝ :=
  -(1 / 2 : ℝ) * ∑ μ : Fin (n + 1),
    coord n μ (outgoingNull n p) * minkowskiSign n μ * raisedTwoTensor Hcov p μ α

theorem ingoingRaisedTwoTensor_def {n : ℕ} (Hcov : TensorField n 2 ℝ) :
    ingoingRaisedTwoTensor Hcov = fun p α ↦
      -(1 / 2 : ℝ) * ∑ μ : Fin (n + 1),
        coord n μ (outgoingNull n p) * minkowskiSign n μ * raisedTwoTensor Hcov p μ α := by rfl

@[simp]
theorem ingoingRaisedTwoTensor_apply {n : ℕ} (Hcov : TensorField n 2 ℝ) (p : Spacetime n)
    (α : Fin (n + 1)) :
    ingoingRaisedTwoTensor Hcov p α =
      -(1 / 2 : ℝ) * ∑ μ : Fin (n + 1),
        coord n μ (outgoingNull n p) * minkowskiSign n μ * raisedTwoTensor Hcov p μ α := by rfl

private def evalSlot {n k : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (M : TensorVal n k G) (v : Fin k → Spacetime n) (r : Fin k) : Spacetime n →ₗ[ℝ] G where
  toFun w := M (Function.update v r w)
  map_add' w₁ w₂ := by
    simpa only [Function.update_idem] using M.map_update_add (Function.update v r w₁) r w₁ w₂
  map_smul' c w := by
    simpa only [Function.update_idem, RingHom.id_apply] using
      M.map_update_smul (Function.update v r w) r c w

private lemma update_pair_zero {α : Type*} (a b c : α) :
    Function.update ![a, b] 0 c = ![c, b] := by ext i : 1; fin_cases i <;> rfl

private lemma update_pair_one {α : Type*} (a b c : α) :
    Function.update ![a, b] 1 c = ![a, c] := by ext i : 1; fin_cases i <;> rfl

/-- Contraction identity `H^{L̄ α} = -(1/2) η_α H(L, e_α)` at every spacetime point `p`. -/
theorem ingoingRaisedTwoTensor_eq_outgoingNull {n : ℕ} (Hcov : TensorField n 2 ℝ)
    (p : Spacetime n) (α : Fin (n + 1)) :
    ingoingRaisedTwoTensor Hcov p α =
      -(1 / 2 : ℝ) * minkowskiSign n α * Hcov p ![outgoingNull n p, basisVec n α] := by
  rw [ingoingRaisedTwoTensor_apply]
  have hsum : ∑ μ : Fin (n + 1),
      coord n μ (outgoingNull n p) * minkowskiSign n μ * raisedTwoTensor Hcov p μ α =
      minkowskiSign n α * Hcov p ![outgoingNull n p, basisVec n α] := by
    calc
      ∑ μ : Fin (n + 1),
          coord n μ (outgoingNull n p) * minkowskiSign n μ * raisedTwoTensor Hcov p μ α
        = minkowskiSign n α * ∑ μ : Fin (n + 1),
            coord n μ (outgoingNull n p) * Hcov p ![basisVec n μ, basisVec n α] := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [raisedTwoTensor_apply]
          linear_combination
            minkowskiSign n α * coord n μ (outgoingNull n p) *
              Hcov p ![basisVec n μ, basisVec n α] * minkowskiSign_sq μ
      _ = minkowskiSign n α * evalSlot (Hcov p) ![0, basisVec n α] 0
            (∑ μ : Fin (n + 1), coord n μ (outgoingNull n p) • basisVec n μ) := by
          rw [map_sum]; simp [evalSlot, update_pair_zero]
      _ = minkowskiSign n α * Hcov p ![outgoingNull n p, basisVec n α] := by
          rw [spacetime_eq_sum_coord_basisVec]; simp [evalSlot, update_pair_zero]
  rw [hsum]; ring

/-! ### 2. Null-Frame Trace Identities and Bilinear Contraction Bounds -/

private lemma sum_minkowskiSign_bilin_eq_nullFrame {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0)
    {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n p.2 e)
    (α_lin β_lin : Spacetime n →ₗ[ℝ] ℝ) :
    ∑ ν : Fin (n + 1), minkowskiSign n ν * α_lin (basisVec n ν) * β_lin (basisVec n ν) =
      -(1 / 2 : ℝ) * α_lin (outgoingNull n p) * β_lin (ingoingNull n p) -
      (1 / 2 : ℝ) * α_lin (ingoingNull n p) * β_lin (outgoingNull n p) +
      ∑ A : Fin (n - 1), α_lin (sphereTangentVec n e A) * β_lin (sphereTangentVec n e A) := by
  let w : Spacetime n :=
    ∑ ν : Fin (n + 1), (minkowskiSign n ν * α_lin (basisVec n ν)) • basisVec n ν
  have hw_pair (v : Spacetime n) : minkowskiBilinCLM n v w = α_lin v := by
    simp only [w, map_sum, map_smul, smul_eq_mul]
    calc
      ∑ ν : Fin (n + 1),
          minkowskiSign n ν * α_lin (basisVec n ν) * minkowskiBilinCLM n v (basisVec n ν)
        = ∑ ν : Fin (n + 1), coord n ν v * α_lin (basisVec n ν) := by
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [minkowskiBilinCLM_comm, minkowskiBilinCLM_eq_sum]
          simp only [coord_basisVec, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          linear_combination coord n ν v * α_lin (basisVec n ν) * minkowskiSign_sq ν
      _ = α_lin (∑ ν : Fin (n + 1), coord n ν v • basisVec n ν) := by rw [map_sum]; simp
      _ = α_lin v := by rw [spacetime_eq_sum_coord_basisVec]
  calc
    ∑ ν : Fin (n + 1), minkowskiSign n ν * α_lin (basisVec n ν) * β_lin (basisVec n ν)
      = β_lin w := by simp [w, map_sum, map_smul]
    _ = _ := by
        conv_lhs => rw [spacetime_eq_nullFrame_decomp hp he w]
        simp only [map_add, map_smul, map_sum, hw_pair, smul_eq_mul]; ring

private lemma sum_minkowskiSign_diag_eq_nullFrame {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0)
    {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n p.2 e)
    (B : Spacetime n →ₗ[ℝ] Spacetime n →ₗ[ℝ] ℝ) :
    ∑ μ : Fin (n + 1), minkowskiSign n μ * B (basisVec n μ) (basisVec n μ) =
      -(1 / 2 : ℝ) * B (outgoingNull n p) (ingoingNull n p) -
      (1 / 2 : ℝ) * B (ingoingNull n p) (outgoingNull n p) +
      ∑ A : Fin (n - 1), B (sphereTangentVec n e A) (sphereTangentVec n e A) := by
  have hexp (μ : Fin (n + 1)) : B (basisVec n μ) (basisVec n μ) =
      ∑ ν : Fin (n + 1), coord n ν (basisVec n μ) * B (basisVec n ν) (basisVec n μ) := by
    conv_lhs => arg 1; rw [← spacetime_eq_sum_coord_basisVec (basisVec n μ)]
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun ν _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  simp_rw [hexp, Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner (ν : Fin (n + 1)) :
      ∑ μ : Fin (n + 1), minkowskiSign n μ *
          (coord n ν (basisVec n μ) * B (basisVec n ν) (basisVec n μ)) =
        -(1 / 2 : ℝ) * (coord n ν (outgoingNull n p) * B (basisVec n ν) (ingoingNull n p)) -
        (1 / 2 : ℝ) * (coord n ν (ingoingNull n p) * B (basisVec n ν) (outgoingNull n p)) +
        ∑ A : Fin (n - 1),
          coord n ν (sphereTangentVec n e A) * B (basisVec n ν) (sphereTangentVec n e A) := by
    have h := sum_minkowskiSign_bilin_eq_nullFrame hp he
      (coord n ν).toLinearMap (B (basisVec n ν))
    simp only [ContinuousLinearMap.coe_coe] at h
    calc
      ∑ μ : Fin (n + 1), minkowskiSign n μ *
          (coord n ν (basisVec n μ) * B (basisVec n ν) (basisVec n μ))
        = ∑ μ : Fin (n + 1), minkowskiSign n μ * coord n ν (basisVec n μ) *
            B (basisVec n ν) (basisVec n μ) := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [h]; ring
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hreass (x y : Spacetime n) :
      ∑ ν : Fin (n + 1), coord n ν x * B (basisVec n ν) y = B x y := by
    calc
      ∑ ν : Fin (n + 1), coord n ν x * B (basisVec n ν) y
        = B.flip y (∑ ν : Fin (n + 1), coord n ν x • basisVec n ν) := by
          rw [map_sum]; simp [LinearMap.flip_apply]
      _ = B x y := by rw [spacetime_eq_sum_coord_basisVec, LinearMap.flip_apply]
  rw [hreass, hreass, Finset.sum_comm]; simp_rw [hreass]

private lemma sphereTangentVec_eq_sum_angVec {n : ℕ} {p : Spacetime n}
    {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n p.2 e)
    (A : Fin (n - 1)) : sphereTangentVec n e A = ∑ i : Fin n, (e A i) • angVec n i p := by
  simp_rw [angVec_apply, smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul]
  have horth : ∑ i : Fin n, e A i * (p.2 i / ‖p.2‖) = 0 := by
    have h0 : ∑ i : Fin n, e A i * p.2 i = 0 := by
      have hin := he.orth_radial A; rw [PiLp.inner_apply] at hin; simpa [mul_comm] using hin
    simp_rw [← mul_div_assoc, ← Finset.sum_div, h0, zero_div]
  rw [horth, zero_smul, sub_zero]
  refine Prod.ext (by simp [Prod.fst_sum]) ?_
  ext j
  simp [sphereTangentVec_apply, basisVec_succ, Prod.snd_sum, WithLp.ofLp_sum, Finset.sum_apply,
    Pi.single_apply]

private lemma euclNorm_outgoingNull_le {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    Real.sqrt ((outgoingNull n p).1 ^ 2 + ‖(outgoingNull n p).2‖ ^ 2) ≤ 2 := by
  have hunit : ‖‖p.2‖⁻¹ • p.2‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
  refine euclNorm_le_two_of_l1 ?_
  simp only [outgoingNull_apply, radialDir_apply, basisVec_zero, Prod.fst_add, Prod.snd_add,
    add_zero, zero_add, hunit]; norm_num

private lemma euclNorm_ingoingNull_le {n : ℕ} {p : Spacetime n} (hp : p.2 ≠ 0) :
    Real.sqrt ((ingoingNull n p).1 ^ 2 + ‖(ingoingNull n p).2‖ ^ 2) ≤ 2 := by
  have hunit : ‖‖p.2‖⁻¹ • p.2‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
  refine euclNorm_le_two_of_l1 ?_
  simp only [ingoingNull_apply, radialDir_apply, basisVec_zero, Prod.fst_sub, Prod.snd_sub,
    sub_zero, zero_sub, norm_neg, hunit]; norm_num

private lemma euclNorm_sphereTangentVec_le {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n x e)
    (A : Fin (n - 1)) :
    Real.sqrt ((sphereTangentVec n e A).1 ^ 2 + ‖(sphereTangentVec n e A).2‖ ^ 2) ≤ 2 :=
  euclNorm_le_two_of_l1 (by simp [sphereTangentVec_apply, he.orthonormal.1 A])

private lemma tensor_eval_le_two_pow {n k : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (M : TensorField n k F) (p : Spacetime n) {v : Fin k → Spacetime n}
    (hv : ∀ i, Real.sqrt ((v i).1 ^ 2 + ‖(v i).2‖ ^ 2) ≤ 2) :
    ‖M p v‖ ≤ (2 : ℝ) ^ k * tensorNorm M p := by
  refine (norm_eval_le_tensorNorm M p v).trans
    (mul_le_mul_of_nonneg_right ?_ (tensorNorm_nonneg M p))
  simpa using prod_le_pow_card Finset.univ zero_le_two
    (fun i _ ↦ Real.sqrt_nonneg _) (fun i _ ↦ hv i)

private lemma twoTensor_eval_le {n : ℕ} (K : TensorField n 2 ℝ) (p : Spacetime n)
    {v w : Spacetime n} (hv : Real.sqrt (v.1 ^ 2 + ‖v.2‖ ^ 2) ≤ 2)
    (hw : Real.sqrt (w.1 ^ 2 + ‖w.2‖ ^ 2) ≤ 2) : |K p ![v, w]| ≤ 4 * tensorNorm K p := by
  simpa [Real.norm_eq_abs] using
    (tensor_eval_le_two_pow K p (v := ![v, w]) (Fin.forall_fin_two.mpr ⟨hv, hw⟩)).trans_eq
      (by ring)

private lemma threeTensor_eval_le {n : ℕ} (M : TensorField n 3 ℝ) (p : Spacetime n)
    {x v w : Spacetime n} (hx : Real.sqrt (x.1 ^ 2 + ‖x.2‖ ^ 2) ≤ 2)
    (hv : Real.sqrt (v.1 ^ 2 + ‖v.2‖ ^ 2) ≤ 2) (hw : Real.sqrt (w.1 ^ 2 + ‖w.2‖ ^ 2) ≤ 2) :
    |M p ![x, v, w]| ≤ 8 * tensorNorm M p := by
  have hall : ∀ i : Fin 3, Real.sqrt ((![x, v, w] i).1 ^ 2 + ‖(![x, v, w] i).2‖ ^ 2) ≤ 2 :=
    fun i ↦ by fin_cases i <;> assumption
  simpa [Real.norm_eq_abs] using (tensor_eval_le_two_pow M p hall).trans_eq (by ring)

private lemma tensorNorm_sphereTangentVec_le_tangGradNorm {n k : ℕ} {p : Spacetime n}
    (hp : p.2 ≠ 0) {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)}
    (he : IsSphereTangentFrame n p.2 e) (T : TensorField n k ℝ) (A : Fin (n - 1)) :
    tensorNorm (covDerivDir (sphereTangentVec n e A) T) p ≤ tangGradNorm T p := by
  have heq : tensorNorm (covDerivDir (sphereTangentVec n e A) T) p =
      tensorNorm (fun q ↦ covDerivDir (tangFrameVec n q e (TangFrameIdx.sph A)) T q) p := by
    simp only [tensorNorm_def, tensorNormSq_def, covDerivDir_apply, tangFrameVec_sph]
  rw [heq, tensorNorm_def, tangGradNorm_def,
    ← sum_tangFrameIdx_tensorNormSq_eq_tangGradNormSq hp he]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun V ↦ tensorNormSq (fun q ↦ covDerivDir (tangFrameVec n q e V) T q) p)
    (fun _ _ ↦ tensorNormSq_nonneg _ p) (Finset.mem_univ (TangFrameIdx.sph A)))

section BilinearHelpers

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F]

private def uLinMap [NormedSpace ℝ F] (u : Fin (n + 1) → F) : Spacetime n →ₗ[ℝ] F :=
  ∑ γ : Fin (n + 1), (coord n γ).toLinearMap.smulRight (u γ)

private lemma uLinMap_basisVec [NormedSpace ℝ F] (u : Fin (n + 1) → F) (α : Fin (n + 1)) :
    uLinMap u (basisVec n α) = u α := by simp [uLinMap, coord_basisVec]

private lemma uLinMap_radialDir [NormedSpace ℝ F] (p : Spacetime n) (u : Fin (n + 1) → F) :
    uLinMap u (radialDir n p) = gradRadialComp p u := by
  rw [radialDir_eq_sum_basisVec_succ p, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, uLinMap_basisVec]

private lemma norm_u_le_gradFullNorm (u : Fin (n + 1) → F) (α : Fin (n + 1)) :
    ‖u α‖ ≤ gradFullNorm u := by
  simpa [gradFullNorm_apply, abs_of_nonneg (norm_nonneg (u α))] using
    abs_le_sqrt_sum_sq (fun μ ↦ ‖u μ‖) α

private lemma norm_gradRadialComp_le [InnerProductSpace ℝ F] {p : Spacetime n} (hp : p.2 ≠ 0)
    (u : Fin (n + 1) → F) : ‖gradRadialComp p u‖ ≤ gradFullNorm u := by
  have hsp := sum_ang_norm_sq_add_radial_sq hp u
  change (∑ i : Fin n, ‖gradAngComp p u i‖ ^ 2) + ‖gradRadialComp p u‖ ^ 2 =
    ∑ i : Fin n, ‖u (Fin.succ i)‖ ^ 2 at hsp
  have hang0 : 0 ≤ ∑ i : Fin n, ‖gradAngComp p u i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖gradRadialComp p u‖ ^ 2 ≤ gradFullNorm u ^ 2 := by
    rw [gradFullNorm_sq_eq, Fin.sum_univ_succ]; nlinarith [sq_nonneg ‖u 0‖]
  nlinarith [norm_nonneg (gradRadialComp p u), gradFullNorm_nonneg u]

private lemma norm_uLinMap_outgoingNull_le [NormedSpace ℝ F] (p : Spacetime n)
    (u : Fin (n + 1) → F) : ‖uLinMap u (outgoingNull n p)‖ ≤ gradTangNorm p u := by
  rw [outgoingNull_apply, map_add, uLinMap_basisVec, uLinMap_radialDir]
  refine (Real.sqrt_sq (norm_nonneg _)).symm.trans_le ?_
  rw [gradTangNorm_apply]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma norm_uLinMap_ingoingNull_le [InnerProductSpace ℝ F] {p : Spacetime n}
    (hp : p.2 ≠ 0) (u : Fin (n + 1) → F) :
    ‖uLinMap u (ingoingNull n p)‖ ≤ 2 * gradFullNorm u := by
  rw [ingoingNull_apply, map_sub, uLinMap_basisVec, uLinMap_radialDir]
  linarith [norm_sub_le (u 0) (gradRadialComp p u), norm_u_le_gradFullNorm u 0,
    norm_gradRadialComp_le hp u]

private lemma norm_gradAngComp_le [NormedSpace ℝ F] (p : Spacetime n) (u : Fin (n + 1) → F)
    (i : Fin n) : ‖gradAngComp p u i‖ ≤ gradTangNorm p u := by
  refine (Real.sqrt_sq (norm_nonneg _)).symm.trans_le ?_
  rw [gradTangNorm_apply]; refine Real.sqrt_le_sqrt ?_
  have h1 : ‖gradAngComp p u i‖ ^ 2 ≤ ∑ j : Fin n, ‖gradAngComp p u j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ ‖gradAngComp p u j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  linarith [sq_nonneg ‖u 0 + gradRadialComp p u‖]

private lemma norm_uLinMap_sphereTangentVec_le [NormedSpace ℝ F] {p : Spacetime n}
    {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)} (he : IsSphereTangentFrame n p.2 e)
    (u : Fin (n + 1) → F) (A : Fin (n - 1)) :
    ‖uLinMap u (sphereTangentVec n e A)‖ ≤ (n : ℝ) * gradTangNorm p u := by
  rw [sphereTangentVec_eq_sum_angVec he A, map_sum]
  have hang (i : Fin n) : uLinMap u (angVec n i p) = gradAngComp p u i := by
    rw [angVec_apply, map_sub, map_smul, uLinMap_basisVec, uLinMap_radialDir, gradAngComp_apply]
  refine (norm_sum_le _ _).trans (sum_fin_le (B := gradTangNorm p u) fun i ↦ ?_)
  rw [map_smul, hang i, norm_smul, Real.norm_eq_abs]
  have heA : |e A i| ≤ 1 := by simpa [he.orthonormal.1 A] using abs_coord_le_norm (e A) i
  simpa using mul_le_mul heA (norm_gradAngComp_le p u i) (norm_nonneg _) zero_le_one

private lemma abs_twoTensor_inner_le [InnerProductSpace ℝ F] (K : TensorField n 2 ℝ)
    (p : Spacetime n) {v w : Spacetime n} (hv : Real.sqrt (v.1 ^ 2 + ‖v.2‖ ^ 2) ≤ 2)
    (hw : Real.sqrt (w.1 ^ 2 + ‖w.2‖ ^ 2) ≤ 2) {x y : F} {Bx By : ℝ}
    (hBx0 : 0 ≤ Bx) (hx : ‖x‖ ≤ Bx) (hy : ‖y‖ ≤ By) :
    |K p ![v, w] * ⟪x, y⟫_ℝ| ≤ 4 * Bx * By * tensorNorm K p := by
  rw [abs_mul]
  have hin : |⟪x, y⟫_ℝ| ≤ Bx * By :=
    (abs_real_inner_le_norm x y).trans (mul_le_mul hx hy (norm_nonneg y) hBx0)
  exact (mul_le_mul (twoTensor_eval_le K p hv hw) hin (abs_nonneg _)
    (mul_nonneg (by norm_num) (tensorNorm_nonneg K p))).trans_eq (by ring)

private def innerRightLin [InnerProductSpace ℝ F] (u : Fin (n + 1) → F) (y : F) :
    Spacetime n →ₗ[ℝ] ℝ where
  toFun v := ⟪uLinMap u v, y⟫_ℝ
  map_add' v₁ v₂ := by rw [map_add, inner_add_left]
  map_smul' c v := by simp [real_inner_smul_left]

private def uInnerTensorVal [InnerProductSpace ℝ F] (u : Fin (n + 1) → F) : TensorVal n 2 ℝ :=
  (((continuousMultilinearCurryFin1 ℝ (Spacetime n) ℝ).symm.toContinuousLinearEquiv :
    (Spacetime n →L[ℝ] ℝ) →L[ℝ] TensorVal n 1 ℝ).comp
      (∑ α : Fin (n + 1), (coord n α).smulRight
        (∑ β : Fin (n + 1), ⟪u α, u β⟫_ℝ • coord n β))).uncurryLeft

private lemma uInnerTensorVal_apply [InnerProductSpace ℝ F] (u : Fin (n + 1) → F)
    (v w : Spacetime n) : uInnerTensorVal u ![v, w] = ⟪uLinMap u v, uLinMap u w⟫_ℝ := by
  have hv : uLinMap u v = ∑ α : Fin (n + 1), coord n α v • u α := by simp [uLinMap]
  have hw : uLinMap u w = ∑ β : Fin (n + 1), coord n β w • u β := by simp [uLinMap]
  rw [hv, hw, sum_inner]
  change (∑ α : Fin (n + 1), (coord n α).smulRight
    (∑ β : Fin (n + 1), ⟪u α, u β⟫_ℝ • coord n β)) v w = _
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    Finset.mul_sum, real_inner_smul_left, inner_sum, real_inner_smul_right]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma single_nullFrame_inner_u0_le [InnerProductSpace ℝ F] {p : Spacetime n}
    (hp : p.2 ≠ 0) {e : Fin (n - 1) → EuclideanSpace ℝ (Fin n)}
    (he : IsSphereTangentFrame n p.2 e) (φ : Spacetime n →ₗ[ℝ] ℝ) {N : ℝ} (hN0 : 0 ≤ N)
    (hφ : ∀ w : Spacetime n, Real.sqrt (w.1 ^ 2 + ‖w.2‖ ^ 2) ≤ 2 → |φ w| ≤ N)
    (u : Fin (n + 1) → F) :
    |-(1 / 2 : ℝ) * ∑ α : Fin (n + 1),
        minkowskiSign n α * φ (basisVec n α) * ⟪u α, u 0⟫_ℝ| ≤
      |φ (outgoingNull n p)| * gradFullNorm u ^ 2 +
        (1 + (n : ℝ) ^ 2) * (N * gradTangNorm p u * gradFullNorm u) := by
  have h0 := sum_minkowskiSign_bilin_eq_nullFrame hp he φ (innerRightLin u (u 0))
  simp only [innerRightLin, LinearMap.coe_mk, AddHom.coe_mk, uLinMap_basisVec] at h0
  have hident : -(1 / 2 : ℝ) * ∑ α : Fin (n + 1),
      minkowskiSign n α * φ (basisVec n α) * ⟪u α, u 0⟫_ℝ =
      (1 / 4 : ℝ) * φ (outgoingNull n p) * ⟪uLinMap u (ingoingNull n p), u 0⟫_ℝ +
      (1 / 4 : ℝ) * φ (ingoingNull n p) * ⟪uLinMap u (outgoingNull n p), u 0⟫_ℝ -
      (1 / 2 : ℝ) * ∑ A : Fin (n - 1),
        φ (sphereTangentVec n e A) * ⟪uLinMap u (sphereTangentVec n e A), u 0⟫_ℝ := by
    rw [h0]; ring
  rw [hident]
  have hf0 := gradFullNorm_nonneg u
  have ht0 := gradTangNorm_nonneg p u
  have hu0 := norm_u_le_gradFullNorm u 0
  have hs1 : |(1 / 4 : ℝ) * φ (outgoingNull n p) * ⟪uLinMap u (ingoingNull n p), u 0⟫_ℝ| ≤
      |φ (outgoingNull n p)| * gradFullNorm u ^ 2 := by
    rw [abs_mul, abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
    have hin : |⟪uLinMap u (ingoingNull n p), u 0⟫_ℝ| ≤ 2 * gradFullNorm u ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have hm := mul_le_mul (norm_uLinMap_ingoingNull_le hp u) hu0 (norm_nonneg _)
        (mul_nonneg zero_le_two hf0)
      linarith
    have hm := mul_le_mul_of_nonneg_left hin (abs_nonneg (φ (outgoingNull n p)))
    linarith [mul_nonneg (abs_nonneg (φ (outgoingNull n p))) (sq_nonneg (gradFullNorm u))]
  have hs2 : |(1 / 4 : ℝ) * φ (ingoingNull n p) * ⟪uLinMap u (outgoingNull n p), u 0⟫_ℝ| ≤
      N * gradTangNorm p u * gradFullNorm u := by
    rw [abs_mul, abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
    have hin : |⟪uLinMap u (outgoingNull n p), u 0⟫_ℝ| ≤ gradTangNorm p u * gradFullNorm u :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (norm_uLinMap_outgoingNull_le p u) hu0 (norm_nonneg _) ht0)
    have hm := mul_le_mul (hφ _ (euclNorm_ingoingNull_le hp)) hin (abs_nonneg _) hN0
    linarith [mul_nonneg (mul_nonneg hN0 ht0) hf0]
  have hs3 : |(1 / 2 : ℝ) * ∑ A : Fin (n - 1),
      φ (sphereTangentVec n e A) * ⟪uLinMap u (sphereTangentVec n e A), u 0⟫_ℝ| ≤
      (n : ℝ) ^ 2 * (N * gradTangNorm p u * gradFullNorm u) := by
    rw [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have hsum : |∑ A : Fin (n - 1),
        φ (sphereTangentVec n e A) * ⟪uLinMap u (sphereTangentVec n e A), u 0⟫_ℝ| ≤
        (n : ℝ) ^ 2 * (N * gradTangNorm p u * gradFullNorm u) :=
      abs_sum_sub_one_le (B := (n : ℝ) * (N * gradTangNorm p u * gradFullNorm u))
        (C := (n : ℝ) ^ 2 * (N * gradTangNorm p u * gradFullNorm u))
        (by positivity) (fun A ↦ by
          rw [abs_mul]
          have hin : |⟪uLinMap u (sphereTangentVec n e A), u 0⟫_ℝ| ≤
              ((n : ℝ) * gradTangNorm p u) * gradFullNorm u :=
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul (norm_uLinMap_sphereTangentVec_le he u A) hu0 (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg n) ht0))
          exact (mul_le_mul (hφ _ (euclNorm_sphereTangentVec_le he A)) hin
            (abs_nonneg _) hN0).trans_eq (by ring)) (by linarith [sq (n : ℝ)])
    linarith [show 0 ≤ (n : ℝ) ^ 2 * (N * gradTangNorm p u * gradFullNorm u) by positivity]
  have htri (a₁ a₂ a₃ : ℝ) : |a₁ + a₂ - a₃| ≤ |a₁| + |a₂| + |a₃| := by
    linarith [abs_sub (a₁ + a₂) a₃, abs_add_le a₁ a₂]
  exact ((htri _ _ _).trans (add_le_add (add_le_add hs1 hs2) hs3)).trans_eq (by ring)

private lemma twoTensor_double_inner_le [InnerProductSpace ℝ F] {p : Spacetime n} (hp : p.2 ≠ 0)
    (K : TensorField n 2 ℝ) (u : Fin (n + 1) → F) :
    |∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
        minkowskiSign n α * minkowskiSign n β * K p ![basisVec n α, basisVec n β] *
          @inner ℝ F _ (u α) (u β)| ≤
      (3 + 4 * (n : ℝ) ^ 2 + 2 * (n + 1 : ℝ) + 4 * (n : ℝ) ^ 2 * (n + 1 : ℝ)) *
        (|K p ![outgoingNull n p, outgoingNull n p]| * gradFullNorm u ^ 2 +
          tensorNorm K p * gradTangNorm p u * gradFullNorm u) := by
  obtain ⟨e, he⟩ := exists_isSphereTangentFrame hp
  have hident := sum_minkowski_contraction_eq_nullFrame hp he (K p) (uInnerTensorVal u)
  simp only [uInnerTensorVal_apply, uLinMap_basisVec, smul_eq_mul, Finset.mul_sum] at hident
  rw [hident]
  let E : ℝ := tensorNorm K p * gradTangNorm p u * gradFullNorm u
  let W : ℝ := |K p ![outgoingNull n p, outgoingNull n p]| * gradFullNorm u ^ 2 + E
  have hf0 := gradFullNorm_nonneg u
  have ht0 := gradTangNorm_nonneg p u
  have hE0 : 0 ≤ E := mul_nonneg (mul_nonneg (tensorNorm_nonneg K p) ht0) hf0
  have hLL0 : 0 ≤ |K p ![outgoingNull n p, outgoingNull n p]| * gradFullNorm u ^ 2 := by
    positivity
  have hLL_W : |K p ![outgoingNull n p, outgoingNull n p]| * gradFullNorm u ^ 2 ≤ W :=
    le_add_of_nonneg_right hE0
  have hE_W : E ≤ W := le_add_of_nonneg_left hLL0
  have hLb_u := norm_uLinMap_ingoingNull_le hp u
  have hL_u := norm_uLinMap_outgoingNull_le p u
  have hL_ev := euclNorm_outgoingNull_le hp
  have hLb_ev := euclNorm_ingoingNull_le hp
  have hsign (β : Fin (n + 1)) : |minkowskiSign n β| = 1 :=
    Fin.cases (by norm_num) (fun _ ↦ by norm_num) β
  have ht1 : |(1 / 4 : ℝ) * (K p ![outgoingNull n p, outgoingNull n p] *
      ⟪uLinMap u (ingoingNull n p), uLinMap u (ingoingNull n p)⟫_ℝ)| ≤ W := by
    rw [abs_mul, abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
    have hin : |⟪uLinMap u (ingoingNull n p), uLinMap u (ingoingNull n p)⟫_ℝ| ≤
        4 * gradFullNorm u ^ 2 :=
      (abs_real_inner_le_norm _ _).trans
        (by nlinarith [norm_nonneg (uLinMap u (ingoingNull n p))])
    have hm := mul_le_mul_of_nonneg_left hin
      (abs_nonneg (K p ![outgoingNull n p, outgoingNull n p]))
    linarith
  have ht2 : |(1 / 4 : ℝ) * (K p ![outgoingNull n p, ingoingNull n p] *
      ⟪uLinMap u (ingoingNull n p), uLinMap u (outgoingNull n p)⟫_ℝ)| ≤ 2 * W := by
    rw [abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
    have h := abs_twoTensor_inner_le K p hL_ev hLb_ev (mul_nonneg zero_le_two hf0) hLb_u hL_u
    dsimp [E] at hE_W; linarith
  have ht3 : |∑ A : Fin (n - 1), (1 / 2 : ℝ) *
      (K p ![outgoingNull n p, sphereTangentVec n e A] *
        ⟪uLinMap u (ingoingNull n p), uLinMap u (sphereTangentVec n e A)⟫_ℝ)| ≤
      4 * (n : ℝ) ^ 2 * W := by
    have hb : (n : ℝ) * (4 * (n : ℝ) * E) ≤ 4 * (n : ℝ) ^ 2 * W :=
      calc (n : ℝ) * (4 * (n : ℝ) * E) = 4 * (n : ℝ) ^ 2 * E := by ring
        _ ≤ 4 * (n : ℝ) ^ 2 * W := mul_le_mul_of_nonneg_left hE_W (by positivity)
    exact abs_sum_sub_one_le (B := 4 * (n : ℝ) * E) (C := 4 * (n : ℝ) ^ 2 * W) (by positivity)
      (fun A ↦ by
        rw [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        have h := abs_twoTensor_inner_le K p hL_ev (euclNorm_sphereTangentVec_le he A)
          (mul_nonneg zero_le_two hf0) hLb_u (norm_uLinMap_sphereTangentVec_le he u A)
        exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
          (by dsimp [E]; ring))
      hb
  have ht4 : |∑ β : Fin (n + 1), (1 / 2 : ℝ) *
      (minkowskiSign n β * K p ![ingoingNull n p, basisVec n β] *
        ⟪uLinMap u (outgoingNull n p), u β⟫_ℝ)| ≤ 2 * (n + 1 : ℝ) * W := by
    have hb : ((n + 1 : ℕ) : ℝ) * (2 * E) ≤ 2 * (n + 1 : ℝ) * W := by
      push_cast
      calc (n + 1 : ℝ) * (2 * E) = 2 * (n + 1 : ℝ) * E := by ring
        _ ≤ 2 * (n + 1 : ℝ) * W := mul_le_mul_of_nonneg_left hE_W (by positivity)
    exact abs_sum_fin_le (B := 2 * E) (C := 2 * (n + 1 : ℝ) * W)
      (fun β ↦ by
        rw [abs_mul, mul_assoc, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num, hsign β,
          one_mul]
        have h := abs_twoTensor_inner_le K p hLb_ev (euclNorm_basisVec_le β) ht0 hL_u
          (norm_u_le_gradFullNorm u β)
        exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
          (by dsimp [E]; ring))
      hb
  have ht5 : |∑ A : Fin (n - 1), ∑ β : Fin (n + 1),
      minkowskiSign n β * K p ![sphereTangentVec n e A, basisVec n β] *
        ⟪uLinMap u (sphereTangentVec n e A), u β⟫_ℝ| ≤
      4 * (n : ℝ) ^ 2 * (n + 1 : ℝ) * W := by
    have hb : (n : ℝ) * ((n + 1 : ℝ) * (4 * (n : ℝ) * E)) ≤
        4 * (n : ℝ) ^ 2 * (n + 1 : ℝ) * W :=
      calc (n : ℝ) * ((n + 1 : ℝ) * (4 * (n : ℝ) * E))
            = 4 * (n : ℝ) ^ 2 * (n + 1 : ℝ) * E := by ring
        _ ≤ 4 * (n : ℝ) ^ 2 * (n + 1 : ℝ) * W := mul_le_mul_of_nonneg_left hE_W (by positivity)
    exact abs_sum_sub_one_le (B := (n + 1 : ℝ) * (4 * (n : ℝ) * E))
      (C := 4 * (n : ℝ) ^ 2 * (n + 1 : ℝ) * W) (by positivity)
      (fun A ↦ abs_sum_fin_le (B := 4 * (n : ℝ) * E)
        (fun β ↦ by
          rw [mul_assoc, abs_mul, hsign β, one_mul]
          exact (abs_twoTensor_inner_le K p (euclNorm_sphereTangentVec_le he A)
            (euclNorm_basisVec_le β) (mul_nonneg (Nat.cast_nonneg n) ht0)
            (norm_uLinMap_sphereTangentVec_le he u A) (norm_u_le_gradFullNorm u β)).trans_eq
            (by dsimp [E]; ring))
        (by push_cast; rfl))
      hb
  have htri (a₁ a₂ a₃ a₄ a₅ : ℝ) :
      |a₁ + a₂ - a₃ - a₄ + a₅| ≤ |a₁| + |a₂| + |a₃| + |a₄| + |a₅| := by
    linarith [abs_add_le (a₁ + a₂ - a₃ - a₄) a₅, abs_sub (a₁ + a₂ - a₃) a₄,
      abs_sub (a₁ + a₂) a₃, abs_add_le a₁ a₂]
  exact ((htri _ _ _ _ _).trans
    (add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) ht5)).trans_eq (by ring)

end BilinearHelpers

/-- Lindblad--Rodnianski undifferentiated null-frame bilinear contraction estimates: away from the
spatial axis `p.2 ≠ 0`, both `∑_{α,β} H^{α β} ⟪u_α, u_β⟫` and `∑_α H^{L̄ α} ⟪u_α, u_0⟫` are
bounded up to a constant depending only on `n` by
`|H(L, L)| |u|² + |H|_p |∂̄ u|_p |u|`. -/
theorem nullFrame_bilinear_le (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        {p : Spacetime n}, p.2 ≠ 0 →
        ∀ (Hcov : TensorField n 2 ℝ) (u : Fin (n + 1) → F),
          |∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
              raisedTwoTensor Hcov p α β * @inner ℝ F _ (u α) (u β)| ≤
            C * (|Hcov p ![outgoingNull n p, outgoingNull n p]| * gradFullNorm u ^ 2 +
              tensorNorm Hcov p * gradTangNorm p u * gradFullNorm u) ∧
          |∑ α : Fin (n + 1),
              ingoingRaisedTwoTensor Hcov p α * @inner ℝ F _ (u α) (u 0)| ≤
            C * (|Hcov p ![outgoingNull n p, outgoingNull n p]| * gradFullNorm u ^ 2 +
              tensorNorm Hcov p * gradTangNorm p u * gradFullNorm u) := by
  let C₁ : ℝ := 3 + 4 * (n : ℝ) ^ 2 + 2 * (n + 1 : ℝ) + 4 * (n : ℝ) ^ 2 * (n + 1 : ℝ)
  let C₂ : ℝ := 4 * (1 + (n : ℝ) ^ 2)
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro F _ _ p hp Hcov u
  let LL : ℝ := |Hcov p ![outgoingNull n p, outgoingNull n p]| * gradFullNorm u ^ 2
  let E : ℝ := tensorNorm Hcov p * gradTangNorm p u * gradFullNorm u
  let W : ℝ := LL + E
  have hLL0 : 0 ≤ LL := by positivity
  have hE0 : 0 ≤ E :=
    mul_nonneg (mul_nonneg (tensorNorm_nonneg Hcov p) (gradTangNorm_nonneg p u))
      (gradFullNorm_nonneg u)
  have hW0 : 0 ≤ W := add_nonneg hLL0 hE0
  refine ⟨?_, ?_⟩
  · simp only [raisedTwoTensor_apply]
    exact (twoTensor_double_inner_le hp Hcov u).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hW0)
  · obtain ⟨e, he⟩ := exists_isSphereTangentFrame hp
    simp_rw [ingoingRaisedTwoTensor_eq_outgoingNull]
    have hrew : ∑ α : Fin (n + 1),
        (-(1 / 2 : ℝ) * minkowskiSign n α * Hcov p ![outgoingNull n p, basisVec n α]) *
          ⟪u α, u 0⟫_ℝ =
        -(1 / 2 : ℝ) * ∑ α : Fin (n + 1),
          minkowskiSign n α * Hcov p ![outgoingNull n p, basisVec n α] * ⟪u α, u 0⟫_ℝ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew]
    have hsingle := single_nullFrame_inner_u0_le hp he
      (evalSlot (Hcov p) ![outgoingNull n p, 0] 1)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (tensorNorm_nonneg Hcov p))
      (fun w hw ↦ by
        simpa [evalSlot, update_pair_one] using
          twoTensor_eval_le Hcov p (euclNorm_outgoingNull_le hp) hw) u
    simp only [evalSlot, update_pair_one, LinearMap.coe_mk, AddHom.coe_mk] at hsingle
    have hbnd : LL + (1 + (n : ℝ) ^ 2) * (4 * tensorNorm Hcov p * gradTangNorm p u *
        gradFullNorm u) ≤ (1 + C₂) * W := by
      have h1 : LL ≤ W := le_add_of_nonneg_right hE0
      have h2 : (1 + (n : ℝ) ^ 2) * (4 * tensorNorm Hcov p * gradTangNorm p u *
          gradFullNorm u) ≤ C₂ * W :=
        (by ring : _ = C₂ * E).trans_le
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hLL0) (by positivity))
      exact (add_le_add h1 h2).trans_eq (by ring)
    have hC1_ge : 1 ≤ C₁ := by
      dsimp [C₁]
      linarith [show (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2 + 2 * (n + 1 : ℝ) + 4 * (n : ℝ) ^ 2 * (n + 1 : ℝ)
        by positivity]
    exact (hsingle.trans hbnd).trans (mul_le_mul_of_nonneg_right (by linarith) hW0)

private def slot0Bilin {n : ℕ} (Hcov : TensorField n 2 ℝ) (p : Spacetime n)
    (z : Spacetime n) : Spacetime n →ₗ[ℝ] Spacetime n →ₗ[ℝ] ℝ where
  toFun X := evalSlot (fderiv ℝ Hcov p X) ![0, z] 0
  map_add' X₁ X₂ :=
    LinearMap.ext fun Y ↦ by simp [evalSlot, update_pair_zero, map_add, add_apply]
  map_smul' c X :=
    LinearMap.ext fun Y ↦ by simp [evalSlot, update_pair_zero, map_smul, smul_apply]

/-- Lindblad--Rodnianski differentiated null-frame bilinear estimate: away from `p.2 ≠ 0`, the
sum of `|∑_{μ,α} η_μ η_α (∇_{e_μ} H)(e_μ, e_α) ⟪u_α, u_0⟫|` and
`|∑_{α,β} η_α η_β (∇_{e_0} H)(e_α, e_β) ⟪u_α, u_β⟫|` is bounded up to a constant depending only
on `n` by `(√(∑_μ |(∇_{e_μ} H)(L, L)|²) + |∂̄ H|_p) |u|² + |∇ H|_p |∂̄ u|_p |u|`. -/
theorem nullFrame_covDeriv_bilinear_le (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        {p : Spacetime n}, p.2 ≠ 0 →
        ∀ (Hcov : TensorField n 2 ℝ) (u : Fin (n + 1) → F),
          |∑ μ : Fin (n + 1), ∑ α : Fin (n + 1),
              minkowskiSign n μ * minkowskiSign n α *
                covDeriv Hcov p ![basisVec n μ, basisVec n μ, basisVec n α] *
                @inner ℝ F _ (u α) (u 0)| +
            |∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
              minkowskiSign n α * minkowskiSign n β *
                covDeriv Hcov p ![basisVec n 0, basisVec n α, basisVec n β] *
                @inner ℝ F _ (u α) (u β)| ≤
            C * ((Real.sqrt (∑ μ : Fin (n + 1),
                  |covDeriv Hcov p ![basisVec n μ, outgoingNull n p, outgoingNull n p]| ^ 2) +
                tangGradNorm Hcov p) * gradFullNorm u ^ 2 +
              tensorNorm (covDeriv Hcov) p * gradTangNorm p u * gradFullNorm u) := by
  let C₀ : ℝ := 3 + 4 * (n : ℝ) ^ 2 + 2 * (n + 1 : ℝ) + 4 * (n : ℝ) ^ 2 * (n + 1 : ℝ)
  let C_div : ℝ := (n + 1 : ℝ) + 2 * (n + 1 : ℝ) + 4 * (n : ℝ) * (n + 1 : ℝ) +
    8 * (1 + (n : ℝ) ^ 2)
  refine ⟨C_div + C₀, by positivity, ?_⟩
  intro F _ _ p hp Hcov u
  obtain ⟨e, he⟩ := exists_isSphereTangentFrame hp
  let gradLL : ℝ := Real.sqrt (∑ μ : Fin (n + 1),
    |covDeriv Hcov p ![basisVec n μ, outgoingNull n p, outgoingNull n p]| ^ 2)
  let T1 : ℝ := gradLL * gradFullNorm u ^ 2
  let T2 : ℝ := tangGradNorm Hcov p * gradFullNorm u ^ 2
  let T3 : ℝ := tensorNorm (covDeriv Hcov) p * gradTangNorm p u * gradFullNorm u
  let W : ℝ := (gradLL + tangGradNorm Hcov p) * gradFullNorm u ^ 2 + T3
  have hT1_0 : 0 ≤ T1 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hT2_0 : 0 ≤ T2 := mul_nonneg (tangGradNorm_nonneg Hcov p) (sq_nonneg _)
  have hT3_0 : 0 ≤ T3 := mul_nonneg
    (mul_nonneg (tensorNorm_nonneg (covDeriv Hcov) p) (gradTangNorm_nonneg p u))
    (gradFullNorm_nonneg u)
  have hW_eq : W = T1 + T2 + T3 := by dsimp [W, T1, T2]; ring
  have hT1_W : T1 ≤ W := by linarith
  have hT2_W : T2 ≤ W := by linarith
  have hT3_W : T3 ≤ W := by linarith
  have hgradLL_μ (μ : Fin (n + 1)) :
      |covDeriv Hcov p ![basisVec n μ, outgoingNull n p, outgoingNull n p]| ≤ gradLL := by
    simpa only [gradLL, sq_abs] using abs_le_sqrt_sum_sq
      (fun ν : Fin (n + 1) ↦
        covDeriv Hcov p ![basisVec n ν, outgoingNull n p, outgoingNull n p]) μ
  have hf0 := gradFullNorm_nonneg u
  have htu0 := gradTangNorm_nonneg p u
  have hu0 := norm_u_le_gradFullNorm u 0
  have hL_ev := euclNorm_outgoingNull_le hp
  have hLb_ev := euclNorm_ingoingNull_le hp
  have hsign (α : Fin (n + 1)) : |minkowskiSign n α| = 1 :=
    Fin.cases (by norm_num) (fun _ ↦ by norm_num) α
  have htail (X Y Z : Spacetime n) : Fin.tail ![X, Y, Z] = ![Y, Z] := by
    ext i : 1; fin_cases i <;> rfl
  have hcov_dir (X Y Z : Spacetime n) :
      covDeriv Hcov p ![X, Y, Z] = covDerivDir X Hcov p ![Y, Z] := by
    simp [covDeriv_apply, covDerivDir_apply, htail]
  have hS2 : |∑ α : Fin (n + 1), ∑ β : Fin (n + 1), minkowskiSign n α * minkowskiSign n β *
      covDeriv Hcov p ![basisVec n 0, basisVec n α, basisVec n β] * ⟪u α, u β⟫_ℝ| ≤ C₀ * W := by
    simp_rw [hcov_dir (basisVec n 0)]
    refine (twoTensor_double_inner_le hp (covDerivDir (basisVec n 0) Hcov) u).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hLL_le : |covDerivDir (basisVec n 0) Hcov p ![outgoingNull n p, outgoingNull n p]| ≤
        gradLL + tangGradNorm Hcov p := by
      rw [← hcov_dir]; exact (hgradLL_μ 0).trans (le_add_of_nonneg_right (tangGradNorm_nonneg _ p))
    exact add_le_add (mul_le_mul_of_nonneg_right hLL_le (sq_nonneg _))
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (tensorNorm_covDerivDir_basisVec_le Hcov p 0) htu0) hf0)
  let Bsum : Spacetime n →ₗ[ℝ] Spacetime n →ₗ[ℝ] ℝ :=
    ∑ α : Fin (n + 1), (minkowskiSign n α * ⟪u α, u 0⟫_ℝ) • slot0Bilin Hcov p (basisVec n α)
  have hBsum_apply (X Y : Spacetime n) : Bsum X Y = ∑ α : Fin (n + 1),
      minkowskiSign n α * covDeriv Hcov p ![X, Y, basisVec n α] * ⟪u α, u 0⟫_ℝ := by
    simp only [Bsum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, slot0Bilin,
      LinearMap.coe_mk, AddHom.coe_mk, evalSlot, update_pair_zero, covDeriv_apply,
      Matrix.cons_val_zero, htail]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS1_eq : ∑ μ : Fin (n + 1), ∑ α : Fin (n + 1), minkowskiSign n μ * minkowskiSign n α *
      covDeriv Hcov p ![basisVec n μ, basisVec n μ, basisVec n α] * ⟪u α, u 0⟫_ℝ =
      (-(1 / 2 : ℝ) * Bsum (outgoingNull n p) (ingoingNull n p)) +
      (-(1 / 2 : ℝ) * Bsum (ingoingNull n p) (outgoingNull n p)) +
      ∑ A : Fin (n - 1), Bsum (sphereTangentVec n e A) (sphereTangentVec n e A) := by
    calc
      ∑ μ : Fin (n + 1), ∑ α : Fin (n + 1), minkowskiSign n μ * minkowskiSign n α *
          covDeriv Hcov p ![basisVec n μ, basisVec n μ, basisVec n α] * ⟪u α, u 0⟫_ℝ
        = ∑ μ : Fin (n + 1), minkowskiSign n μ * Bsum (basisVec n μ) (basisVec n μ) := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [hBsum_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [sum_minkowskiSign_diag_eq_nullFrame hp he Bsum]; ring
  rw [hS1_eq]
  have hB1 : |-(1 / 2 : ℝ) * Bsum (outgoingNull n p) (ingoingNull n p)| ≤
      2 * (n + 1 : ℝ) * W := by
    rw [hBsum_apply, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have hs : |∑ α : Fin (n + 1), minkowskiSign n α *
        covDeriv Hcov p ![outgoingNull n p, ingoingNull n p, basisVec n α] * ⟪u α, u 0⟫_ℝ| ≤
        4 * (n + 1 : ℝ) * W :=
      abs_sum_fin_le (B := 4 * T2) (C := 4 * (n + 1 : ℝ) * W)
        (fun α ↦ by
          rw [mul_assoc, abs_mul, hsign α, one_mul, hcov_dir]
          have h1 := abs_twoTensor_inner_le (covDerivDir (outgoingNull n p) Hcov) p
            hLb_ev (euclNorm_basisVec_le α) hf0 (norm_u_le_gradFullNorm u α) hu0
          exact (h1.trans (mul_le_mul_of_nonneg_left
            (tensorNorm_outgoingNull_le_tangGradNorm Hcov p) (by positivity))).trans_eq
            (by dsimp [T2]; ring))
        (by push_cast; nlinarith)
    linarith
  have hB3 : |∑ A : Fin (n - 1), Bsum (sphereTangentVec n e A) (sphereTangentVec n e A)| ≤
      4 * (n : ℝ) * (n + 1 : ℝ) * W :=
    abs_sum_sub_one_le (B := (n + 1 : ℝ) * (4 * T2))
      (C := 4 * (n : ℝ) * (n + 1 : ℝ) * W) (by positivity)
      (fun A ↦ by
        rw [hBsum_apply]
        exact abs_sum_fin_le (B := 4 * T2)
          (fun α ↦ by
            rw [mul_assoc, abs_mul, hsign α, one_mul, hcov_dir]
            have h1 := abs_twoTensor_inner_le (covDerivDir (sphereTangentVec n e A) Hcov) p
              (euclNorm_sphereTangentVec_le he A) (euclNorm_basisVec_le α) hf0
              (norm_u_le_gradFullNorm u α) hu0
            exact (h1.trans (mul_le_mul_of_nonneg_left
              (tensorNorm_sphereTangentVec_le_tangGradNorm hp he Hcov A)
              (by positivity))).trans_eq (by dsimp [T2]; ring))
          (by push_cast; rfl))
      (calc (n : ℝ) * ((n + 1 : ℝ) * (4 * T2)) = 4 * (n : ℝ) * (n + 1 : ℝ) * T2 := by ring
        _ ≤ 4 * (n : ℝ) * (n + 1 : ℝ) * W := mul_le_mul_of_nonneg_left hT2_W (by positivity))
  have hB2 : |-(1 / 2 : ℝ) * Bsum (ingoingNull n p) (outgoingNull n p)| ≤
      ((n + 1 : ℝ) + 8 * (1 + (n : ℝ) ^ 2)) * W := by
    rw [hBsum_apply]
    have hev (w : Spacetime n) :
        covDeriv Hcov p ![ingoingNull n p, outgoingNull n p, w] =
          evalSlot (covDerivDir (ingoingNull n p) Hcov p) ![outgoingNull n p, 0] 1 w := by
      simp [evalSlot, update_pair_one, hcov_dir]
    simp_rw [hev]
    have hsingle := single_nullFrame_inner_u0_le hp he
      (evalSlot (covDerivDir (ingoingNull n p) Hcov p) ![outgoingNull n p, 0] 1)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (tensorNorm_nonneg (covDeriv Hcov) p))
      (fun w hw ↦ by
        rw [← hev w]; exact threeTensor_eval_le (covDeriv Hcov) p hLb_ev hL_ev hw) u
    rw [← hev (outgoingNull n p)] at hsingle
    have hLb_LL : |covDeriv Hcov p ![ingoingNull n p, outgoingNull n p, outgoingNull n p]| ≤
        (n + 1 : ℝ) * gradLL := by
      have heval_μ (μ : Fin (n + 1)) :
          slot0Bilin Hcov p (outgoingNull n p) (basisVec n μ) (outgoingNull n p) =
            covDeriv Hcov p ![basisVec n μ, outgoingNull n p, outgoingNull n p] := by
        simp [slot0Bilin, evalSlot, update_pair_zero, covDeriv_apply, htail]
      have hlin : covDeriv Hcov p ![ingoingNull n p, outgoingNull n p, outgoingNull n p] =
          slot0Bilin Hcov p (outgoingNull n p) (ingoingNull n p) (outgoingNull n p) := by
        simp [slot0Bilin, evalSlot, update_pair_zero, covDeriv_apply, htail]
      rw [hlin]
      conv_lhs => arg 1; rw [ingoingNull_apply, radialDir_eq_sum_basisVec_succ]
      rw [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, heval_μ 0]
      have hsum_j : |∑ j : Fin n, slot0Bilin Hcov p (outgoingNull n p)
          ((p.2 j / ‖p.2‖) • basisVec n (Fin.succ j)) (outgoingNull n p)| ≤
          (n : ℝ) * gradLL :=
        abs_sum_fin_le (B := gradLL)
          (fun j ↦ by
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul, heval_μ, abs_mul]
            simpa using mul_le_mul (abs_coord_div_norm_le_one p.2 j) (hgradLL_μ (Fin.succ j))
              (abs_nonneg _) zero_le_one) le_rfl
      linarith [hgradLL_μ 0, abs_sub
        (covDeriv Hcov p ![basisVec n 0, outgoingNull n p, outgoingNull n p])
        (∑ j : Fin n, slot0Bilin Hcov p (outgoingNull n p)
          ((p.2 j / ‖p.2‖) • basisVec n (Fin.succ j)) (outgoingNull n p))]
    have hpart1 : |covDeriv Hcov p ![ingoingNull n p, outgoingNull n p, outgoingNull n p]| *
        gradFullNorm u ^ 2 ≤ (n + 1 : ℝ) * W :=
      ((mul_le_mul_of_nonneg_right hLb_LL (sq_nonneg _)).trans_eq (by dsimp [T1]; ring)).trans
        (mul_le_mul_of_nonneg_left hT1_W (by positivity))
    have hpart2 : (1 + (n : ℝ) ^ 2) * (8 * tensorNorm (covDeriv Hcov) p * gradTangNorm p u *
        gradFullNorm u) ≤ 8 * (1 + (n : ℝ) ^ 2) * W :=
      (by dsimp [T3]; ring : _ = 8 * (1 + (n : ℝ) ^ 2) * T3).trans_le
        (mul_le_mul_of_nonneg_left hT3_W (by positivity))
    exact (hsingle.trans (add_le_add hpart1 hpart2)).trans_eq (by ring)
  have htri3 (a₁ a₂ a₃ : ℝ) : |a₁ + a₂ + a₃| ≤ |a₁| + |a₂| + |a₃| := by
    linarith [abs_add_le (a₁ + a₂) a₃, abs_add_le a₁ a₂]
  have hS1 : |-(1 / 2 : ℝ) * Bsum (outgoingNull n p) (ingoingNull n p) +
      -(1 / 2 : ℝ) * Bsum (ingoingNull n p) (outgoingNull n p) +
      ∑ A : Fin (n - 1), Bsum (sphereTangentVec n e A) (sphereTangentVec n e A)| ≤ C_div * W :=
    ((htri3 _ _ _).trans (add_le_add (add_le_add hB1 hB2) hB3)).trans_eq (by ring)
  exact (add_le_add hS1 hS2).trans_eq (by ring)

end KlainermanWave
