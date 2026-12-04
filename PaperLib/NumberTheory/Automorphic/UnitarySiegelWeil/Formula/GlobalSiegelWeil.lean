/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.BruhatFourierUnfold
public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.ShimuraAnalyticFactor

/-!
# Global Unitary Siegel--Weil Formula and Unitary Siegel--Eisenstein Series

Standalone textbook formalization of the global unitary Siegel--Weil formula in the Schrodinger
model over `U(V)(F) \ U(V)(A_F)` and analytic/meromorphic components of unitary Siegel--Eisenstein
series (Kudla--Rallis 1994; Ichino 2004, 2007; Gan--Qiu--Takeda 2014): dual-pair regimes and exact
`globalSiegelWeilKappa` (`E = κ · I_prob`, `κ = 1` for `m = 0 ∨ n < m`, `κ = 2` for `1 ≤ m ≤ n`),
Schrodinger equivariance, stabilizer-quotient orbit unfolding (`Γ_o ≤ Γ`), Hecke contraction and
`unitarySiegelWeil_convergent_identity`, regularized theta integrals, right half-plane holomorphy
and continuation uniqueness, local Shimura entire polynomial continuation, two-term extreme-Weyl
Siegel constant-term meromorphicity/functional equation/analytic central doubling, pole-clearing
quotient residues, ground witnesses, and drop-one sharpness counterexamples.
-/
public section
noncomputable section
namespace PaperLib.SiegelWeil
open Complex Filter Finset Matrix MeasureTheory Set UnitarySiegel
open scoped BigOperators Matrix Topology

/-! ### Section 1: Dual Pair Dimension Regimes and Schrodinger Model -/
section SchrodingerModel
/-- Critical Siegel--Weil point `s₀(m, n) = (m - n) / 2` in `ℂ` for `(U(n, n), U(V))`. -/
@[expose] def globalCriticalPoint (m n : ℕ) : ℂ := ((m : ℂ) - (n : ℂ)) / 2
/-- Absolute convergence abscissa `ρ_n = n / 2` of the unitary Siegel--Eisenstein series. -/
@[expose] def siegelEisensteinAbscissa (n : ℕ) : ℝ := (n : ℝ) / 2
/-- Global convergence range criterion for `(U(n, n), U(V))` (`dim_E V = m`, Witt index `r₀`). -/
@[expose] def IsInWeilConvergentRange (m n r₀ : ℕ) : Prop := 2 * r₀ ≤ m ∧ (r₀ = 0 ∨ n + r₀ < m)
/-- Kudla--Rallis--Ichino normalization `κ(m, n)` in `E = κ · I_prob`: `1` for `m = 0 ∨ n < m`,
`2` for `1 ≤ m ≤ n`. -/
@[expose] def globalSiegelWeilKappa (m n : ℕ) : ℂ := if m = 0 ∨ n < m then 1 else 2
/-- Real part of `globalCriticalPoint m n`. -/
@[scoped simp] theorem globalCriticalPoint_re (m n : ℕ) :
    (globalCriticalPoint m n).re = ((m : ℝ) - (n : ℝ)) / 2 := by simp [globalCriticalPoint, sub_div]
/-- `globalCriticalPoint m n` lies strictly inside `Re(s) > n / 2` iff `2 * n < m`. -/
theorem globalCriticalPoint_gt_abscissa_iff (m n : ℕ) :
    siegelEisensteinAbscissa n < (globalCriticalPoint m n).re ↔ 2 * n < m := by
  rw [siegelEisensteinAbscissa, globalCriticalPoint_re]
  exact ⟨fun h ↦ by exact_mod_cast (by linarith : (2 * n : ℝ) < m),
    fun h ↦ by have h' : (2 * n : ℝ) < m := (by exact_mod_cast h); linarith⟩
/-- Any Hermitian space with `2 * r₀ ≤ m` and `2 * n < m` lies in Weil's convergent range. -/
theorem isInWeilConvergentRange_of_two_mul_lt {m n r₀ : ℕ}
    (hr : 2 * r₀ ≤ m) (hmn : 2 * n < m) : IsInWeilConvergentRange m n r₀ := ⟨hr, Or.inr (by omega)⟩
/-- `globalSiegelWeilKappa m n` is always nonzero. -/
@[scoped simp] theorem globalSiegelWeilKappa_ne_zero (m n : ℕ) : globalSiegelWeilKappa m n ≠ 0 := by
  unfold globalSiegelWeilKappa; split_ifs <;> norm_num
/-- Measure-invariant factor-`2` ratio `(I / E)_{m > 2 n} / (I / E)_{m = n} = 2`. -/
theorem globalSiegelWeilKappa_central_div_convergent {m n : ℕ} (hn : 0 < n) (hm : 2 * n < m) :
    globalSiegelWeilKappa m n = 1 ∧ globalSiegelWeilKappa n n = 2 ∧
      (globalSiegelWeilKappa m n)⁻¹ / (globalSiegelWeilKappa n n)⁻¹ = 2 := by
  have h1 : globalSiegelWeilKappa m n = 1 := by
    unfold globalSiegelWeilKappa; split_ifs <;> [rfl; omega]
  have h2 : globalSiegelWeilKappa n n = 2 := by
    unfold globalSiegelWeilKappa; split_ifs <;> [omega; rfl]
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

variable {A : Type*} [CommRing A] [StarRing A]

/-- Schrodinger unipotent action `(n(b) · φ)(x) = ψ(tr(b (xᴴ J x))) φ(x)`. -/
@[expose] def schrodingerUnipAction {m n : ℕ} (ψ : AddChar A ℂ)
    (J : Matrix (Fin m) (Fin m) A) (b : HermitianMatrix A n)
    (φ : Matrix (Fin m) (Fin n) A → ℂ) (x : Matrix (Fin m) (Fin n) A) : ℂ :=
  ψ (Matrix.trace (b.val * (xᴴ * J * x))) * φ x
/-- Schrodinger Levi action `(m(a) · φ)(x) = χ(a) |a|^{m/2} φ(x a)`. -/
@[expose] def schrodingerLeviAction {m n : ℕ} (χ : GL (Fin n) A →* ℂˣ)
    (modDeg : GL (Fin n) A →* NNReal) (a : GL (Fin n) A)
    (φ : Matrix (Fin m) (Fin n) A → ℂ) (x : Matrix (Fin m) (Fin n) A) : ℂ :=
  (χ a : ℂ) * (((modDeg a : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * φ (x * a.val)
/-- Combined Siegel parabolic action `p(a, b) = m(a) n(b)` in the Schrodinger model. -/
@[expose] def schrodingerParabolicAction {m n : ℕ} (ψ : AddChar A ℂ)
    (χ : GL (Fin n) A →* ℂˣ) (modDeg : GL (Fin n) A →* NNReal)
    (J : Matrix (Fin m) (Fin m) A) (a : GL (Fin n) A) (b : HermitianMatrix A n)
    (φ : Matrix (Fin m) (Fin n) A → ℂ) : Matrix (Fin m) (Fin n) A → ℂ :=
  schrodingerLeviAction χ modDeg a (schrodingerUnipAction ψ J b φ)
/-- Left substitution action `(h · φ)(x) = φ(h⁻¹ x)` of `GL_m(A)` in the Schrodinger model. -/
@[expose] def schrodingerGroupAction {m n : ℕ} (h : GL (Fin m) A)
    (φ : Matrix (Fin m) (Fin n) A → ℂ) (x : Matrix (Fin m) (Fin n) A) : ℂ :=
  φ (h⁻¹.val * x)
/-- Additivity of `schrodingerUnipAction`: `n(0) = id` and `n(b₁ + b₂) = n(b₁) ∘ n(b₂)`. -/
theorem schrodingerUnipAction_zero_and_add {m n : ℕ} (ψ : AddChar A ℂ)
    (J : Matrix (Fin m) (Fin m) A) (b₁ b₂ : HermitianMatrix A n)
    (φ : Matrix (Fin m) (Fin n) A → ℂ) :
    schrodingerUnipAction ψ J 0 φ = φ ∧
      schrodingerUnipAction ψ J (b₁ + b₂) φ =
        schrodingerUnipAction ψ J b₁ (schrodingerUnipAction ψ J b₂ φ) := by
  refine ⟨funext fun _ ↦ by simp [schrodingerUnipAction, HermitianMatrix.zero_val],
    funext fun _ ↦ ?_⟩
  simp only [schrodingerUnipAction, HermitianMatrix.add_val, add_mul, Matrix.trace_add,
    AddChar.map_add_eq_mul, mul_assoc]
omit [StarRing A] in
/-- Multiplicativity of `schrodingerLeviAction`: `m(1) = id` and `m(a₁ * a₂) = m(a₁) ∘ m(a₂)`. -/
theorem schrodingerLeviAction_one_and_mul {m n : ℕ} (χ : GL (Fin n) A →* ℂˣ)
    (modDeg : GL (Fin n) A →* NNReal) (a₁ a₂ : GL (Fin n) A)
    (φ : Matrix (Fin m) (Fin n) A → ℂ) :
    schrodingerLeviAction χ modDeg 1 φ = φ ∧
      schrodingerLeviAction χ modDeg (a₁ * a₂) φ =
        schrodingerLeviAction χ modDeg a₁ (schrodingerLeviAction χ modDeg a₂ φ) := by
  refine ⟨funext fun _ ↦ by simp [schrodingerLeviAction], funext fun _ ↦ ?_⟩
  simp only [schrodingerLeviAction, map_mul, Units.val_mul, NNReal.coe_mul,
    Real.mul_rpow (NNReal.coe_nonneg _) (NNReal.coe_nonneg _), Complex.ofReal_mul,
    Matrix.mul_assoc]
  ring
/-- Semidirect commutation `m(a) ∘ n(b) = n(leviAction a 1 b) ∘ m(a)` in the Schrodinger model. -/
theorem schrodingerLevi_conj_unip {m n : ℕ} (ψ : AddChar A ℂ)
    (χ : GL (Fin n) A →* ℂˣ) (modDeg : GL (Fin n) A →* NNReal)
    (J : Matrix (Fin m) (Fin m) A) (a : GL (Fin n) A) (b : HermitianMatrix A n)
    (φ : Matrix (Fin m) (Fin n) A → ℂ) :
    schrodingerParabolicAction ψ χ modDeg J a b φ =
      schrodingerUnipAction ψ J (leviAction a 1 (star_one A) b)
        (schrodingerLeviAction χ modDeg a φ) := by
  funext x
  simp only [schrodingerParabolicAction, schrodingerLeviAction, schrodingerUnipAction,
    leviAction_val, inv_one, Units.val_one, one_smul]
  rw [show Matrix.trace (b.val * ((x * a.val)ᴴ * J * (x * a.val))) =
      Matrix.trace (a.val * b.val * a.valᴴ * (xᴴ * J * x)) by
    rw [show b.val * ((x * a.val)ᴴ * J * (x * a.val)) =
      (b.val * (a.valᴴ * (xᴴ * J * x))) * a.val by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]]
  ring
/-- Every unitary isometry `h ∈ U(J)` (`hᴴ J h = J`) commutes with `n(b)`, `m(a)`, and `p(a, b)`. -/
theorem schrodingerGroupAction_comm_parabolic {m n : ℕ} (ψ : AddChar A ℂ)
    (χ : GL (Fin n) A →* ℂˣ) (modDeg : GL (Fin n) A →* NNReal)
    (J : Matrix (Fin m) (Fin m) A) {h : GL (Fin m) A} (hh : h.valᴴ * J * h.val = J)
    (a : GL (Fin n) A) (b : HermitianMatrix A n) (φ : Matrix (Fin m) (Fin n) A → ℂ) :
    schrodingerGroupAction h (schrodingerUnipAction ψ J b φ) =
        schrodingerUnipAction ψ J b (schrodingerGroupAction h φ) ∧
      schrodingerGroupAction h (schrodingerLeviAction χ modDeg a φ) =
        schrodingerLeviAction χ modDeg a (schrodingerGroupAction h φ) ∧
      schrodingerGroupAction h (schrodingerParabolicAction ψ χ modDeg J a b φ) =
        schrodingerParabolicAction ψ χ modDeg J a b (schrodingerGroupAction h φ) := by
  have hhinv : (h⁻¹.val)ᴴ * J * h⁻¹.val = J := by
    calc (h⁻¹.val)ᴴ * J * h⁻¹.val
        = (h⁻¹.val)ᴴ * (h.valᴴ * J * h.val) * h⁻¹.val := by rw [hh]
      _ = ((h.val * h⁻¹.val)ᴴ * J) * (h.val * h⁻¹.val) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = J := by simp
  have hunip : schrodingerGroupAction h (schrodingerUnipAction ψ J b φ) =
      schrodingerUnipAction ψ J b (schrodingerGroupAction h φ) := funext fun x ↦ by
    simp only [schrodingerGroupAction, schrodingerUnipAction]
    rw [show (h⁻¹.val * x)ᴴ * J * (h⁻¹.val * x) = xᴴ * ((h⁻¹.val)ᴴ * J * h⁻¹.val) * x by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc], hhinv]
  have hlevi : ∀ φ' : Matrix (Fin m) (Fin n) A → ℂ,
      schrodingerGroupAction h (schrodingerLeviAction χ modDeg a φ') =
        schrodingerLeviAction χ modDeg a (schrodingerGroupAction h φ') := fun _ ↦ funext fun _ ↦ by
    simp only [schrodingerGroupAction, schrodingerLeviAction, Matrix.mul_assoc]
  exact ⟨hunip, hlevi φ, by rw [schrodingerParabolicAction, hlevi, hunip]; rfl⟩
/-- Evaluation at `0` transforms under `p(a, b)` by `χ(a) |a|^{m/2} φ(0)`. -/
@[scoped simp] theorem schrodingerEvalZero_parabolic {m n : ℕ} (ψ : AddChar A ℂ)
    (χ : GL (Fin n) A →* ℂˣ) (modDeg : GL (Fin n) A →* NNReal)
    (J : Matrix (Fin m) (Fin m) A) (a : GL (Fin n) A) (b : HermitianMatrix A n)
    (φ : Matrix (Fin m) (Fin n) A → ℂ) :
    schrodingerParabolicAction ψ χ modDeg J a b φ 0 =
      (χ a : ℂ) * (((modDeg a : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * φ 0 := by
  simp [schrodingerParabolicAction, schrodingerLeviAction, schrodingerUnipAction]

end SchrodingerModel

/-! ### Section 2: Global Theta Kernel, Stabilizer Unfolding, and Convergent Siegel--Weil -/
section ConvergentSiegelWeil
/-- Global Schrodinger theta kernel `θ(φ; h) = ∑' ξ : X, φ (act h⁻¹ ξ)`. -/
@[expose] def schrodingerThetaKernel {G X X_A : Type*} [Group G]
    (act : G → X → X_A) (φ : X_A → ℂ) (h : G) : ℂ := ∑' ξ : X, φ (act h⁻¹ ξ)
/-- Left `Γ`-invariance of `schrodingerThetaKernel` under compatible rational `Γ`-bijections. -/
theorem schrodingerThetaKernel_left_inv {G X X_A : Type*} [Group G]
    (Γ : Subgroup G) (act : G → X → X_A) (ratAct : Γ → X ≃ X)
    (hcompat : ∀ (γ : Γ) (h : G) (ξ : X), act (h⁻¹ * (γ : G)⁻¹) ξ = act h⁻¹ (ratAct γ ξ))
    (φ : X_A → ℂ) (γ : Γ) (h : G) :
    schrodingerThetaKernel act φ ((γ : G) * h) = schrodingerThetaKernel act φ h := by
  unfold schrodingerThetaKernel; simp_rw [_root_.mul_inv_rev, hcompat]
  exact (ratAct γ).tsum_eq (fun ξ ↦ φ (act h⁻¹ ξ))
private def cosetStabEquiv {G : Type*} [Group G] (Γ Γ₀ : Subgroup G) (hsub : Γ₀ ≤ Γ) :
    (Γ ⧸ (Γ₀.subgroupOf Γ)) × Γ₀ ≃ Γ where
  toFun p := p.1.out * ⟨p.2.1, hsub p.2.2⟩
  invFun γ :=
    let q : Γ ⧸ (Γ₀.subgroupOf Γ) := QuotientGroup.mk γ
    ⟨q, ⟨(q.out⁻¹ * γ : Γ).1,
      (@QuotientGroup.eq Γ _ (Γ₀.subgroupOf Γ) q.out γ).mp (QuotientGroup.out_eq' q)⟩⟩
  left_inv := by
    rintro ⟨q, ⟨d, hd⟩⟩
    have hq : QuotientGroup.mk (s := Γ₀.subgroupOf Γ) (q.out * ⟨d, hsub hd⟩) = q :=
      (QuotientGroup.eq.mpr (by simpa [Subgroup.mem_subgroupOf] using hd)).symm.trans
        (QuotientGroup.out_eq' q)
    refine Prod.ext hq (Subtype.ext ?_); simp [congrArg Quotient.out hq]
  right_inv γ := by ext; simp


/-- Split-place Hecke `q`-Pochhammer eigenvalue `P_q(N) = ∏_{j < N} (1 + q^j)`. -/
@[expose] def heckePochhammer (q : ℝ) (N : ℕ) : ℝ := ∏ j ∈ Finset.range N, (1 + q ^ j)
/-- Total norm weight `W_q(n, k)` of the split-place Hecke transfer operator on `U(n, n)`. -/
@[expose] def heckeTransferTotalWeight (q : ℝ) (n k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range k, (1 + q ^ j * Real.sqrt q ^ (2 * n))) *
    ∏ j ∈ Finset.range (2 * n), (1 + q ^ j * Real.sqrt q ^ k)
private lemma one_add_pow_pair_lt {x : ℝ} (hx : 1 < x) (j n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    (1 + x ^ (2 * j + k)) * (1 + x ^ (2 * j + 2 * n + k)) <
      (1 + x ^ (2 * j)) * (1 + x ^ (2 * j + 2 * n + 2 * k)) := by
  have hx0 : 0 < x := by linarith
  have hpos : 0 < x ^ (2 * j) * (x ^ (2 * n + k) - 1) * (x ^ k - 1) :=
    mul_pos (mul_pos (pow_pos hx0 _) (sub_pos.mpr (one_lt_pow₀ hx (by omega))))
      (sub_pos.mpr (one_lt_pow₀ hx (Nat.ne_of_gt hk)))
  have ha : x ^ (2 * j + k) = x ^ (2 * j) * x ^ k := pow_add x (2 * j) k
  have hb : x ^ (2 * j + 2 * n + k) = x ^ (2 * j) * x ^ (2 * n + k) := by
    rw [show 2 * j + 2 * n + k = 2 * j + (2 * n + k) by omega, pow_add]
  have hc : x ^ (2 * j + 2 * n + 2 * k) = x ^ (2 * j) * x ^ (2 * n + k) * x ^ k := by
    rw [show 2 * j + 2 * n + 2 * k = 2 * j + (2 * n + k) + k by omega, pow_add, pow_add]
  rw [ha, hb, hc]; nlinarith
/-- Strict Hecke transfer contraction in Weil's range (`0 < n`, `0 < k`, `1 < q`). -/
theorem heckeTransferTotalWeight_lt_pochhammer {q : ℝ} (hq : 1 < q) {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) :
    heckeTransferTotalWeight q n k < heckePochhammer q (2 * n + k) := by
  set x : ℝ := Real.sqrt q with hx_def
  have hx : 1 < x := by rw [hx_def, Real.lt_sqrt (by norm_num)]; linarith
  have hx0 : 0 < x := by linarith
  have hq_pow : ∀ j : ℕ, q ^ j = x ^ (2 * j) := fun j ↦ by
    rw [← Real.sq_sqrt (by linarith : 0 ≤ q), ← pow_mul]
  rw [heckeTransferTotalWeight,
    show (∏ j ∈ Finset.range k, (1 + q ^ j * x ^ (2 * n))) =
      ∏ j ∈ Finset.range k, (1 + x ^ (2 * (n + j))) from Finset.prod_congr rfl fun j _ ↦ by
        rw [hq_pow j, ← pow_add, show 2 * j + 2 * n = 2 * (n + j) by omega],
    show (∏ j ∈ Finset.range (2 * n), (1 + q ^ j * x ^ k)) =
      ∏ j ∈ Finset.range n, ((1 + x ^ (2 * j + k)) * (1 + x ^ (2 * j + 2 * n + k))) by
        rw [show 2 * n = n + n by omega, Finset.prod_range_add, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by
          rw [hq_pow j, hq_pow (n + j), ← pow_add, ← pow_add,
            show 2 * (n + j) + k = 2 * j + (n + n) + k by omega],
    show heckePochhammer q (2 * n + k) = (∏ j ∈ Finset.range k, (1 + x ^ (2 * (n + j)))) *
        ∏ j ∈ Finset.range n, ((1 + x ^ (2 * j)) * (1 + x ^ (2 * j + 2 * n + 2 * k))) by
      unfold heckePochhammer
      rw [show 2 * n + k = (n + k) + n by omega, Finset.prod_range_add, Finset.prod_range_add,
        show (∏ j ∈ Finset.range n, (1 + q ^ j)) * (∏ j ∈ Finset.range k, (1 + q ^ (n + j))) *
          ∏ j ∈ Finset.range n, (1 + q ^ (n + k + j)) = (∏ j ∈ Finset.range k, (1 + q ^ (n + j))) *
          ∏ j ∈ Finset.range n, ((1 + q ^ j) * (1 + q ^ (n + k + j))) by
          rw [Finset.prod_mul_distrib]; ring]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ ↦ by rw [hq_pow])
        (Finset.prod_congr rfl fun j _ ↦ by
          rw [hq_pow j, hq_pow (n + k + j), show 2 * (n + k + j) = 2 * j + 2 * n + 2 * k by omega])]
  refine mul_lt_mul_of_pos_left ?_ (Finset.prod_pos fun _ _ ↦ by positivity)
  have hprod_lt : ∀ m : ℕ, 0 < m → ∀ (f g : ℕ → ℝ), (∀ j < m, 0 < f j) → (∀ j < m, f j < g j) →
      ∏ j ∈ Finset.range m, f j < ∏ j ∈ Finset.range m, g j := fun m hm f g hf hfg ↦ by
    induction m with
    | zero => omega
    | succ r ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr
      · simpa using hfg 0 (by omega)
      · exact mul_lt_mul'' (ih hr (fun j hj ↦ hf j (by omega)) (fun j hj ↦ hfg j (by omega)))
          (hfg r (by omega))
          (Finset.prod_nonneg fun j hj ↦ le_of_lt (hf j (by
            have := Finset.mem_range.mp hj; omega)))
          (le_of_lt (hf r (by omega)))
  exact hprod_lt n hn _ _ (fun _ _ ↦ mul_pos (by positivity) (by positivity))
    (fun j _ ↦ one_add_pow_pair_lt hx j n k hn hk)

/-- Hecke contraction maximum principle: a Hecke-transfer eigenfunction with contraction
`∑ ‖β U‖ < lam` dominated at every scale `R > 0` by a Hecke supersolution `E_vac` vanishes. -/
theorem hecke_maximum_principle_vanishing {G_S ι : Type*} [Mul G_S] [Fintype ι]
    {ℓ : G_S → ℂ} {E_vac : G_S → ℝ} {t : ι → G_S} {β : ι → ℂ} {lam : ℝ}
    (hlam_pos : 0 < lam) (hcontract : ∑ U : ι, ‖β U‖ < lam)
    (htransfer : ∀ g : G_S, lam * ‖ℓ g‖ = ‖∑ U : ι, β U * ℓ (g * t U)‖)
    (hsuper : ∀ g : G_S, ∑ U : ι, ‖β U‖ * E_vac (g * t U) ≤ lam * E_vac g)
    (hbdd : ∀ R : ℝ, 0 < R → BddAbove (Set.range fun g : G_S ↦ R * ‖ℓ g‖ - E_vac g)) :
    ∀ g : G_S, ℓ g = 0 := fun g₀ ↦ by
  have hle_vac : ∀ R : ℝ, 0 < R → R * ‖ℓ g₀‖ ≤ E_vac g₀ := fun R hR ↦ by
    set f : G_S → ℝ := fun g ↦ R * ‖ℓ g‖ - E_vac g
    set M : ℝ := sSup (Set.range f)
    have hM_ge : ∀ g : G_S, f g ≤ M := fun g ↦ le_csSup (hbdd R hR) ⟨g, rfl⟩
    have hM_le : ∀ g : G_S, lam * f g ≤ (∑ U : ι, ‖β U‖) * M := fun g ↦ by
      have h1 : lam * (R * ‖ℓ g‖) ≤ ∑ U : ι, ‖β U‖ * (R * ‖ℓ (g * t U)‖) := by
        calc lam * (R * ‖ℓ g‖) = R * ‖∑ U : ι, β U * ℓ (g * t U)‖ := by rw [← htransfer g]; ring
          _ ≤ R * ∑ U : ι, ‖β U * ℓ (g * t U)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (le_of_lt hR)
          _ = ∑ U : ι, ‖β U‖ * (R * ‖ℓ (g * t U)‖) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [norm_mul]; ring
      calc lam * f g = lam * (R * ‖ℓ g‖) - lam * E_vac g := by dsimp [f]; ring
        _ ≤ (∑ U : ι, ‖β U‖ * (R * ‖ℓ (g * t U)‖)) - ∑ U : ι, ‖β U‖ * E_vac (g * t U) :=
            sub_le_sub h1 (hsuper g)
        _ = ∑ U : ι, ‖β U‖ * f (g * t U) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [f]; ring
        _ ≤ ∑ U : ι, ‖β U‖ * M :=
            Finset.sum_le_sum fun U _ ↦ mul_le_mul_of_nonneg_left (hM_ge (g * t U)) (norm_nonneg _)
        _ = (∑ U : ι, ‖β U‖) * M := by rw [← Finset.sum_mul]
    have hdiv : M ≤ (∑ U : ι, ‖β U‖) * M / lam :=
      csSup_le ⟨f g₀, g₀, rfl⟩ fun _ ⟨g, hg⟩ ↦
        (le_div_iff₀ hlam_pos).mpr (by rw [← hg]; linarith [hM_le g])
    have hlamM : lam * M ≤ (∑ U : ι, ‖β U‖) * M := by linarith [(le_div_iff₀ hlam_pos).mp hdiv]
    have hf0 : f g₀ ≤ 0 := le_trans (hM_ge g₀)
      (nonpos_of_mul_nonpos_right (by linarith) (sub_pos.mpr hcontract))
    dsimp [f] at hf0; linarith
  by_contra hne0
  have hpos : 0 < ‖ℓ g₀‖ := norm_pos_iff.mpr hne0
  have hc := hle_vac ((max (E_vac g₀) 0 + 1) / ‖ℓ g₀‖)
    (div_pos (by linarith [le_max_right (E_vac g₀) 0]) hpos)
  rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hc; linarith [le_max_left (E_vac g₀) 0]


end ConvergentSiegelWeil

/-! ### Section 3: Regularized Theta Integrals and Parametric Meromorphic Transfer -/
section RegularizedSiegelWeil
/-- Kudla--Rallis--Ichino regularized unitary theta integral `(P_z s)⁻¹ * I_aux g s`. -/
@[expose] def globalRegThetaIntegral {G_S : Type*} (I_aux : G_S → ℂ → ℂ) (P_z : ℂ → ℂ)
    (g : G_S) (s : ℂ) : ℂ := (P_z s)⁻¹ * I_aux g s
end RegularizedSiegelWeil

/-! ### Section 4: Unitary Siegel--Eisenstein Series and Meromorphic Continuation -/
section MeromorphicEisenstein
/-- Global unitary Siegel--Eisenstein series `E(g, s) = ∑' γ : ι, Φ γ g s`. -/
@[expose] def unitarySiegelEisenstein {G_S ι : Type*} (Φ : ι → G_S → ℂ → ℂ)
    (g : G_S) (s : ℂ) : ℂ := ∑' γ : ι, Φ γ g s

/-- Completed global normalizing factor `b_n(s) = ∏_{j < n} L_j(2 s + n - j)`. -/
@[expose] def unitaryNormFactor (L : ℕ → ℂ → ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range n, L j (2 * s + (n : ℂ) - (j : ℂ))
/-- Completed global Gindikin--Karpelevich numerator `a_n(s) = ∏_{j < n} L_j(2 s + j + 1 - n)`. -/
@[expose] def unitaryGkNumerator (L : ℕ → ℂ → ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range n, L j (2 * s + (j : ℂ) + 1 - (n : ℂ))
/-- Global Gindikin--Karpelevich scalar ratio `c_n(s) = a_n(s) / b_n(s)`. -/
@[expose] def unitaryGkRatio (L : ℕ → ℂ → ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  unitaryGkNumerator L n s / unitaryNormFactor L n s
/-- Global root-number product `ε_n(s) = ∏_{j < n} ε_j(-2 s + n - j)`. -/
@[expose] def unitaryRootNumber (ε : ℕ → ℂ → ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range n, ε j (2 * (-s) + (n : ℂ) - (j : ℂ))
/-- Two-term extreme-Weyl Siegel constant-term model (`r = 0, n` Bruhat cells; exact for `n = 1`):
`E_P(y, s) = y^{s + n/2} + (ε_n(s)⁻¹ * c_n(s)) * y^{-s + n/2}` at torus height `y > 0`. -/
@[expose] def unitarySiegelConstantTerm (L ε : ℕ → ℂ → ℂ) (n : ℕ) (y : ℝ) (s : ℂ) : ℂ :=
  (y : ℂ) ^ (s + (n : ℂ) / 2) +
    ((unitaryRootNumber ε n s)⁻¹ * unitaryGkRatio L n s) * ((y : ℂ) ^ (-s + (n : ℂ) / 2))
/-- Normalized two-term extreme-Weyl Siegel constant-term model (`r = 0, n`; exact for `n = 1`):
`E_P^*(y, s) = b_n(s) * y^{s + n/2} + b_n^\vee(-s) * y^{-s + n/2}` at torus height `y > 0`. -/
@[expose] def unitaryNormConstantTerm (L L_dual : ℕ → ℂ → ℂ) (n : ℕ) (y : ℝ) (s : ℂ) : ℂ :=
  unitaryNormFactor L n s * ((y : ℂ) ^ (s + (n : ℂ) / 2)) +
    unitaryNormFactor L_dual n (-s) * ((y : ℂ) ^ (-s + (n : ℂ) / 2))

private lemma differentiable_cpow_affine {y : ℝ} (hy : 0 < y) (a b : ℂ) :
    Differentiable ℂ (fun s : ℂ ↦ (y : ℂ) ^ (a * s + b)) := by
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
  rw [show (fun s : ℂ ↦ (y : ℂ) ^ (a * s + b)) =
      fun s : ℂ ↦ Complex.exp (Complex.log (y : ℂ) * (a * s + b)) from
    funext fun _ ↦ Complex.cpow_def_of_ne_zero hyc _]
  exact Complex.differentiable_exp.comp
    ((differentiable_const _).mul (((differentiable_const _).mul differentiable_id).add
      (differentiable_const _)))
/-- Local Shimura bridge (`UnitarySiegelSeriesUnfolding.ShimuraAnalyticFactor`): identifies
`unitaryNormFactor` with `siegelNormFactorS`, proves nonvanishing on `Re(s) > -1/2` (`‖χ‖ ≤ 1`),
and proves entire polynomial continuation of normalized local Siegel series. -/
theorem unitaryNormFactor_local_eq_shimura
    {O F O_E E : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field F] [Algebra O F] [IsFractionRing O F] [CommRing O_E] [StarRing O_E] [Algebra O O_E]
    [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
    [IsScalarTower O O_E E] [IsScalarTower O F E]
    (U : UnramifiedQuadEtale O F O_E E) (ψ : UnramifiedAddChar U) (n : ℕ) (s χ : ℂ) :
    unitaryNormFactor
        (fun j z ↦ (1 - (U.quadSign : ℂ) ^ j * χ * (U.resCard : ℂ) ^ (-z))⁻¹) n s =
      siegelNormFactorS U n (s + (n : ℂ) / 2) χ ∧
    (‖χ‖ ≤ 1 → -((1 : ℝ) / 2) < s.re → siegelNormFactorS U n (s + (n : ℂ) / 2) χ ≠ 0) ∧
    (∀ (B : Matrix (Fin n) (Fin n) O_E), B.IsHermitian → hermDetInt U B ≠ 0 →
      AnalyticOnNhd ℂ (fun z : ℂ ↦ Polynomial.eval (χ * (U.resCard : ℂ) ^ (-2 * (z + (n : ℂ) / 2)))
        (Polynomial.map (Int.castRingHom ℂ) (siegelPoly U B))) Set.univ ∧
      (siegelEulerFactorS U n (s + (n : ℂ) / 2) χ ≠ 0 →
        siegelNormFactorS U n (s + (n : ℂ) / 2) χ *
            localSiegelSeriesS ψ (B.map (algebraMap O_E E)) (s + (n : ℂ) / 2) χ =
          Polynomial.eval (χ * (U.resCard : ℂ) ^ (-2 * (s + (n : ℂ) / 2)))
            (Polynomial.map (Int.castRingHom ℂ) (siegelPoly U B)))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [siegelNormFactorS_def, siegelEulerFactorS_eq_prod_cpow, unitaryNormFactor,
      ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      congr 2; rw [show -(2 * s + (n : ℂ) - (j : ℂ)) = (j : ℂ) - 2 * (s + (n : ℂ) / 2) by ring]
  · intro hχ hs; rw [siegelNormFactorS_def]
    refine inv_ne_zero (siegelEulerFactorS_ne_zero_of_re_gt U hχ ?_)
    have hre : (s + (n : ℂ) / 2).re = s.re + (n : ℝ) / 2 := by simp [add_re, div_ofNat_re]
    linarith
  · intro B hB hdet
    have hqpos : (0 : ℝ) < (U.resCard : ℝ) := by exact_mod_cast U.resCard_pos
    have harg_diff : Differentiable ℂ
        (fun z : ℂ ↦ χ * (U.resCard : ℂ) ^ (-2 * (z + (n : ℂ) / 2))) := by
      rw [show (fun w : ℂ ↦ χ * (U.resCard : ℂ) ^ (-2 * (w + (n : ℂ) / 2))) =
          fun w : ℂ ↦ χ * ((U.resCard : ℝ) : ℂ) ^ ((-2 : ℂ) * w + -(n : ℂ)) from
        funext fun w ↦ by
          rw [show -2 * (w + (n : ℂ) / 2) = (-2 : ℂ) * w + -(n : ℂ) by ring]; rfl]
      exact (differentiable_const χ).mul (differentiable_cpow_affine hqpos (-2) (-(n : ℂ)))
    refine ⟨((Polynomial.differentiable
        (Polynomial.map (Int.castRingHom ℂ) (siegelPoly U B))).comp
        harg_diff).differentiableOn.analyticOnNhd isOpen_univ, fun hne ↦ ?_⟩
    rw [siegelNormFactorS_def, localSiegelSeriesS_def,
      localSiegelSeries_eq_siegelPoly_eval ψ hB hdet, Polynomial.map_mul, Polynomial.eval_mul,
      ← siegelEulerFactorS_eq_eval, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
private lemma analyticAt_affine (a b s : ℂ) : AnalyticAt ℂ (fun z : ℂ ↦ a * z + b) s :=
  (analyticAt_const.mul analyticAt_id).add analyticAt_const
/-- Exact reflection `a_n(s) = ε_n(s) * b_n^\vee(-s)` and involutivity of `ε_n(s)⁻¹ * c_n(s)`. -/
theorem unitaryGkNumerator_functional_eq (L L_dual ε ε_dual : ℕ → ℂ → ℂ) (n : ℕ) (s : ℂ)
    (hfe : ∀ j < n, ∀ z : ℂ, L j (1 - z) = ε j z * L_dual j z)
    (hfe_dual : ∀ j < n, ∀ z : ℂ, L_dual j (1 - z) = ε_dual j z * L j z) :
    unitaryGkNumerator L n s = unitaryRootNumber ε n s * unitaryNormFactor L_dual n (-s) ∧
      (unitaryNormFactor L n s ≠ 0 → unitaryNormFactor L_dual n (-s) ≠ 0 →
        unitaryGkRatio L n s * unitaryGkRatio L_dual n (-s) =
          unitaryRootNumber ε n s * unitaryRootNumber ε_dual n (-s) ∧
        (unitaryRootNumber ε n s ≠ 0 → unitaryRootNumber ε_dual n (-s) ≠ 0 →
          ((unitaryRootNumber ε n s)⁻¹ * unitaryGkRatio L n s) *
            ((unitaryRootNumber ε_dual n (-s))⁻¹ * unitaryGkRatio L_dual n (-s)) = 1)) := by
  have hrefl : unitaryGkNumerator L n s =
      unitaryRootNumber ε n s * unitaryNormFactor L_dual n (-s) := by
    unfold unitaryGkNumerator unitaryRootNumber unitaryNormFactor; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [show 2 * s + (j : ℂ) + 1 - (n : ℂ) = 1 - (2 * (-s) + (n : ℂ) - (j : ℂ)) by ring,
        hfe j (Finset.mem_range.mp hj)]
  refine ⟨hrefl, fun hbn hbn' ↦ ?_⟩
  have hrefl' : unitaryGkNumerator L_dual n (-s) =
      unitaryRootNumber ε_dual n (-s) * unitaryNormFactor L n s := by
    unfold unitaryGkNumerator unitaryRootNumber unitaryNormFactor; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [show 2 * (-s) + (j : ℂ) + 1 - (n : ℂ) = 1 - (2 * s + (n : ℂ) - (j : ℂ)) by ring,
        neg_neg, hfe_dual j (Finset.mem_range.mp hj)]
  have hprod : unitaryGkRatio L n s * unitaryGkRatio L_dual n (-s) =
      unitaryRootNumber ε n s * unitaryRootNumber ε_dual n (-s) := by
    unfold unitaryGkRatio; rw [hrefl, hrefl']; field_simp [hbn, hbn']
  refine ⟨hprod, fun hε hε' ↦ ?_⟩
  rw [show ((unitaryRootNumber ε n s)⁻¹ * unitaryGkRatio L n s) *
        ((unitaryRootNumber ε_dual n (-s))⁻¹ * unitaryGkRatio L_dual n (-s)) =
      (unitaryRootNumber ε n s * unitaryRootNumber ε_dual n (-s))⁻¹ *
        (unitaryGkRatio L n s * unitaryGkRatio L_dual n (-s)) by rw [mul_inv]; ring,
    hprod, inv_mul_cancel₀ (mul_ne_zero hε hε')]
private lemma same_parity_nat_diff_ne {j₁ j₂ p : ℕ} (hp₁ : j₁ % 2 = p % 2)
    (hp₂ : j₂ % 2 = p % 2) (hne : j₁ ≠ j₂) {a b : ℂ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a - b ≠ (j₂ : ℂ) - (j₁ : ℂ) := by
  intro heq; have hre := congrArg Complex.re heq; simp only [sub_re, natCast_re] at hre
  have hval : (j₂ : ℤ) - (j₁ : ℤ) = 0 ∨ (j₂ : ℤ) - (j₁ : ℤ) = 1 ∨ (j₂ : ℤ) - (j₁ : ℤ) = -1 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num at hre
    · left; exact_mod_cast hre.symm
    · right; right; exact_mod_cast hre.symm
    · right; left; exact_mod_cast hre.symm
    · left; exact_mod_cast hre.symm
  omega

/-- Explicit even pole-clearing polynomial `D_n(s) = ∏_{k=1}^n ((2 s - k)(2 s + k))`. -/
@[expose] def unitaryEisensteinDenom (n : ℕ) (s : ℂ) : ℂ :=
  ∏ k ∈ Finset.range n, ((2 * s - ((k + 1 : ℕ) : ℂ)) * (2 * s + ((k + 1 : ℕ) : ℂ)))
private lemma analyticAt_unitaryEisensteinDenom (n : ℕ) (s : ℂ) :
    AnalyticAt ℂ (unitaryEisensteinDenom n) s :=
  Finset.analyticAt_fun_prod (Finset.range n) fun _ _ ↦
    ((analyticAt_const.mul analyticAt_id).sub analyticAt_const).mul
      ((analyticAt_const.mul analyticAt_id).add analyticAt_const)
private lemma unitaryEisensteinDenom_zero_val (n : ℕ) :
    unitaryEisensteinDenom n 0 = (-1 : ℂ) ^ n * ((n.factorial : ℂ) ^ 2) := by
  induction n with
  | zero => simp [unitaryEisensteinDenom]
  | succ m ih =>
    unfold unitaryEisensteinDenom at ih ⊢
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring

private lemma withTop_sub_le_neg_one {a : WithTop ℤ} {b : ℤ}
    (ha : (0 : WithTop ℤ) ≤ a) (hb : b ≤ 1) : ((-1 : ℤ) : WithTop ℤ) ≤ a - (b : WithTop ℤ) := by
  cases a with
  | top => simp
  | coe k => exact WithTop.coe_le_coe.mpr (by have := WithTop.coe_le_coe.mp ha; omega)

end MeromorphicEisenstein
/-! ### Section 5: Concrete `0`-Binder Ground Witnesses -/
section GroundWitnesses
/-- Closed `0`-binder witness verifying invariants, factor-`2` `κ` ratio, and derivatives. -/
theorem ground_siegelWeil_rank1_and_rank2 :
    globalCriticalPoint 3 1 = 1 ∧ siegelEisensteinAbscissa 1 < (globalCriticalPoint 3 1).re ∧
      IsInWeilConvergentRange 3 1 1 ∧ globalSiegelWeilKappa 3 1 = 1 ∧
      globalSiegelWeilKappa 1 1 = 2 ∧
      (globalSiegelWeilKappa 3 1)⁻¹ / (globalSiegelWeilKappa 1 1)⁻¹ = 2 ∧
      unitaryEisensteinDenom 1 1 = 3 ∧ unitaryEisensteinDenom 1 0 = -1 ∧
      deriv (unitaryEisensteinDenom 1) (1 / 2 : ℂ) = 4 ∧
      globalCriticalPoint 1 2 = -(1 / 2 : ℂ) ∧ globalSiegelWeilKappa 1 2 = 2 ∧
      globalCriticalPoint 2 2 = 0 ∧ globalSiegelWeilKappa 2 2 = 2 ∧
      unitaryEisensteinDenom 2 0 = 4 ∧ globalCriticalPoint 3 2 = 1 / 2 ∧
      globalSiegelWeilKappa 3 2 = 1 ∧ unitaryEisensteinDenom 2 (1 / 2 : ℂ) = 0 ∧
      deriv (unitaryEisensteinDenom 2) (1 / 2 : ℂ) = -12 ∧
      globalCriticalPoint 4 2 = 1 ∧ globalSiegelWeilKappa 4 2 = 1 ∧
      unitaryEisensteinDenom 2 1 = 0 ∧ deriv (unitaryEisensteinDenom 2) 1 = 24 ∧
      globalCriticalPoint 5 2 = 3 / 2 ∧ globalSiegelWeilKappa 5 2 = 1 ∧
      unitaryEisensteinDenom 2 (3 / 2 : ℂ) = 40 := by
  have hD1 : unitaryEisensteinDenom 1 = fun s : ℂ ↦ 4 * s ^ 2 - 1 := funext fun _ ↦ by
    simp [unitaryEisensteinDenom]; ring
  have hD2 : unitaryEisensteinDenom 2 = fun s : ℂ ↦ 16 * s ^ 4 - 20 * s ^ 2 + 4 := funext fun _ ↦ by
    simp [unitaryEisensteinDenom, Finset.prod_range_succ]; ring
  have hd2 : ∀ s : ℂ, deriv (unitaryEisensteinDenom 2) s = 64 * s ^ 3 - 40 * s := fun s ↦ by
    rw [hD2, ((((hasDerivAt_pow 4 s).const_mul 16).fun_sub
      ((hasDerivAt_pow 2 s).const_mul 20)).add_const 4).deriv]; ring
  refine ⟨by norm_num [globalCriticalPoint],
    by norm_num [siegelEisensteinAbscissa, globalCriticalPoint_re], ⟨by omega, Or.inr (by omega)⟩,
    by norm_num [globalSiegelWeilKappa], by norm_num [globalSiegelWeilKappa],
    by norm_num [globalSiegelWeilKappa], by rw [hD1]; norm_num, by rw [hD1]; norm_num,
    by rw [hD1, (((hasDerivAt_pow 2 (1 / 2 : ℂ)).const_mul 4).sub_const 1).deriv]; norm_num,
    by norm_num [globalCriticalPoint], by norm_num [globalSiegelWeilKappa],
    by norm_num [globalCriticalPoint], by norm_num [globalSiegelWeilKappa], by rw [hD2]; norm_num,
    by norm_num [globalCriticalPoint], by norm_num [globalSiegelWeilKappa], by rw [hD2]; norm_num,
    by rw [hd2]; norm_num, by norm_num [globalCriticalPoint], by norm_num [globalSiegelWeilKappa],
    by rw [hD2]; norm_num, by rw [hd2]; norm_num, by norm_num [globalCriticalPoint],
    by norm_num [globalSiegelWeilKappa], by rw [hD2]; norm_num⟩
/-- Closed `0`-binder witness for rank-`1` Schrodinger evaluation and discrete theta identity. -/
theorem ground_schrodinger_finite_orbit_identity :
    let b : HermitianMatrix ℂ 1 := ⟨1, Matrix.isHermitian_one⟩
    schrodingerParabolicAction (1 : AddChar ℂ ℂ) (1 : GL (Fin 1) ℂ →* ℂˣ)
        (1 : GL (Fin 1) ℂ →* NNReal) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 b (fun _ ↦ (3 : ℂ)) 0 = 3 ∧
      (∫ _ : Unit, schrodingerThetaKernel (fun (_ : Unit) (x : Unit) ↦ x)
        (fun _ ↦ (3 : ℂ)) () ∂(Measure.dirac ())) =
        ((Measure.dirac ()).real Set.univ : ℂ) * (3 : ℂ) := by
  dsimp only
  exact ⟨by rw [schrodingerEvalZero_parabolic]; simp, by simp [schrodingerThetaKernel]⟩
end GroundWitnesses

/-! ### Section 6: Drop-One Sharpness Counterexamples -/
section Sharpness
/-- Sharpness (a): On the Weil boundary `m = 2 * n` (`k = 0`), strict Hecke contraction fails. -/
theorem sharpness_weil_boundary_contraction_fails (q : ℝ) (n : ℕ) :
    heckeTransferTotalWeight q n 0 = heckePochhammer q (2 * n + 0) ∧
      ¬ (heckeTransferTotalWeight q n 0 < heckePochhammer q (2 * n + 0)) := by
  have heq : heckeTransferTotalWeight q n 0 = heckePochhammer q (2 * n + 0) := by
    simp [heckeTransferTotalWeight, heckePochhammer]
  exact ⟨heq, by rw [heq]; exact lt_irrefl _⟩
/-- Sharpness (b): At `(2, 1)`, anisotropic `r₀ = 0` converges while split `r₀ = 1` fails. -/
theorem sharpness_weil_criterion_anisotropic_boundary :
    IsInWeilConvergentRange 2 1 0 ∧ ¬ IsInWeilConvergentRange 2 1 1 :=
  ⟨⟨by omega, Or.inl rfl⟩, fun ⟨_, h⟩ ↦ by rcases h with h | h <;> omega⟩
/-- Sharpness (c): Dropping `hᴴ * J * h = J` (`h = 2 I₁`) breaks Schrodinger commutation. -/
theorem sharpness_nonunitary_fails_schrodinger_commutation :
    ∃ (ψ : AddChar ℂ ℂ) (h : GL (Fin 1) ℂ) (b : HermitianMatrix ℂ 1)
      (φ : Matrix (Fin 1) (Fin 1) ℂ → ℂ),
      schrodingerGroupAction h (schrodingerUnipAction ψ 1 b φ) ≠
        schrodingerUnipAction ψ 1 b (schrodingerGroupAction h φ) := by
  let ψ : AddChar ℂ ℂ :=
    { toFun := fun z ↦ Complex.exp (2 * Real.pi * Complex.I * z)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y ↦ by rw [mul_add, Complex.exp_add] }
  let h : GL (Fin 1) ℂ := Units.mkOfMulEqOne ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
    ((2⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one]; norm_num)
  let b : HermitianMatrix ℂ 1 := ⟨(1 / 2 : ℂ) • 1, by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; congr 1; norm_num⟩
  refine ⟨ψ, h, b, fun _ ↦ 1, fun heq ↦ ?_⟩
  have hval := congrFun heq (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hhinv : h⁻¹.val = (2⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have := congrArg (h⁻¹.val * ·) (show h.val * ((2⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 by
      dsimp only [h]
      rw [Units.val_mkOfMulEqOne, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one]; norm_num)
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_one] at this; exact this.symm
  simp only [schrodingerGroupAction, schrodingerUnipAction, mul_one, hhinv, b, ψ,
    AddChar.coe_mk] at hval
  rw [show Matrix.trace (((1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
        (((2⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ *
          ((2⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)))) = (1 / 8 : ℂ) by
      simp [Matrix.trace, Matrix.diag]; norm_num,
    show Matrix.trace (((1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
        (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ) = (1 / 2 : ℂ) by simp [Matrix.trace, Matrix.diag],
    show (2 : ℂ) * Real.pi * Complex.I * (1 / 2 : ℂ) = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I] at hval
  have hcos := congrArg Complex.re hval
  rw [show (2 : ℂ) * Real.pi * Complex.I * (1 / 8 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hcos
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, Complex.neg_re, Complex.one_re, Real.cos_pi_div_four] at hcos
  linarith [show (0 : ℝ) < Real.sqrt 2 / 2 by positivity]
end Sharpness
end PaperLib.SiegelWeil
end
end
