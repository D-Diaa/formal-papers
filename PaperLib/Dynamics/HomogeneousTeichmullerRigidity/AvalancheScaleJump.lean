module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.BjaAvalanche

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Cocycle Scale-Jumping via the Avalanche Principle

Combines the deterministic Goldstein–Schlag Avalanche Principle (`bja_avalanche_principle`) with
finite-scale large deviation estimates (LDT) to obtain the Bourgain–Goldstein–Schlag scale-jumping
inequality for finite-scale Lyapunov averages of continuous $1$-periodic
$\mathrm{SL}(2, \mathbb{C})$ cocycles.

## Main declarations

- `qpLogNormAvg`: finite-scale average $L_N(\alpha, A) = \frac{1}{N}\int_0^1 \log\|M_N(x)\|\,dx$.
- `qpLogNormAvg_def`, `qpLogNormAvg_nonneg`, `log_norm_qpIterate_le_mul`, `qpLogNormAvg_le`:
  basic identities and uniform bounds for `qpLogNormAvg`.
- `avalanche_scale_jump`: given LDT at scales $N$ and $2N$ with deviation $\gamma / 20$ and bad
  measure $\le \delta$, together with $L_N \ge \gamma$ and $L_N - L_{2N} \le \gamma / 20$,
  $$|L_{mN} + L_N - 2 L_{2N}| \le \frac{2 M}{m} + \frac{14}{N \exp(\frac{3}{4} N \gamma)} +
    4 m M \delta.$$
-/

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator ENNReal
open Filter MeasureTheory Set Topology

namespace Dynamics

public section

local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ

/-! ### 1. Finite-Scale Lyapunov Averages and Basic Bounds -/

/-- Finite-scale Lyapunov average $L_N(\alpha, A) = \frac{1}{N} \int_0^1 \log \|M_N(x)\|\,dx$. -/
@[expose] noncomputable def qpLogNormAvg (α : ℝ) (A : ℝ → SL2ℂ) (N : ℕ) : ℝ :=
  (∫ x in (0 : ℝ)..1, Real.log ‖(TransferCocycle.qpIterate α A (N : ℤ) x : Mat2ℂ)‖) / (N : ℝ)

lemma qpLogNormAvg_def (α : ℝ) (A : ℝ → SL2ℂ) (N : ℕ) :
    qpLogNormAvg α A N =
      (∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.qpIterate α A (N : ℤ) x : Mat2ℂ)‖) / (N : ℝ) := rfl

lemma qpLogNormAvg_nonneg (α : ℝ) (A : ℝ → SL2ℂ) (N : ℕ) :
    0 ≤ qpLogNormAvg α A N := by
  rw [qpLogNormAvg_def]
  refine div_nonneg ?_ (Nat.cast_nonneg N)
  refine intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ ?_
  exact Real.log_nonneg (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)

lemma log_norm_qpIterate_le_mul (α : ℝ) {A : ℝ → SL2ℂ} {M : ℝ}
    (hbound : ∀ x, Real.log ‖(A x : Mat2ℂ)‖ ≤ M) (N : ℕ) (x : ℝ) :
    Real.log ‖(TransferCocycle.qpIterate α A (N : ℤ) x : Mat2ℂ)‖ ≤ (N : ℝ) * M := by
  induction N with
  | zero =>
    have h1 : ‖((1 : SL2ℂ) : Mat2ℂ)‖ = 1 := by
      rw [Matrix.SpecialLinearGroup.coe_one,
        ← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) 1]
      have hid : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (1 : Mat2ℂ) =
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
        ext v i; simp
      rw [hid, ContinuousLinearMap.norm_id]
    rw [Nat.cast_zero, TransferCocycle.qpIterate_zero, h1, Real.log_one]
    simp
  | succ k ih =>
    have hcoc := TransferCocycle.qpIterate_add α A 1 (k : ℤ) x
    rw [show (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hcoc
    rw [hcoc, TransferCocycle.qpIterate_one, Matrix.SpecialLinearGroup.coe_mul]
    have hpos1 : 0 < ‖(A (x + (k : ℤ) * α) : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have hpos2 : 0 < ‖(TransferCocycle.qpIterate α A (k : ℤ) x : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have hpos12 : 0 < ‖((A (x + (k : ℤ) * α) : Mat2ℂ) *
        (TransferCocycle.qpIterate α A (k : ℤ) x : Mat2ℂ))‖ := by
      rw [← Matrix.SpecialLinearGroup.coe_mul]
      exact lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have hsub : Real.log ‖((A (x + (k : ℤ) * α) : Mat2ℂ) *
        (TransferCocycle.qpIterate α A (k : ℤ) x : Mat2ℂ))‖ ≤
        Real.log ‖(A (x + (k : ℤ) * α) : Mat2ℂ)‖ +
          Real.log ‖(TransferCocycle.qpIterate α A (k : ℤ) x : Mat2ℂ)‖ := by
      rw [← Real.log_mul hpos1.ne' hpos2.ne']
      exact Real.log_le_log hpos12 (Matrix.l2_opNorm_mul _ _)
    have hstep := hbound (x + (k : ℤ) * α)
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith

lemma qpLogNormAvg_le (α : ℝ) {A : ℝ → SL2ℂ} (hA : Continuous A) {M : ℝ}
    (hbound : ∀ x, Real.log ‖(A x : Mat2ℂ)‖ ≤ M) {N : ℕ} (hN : 1 ≤ N) :
    qpLogNormAvg α A N ≤ M := by
  rw [qpLogNormAvg_def]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ hN_pos]
  have hint :=
    (TransferCocycle.continuous_log_norm_qpIterate α hA N).intervalIntegrable (μ := volume) 0 1
  calc ∫ x in (0 : ℝ)..1, Real.log ‖(TransferCocycle.qpIterate α A (N : ℤ) x : Mat2ℂ)‖
      ≤ ∫ _ in (0 : ℝ)..1, (N : ℝ) * M :=
        intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
          fun x _ ↦ log_norm_qpIterate_le_mul α hbound N x
    _ = M * (N : ℝ) := by simp [mul_comm]

/-! ### 2. Block Product Identity and Periodic Measure Translation -/

private lemma qpIterate_block_prod (α : ℝ) (A : ℝ → SL2ℂ) (N : ℕ) (x : ℝ) :
    ∀ k : ℕ, matPrefixProd (fun j ↦ TransferCocycle.qpIterate α A (N : ℤ) (x + (j * N : ℕ) * α)) k =
      TransferCocycle.qpIterate α A ((k * N : ℕ) : ℤ) x
  | 0 => by simp [matPrefixProd_zero, TransferCocycle.qpIterate_zero]
  | k + 1 => by
    rw [matPrefixProd_succ, qpIterate_block_prod α A N x k]
    have hcoc := TransferCocycle.qpIterate_add α A (N : ℤ) ((k * N : ℕ) : ℤ) x
    have hcast : (N : ℤ) + ((k * N : ℕ) : ℤ) = (((k + 1) * N : ℕ) : ℤ) := by
      push_cast; ring
    have harg : x + (((k * N : ℕ) : ℤ) : ℝ) * α = x + ((k * N : ℕ) : ℝ) * α := by
      push_cast; rfl
    rw [hcast, harg] at hcoc
    exact hcoc.symm

private lemma periodic_log_norm_qpIterate {α : ℝ} {A : ℝ → SL2ℂ}
    (hper : Function.Periodic A 1) (N : ℕ) :
    Function.Periodic (fun x : ℝ ↦
      Real.log ‖(TransferCocycle.qpIterate α A (N : ℤ) x : Mat2ℂ)‖) 1 := by
  intro x
  have hiter : ∀ k : ℕ,
      TransferCocycle.qpIterate α A (k : ℤ) (x + 1) =
        TransferCocycle.qpIterate α A (k : ℤ) x := by
    intro k
    induction k with
    | zero => simp [TransferCocycle.qpIterate_zero]
    | succ k ih =>
      have h1 := TransferCocycle.qpIterate_add α A 1 (k : ℤ) (x + 1)
      have h2 := TransferCocycle.qpIterate_add α A 1 (k : ℤ) x
      rw [show (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at h1 h2
      rw [h1, h2, ih, TransferCocycle.qpIterate_one, TransferCocycle.qpIterate_one]
      have harg : x + 1 + (k : ℤ) * α = (x + (k : ℤ) * α) + 1 := by ring
      rw [harg, hper]
  dsimp only
  rw [hiter N]

private lemma volume_Ioc_preimage_add_le_of_periodic {S : Set ℝ}
    (hS : ∀ x, x + 1 ∈ S ↔ x ∈ S) (c : ℝ) :
    volume (Ioc (0 : ℝ) 1 ∩ {x | x + c ∈ S}) ≤ volume (Ioc (0 : ℝ) 1 ∩ S) := by
  have hSint : ∀ (k : ℤ) (x : ℝ), x + (k : ℝ) ∈ S ↔ x ∈ S := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have h1 : x + ((n + 1 : ℤ) : ℝ) = (x + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
      rw [h1, hS, ih]
    | pred n ih =>
      intro x
      have h := ih (x - 1)
      have h1 : x - 1 + ((-n : ℤ) : ℝ) = x + ((-n - 1 : ℤ) : ℝ) := by push_cast; ring
      have h2 : x - 1 ∈ S ↔ x ∈ S := by
        have := hS (x - 1)
        rw [sub_add_cancel] at this
        exact this.symm
      exact (by rwa [h1] at h : x + ((-n - 1 : ℤ) : ℝ) ∈ S ↔ x - 1 ∈ S).trans h2
  have hshift1 : Ioc (0 : ℝ) 1 ∩ {x | x + c ∈ S} = (fun x ↦ x + c) ⁻¹' (Ioc c (c + 1) ∩ S) := by
    ext x; simp [Set.mem_Ioc]
  rw [hshift1, measure_preimage_add_right]
  set k : ℤ := ⌊c⌋
  set a : ℝ := (k : ℝ) + 1
  set t : ℝ := c - (k : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le c)
  have ht1 : t < 1 := by
    have : c < (k : ℝ) + 1 := Int.lt_floor_add_one c
    dsimp [t]; linarith
  have hsub : Ioc c (c + 1) ∩ S ⊆ (Ioc c a ∩ S) ∪ (Ioc a (c + 1) ∩ S) := by
    intro y ⟨hy, hyS⟩
    by_cases hya : y ≤ a
    · exact Or.inl ⟨⟨hy.1, hya⟩, hyS⟩
    · exact Or.inr ⟨⟨lt_of_not_ge hya, hy.2⟩, hyS⟩
  have hpart1 : volume (Ioc c a ∩ S) = volume (Ioc t 1 ∩ S) := by
    have heq : Ioc t 1 ∩ S = (fun y ↦ y + (k : ℝ)) ⁻¹' (Ioc c a ∩ S) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioc, hSint k y]
      constructor
      · rintro ⟨⟨h1, h2⟩, hyS⟩
        refine ⟨⟨?_, ?_⟩, hyS⟩
        · dsimp [t] at h1; linarith
        · dsimp [a]; linarith
      · rintro ⟨⟨h1, h2⟩, hyS⟩
        refine ⟨⟨?_, ?_⟩, hyS⟩
        · dsimp [t]; linarith
        · dsimp [a] at h2; linarith
    rw [heq, measure_preimage_add_right]
  have hpart2 : volume (Ioc a (c + 1) ∩ S) = volume (Ioc (0 : ℝ) t ∩ S) := by
    have heq : Ioc (0 : ℝ) t ∩ S = (fun y ↦ y + ((k + 1 : ℤ) : ℝ)) ⁻¹' (Ioc a (c + 1) ∩ S) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioc, hSint (k + 1) y]
      push_cast
      constructor
      · rintro ⟨⟨h1, h2⟩, hyS⟩
        refine ⟨⟨?_, ?_⟩, hyS⟩
        · dsimp [a]; linarith
        · dsimp [t] at h2; linarith
      · rintro ⟨⟨h1, h2⟩, hyS⟩
        refine ⟨⟨?_, ?_⟩, hyS⟩
        · dsimp [a] at h1; linarith
        · dsimp [t]; linarith
    rw [heq, measure_preimage_add_right]
  have hsplit : volume (Ioc (0 : ℝ) t ∩ S) + volume (Ioc t 1 ∩ S) = volume (Ioc (0 : ℝ) 1 ∩ S) := by
    have hcar := measure_inter_add_sdiff (μ := volume) (Ioc (0 : ℝ) 1 ∩ S)
      (measurableSet_Ioc (a := (0 : ℝ)) (b := t))
    have hleft : (Ioc (0 : ℝ) 1 ∩ S) ∩ Ioc (0 : ℝ) t = Ioc (0 : ℝ) t ∩ S := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨h0, _⟩, hyS⟩, ⟨_, hyt⟩⟩; exact ⟨⟨h0, hyt⟩, hyS⟩
      · rintro ⟨⟨h0, hyt⟩, hyS⟩; exact ⟨⟨⟨h0, hyt.trans ht1.le⟩, hyS⟩, ⟨h0, hyt⟩⟩
    have hright : (Ioc (0 : ℝ) 1 ∩ S) \ Ioc (0 : ℝ) t = Ioc t 1 ∩ S := by
      ext y; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioc, not_and, not_le]
      constructor
      · rintro ⟨⟨⟨h0, h1⟩, hyS⟩, hnot⟩; exact ⟨⟨hnot h0, h1⟩, hyS⟩
      · rintro ⟨⟨hyt, h1⟩, hyS⟩
        exact ⟨⟨⟨lt_of_le_of_lt ht0 hyt, h1⟩, hyS⟩, fun _ ↦ hyt⟩
    rw [hleft, hright] at hcar
    exact hcar
  calc volume (Ioc c (c + 1) ∩ S)
      ≤ volume ((Ioc c a ∩ S) ∪ (Ioc a (c + 1) ∩ S)) := measure_mono hsub
    _ ≤ volume (Ioc c a ∩ S) + volume (Ioc a (c + 1) ∩ S) := measure_union_le _ _
    _ = volume (Ioc t 1 ∩ S) + volume (Ioc (0 : ℝ) t ∩ S) := by rw [hpart1, hpart2]
    _ = volume (Ioc (0 : ℝ) 1 ∩ S) := by rw [add_comm, hsplit]

/-! ### 3. Cocycle Scale-Jumping Theorem -/

/-- **Avalanche Principle Scale-Jumping Theorem**: for a continuous $1$-periodic
$\mathrm{SL}(2, \mathbb{C})$ cocycle $A$ with $\log \|A(x)\| \le M$, if at scales $N$ and $2N$
the finite-scale Lyapunov averages satisfy $L_N \ge \gamma > 0$, $L_N - L_{2N} \le \gamma / 20$,
$\exp(\frac{3}{4} N \gamma) \ge 16$, and both scales satisfy a large-deviation estimate with
threshold $\gamma / 20$ and bad-set measure at most $\delta$, then for every $m \ge 2$,
$$|L_{mN}(\alpha, A) + L_N(\alpha, A) - 2 L_{2N}(\alpha, A)| \le
  \frac{2 M}{m} + \frac{14}{N \exp(\frac{3}{4} N \gamma)} + 4 m M \delta.$$ -/
theorem avalanche_scale_jump {α : ℝ} {A : ℝ → SL2ℂ} (hA : Continuous A)
    (hper : Function.Periodic A 1) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x, Real.log ‖(A x : Mat2ℂ)‖ ≤ M)
    {N m : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {γ : ℝ} (hγ : 0 < γ) (hμ_ge : 16 ≤ Real.exp ((3 / 4 : ℝ) * (N : ℝ) * γ))
    (hLN : γ ≤ qpLogNormAvg α A N)
    (hL2N : qpLogNormAvg α A N - qpLogNormAvg α A (2 * N) ≤ γ / 20)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hldt_N : volume (Ioc (0 : ℝ) 1 ∩ {x : ℝ |
      |Real.log ‖(TransferCocycle.qpIterate α A (N : ℤ) x : Mat2ℂ)‖ / (N : ℝ) -
        qpLogNormAvg α A N| > γ / 20}) ≤ ENNReal.ofReal δ)
    (hldt_2N : volume (Ioc (0 : ℝ) 1 ∩ {x : ℝ |
      |Real.log ‖(TransferCocycle.qpIterate α A ((2 * N : ℕ) : ℤ) x : Mat2ℂ)‖ /
        ((2 * N : ℕ) : ℝ) - qpLogNormAvg α A (2 * N)| > γ / 20}) ≤ ENNReal.ofReal δ) :
    |qpLogNormAvg α A (m * N) + qpLogNormAvg α A N - 2 * qpLogNormAvg α A (2 * N)| ≤
      2 * M / (m : ℝ) + 14 / ((N : ℝ) * Real.exp ((3 / 4 : ℝ) * (N : ℝ) * γ)) +
        4 * (m : ℝ) * M * δ := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set μ : ℝ := Real.exp ((3 / 4 : ℝ) * (N : ℝ) * γ)
  have hμ_pos : 0 < μ := Real.exp_pos _
  have hlogμ : Real.log μ = (3 / 4 : ℝ) * (N : ℝ) * γ := Real.log_exp _
  set L_N : ℝ := qpLogNormAvg α A N
  set L_2N : ℝ := qpLogNormAvg α A (2 * N)
  set L_mN : ℝ := qpLogNormAvg α A (m * N)
  let f : ℕ → ℝ → ℝ := fun r x ↦
    Real.log ‖(TransferCocycle.qpIterate α A (r : ℤ) x : Mat2ℂ)‖
  have hf_cont : ∀ r, Continuous (f r) := fun r ↦
    TransferCocycle.continuous_log_norm_qpIterate α hA r
  have hf_per : ∀ r, Function.Periodic (f r) 1 := fun r ↦
    periodic_log_norm_qpIterate hper r
  have hf_nonneg : ∀ r x, 0 ≤ f r x := fun r x ↦
    Real.log_nonneg (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
  have hf_le : ∀ r x, f r x ≤ (r : ℝ) * M := fun r x ↦
    log_norm_qpIterate_le_mul α hbound r x
  let F : ℝ → ℝ := fun x ↦
    f (m * N) x + (∑ k ∈ Finset.Ico 1 (m - 1), f N (x + (k * N : ℕ) * α)) -
      (∑ k ∈ Finset.range (m - 1), f (2 * N) (x + (k * N : ℕ) * α))
  have hsum_cont : ∀ (s : Finset ℕ) (r : ℕ),
      Continuous (fun x ↦ ∑ k ∈ s, f r (x + (k * N : ℕ) * α)) := by
    intro s r
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact ((hf_cont r).comp (continuous_id.add continuous_const)).add ih
  have hF_cont : Continuous F :=
    ((hf_cont (m * N)).add (hsum_cont _ N)).sub (hsum_cont _ (2 * N))
  have hF_int : ∫ x in (0 : ℝ)..1, F x =
      (m : ℝ) * (N : ℝ) * L_mN + ((m - 2 : ℕ) : ℝ) * (N : ℝ) * L_N -
        ((m - 1 : ℕ) : ℝ) * (2 * (N : ℝ)) * L_2N := by
    have hshift : ∀ (r : ℕ) (c : ℝ),
        ∫ x in (0 : ℝ)..1, f r (x + c) = ∫ x in (0 : ℝ)..1, f r x := by
      intro r c
      have hper := (hf_per r).intervalIntegral_add_eq c 0
      rw [zero_add] at hper
      rw [intervalIntegral.integral_comp_add_right (f := f r) c (a := (0 : ℝ)) (b := 1),
        zero_add, add_comm (1 : ℝ) c]
      exact hper
    have hint_f : ∀ (r : ℕ) (c : ℝ),
        IntervalIntegrable (fun x ↦ f r (x + c)) volume 0 1 := fun r c ↦
      ((hf_cont r).comp (continuous_id.add continuous_const)).intervalIntegrable 0 1
    have hint_s1 : IntervalIntegrable
        (fun x ↦ ∑ k ∈ Finset.Ico 1 (m - 1), f N (x + (k * N : ℕ) * α)) volume 0 1 :=
      (hsum_cont _ N).intervalIntegrable 0 1
    have hint_s2 : IntervalIntegrable
        (fun x ↦ ∑ k ∈ Finset.range (m - 1), f (2 * N) (x + (k * N : ℕ) * α)) volume 0 1 :=
      (hsum_cont _ (2 * N)).intervalIntegrable 0 1
    have h1 : ∫ x in (0 : ℝ)..1, F x =
        (∫ x in (0 : ℝ)..1, f (m * N) x) +
          (∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.Ico 1 (m - 1), f N (x + (k * N : ℕ) * α)) -
          (∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range (m - 1), f (2 * N) (x + (k * N : ℕ) * α)) := by
      dsimp only [F]
      rw [intervalIntegral.integral_sub ((hf_cont (m * N)).intervalIntegrable 0 1 |>.add hint_s1)
            hint_s2,
          intervalIntegral.integral_add ((hf_cont (m * N)).intervalIntegrable 0 1) hint_s1]
    rw [h1, intervalIntegral.integral_finsetSum fun k _ ↦ hint_f N _,
      intervalIntegral.integral_finsetSum fun k _ ↦ hint_f (2 * N) _]
    have hs1 : ∑ k ∈ Finset.Ico 1 (m - 1), ∫ x in (0 : ℝ)..1, f N (x + (k * N : ℕ) * α) =
        ((m - 2 : ℕ) : ℝ) * (∫ x in (0 : ℝ)..1, f N x) := by
      simp_rw [hshift N]
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have : m - 1 - 1 = m - 2 := by omega
      rw [this]
    have hs2 : ∑ k ∈ Finset.range (m - 1), ∫ x in (0 : ℝ)..1, f (2 * N) (x + (k * N : ℕ) * α) =
        ((m - 1 : ℕ) : ℝ) * (∫ x in (0 : ℝ)..1, f (2 * N) x) := by
      simp_rw [hshift (2 * N)]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hs1, hs2]
    have hLmN : ∫ x in (0 : ℝ)..1, f (m * N) x = (m : ℝ) * (N : ℝ) * L_mN := by
      dsimp only [L_mN, qpLogNormAvg, f]
      rw [show ((m * N : ℕ) : ℝ) = (m : ℝ) * (N : ℝ) by push_cast; rfl]
      field_simp [hm_pos.ne', hN_pos.ne']
    have hLN_eq : ∫ x in (0 : ℝ)..1, f N x = (N : ℝ) * L_N := by
      dsimp only [L_N, qpLogNormAvg, f]
      field_simp [hN_pos.ne']
    have hL2N_eq : ∫ x in (0 : ℝ)..1, f (2 * N) x = 2 * (N : ℝ) * L_2N := by
      dsimp only [L_2N, qpLogNormAvg, f]
      rw [show ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) by push_cast; rfl]
      field_simp [hN_pos.ne']
    rw [hLmN, hLN_eq, hL2N_eq]; ring
  set BN : Set ℝ := {x : ℝ | |f N x / (N : ℝ) - L_N| > γ / 20}
  set B2N : Set ℝ := {x : ℝ | |f (2 * N) x / ((2 * N : ℕ) : ℝ) - L_2N| > γ / 20}
  have hBN_per : ∀ x, x + 1 ∈ BN ↔ x ∈ BN := fun x ↦ by
    simp only [BN, Set.mem_ofPred_eq, hf_per N x]
  have hB2N_per : ∀ x, x + 1 ∈ B2N ↔ x ∈ B2N := fun x ↦ by
    simp only [B2N, Set.mem_ofPred_eq, hf_per (2 * N) x]
  have hBN_open : IsOpen BN :=
    isOpen_lt continuous_const (((hf_cont N).div_const _).sub continuous_const).abs
  have hB2N_open : IsOpen B2N :=
    isOpen_lt continuous_const (((hf_cont (2 * N)).div_const _).sub continuous_const).abs
  set B : Set ℝ :=
    (⋃ k ∈ Finset.range m, {x : ℝ | x + (k * N : ℕ) * α ∈ BN}) ∪
      (⋃ k ∈ Finset.range (m - 1), {x : ℝ | x + (k * N : ℕ) * α ∈ B2N})
  have hB_meas : MeasurableSet B := by
    refine MeasurableSet.union ?_ ?_
    · exact Finset.measurableSet_biUnion _ fun k _ ↦
        (hBN_open.preimage (continuous_id.add continuous_const)).measurableSet
    · exact Finset.measurableSet_biUnion _ fun k _ ↦
        (hB2N_open.preimage (continuous_id.add continuous_const)).measurableSet
  have hB_vol : volume (Ioc (0 : ℝ) 1 ∩ B) ≤ ENNReal.ofReal ((2 * (m : ℝ)) * δ) := by
    have hsub : Ioc (0 : ℝ) 1 ∩ B =
        (⋃ k ∈ Finset.range m, Ioc (0 : ℝ) 1 ∩ {x : ℝ | x + (k * N : ℕ) * α ∈ BN}) ∪
          (⋃ k ∈ Finset.range (m - 1),
            Ioc (0 : ℝ) 1 ∩ {x : ℝ | x + (k * N : ℕ) * α ∈ B2N}) := by
      dsimp only [B]
      rw [Set.inter_union_distrib_left, Set.inter_iUnion₂, Set.inter_iUnion₂]
    rw [hsub]
    have h1 : volume (⋃ k ∈ Finset.range m,
        Ioc (0 : ℝ) 1 ∩ {x : ℝ | x + (k * N : ℕ) * α ∈ BN}) ≤
        (m : ℝ≥0∞) * ENNReal.ofReal δ := by
      calc volume (⋃ k ∈ Finset.range m,
              Ioc (0 : ℝ) 1 ∩ {x : ℝ | x + (k * N : ℕ) * α ∈ BN})
          ≤ ∑ k ∈ Finset.range m,
              volume (Ioc (0 : ℝ) 1 ∩ {x : ℝ | x + (k * N : ℕ) * α ∈ BN}) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _k ∈ Finset.range m, ENNReal.ofReal δ :=
            Finset.sum_le_sum fun k _ ↦
              (volume_Ioc_preimage_add_le_of_periodic hBN_per _).trans hldt_N
        _ = (m : ℝ≥0∞) * ENNReal.ofReal δ := by simp
    have h2 : volume (⋃ k ∈ Finset.range (m - 1),
        Ioc (0 : ℝ) 1 ∩ {x : ℝ | x + (k * N : ℕ) * α ∈ B2N}) ≤
        ((m - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ := by
      calc volume (⋃ k ∈ Finset.range (m - 1),
              Ioc (0 : ℝ) 1 ∩ {x : ℝ | x + (k * N : ℕ) * α ∈ B2N})
          ≤ ∑ k ∈ Finset.range (m - 1),
              volume (Ioc (0 : ℝ) 1 ∩ {x : ℝ | x + (k * N : ℕ) * α ∈ B2N}) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _k ∈ Finset.range (m - 1), ENNReal.ofReal δ :=
            Finset.sum_le_sum fun k _ ↦
              (volume_Ioc_preimage_add_le_of_periodic hB2N_per _).trans hldt_2N
        _ = ((m - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ := by simp
    calc volume ((⋃ k ∈ Finset.range m,
              Ioc (0 : ℝ) 1 ∩ {x : ℝ | x + (k * N : ℕ) * α ∈ BN}) ∪
            (⋃ k ∈ Finset.range (m - 1),
              Ioc (0 : ℝ) 1 ∩ {x : ℝ | x + (k * N : ℕ) * α ∈ B2N}))
        ≤ (m : ℝ≥0∞) * ENNReal.ofReal δ + ((m - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ :=
          (measure_union_le _ _).trans (add_le_add h1 h2)
      _ ≤ (m : ℝ≥0∞) * ENNReal.ofReal δ + (m : ℝ≥0∞) * ENNReal.ofReal δ := by
          gcongr; exact_mod_cast Nat.sub_le m 1
      _ = ENNReal.ofReal ((2 * (m : ℝ)) * δ) := by
          rw [← two_mul, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ)),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_natCast, mul_assoc]
  have hF_good : ∀ x, x ∉ B → |F x| ≤ 14 * (m : ℝ) / μ := by
    intro x hx
    let blk : ℕ → SL2ℂ := fun j ↦
      TransferCocycle.qpIterate α A (N : ℤ) (x + (j * N : ℕ) * α)
    have hblk_pair : ∀ j, blk (j + 1) * blk j =
        TransferCocycle.qpIterate α A ((2 * N : ℕ) : ℤ) (x + (j * N : ℕ) * α) := by
      intro j
      dsimp only [blk]
      have hcoc := TransferCocycle.qpIterate_add α A (N : ℤ) (N : ℤ) (x + (j * N : ℕ) * α)
      have h1 : (N : ℤ) + (N : ℤ) = ((2 * N : ℕ) : ℤ) := by push_cast; ring
      have h2 : x + (j * N : ℕ) * α + (N : ℤ) * α = x + ((j + 1) * N : ℕ) * α := by
        push_cast; ring
      rw [h1, h2] at hcoc
      exact hcoc.symm
    have hgood_N : ∀ i < m, |f N (x + (i * N : ℕ) * α) / (N : ℝ) - L_N| ≤ γ / 20 := by
      intro i hi
      by_contra hlt
      push Not at hlt
      exact hx (Or.inl (Set.mem_biUnion (Finset.mem_range.mpr hi) hlt))
    have hgood_2N : ∀ i < m - 1,
        |f (2 * N) (x + (i * N : ℕ) * α) / ((2 * N : ℕ) : ℝ) - L_2N| ≤ γ / 20 := by
      intro i hi
      by_contra hlt
      push Not at hlt
      exact hx (Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hi) hlt))
    have hnorm : ∀ i < m, μ ≤ ‖(blk i : Mat2ℂ)‖ := by
      intro i hi
      have hg := (abs_le.mp (hgood_N i hi)).1
      have hlog_ge : (3 / 4 : ℝ) * (N : ℝ) * γ ≤ f N (x + (i * N : ℕ) * α) := by
        have h1 : (19 / 20 : ℝ) * γ ≤ f N (x + (i * N : ℕ) * α) / (N : ℝ) := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 hN_pos.le
        rw [div_mul_cancel₀ _ hN_pos.ne'] at h2
        nlinarith
      have hpos_blk : 0 < ‖(blk i : Mat2ℂ)‖ :=
        lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
      exact (Real.log_le_log_iff hμ_pos hpos_blk).mp (by rwa [hlogμ])
    have hangle : ∀ i < m - 1,
        Real.log ‖(blk (i + 1) : Mat2ℂ)‖ + Real.log ‖(blk i : Mat2ℂ)‖ - (1 / 2) * Real.log μ ≤
          Real.log ‖((blk (i + 1) * blk i : SL2ℂ) : Mat2ℂ)‖ := by
      intro i hi
      have hg1 := (abs_le.mp (hgood_N i (by omega))).2
      have hg2 := (abs_le.mp (hgood_N (i + 1) (by omega))).2
      have hg12 := (abs_le.mp (hgood_2N i hi)).1
      have h1 : f N (x + (i * N : ℕ) * α) ≤ (N : ℝ) * (L_N + γ / 20) := by
        have := mul_le_mul_of_nonneg_right (by linarith :
          f N (x + (i * N : ℕ) * α) / (N : ℝ) ≤ L_N + γ / 20) hN_pos.le
        rw [div_mul_cancel₀ _ hN_pos.ne'] at this
        linarith
      have h2 : f N (x + ((i + 1) * N : ℕ) * α) ≤ (N : ℝ) * (L_N + γ / 20) := by
        have := mul_le_mul_of_nonneg_right (by linarith :
          f N (x + ((i + 1) * N : ℕ) * α) / (N : ℝ) ≤ L_N + γ / 20) hN_pos.le
        rw [div_mul_cancel₀ _ hN_pos.ne'] at this
        linarith
      have h12 : 2 * (N : ℝ) * (L_2N - γ / 20) ≤ f (2 * N) (x + (i * N : ℕ) * α) := by
        have h2N_pos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_right (by linarith :
          L_2N - γ / 20 ≤ f (2 * N) (x + (i * N : ℕ) * α) / ((2 * N : ℕ) : ℝ)) h2N_pos.le
        rw [div_mul_cancel₀ _ h2N_pos.ne'] at this
        have hcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; rfl
        rw [hcast] at this; linarith
      rw [hblk_pair i, hlogμ]
      change f N (x + ((i + 1) * N : ℕ) * α) + f N (x + (i * N : ℕ) * α) -
          1 / 2 * (3 / 4 * (N : ℝ) * γ) ≤
        f (2 * N) (x + (i * N : ℕ) * α)
      nlinarith
    have hav := bja_avalanche_principle hm hμ_ge hnorm hangle
    have hF_eq : F x =
        Real.log ‖(matPrefixProd blk m : Mat2ℂ)‖ +
          (∑ k ∈ Finset.Ico 1 (m - 1), Real.log ‖(blk k : Mat2ℂ)‖) -
          (∑ k ∈ Finset.range (m - 1), Real.log ‖((blk (k + 1) * blk k : SL2ℂ) : Mat2ℂ)‖) := by
      rw [qpIterate_block_prod]
      dsimp only [F, f]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hblk_pair k]
    rw [hF_eq]
    refine hav.trans ?_
    gcongr
    exact_mod_cast Nat.sub_le m 1
  have hF_bad : ∀ x, |F x| ≤ 2 * (m : ℝ) * (N : ℝ) * M := by
    intro x
    have hpos_a : 0 ≤ f (m * N) x + ∑ k ∈ Finset.Ico 1 (m - 1), f N (x + (k * N : ℕ) * α) :=
      add_nonneg (hf_nonneg _ _) (Finset.sum_nonneg fun k _ ↦ hf_nonneg _ _)
    have hpos_b : 0 ≤ ∑ k ∈ Finset.range (m - 1), f (2 * N) (x + (k * N : ℕ) * α) :=
      Finset.sum_nonneg fun k _ ↦ hf_nonneg _ _
    have hle_a : f (m * N) x + ∑ k ∈ Finset.Ico 1 (m - 1), f N (x + (k * N : ℕ) * α) ≤
        2 * (m : ℝ) * (N : ℝ) * M := by
      have h1 : f (m * N) x ≤ (m : ℝ) * (N : ℝ) * M := by
        simpa [Nat.cast_mul, mul_assoc] using hf_le (m * N) x
      have h2 : ∑ k ∈ Finset.Ico 1 (m - 1), f N (x + (k * N : ℕ) * α) ≤
          (m : ℝ) * (N : ℝ) * M := by
        calc ∑ k ∈ Finset.Ico 1 (m - 1), f N (x + (k * N : ℕ) * α)
            ≤ ∑ _k ∈ Finset.Ico 1 (m - 1), (N : ℝ) * M :=
              Finset.sum_le_sum fun k _ ↦ hf_le N _
          _ = ((m - 1 - 1 : ℕ) : ℝ) * ((N : ℝ) * M) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ (m : ℝ) * ((N : ℝ) * M) := by
              gcongr; exact_mod_cast (by omega : m - 1 - 1 ≤ m)
          _ = (m : ℝ) * (N : ℝ) * M := by ring
      linarith
    have hle_b : ∑ k ∈ Finset.range (m - 1), f (2 * N) (x + (k * N : ℕ) * α) ≤
        2 * (m : ℝ) * (N : ℝ) * M := by
      calc ∑ k ∈ Finset.range (m - 1), f (2 * N) (x + (k * N : ℕ) * α)
          ≤ ∑ _k ∈ Finset.range (m - 1), ((2 * N : ℕ) : ℝ) * M :=
            Finset.sum_le_sum fun k _ ↦ hf_le (2 * N) _
        _ = ((m - 1 : ℕ) : ℝ) * (2 * (N : ℝ) * M) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        _ ≤ (m : ℝ) * (2 * (N : ℝ) * M) := by
            gcongr; exact_mod_cast Nat.sub_le m 1
        _ = 2 * (m : ℝ) * (N : ℝ) * M := by ring
    dsimp only [F]
    rw [abs_le]
    constructor <;> linarith
  have hF_abs_int : |∫ x in (0 : ℝ)..1, F x| ≤
      14 * (m : ℝ) / μ + 4 * (m : ℝ) ^ 2 * (N : ℝ) * M * δ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have habs_le : |∫ x in Ioc (0 : ℝ) 1, F x| ≤ ∫ x in Ioc (0 : ℝ) 1, |F x| :=
      abs_integral_le_integral_abs
    have hpt : ∀ x ∈ Ioc (0 : ℝ) 1,
        |F x| ≤ (14 * (m : ℝ) / μ) +
          B.indicator (fun _ ↦ 2 * (m : ℝ) * (N : ℝ) * M) x := by
      intro x _
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
        have : 0 ≤ 14 * (m : ℝ) / μ := by positivity
        linarith [hF_bad x]
      · rw [Set.indicator_of_notMem hx, add_zero]
        exact hF_good x hx
    have hint_Fabs : IntegrableOn (fun x ↦ |F x|) (Ioc (0 : ℝ) 1) volume :=
      (hF_cont.abs.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hint_ind : IntegrableOn
        (B.indicator (fun _ : ℝ ↦ 2 * (m : ℝ) * (N : ℝ) * M)) (Ioc (0 : ℝ) 1) volume :=
      (integrableOn_const (hs := by simp)).indicator hB_meas
    have hint_rhs : IntegrableOn
        (fun x ↦ (14 * (m : ℝ) / μ) +
          B.indicator (fun _ : ℝ ↦ 2 * (m : ℝ) * (N : ℝ) * M) x) (Ioc (0 : ℝ) 1) volume :=
      (integrableOn_const (hs := by simp)).add hint_ind
    have hmono := setIntegral_mono_on hint_Fabs hint_rhs measurableSet_Ioc hpt
    rw [integral_add (integrableOn_const (hs := by simp)) hint_ind,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_mul,
      setIntegral_indicator hB_meas, setIntegral_const, smul_eq_mul] at hmono
    have hvol_real : volume.real (Ioc (0 : ℝ) 1 ∩ B) ≤ 2 * (m : ℝ) * δ := by
      rw [Measure.real, inter_comm]
      have hfin : volume (Ioc (0 : ℝ) 1 ∩ B) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB_vol
      rw [inter_comm]
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_vol
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hprod_le : volume.real (Ioc (0 : ℝ) 1 ∩ B) * (2 * (m : ℝ) * (N : ℝ) * M) ≤
        4 * (m : ℝ) ^ 2 * (N : ℝ) * M * δ := by
      calc volume.real (Ioc (0 : ℝ) 1 ∩ B) * (2 * (m : ℝ) * (N : ℝ) * M)
          ≤ (2 * (m : ℝ) * δ) * (2 * (m : ℝ) * (N : ℝ) * M) :=
            mul_le_mul_of_nonneg_right hvol_real (by positivity)
        _ = 4 * (m : ℝ) ^ 2 * (N : ℝ) * M * δ := by ring
    linarith
  have hm2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub hm]; norm_num
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]; norm_num
  have hident : L_mN + L_N - 2 * L_2N =
      (∫ x in (0 : ℝ)..1, F x) / ((m : ℝ) * (N : ℝ)) + 2 * (L_N - L_2N) / (m : ℝ) := by
    rw [hF_int, hm2, hm1]
    field_simp [hm_pos.ne', hN_pos.ne']
    ring
  rw [hident]
  have h1 : |(∫ x in (0 : ℝ)..1, F x) / ((m : ℝ) * (N : ℝ))| ≤
      14 / ((N : ℝ) * μ) + 4 * (m : ℝ) * M * δ := by
    rw [abs_div, abs_of_pos (mul_pos hm_pos hN_pos), div_le_iff₀ (mul_pos hm_pos hN_pos)]
    calc |∫ x in (0 : ℝ)..1, F x|
        ≤ 14 * (m : ℝ) / μ + 4 * (m : ℝ) ^ 2 * (N : ℝ) * M * δ := hF_abs_int
      _ = (14 / ((N : ℝ) * μ) + 4 * (m : ℝ) * M * δ) * ((m : ℝ) * (N : ℝ)) := by
          field_simp [hm_pos.ne', hN_pos.ne', hμ_pos.ne']
  have h2 : |2 * (L_N - L_2N) / (m : ℝ)| ≤ 2 * M / (m : ℝ) := by
    have hLN_nn : 0 ≤ L_N := qpLogNormAvg_nonneg α A N
    have hL2N_nn : 0 ≤ L_2N := qpLogNormAvg_nonneg α A (2 * N)
    have hLN_le : L_N ≤ M := qpLogNormAvg_le α hA hbound hN
    have hL2N_le : L_2N ≤ M := qpLogNormAvg_le α hA hbound (by omega)
    have hdiff : |L_N - L_2N| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hm_pos]
    gcongr
  exact (abs_add_le _ _).trans (by linarith)

end

end Dynamics
