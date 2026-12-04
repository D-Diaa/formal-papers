module

public import PaperLib.Probability.RoughPath.LyonsSewingCore

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lyons's Extension Theorem

In Lean with standard axioms, the full signature extension of Lyons's rough-path theory
(Lyons 1998; Lyons–Caruana–Lévy 2007, Theorem 3.7): construction of `roughSignature`,
its truncation projection, Chen multiplicativity on $[a, b]^3$, finite $(p/k)$-variation at all
levels $k \ge 1$, uniqueness of finite-$p$-variation Chen extensions, and exact agreement with
`smoothFullSignature` on $C^1$ paths.

## Main declarations

- `ProbabilityTheory.roughSignature`, `ProbabilityTheory.roughSignature_apply`: unique full
  formal tensor series signature $S(\mathbf{X})_{s, t} \in T((\mathbb{R}^d))$ for every geometric
  $p$-rough path $\mathbf{X} \in \mathscr{C}^p_g([a, b], \mathbb{R}^d)$ ($p \ge 1$).
- `ProbabilityTheory.roughSignatureLevelLeAux_properties`: inductive Chen multiplicativity and
  control dominance for `roughSignatureLevelLeAux`.
- `ProbabilityTheory.fullTensorTrunc_roughSignature`, `ProbabilityTheory.roughSignature_chen`,
  `ProbabilityTheory.roughSignature_zero_level`, `ProbabilityTheory.roughSignature_diag`,
  `ProbabilityTheory.roughSignature_hasFinitePVar`, `ProbabilityTheory.roughSignature_unique`,
  `ProbabilityTheory.roughSignature_smooth`: truncation projection, Chen multiplicativity,
  finite $(p/k)$-variation at all levels $k \ge 1$, uniqueness, and agreement with
  `smoothFullSignature`.
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section LyonsExtensionTheorem

/-- Canonical full signature $S(\mathbf{X})_{s, t} \in T((\mathbb{R}^d))$ of a geometric
$p$-rough path $\mathbf{X} \in \mathscr{C}^p_g([a, b], \mathbb{R}^d)$. -/
noncomputable def roughSignature {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : GeometricPRoughPath d hp a b) (s t : Set.Icc a b) : FullTensor d :=
  fun k w ↦ roughSignatureLevelLeAux X.1 k s.1 t.1 k w

@[simp, grind =]
theorem roughSignature_apply {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : GeometricPRoughPath d hp a b) (s t : Set.Icc a b) (k : ℕ) (w : Fin k → Fin d) :
    roughSignature X s t k w = roughSignatureLevelLeAux X.1 k s.1 t.1 k w := rfl

/-- **Core inductive theorem for Lyons's Extension Theorem**: Chen multiplicativity on $[a, b]^3$
and control dominance for all levels $k \le M$. -/
theorem roughSignatureLevelLeAux_properties {d : ℕ} {p a b : ℝ} (hp : 1 ≤ p)
    (X : GeometricPRoughPath d hp a b) :
    ∀ M : ℕ,
      (∀ (s u t : ℝ), s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
        ∀ k ≤ M, ∀ w : Fin k → Fin d,
          fullTensorMul (roughSignatureLevelLeAux X.1 M s u)
            (roughSignatureLevelLeAux X.1 M u t) k w =
          roughSignatureLevelLeAux X.1 M s t k w) ∧
      (∀ k, 1 ≤ k → k ≤ M → ∃ C : ℝ, 0 ≤ C ∧
        ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b →
          ‖roughSignatureLevelLeAux X.1 M s t k‖ ≤
            C * (roughControl X.1 (s, t) : ℝ) ^ ((k : ℝ) / p)) := by
  intro M
  induction M with
  | zero =>
    refine ⟨fun s u t hs hu ht k hk w ↦ ?_, fun k hk1 hk0 ↦ absurd (hk1.trans hk0) (by omega)⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0
    rw [fullTensorMul_apply, Finset.sum_eq_single (0 : Fin 1)]
    · simp only [Fin.val_zero, Nat.sub_zero, roughSignatureLevelLeAux_zero X.1 0 hs hu,
        roughSignatureLevelLeAux_zero X.1 0 hu ht, roughSignatureLevelLeAux_zero X.1 0 hs ht,
        mul_one]
    · intro j _ hj; exact absurd (Fin.ext (by omega)) hj
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  | succ M0 ih =>
    rcases ih with ⟨ih_chen, ih_ctrl⟩
    by_cases hM1 : M0 + 1 ≤ ⌊p⌋₊
    · have hchen : ∀ (s u t : ℝ), s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
          ∀ k ≤ M0 + 1, ∀ w : Fin k → Fin d,
            fullTensorMul (roughSignatureLevelLeAux X.1 (M0 + 1) s u)
              (roughSignatureLevelLeAux X.1 (M0 + 1) u t) k w =
            roughSignatureLevelLeAux X.1 (M0 + 1) s t k w := fun s u t hs hu ht k hk w ↦ by
        rw [fullTensorMul_apply]
        have hterm : ∀ j : Fin (k + 1),
            roughSignatureLevelLeAux X.1 (M0 + 1) s u j.1 (fun i ↦ w ⟨i.1, by omega⟩) *
              roughSignatureLevelLeAux X.1 (M0 + 1) u t (k - j.1)
                (fun i ↦ w ⟨j.1 + i.1, by omega⟩) =
            X.1.toFun ⟨s, hs⟩ ⟨u, hu⟩
                ⟨j.1, Nat.lt_succ_of_le ((Nat.le_of_lt_succ j.isLt).trans (hk.trans hM1))⟩
                (fun i ↦ w ⟨i.1, by have := i.isLt; have := j.isLt; dsimp at *; omega⟩) *
              X.1.toFun ⟨u, hu⟩ ⟨t, ht⟩
                ⟨k - j.1, Nat.lt_succ_of_le ((Nat.sub_le k j.1).trans (hk.trans hM1))⟩
                (fun i ↦ w ⟨j.1 + i.1, by have := i.isLt; dsimp at *; omega⟩) := fun j ↦ by
          rw [roughSignatureLevelLeAux_base X.1 hM1, roughSignatureLevelLeAux_base X.1 hM1]
          have hj1 : j.1 ≤ M0 + 1 := (Nat.le_of_lt_succ j.isLt).trans hk
          have hj2 : k - j.1 ≤ M0 + 1 := (Nat.sub_le k j.1).trans hk
          simp [hj1, hj2, hs, hu, ht]
        simp_rw [hterm]
        have hXchen := congrFun (congrFun (X.1.hasFinitePVar.1.2 ⟨s, hs⟩ ⟨u, hu⟩ ⟨t, ht⟩)
          ⟨k, Nat.lt_succ_of_le (hk.trans hM1)⟩) w
        rw [tensorMul_apply] at hXchen
        rw [hXchen, roughSignatureLevelLeAux_base X.1 hM1]
        simp [hk, hs, ht]
      have hctrl : ∀ k, 1 ≤ k → k ≤ M0 + 1 → ∃ C : ℝ, 0 ≤ C ∧
          ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b →
            ‖roughSignatureLevelLeAux X.1 (M0 + 1) s t k‖ ≤
              C * (roughControl X.1 (s, t) : ℝ) ^ ((k : ℝ) / p) := fun k hk1 hkM ↦ by
        refine ⟨1, zero_le_one, fun {s t} has hst htb ↦ ?_⟩
        rw [one_mul]
        have hs : s ∈ Set.Icc a b := ⟨has, hst.trans htb⟩
        have ht : t ∈ Set.Icc a b := ⟨has.trans hst, htb⟩
        have heq : roughSignatureLevelLeAux X.1 (M0 + 1) s t k =
            X.1.toFun ⟨s, hs⟩ ⟨t, ht⟩ ⟨k, Nat.lt_succ_of_le (hkM.trans hM1)⟩ := by
          funext w; rw [roughSignatureLevelLeAux_base X.1 hM1]; simp [hkM, hs, ht]
        rw [heq]
        exact norm_pRoughPath_le_roughControl X.1
          (k := ⟨k, Nat.lt_succ_of_le (hkM.trans hM1)⟩) hk1 has hst htb
      exact ⟨hchen, hctrl⟩
    · have hM0 : ⌊p⌋₊ ≤ M0 := by omega
      have hθ : 1 < ((M0 + 1 : ℕ) : ℝ) / p := by
        rw [one_lt_div (zero_lt_one.trans_le hp)]; exact Nat.lt_of_floor_lt (by omega)
      let prev := roughSignatureLevelLeAux X.1 M0
      let Ξ := lyonsNextGerm prev a M0
      have hCf_ex : ∀ j : Fin M0, ∃ C : ℝ, 0 ≤ C ∧
          ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b →
            ‖prev s t (j.1 + 1)‖ ≤ C * (roughControl X.1 (s, t) : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / p) :=
        fun j ↦ ih_ctrl (j.1 + 1) (by omega) (by omega)
      have hCg_ex : ∀ j : Fin M0, ∃ C : ℝ, 0 ≤ C ∧
          ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b → ‖prev s t (M0 - j.1)‖ ≤
            C * (roughControl X.1 (s, t) : ℝ) ^ (((M0 - j.1 : ℕ) : ℝ) / p) :=
        fun j ↦ ih_ctrl (M0 - j.1) (by omega) (by omega)
      choose Cf hCf_nn hCf_bd using hCf_ex
      choose Cg hCg_nn hCg_bd using hCg_ex
      set K : ℝ := ∑ j : Fin M0, Cf j * Cg j
      have hK : 0 ≤ K := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hCf_nn j) (hCg_nn j)
      have hω := isControlOn_roughControl X.1
      have hω_cont := continuousOn_roughControl_geometric hp X
      have hcob_eq : ∀ {s u t : ℝ}, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
          ∀ w : Fin (M0 + 1) → Fin d,
            RoughPath.germCoboundary Ξ (s, u, t) w =
              -∑ j : Fin M0,
                prev s u (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
                  prev u t (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) :=
        fun {s u t} hs hu ht w ↦ lyons_germCoboundary_eq prev M0
          (fun {_ _} h1 h2 ↦ roughSignatureLevelLeAux_zero X.1 M0 h1 h2) ih_chen hs hu ht w
      have hcob_bd : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
          s ≤ u → u ≤ t →
          ‖RoughPath.germCoboundary Ξ (s, u, t)‖ ≤
            K * (roughControl X.1 (s, t) : ℝ) ^ (((M0 + 1 : ℕ) : ℝ) / p) := by
        intro s u t hs hu ht hsu hut
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ ?_
        rw [hcob_eq hs hu ht w, Real.norm_eq_abs, abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        dsimp only [K]; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        have h1 : |prev s u (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩)| ≤
            Cf j * (roughControl X.1 (s, u) : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / p) :=
          (norm_le_pi_norm (prev s u (j.1 + 1)) _).trans (hCf_bd j hs.1 hsu hu.2)
        have h2 : |prev u t (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)| ≤
            Cg j * (roughControl X.1 (u, t) : ℝ) ^ (((M0 - j.1 : ℕ) : ℝ) / p) :=
          (norm_le_pi_norm (prev u t (M0 - j.1)) _).trans (hCg_bd j hu.1 hut ht.2)
        have hωsu_le : (roughControl X.1 (s, u) : ℝ) ≤ (roughControl X.1 (s, t) : ℝ) := by
          exact_mod_cast hω.mono_endpoints hs hs hu ht le_rfl hsu hut
        have hωut_le : (roughControl X.1 (u, t) : ℝ) ≤ (roughControl X.1 (s, t) : ℝ) := by
          exact_mod_cast hω.mono_endpoints hs hu ht ht hsu hut le_rfl
        have h1' := h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (NNReal.coe_nonneg _) hωsu_le (by positivity)) (hCf_nn j))
        have h2' := h2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (NNReal.coe_nonneg _) hωut_le (by positivity)) (hCg_nn j))
        refine (mul_le_mul h1' h2' (abs_nonneg _) (mul_nonneg (hCf_nn j)
          (Real.rpow_nonneg (NNReal.coe_nonneg _) _))).trans_eq ?_
        have hexp : (((j.1 + 1 : ℕ) : ℝ) / p) + (((M0 - j.1 : ℕ) : ℝ) / p) =
            ((M0 + 1 : ℕ) : ℝ) / p := by
          have hj_le : j.1 ≤ M0 := j.isLt.le
          have hnat : j.1 + 1 + (M0 - j.1) = M0 + 1 := by omega
          rw [← add_div, ← Nat.cast_add, hnat]
        calc Cf j * (roughControl X.1 (s, t) : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / p) *
                (Cg j * (roughControl X.1 (s, t) : ℝ) ^ (((M0 - j.1 : ℕ) : ℝ) / p))
            = (Cf j * Cg j) *
                ((roughControl X.1 (s, t) : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / p) *
                  (roughControl X.1 (s, t) : ℝ) ^ (((M0 - j.1 : ℕ) : ℝ) / p)) := by ring
          _ = Cf j * Cg j * (roughControl X.1 (s, t) : ℝ) ^ (((M0 + 1 : ℕ) : ℝ) / p) := by
              congr 1
              rcases eq_or_lt_of_le (NNReal.coe_nonneg (roughControl X.1 (s, t))) with h0 | hpos
              · rw [← h0, Real.zero_rpow (by positivity), zero_mul, Real.zero_rpow (by positivity)]
              · rw [← Real.rpow_add hpos, hexp]
      have hrem_bd : ∀ {s t : ℝ}, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
          ‖RoughPath.sewingMap Ξ (s, t) - Ξ (s, t)‖ ≤
            (K * RoughPath.sewingConst (((M0 + 1 : ℕ) : ℝ) / p)) *
              (roughControl X.1 (s, t) : ℝ) ^ (((M0 + 1 : ℕ) : ℝ) / p) := fun hs ht hst ↦
        RoughPath.norm_sewingMap_sub_le_of_control hω hω_cont hθ hK hcob_bd hs ht hst
      have hadd_sew := RoughPath.isOrderedAdditiveOn_sewingMap hω hω_cont hθ hK hcob_bd
      let fwd : ℝ → ℝ → FullTensor d := fun u v k ξ ↦
        if k ≤ M0 then prev u v k ξ
        else if hk1 : k = M0 + 1 then
          RoughPath.sewingMap Ξ (u, v) (fun i ↦ ξ ⟨i.1, hk1 ▸ i.2⟩) -
            Ξ (u, v) (fun i ↦ ξ ⟨i.1, hk1 ▸ i.2⟩)
        else 0
      have hfwd_zero : ∀ {u v : ℝ}, u ∈ Set.Icc a b → v ∈ Set.Icc a b → ∀ ξ, fwd u v 0 ξ = 1 :=
        fun hu hv ξ ↦ by
          simp only [fwd, Nat.zero_le, ↓reduceIte]
          exact roughSignatureLevelLeAux_zero X.1 M0 hu hv ξ
      have hfwd_chen_ord : ∀ {s u t : ℝ}, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
          s ≤ u → u ≤ t → ∀ k ≤ M0 + 1, ∀ w : Fin k → Fin d,
            fullTensorMul (fwd s u) (fwd u t) k w = fwd s t k w := by
        intro s u t hs hu ht hsu hut k hk w
        rcases le_or_gt k M0 with hle0 | hgt0
        · simp only [fwd, hle0, ↓reduceIte]
          rw [fullTensorMul_apply]
          have hprev_eq := ih_chen s u t hs hu ht k hle0 w
          rw [fullTensorMul_apply] at hprev_eq
          refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hprev_eq
          have hj1 : j.1 ≤ M0 := (Nat.le_of_lt_succ j.isLt).trans hle0
          have hj2 : k - j.1 ≤ M0 := (Nat.sub_le k j.1).trans hle0
          simp only [hj1, hj2, ↓reduceIte]; rfl
        · have hk1 : k = M0 + 1 := by omega
          subst hk1
          simp only [fwd, show ¬ (M0 + 1 ≤ M0) by omega, ↓reduceIte, ↓reduceDIte]
          rw [fullTensorMul_apply, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
          have h0_term : (if (0 : Fin (M0 + 2)).1 ≤ M0 then
                prev s u (0 : Fin (M0 + 2)).1 (fun i ↦ w ⟨i.1, by omega⟩)
              else if hk1 : (0 : Fin (M0 + 2)).1 = M0 + 1 then
                RoughPath.sewingMap Ξ (s, u) (fun i ↦ w ⟨i.1, by omega⟩) -
                  Ξ (s, u) (fun i ↦ w ⟨i.1, by omega⟩)
              else 0) *
              (if M0 + 1 - (0 : Fin (M0 + 2)).1 ≤ M0 then
                prev u t (M0 + 1 - (0 : Fin (M0 + 2)).1)
                  (fun i ↦ w ⟨(0 : Fin (M0 + 2)).1 + i.1, by omega⟩)
              else if hk1 : M0 + 1 - (0 : Fin (M0 + 2)).1 = M0 + 1 then
                RoughPath.sewingMap Ξ (u, t) (fun i ↦ w ⟨(0 : Fin (M0 + 2)).1 + i.1, by omega⟩) -
                  Ξ (u, t) (fun i ↦ w ⟨(0 : Fin (M0 + 2)).1 + i.1, by omega⟩)
              else 0) = RoughPath.sewingMap Ξ (u, t) w - Ξ (u, t) w := by
            have h0L' : prev s u 0 (fun i : Fin 0 ↦ w ⟨i.1, by omega⟩) = 1 :=
              roughSignatureLevelLeAux_zero X.1 M0 hs hu _
            simp only [Fin.val_zero, Nat.sub_zero, zero_add, Nat.zero_le, ↓reduceIte, ↓reduceDIte]
            rw [h0L', one_mul, ite_eq_right (by omega)]
          have hlast_term : (if (Fin.last M0).succ.1 ≤ M0 then
                prev s u (Fin.last M0).succ.1 (fun i ↦ w ⟨i.1, by omega⟩)
              else if hk1 : (Fin.last M0).succ.1 = M0 + 1 then
                RoughPath.sewingMap Ξ (s, u) (fun i ↦ w ⟨i.1, by omega⟩) -
                  Ξ (s, u) (fun i ↦ w ⟨i.1, by omega⟩)
              else 0) *
              (if M0 + 1 - (Fin.last M0).succ.1 ≤ M0 then
                prev u t (M0 + 1 - (Fin.last M0).succ.1)
                  (fun i ↦ w ⟨(Fin.last M0).succ.1 + i.1, by omega⟩)
              else if hk1 : M0 + 1 - (Fin.last M0).succ.1 = M0 + 1 then
                RoughPath.sewingMap Ξ (u, t)
                  (fun i ↦ w ⟨(Fin.last M0).succ.1 + i.1, by omega⟩) -
                  Ξ (u, t) (fun i ↦ w ⟨(Fin.last M0).succ.1 + i.1, by omega⟩)
              else 0) = RoughPath.sewingMap Ξ (s, u) w - Ξ (s, u) w := by
            simp only [Fin.val_succ, Fin.val_last, Nat.sub_self, Nat.zero_le, ↓reduceIte,
              ↓reduceDIte]
            have h0R' : prev u t (M0 + 1 - (M0 + 1)) (fun i ↦ w ⟨M0 + 1 + i.1, by omega⟩) = 1 := by
              have hcast : ∀ {a₁ : ℕ} (ha1 : a₁ = 0) (g : Fin a₁ → Fin d), prev u t a₁ g = 1 := by
                rintro _ rfl g; exact roughSignatureLevelLeAux_zero X.1 M0 hu ht g
              exact hcast (Nat.sub_self _) _
            rw [h0R', mul_one, ite_eq_right (by omega)]
          have hmid_term : ∑ x : Fin M0,
              (if x.castSucc.succ.1 ≤ M0 then
                prev s u x.castSucc.succ.1 (fun i ↦ w ⟨i.1, by omega⟩)
              else if hk1 : x.castSucc.succ.1 = M0 + 1 then
                RoughPath.sewingMap Ξ (s, u) (fun i ↦ w ⟨i.1, by omega⟩) -
                  Ξ (s, u) (fun i ↦ w ⟨i.1, by omega⟩)
              else 0) *
              (if M0 + 1 - x.castSucc.succ.1 ≤ M0 then
                prev u t (M0 + 1 - x.castSucc.succ.1)
                  (fun i ↦ w ⟨x.castSucc.succ.1 + i.1, by omega⟩)
              else if hk1 : M0 + 1 - x.castSucc.succ.1 = M0 + 1 then
                RoughPath.sewingMap Ξ (u, t)
                  (fun i ↦ w ⟨x.castSucc.succ.1 + i.1, by omega⟩) -
                  Ξ (u, t) (fun i ↦ w ⟨x.castSucc.succ.1 + i.1, by omega⟩)
              else 0) =
              ∑ j : Fin M0,
                prev s u (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
                  prev u t (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have h1 : j.1 + 1 ≤ M0 := j.isLt
            have h2 : M0 + 1 - (j.1 + 1) ≤ M0 := by omega
            simp only [Fin.val_succ, Fin.val_castSucc, h1, h2, ↓reduceIte]
            have hcast : ∀ {a₁ a₂ : ℕ} (ha : a₁ = a₂) (g₁ : Fin a₁ → Fin d) (g₂ : Fin a₂ → Fin d),
                (∀ i : Fin a₁, g₁ i = g₂ ⟨i.1, ha ▸ i.2⟩) → prev u t a₁ g₁ = prev u t a₂ g₂ := by
              rintro a₁ _ rfl g₁ g₂ h; congr 1; exact funext h
            congr 1; exact hcast (by omega) _ _ fun i ↦ congrArg w (Fin.ext rfl)
          rw [h0_term, hlast_term, hmid_term]
          have hadd := congrFun (hadd_sew hs hu ht hsu hut) w
          have hcob := hcob_eq hs hu ht w
          rw [RoughPath.germCoboundary_apply] at hcob
          simp only [Pi.add_apply] at hadd
          simp only [Pi.sub_apply] at hcob
          have heta : (fun i : Fin (M0 + 1) ↦ w ⟨i.1, i.2⟩) = w := rfl
          rw [heta]
          linarith [hadd, hcob]
      have hfull_chen : ∀ (s u t : ℝ), s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
          ∀ k ≤ M0 + 1, ∀ w : Fin k → Fin d,
            fullTensorMul (roughSignatureLevelLeAux X.1 (M0 + 1) s u)
              (roughSignatureLevelLeAux X.1 (M0 + 1) u t) k w =
            roughSignatureLevelLeAux X.1 (M0 + 1) s t k w := by
        let A : Set.Icc a b → Set.Icc a b → TruncatedTensor d (M0 + 1) := fun u v k ξ ↦
          roughSignatureLevelLeAux X.1 (M0 + 1) u.1 v.1 k.1 ξ
        have hA0 : ∀ u v ξ, A u v 0 ξ = 1 := fun u v ξ ↦
          roughSignatureLevelLeAux_zero X.1 (M0 + 1) u.2 v.2 ξ
        have hA_fwd : ∀ {u v : Set.Icc a b}, u ≤ v →
            A u v = fullTensorTrunc (M0 + 1) (fwd u.1 v.1) := fun {u v} huv ↦ by
          funext k ξ; rw [fullTensorTrunc_apply]; dsimp only [A]
          rw [roughSignatureLevelLeAux_succ X.1 hM0]; dsimp only
          rcases le_or_gt k.1 M0 with hk0 | hgt0
          · simp only [hk0, ↓reduceIte, fwd]; rfl
          · have hk1 : k.1 = M0 + 1 := by have := k.isLt; omega
            have hnot : ¬ (k.1 ≤ M0) := by omega
            rw [ite_eq_right hnot, dite_eq_left hk1, ite_eq_left (show u.1 ≤ v.1 from huv)]
            dsimp only [fwd]
            rw [ite_eq_right hnot, dite_eq_left hk1]
            have hcast : ∀ {a₁ : ℕ} (ha : a₁ = M0 + 1) (g₁ : Fin a₁ → Fin d),
                (RoughPath.sewingMap Ξ (u.1, v.1) (ha ▸ g₁) - Ξ (u.1, v.1) (ha ▸ g₁)) =
                  RoughPath.sewingMap Ξ (u.1, v.1) (fun i ↦ g₁ ⟨i.1, ha.symm ▸ i.2⟩) -
                    Ξ (u.1, v.1) (fun i ↦ g₁ ⟨i.1, ha.symm ▸ i.2⟩) := by
              rintro _ rfl g₁; rfl
            exact hcast hk1 ξ
        have hprev_diag : ∀ {v : Set.Icc a b} {m : ℕ}, 1 ≤ m → m ≤ M0 →
            prev v.1 v.1 m = 0 := fun {v m} hm1 hmM ↦ by
          have hbd := (ih_ctrl m hm1 hmM).choose_spec.2 v.2.1 le_rfl v.2.2
          rw [hω.diag_eq_zero v.2, NNReal.coe_zero, Real.zero_rpow (by positivity), mul_zero,
            norm_le_zero_iff] at hbd
          exact hbd
        have hprev_eq_inv : ∀ {u v : Set.Icc a b}, v ≤ u →
            ∀ k ≤ M0, prev u.1 v.1 k = fullTensorInv (fwd v.1 u.1) k := by
          intro u v _ k hk0
          let F : TruncatedTensor d M0 := fullTensorTrunc M0 (fwd v.1 u.1)
          let P : TruncatedTensor d M0 := fullTensorTrunc M0 (prev u.1 v.1)
          have hF0 : ∀ ξ, F 0 ξ = 1 := fun ξ ↦ hfwd_zero v.2 u.2 ξ
          have hmul_FP : tensorMul F P = tensorOne d M0 := by
            funext m ξ; rw [tensorMul_apply, tensorOne_apply]
            have hm_le : m.1 ≤ M0 := Nat.lt_succ_iff.mp m.2
            have hterm : ∀ j : Fin (m.1 + 1),
                F ⟨j.1, (Nat.le_of_lt_succ j.isLt).trans_lt m.2⟩
                    (fun i ↦ ξ ⟨i.1, by have := i.isLt; have := j.isLt; dsimp at *; omega⟩) *
                  P ⟨m.1 - j.1, Nat.lt_succ_of_le ((Nat.sub_le m.1 j.1).trans hm_le)⟩
                    (fun i ↦ ξ ⟨j.1 + i.1, by have := i.isLt; dsimp at *; omega⟩) =
                prev v.1 u.1 j.1 (fun i ↦ ξ ⟨i.1, by omega⟩) *
                  prev u.1 v.1 (m.1 - j.1) (fun i ↦ ξ ⟨j.1 + i.1, by omega⟩) := fun j ↦ by
              have hj_le : j.1 ≤ M0 := (Nat.le_of_lt_succ j.isLt).trans hm_le
              simp only [F, P, fullTensorTrunc_apply, fwd, hj_le, ↓reduceIte]
            rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← fullTensorMul_apply,
              ih_chen v.1 u.1 v.1 v.2 u.2 v.2 m.1 hm_le ξ]
            rcases eq_or_ne m.1 0 with hm0 | hm_ne
            · have hz : ∀ g : Fin m.1 → Fin d, prev v.1 v.1 m.1 g = 1 := fun g ↦ by
                have hcast : ∀ {a₁ : ℕ} (ha1 : a₁ = 0) (f : Fin a₁ → Fin d),
                    prev v.1 v.1 a₁ f = 1 := by
                  rintro _ rfl f; exact roughSignatureLevelLeAux_zero X.1 M0 v.2 v.2 f
                exact hcast hm0 g
              simp only [hm0, ↓reduceIte]
              exact hz ξ
            · simp only [hm_ne, ↓reduceIte]
              exact congrFun (hprev_diag (Nat.pos_of_ne_zero hm_ne) hm_le) ξ
          have hP_inv : P = tensorInv F :=
            tensorMul_left_cancel_of_eq_one hF0 hmul_FP (tensorMul_tensorInv hF0)
          have hinv_trunc : fullTensorTrunc M0 (fullTensorInv (fwd v.1 u.1)) = tensorInv F :=
            fullTensorTrunc_inv (hfwd_zero v.2 u.2) M0
          exact congrFun (hP_inv.trans hinv_trunc.symm) ⟨k, Nat.lt_succ_of_le hk0⟩
        have hA_inv_of_lt : ∀ {u v : Set.Icc a b}, v < u → A u v = tensorInv (A v u) := by
          intro u v hvu
          have hvu_le : v ≤ u := hvu.le
          have hnot : ¬ (u.1 ≤ v.1) := not_le.mpr hvu
          have heq_inv : A u v = fullTensorTrunc (M0 + 1) (fullTensorInv (fwd v.1 u.1)) := by
            funext k ξ; rw [fullTensorTrunc_apply]; dsimp only [A]
            rw [roughSignatureLevelLeAux_succ X.1 hM0]; dsimp only
            rcases le_or_gt k.1 M0 with hle0 | hgt0
            · rw [ite_eq_left hle0]
              exact congrFun (hprev_eq_inv hvu_le k.1 hle0) ξ
            · have hk1 : k.1 = M0 + 1 := by have := k.isLt; omega
              have hnot0 : ¬ (k.1 ≤ M0) := by omega
              rw [ite_eq_right hnot0, dite_eq_left hk1, ite_eq_right hnot]
              have hcast : ∀ {a₁ : ℕ} (ha : a₁ = M0 + 1) (g₁ : Fin a₁ → Fin d),
                  fullTensorInv (fwd v.1 u.1) (M0 + 1) (ha ▸ g₁) =
                    fullTensorInv (fwd v.1 u.1) a₁ g₁ := by
                rintro _ rfl g₁; rfl
              exact hcast hk1 ξ
          rw [heq_inv, hA_fwd hvu_le, fullTensorTrunc_inv (hfwd_zero v.2 u.2) (M0 + 1)]
        have hA_diag : ∀ v : Set.Icc a b, A v v = tensorOne d (M0 + 1) := fun v ↦ by
          funext k ξ; rw [hA_fwd (le_refl v), fullTensorTrunc_apply, tensorOne_apply]
          rcases eq_or_ne k.1 0 with hk0 | hk_ne
          · have hcast : ∀ {a₁ : ℕ} (ha : a₁ = 0) (g : Fin a₁ → Fin d),
                fwd v.1 v.1 a₁ g = 1 := by rintro _ rfl g; exact hfwd_zero v.2 v.2 g
            simp only [hk0, ↓reduceIte, hcast hk0 ξ]
          · simp only [hk_ne, ↓reduceIte]
            rcases le_or_gt k.1 M0 with hkM | hgtM
            · simp only [fwd, hkM, ↓reduceIte]
              exact congrFun (hprev_diag (Nat.pos_of_ne_zero hk_ne) hkM) ξ
            · have hk1 : k.1 = M0 + 1 := by have := k.isLt; omega
              have hnot0 : ¬ (k.1 ≤ M0) := by omega
              dsimp only [fwd]
              rw [ite_eq_right hnot0, dite_eq_left hk1]
              have hrem0 := hrem_bd v.2 v.2 le_rfl
              rw [hω.diag_eq_zero v.2, NNReal.coe_zero, Real.zero_rpow (by positivity), mul_zero,
                norm_le_zero_iff] at hrem0
              exact congrFun hrem0 _
        have hA_ord : ∀ {x y z : Set.Icc a b}, x ≤ y → y ≤ z →
            tensorMul (A x y) (A y z) = A x z := fun {x y z} hxy hyz ↦ by
          funext k ξ; rw [tensorMul_apply, hA_fwd hxy, hA_fwd hyz, hA_fwd (hxy.trans hyz),
            fullTensorTrunc_apply]
          simp only [fullTensorTrunc_apply]
          rw [← fullTensorMul_apply]
          exact hfwd_chen_ord x.2 y.2 z.2 hxy hyz k.1 (Nat.lt_succ_iff.mp k.2) ξ
        have hA_chen_all := chen_all_of_ordered A hA0 hA_diag hA_inv_of_lt hA_ord
        intro s u t hs hu ht k hk w
        have hres := congrFun (congrFun (hA_chen_all ⟨s, hs⟩ ⟨u, hu⟩ ⟨t, ht⟩)
          ⟨k, Nat.lt_succ_of_le hk⟩) w
        rw [tensorMul_apply] at hres
        simpa only [fullTensorMul_apply, A] using hres
      have hctrl : ∀ k, 1 ≤ k → k ≤ M0 + 1 → ∃ C : ℝ, 0 ≤ C ∧
          ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b →
            ‖roughSignatureLevelLeAux X.1 (M0 + 1) s t k‖ ≤
              C * (roughControl X.1 (s, t) : ℝ) ^ ((k : ℝ) / p) := by
        intro k hk1 hkM
        rcases le_or_gt k M0 with hk0 | hgt0
        · obtain ⟨C, hC0, hCbd⟩ := ih_ctrl k hk1 hk0
          refine ⟨C, hC0, fun {s t} has hst htb ↦ ?_⟩
          have heq : roughSignatureLevelLeAux X.1 (M0 + 1) s t k = prev s t k := by
            funext w; rw [roughSignatureLevelLeAux_succ X.1 hM0]; simp [prev, hk0]
          rw [heq]; exact hCbd has hst htb
        · have hk1' : k = M0 + 1 := by omega
          subst hk1'
          have hsew_nn : 0 ≤ K * RoughPath.sewingConst (((M0 + 1 : ℕ) : ℝ) / p) :=
            mul_nonneg hK (RoughPath.sewingConst_pos hθ).le
          refine ⟨K * RoughPath.sewingConst (((M0 + 1 : ℕ) : ℝ) / p), hsew_nn,
            fun {s t} has hst htb ↦ ?_⟩
          have hs : s ∈ Set.Icc a b := ⟨has, hst.trans htb⟩
          have ht : t ∈ Set.Icc a b := ⟨has.trans hst, htb⟩
          have heq : roughSignatureLevelLeAux X.1 (M0 + 1) s t (M0 + 1) =
              RoughPath.sewingMap Ξ (s, t) - Ξ (s, t) := by
            funext w; rw [roughSignatureLevelLeAux_succ X.1 hM0]; simp [hst, prev, Ξ]
          rw [heq]; exact hrem_bd hs ht hst
      exact ⟨hfull_chen, hctrl⟩

/-- Truncation of `roughSignature X s t` to degree $\lfloor p \rfloor$ recovers $X_{s, t}$. -/
@[simp, grind =]
theorem fullTensorTrunc_roughSignature {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : GeometricPRoughPath d hp a b) (s t : Set.Icc a b) :
    fullTensorTrunc ⌊p⌋₊ (roughSignature X s t) = X.1.toFun s t := by
  funext k w
  rw [fullTensorTrunc_apply, roughSignature_apply,
    roughSignatureLevelLeAux_base X.1 (Nat.lt_succ_iff.mp k.2)]
  simp [s.2, t.2]

/-- **Chen's multiplicative identity** for `roughSignature`:
$S(\mathbf{X})_{s, u} \otimes S(\mathbf{X})_{u, t} = S(\mathbf{X})_{s, t}$ in $T((\mathbb{R}^d))$
for all $s, u, t \in [a, b]$. -/
theorem roughSignature_chen {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : GeometricPRoughPath d hp a b) (s u t : Set.Icc a b) :
    fullTensorMul (roughSignature X s u) (roughSignature X u t) = roughSignature X s t := by
  funext k w
  rw [fullTensorMul_apply]
  have hcohere : ∀ j : Fin (k + 1),
      roughSignature X s u j.1 (fun i ↦ w ⟨i.1, by omega⟩) *
        roughSignature X u t (k - j.1) (fun i ↦ w ⟨j.1 + i.1, by omega⟩) =
      roughSignatureLevelLeAux X.1 k s.1 u.1 j.1 (fun i ↦ w ⟨i.1, by omega⟩) *
        roughSignatureLevelLeAux X.1 k u.1 t.1 (k - j.1)
          (fun i ↦ w ⟨j.1 + i.1, by omega⟩) := fun j ↦ by
    have hj1 : j.1 ≤ k := Nat.le_of_lt_succ j.isLt
    have hj2 : k - j.1 ≤ k := Nat.sub_le k j.1
    rw [roughSignature_apply, roughSignature_apply,
      ← roughSignatureLevelLeAux_cohere X.1 k s.1 u.1 hj1,
      ← roughSignatureLevelLeAux_cohere X.1 k u.1 t.1 hj2]
  rw [Finset.sum_congr rfl fun j _ ↦ hcohere j, ← fullTensorMul_apply]
  exact (roughSignatureLevelLeAux_properties hp X k).1 s.1 u.1 t.1 s.2 u.2 t.2 k le_rfl w

@[grind =]
theorem roughSignature_zero_level {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : GeometricPRoughPath d hp a b) (s t : Set.Icc a b) (w : Fin 0 → Fin d) :
    roughSignature X s t 0 w = 1 :=
  roughSignatureLevelLeAux_zero X.1 0 s.2 t.2 w

@[simp, grind =]
theorem roughSignature_diag {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : GeometricPRoughPath d hp a b) (t : Set.Icc a b) :
    roughSignature X t t = fullTensorOne d := by
  have h1 := roughSignature_chen X t t t
  have h0 : ∀ w, roughSignature X t t 0 w = 1 := roughSignature_zero_level X t t
  have hinv := congrArg (fullTensorMul (fullTensorInv (roughSignature X t t))) h1
  rw [← fullTensorMul_assoc, fullTensorInv_fullTensorMul h0, fullTensorOne_mul] at hinv
  exact hinv

/-- **Finite $(p/k)$-variation at every level $k \ge 1$** of `roughSignature`:
for every $k \ge 1$, `ePVar (p / k) (fun s t ↦ roughSignature X s t k) < ⊤`. -/
theorem roughSignature_hasFinitePVar {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : GeometricPRoughPath d hp a b) {k : ℕ} (hk : 1 ≤ k) :
    ePVar (p / (k : ℝ)) (fun s t : Set.Icc a b ↦ roughSignature X s t k) < ⊤ := by
  obtain ⟨C, hC0, hCbd⟩ := (roughSignatureLevelLeAux_properties hp X k).2 k hk le_rfl
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : 0 < p / (k : ℝ) := div_pos (zero_lt_one.trans_le hp) hk_pos
  have hω := isControlOn_roughControl X.1
  by_cases hab : a ≤ b
  · let R : ℝ × ℝ → ((Fin k → Fin d) → ℝ) := fun uv ↦
      roughSignatureLevelLeAux X.1 k uv.1 uv.2 k
    have hbound : ∀ ⦃u v : ℝ⦄, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v → ‖R (u, v)‖ ≤
        C * (roughControl X.1 (u, v) : ℝ) ^ (1 / (p / (k : ℝ))) := fun u v hu hv huv ↦ by
      have hexp : 1 / (p / (k : ℝ)) = (k : ℝ) / p := by field_simp
      rw [hexp]; exact hCbd hu.1 huv hv.2
    have hfin_two := (RoughPath.hasFiniteTwoParamPVar_and_twoParamPVar_le_of_control
      hq hC0 hω hbound).1
    rw [RoughPath.hasFiniteTwoParamPVar_iff, RoughPath.twoParamEPVar_def] at hfin_two
    rw [ePVar_def, ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hq)]
    refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hfin_two)
    refine iSup_le fun m ↦ iSup_le fun t ↦ iSup_le fun ht ↦ ?_
    let u : ℕ → ℝ := fun i ↦ if hi : i ≤ m then (t ⟨i, by omega⟩).1 else (t (Fin.last m)).1
    have hu : MonotoneOn u (Set.Iic m) := fun i hi j hj hij ↦ by
      simp only [Set.mem_Iic] at hi hj; simp only [u, hi, hj, ↓reduceDIte]
      exact ht (Fin.mk_le_mk.mpr hij)
    have humem : ∀ i ≤ m, u i ∈ Set.Icc a b := fun i hi ↦ by
      simp only [u, hi, ↓reduceDIte]; exact (t ⟨i, by omega⟩).2
    have hsum : ∑ i : Fin m, (‖roughSignature X (t i.castSucc) (t i.succ) k‖ₑ) ^ (p / (k : ℝ)) =
        ∑ i ∈ Finset.range m, ‖roughSignatureLevelLeAux X.1 k (u i) (u (i + 1)) k‖ₑ ^
          (p / (k : ℝ)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : i.1 ≤ m := i.isLt.le; have h2 : i.1 + 1 ≤ m := i.isLt
      simp only [u, h1, h2, ↓reduceDIte]; rfl
    rw [hsum]
    exact le_iSup_of_le ⟨m, u, hu, humem⟩ le_rfl
  · have hsup : (⨆ (m : ℕ) (t : Fin (m + 1) → Set.Icc a b) (_ : Monotone t),
        ∑ i : Fin m, (‖roughSignature X (t i.castSucc) (t i.succ) k‖ₑ) ^ (p / (k : ℝ))) = 0 := by
      refine le_antisymm (iSup_le fun m ↦ iSup_le fun t ↦ iSup_le fun _ ↦ ?_) bot_le
      exact absurd ((t 0).2.1.trans (t 0).2.2) hab
    rw [ePVar_def, hsup, ENNReal.zero_rpow_of_pos (inv_pos.mpr hq)]
    exact ENNReal.zero_lt_top

/-- **Uniqueness of Lyons's extension**: any full signature $Y : [a, b]^2 \to T((\mathbb{R}^d))$
extending $X$ up to level $\lfloor p \rfloor$, satisfying Chen's identity on $[a, b]^3$, and
controlled by a continuous control $\omega$ on $[a, b]$ via
$\|Y_{s, t}^{(k)}\| \le C_k\,\omega(s, t)^{k / p}$ coincides identically with `roughSignature X`. -/
theorem roughSignature_unique {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : GeometricPRoughPath d hp a b) (Y : Set.Icc a b → Set.Icc a b → FullTensor d)
    (hY_trunc : ∀ s t, fullTensorTrunc ⌊p⌋₊ (Y s t) = X.1.toFun s t)
    (hY_chen : ∀ s u t, fullTensorMul (Y s u) (Y u t) = Y s t)
    (ω : ℝ × ℝ → ℝ≥0) (hω : RoughPath.IsControlOn ω (Set.Icc a b))
    (hω_cont : ContinuousOn ω (Set.Icc a b ×ˢ Set.Icc a b))
    (hY_ctrl : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ {s t : Set.Icc a b}, s ≤ t →
      ‖Y s t k‖ ≤ C * (ω (s.1, t.1) : ℝ) ^ ((k : ℝ) / p)) :
    ∀ s t : Set.Icc a b, Y s t = roughSignature X s t := by
  -- Prove by strong induction on `k` that `Y s t k = roughSignature X s t k` for all `s, t`.
  have hk_all : ∀ k : ℕ, ∀ s t : Set.Icc a b, Y s t k = roughSignature X s t k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
      by_cases hk : k ≤ ⌊p⌋₊
      · intro s t
        have hY_k := congrFun (congrFun (hY_trunc s t) ⟨k, Nat.lt_succ_of_le hk⟩)
        have hX_k := congrFun (congrFun (fullTensorTrunc_roughSignature X s t)
          ⟨k, Nat.lt_succ_of_le hk⟩)
        exact funext fun w ↦ (hY_k w).trans (hX_k w).symm
      · obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
        have hk0 : ⌊p⌋₊ ≤ k0 := by omega
        -- Let `Δ(s, t) := Y s t (k0 + 1) - roughSignature X s t (k0 + 1)`.
        -- Since `Y` and `roughSignature X` agree at all levels `≤ k0` and both satisfy Chen:
        -- `Δ(s, t) = Δ(s, u) + Δ(u, t)` is ordered-additive on `[a, b]`!
        have hΔ_add : ∀ s u t : Set.Icc a b,
            (Y s t (k0 + 1) - roughSignature X s t (k0 + 1)) =
              (Y s u (k0 + 1) - roughSignature X s u (k0 + 1)) +
              (Y u t (k0 + 1) - roughSignature X u t (k0 + 1)) := by
          intro s u t
          have hYc := congrFun (hY_chen s u t) (k0 + 1)
          have hRc := congrFun (roughSignature_chen X s u t) (k0 + 1)
          funext w
          have hY_w := congrFun hYc w
          have hR_w := congrFun hRc w
          rw [fullTensorMul_apply, Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hY_w hR_w
          have h0Y : Y s u 0 (fun i : Fin 0 ↦ w ⟨i.1, by omega⟩) = 1 :=
            (congrFun (congrFun (hY_trunc s u) 0) _).trans
              (congrFun (X.1.hasFinitePVar.1.1 s u) _)
          have h0R : roughSignature X s u 0 (fun i : Fin 0 ↦ w ⟨i.1, by omega⟩) = 1 :=
            roughSignature_zero_level X s u _
          have h0RY : Y u t (k0 + 1 - (k0 + 1)) (fun i ↦ w ⟨k0 + 1 + i.1, by omega⟩) = 1 := by
            have hcast : ∀ {a₁ : ℕ} (ha : a₁ = 0) (g : Fin a₁ → Fin d), Y u t a₁ g = 1 := by
              rintro _ rfl g
              exact (congrFun (congrFun (hY_trunc u t) 0) g).trans
                (congrFun (X.1.hasFinitePVar.1.1 u t) g)
            exact hcast (Nat.sub_self _) _
          have h0RR : roughSignature X u t (k0 + 1 - (k0 + 1))
              (fun i ↦ w ⟨k0 + 1 + i.1, by omega⟩) = 1 := by
            have hcast : ∀ {a₁ : ℕ} (ha : a₁ = 0) (g : Fin a₁ → Fin d),
                roughSignature X u t a₁ g = 1 := by
              rintro _ rfl g; exact roughSignature_zero_level X u t g
            exact hcast (Nat.sub_self _) _
          have hmid : ∑ x : Fin k0,
              Y s u (x.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
                Y u t (k0 - x.1) (fun i ↦ w ⟨x.1 + 1 + i.1, by omega⟩) =
              ∑ x : Fin k0,
                roughSignature X s u (x.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
                  roughSignature X u t (k0 - x.1) (fun i ↦ w ⟨x.1 + 1 + i.1, by omega⟩) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hx1 : x.1 + 1 < k0 + 1 := by omega
            have hx2 : k0 - x.1 < k0 + 1 := by omega
            rw [ihk (x.1 + 1) hx1 s u, ihk (k0 - x.1) hx2 u t]
          simp only [Fin.val_zero, Nat.sub_zero, zero_add, Fin.val_succ, Fin.val_castSucc,
            Fin.val_last] at hY_w hR_w
          rw [h0Y, one_mul, h0RY, mul_one] at hY_w
          rw [h0R, one_mul, h0RR, mul_one] at hR_w
          have hmid_eq : (∑ x : Fin k0,
              Y s u (x.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
                Y u t (k0 + 1 - (x.1 + 1)) (fun i ↦ w ⟨x.1 + 1 + i.1, by omega⟩)) =
              ∑ x : Fin k0,
                roughSignature X s u (x.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
                  roughSignature X u t (k0 + 1 - (x.1 + 1))
                    (fun i ↦ w ⟨x.1 + 1 + i.1, by omega⟩) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hx1 : x.1 + 1 < k0 + 1 := by omega
            have hx2 : k0 + 1 - (x.1 + 1) < k0 + 1 := by omega
            rw [ihk (x.1 + 1) hx1 s u, ihk (k0 + 1 - (x.1 + 1)) hx2 u t]
          have hetaR : (fun i : Fin (k0 + 1) ↦ w ⟨i.1, by omega⟩) = w := rfl
          rw [hetaR] at hY_w hR_w
          simp only [Pi.sub_apply, Pi.add_apply]
          linarith [hY_w, hR_w, hmid_eq]
        -- Combine `ω` and `roughControl X.1` into `ωSum := ω + roughControl X.1`!
        let ωSum : ℝ × ℝ → ℝ≥0 := fun st ↦ ω st + roughControl X.1 st
        have hωSum : RoughPath.IsControlOn ωSum (Set.Icc a b) :=
          hω.add (isControlOn_roughControl X.1)
        have hωSum_cont : ContinuousOn ωSum (Set.Icc a b ×ˢ Set.Icc a b) :=
          hω_cont.add (continuousOn_roughControl_geometric hp X)
        obtain ⟨CY, hCY0, hCYbd⟩ := hY_ctrl (k0 + 1) (by omega)
        obtain ⟨CR, hCR0, hCRbd⟩ := (roughSignatureLevelLeAux_properties hp X (k0 + 1)).2
          (k0 + 1) (by omega) le_rfl
        let C : ℝ≥0 := ⟨CY + CR, add_nonneg hCY0 hCR0⟩
        let Δext : ℝ × ℝ → ((Fin (k0 + 1) → Fin d) → ℝ) := fun ⟨u, v⟩ ↦
          if hu : u ∈ Set.Icc a b then if hv : v ∈ Set.Icc a b then
            Y ⟨u, hu⟩ ⟨v, hv⟩ (k0 + 1) - roughSignature X ⟨u, hu⟩ ⟨v, hv⟩ (k0 + 1)
          else 0 else 0
        have hΔ_add_ext : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
            s ≤ u → u ≤ t → Δext (s, t) = Δext (s, u) + Δext (u, t) := by
          intro s u t hs hu ht _ _
          simp only [Δext, hs, hu, ht, ↓reduceDIte]
          exact hΔ_add ⟨s, hs⟩ ⟨u, hu⟩ ⟨t, ht⟩
        have hΔ_bd_ext : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
            ‖Δext (s, t)‖ ≤ (C : ℝ) * (ωSum (s, t) : ℝ) ^ (((k0 + 1 : ℕ) : ℝ) / p) := by
          intro s t hs ht hst
          simp only [Δext, hs, ht, ↓reduceDIte]
          have hY1 : ‖Y ⟨s, hs⟩ ⟨t, ht⟩ (k0 + 1)‖ ≤
              CY * (ωSum (s, t) : ℝ) ^ (((k0 + 1 : ℕ) : ℝ) / p) :=
            (hCYbd (show (⟨s, hs⟩ : Set.Icc a b) ≤ ⟨t, ht⟩ from hst)).trans
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (NNReal.coe_nonneg _)
                (by simp [ωSum]) (by positivity)) hCY0)
          have hR1 : ‖roughSignature X ⟨s, hs⟩ ⟨t, ht⟩ (k0 + 1)‖ ≤
              CR * (ωSum (s, t) : ℝ) ^ (((k0 + 1 : ℕ) : ℝ) / p) := by
            have heq : roughSignature X ⟨s, hs⟩ ⟨t, ht⟩ (k0 + 1) =
                roughSignatureLevelLeAux X.1 (k0 + 1) s t (k0 + 1) := rfl
            rw [heq]
            exact (hCRbd hs.1 hst ht.2).trans
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (NNReal.coe_nonneg _)
                (by simp [ωSum]) (by positivity)) hCR0)
          refine (norm_sub_le _ _).trans ((add_le_add hY1 hR1).trans_eq ?_)
          change (CY * _ + CR * _) = (CY + CR) * _; ring
        have hθ : 1 < ((k0 + 1 : ℕ) : ℝ) / p := by
          rw [one_lt_div (zero_lt_one.trans_le hp)]; exact Nat.lt_of_floor_lt (by omega)
        have hΔ_zero_ord := RoughPath.eq_zero_of_additive_of_continuousOn_control_rpow_le
          hωSum hωSum_cont hΔ_add_ext hΔ_bd_ext hθ
        intro s t
        rcases le_total s t with hst | hts
        · have hz := hΔ_zero_ord s.2 t.2 hst
          simp only [Δext, s.2, t.2, ↓reduceDIte] at hz
          exact sub_eq_zero.mp hz
        · -- For `t ≤ s`, deduce from `Δ(s, t) + Δ(t, s) = Δ(s, s) = 0`!
          have hss : Y s s (k0 + 1) - roughSignature X s s (k0 + 1) = 0 := by
            have hz := hΔ_zero_ord s.2 s.2 le_rfl
            simpa only [Δext, s.2, ↓reduceDIte] using hz
          have hadd_ts := hΔ_add s t s
          rw [hss] at hadd_ts
          have hts0 : Y t s (k0 + 1) - roughSignature X t s (k0 + 1) = 0 := by
            have hz := hΔ_zero_ord t.2 s.2 hts
            simpa only [Δext, t.2, s.2, ↓reduceDIte] using hz
          rw [hts0, add_zero] at hadd_ts
          exact sub_eq_zero.mp hadd_ts.symm
  exact fun s t ↦ funext fun k ↦ hk_all k s t

/-- For any $C^1$ path $x : \mathbb{R} \to \mathbb{R}^d$, `roughSignature` agrees identically
with `smoothFullSignature x`. -/
@[simp, grind =]
theorem roughSignature_smooth {d : ℕ} {p a b : ℝ} (hp : 1 ≤ p)
    (x : ℝ → Fin d → ℝ) (hx : ContDiff ℝ 1 x) (s t : Set.Icc a b) :
    roughSignature (smoothGeometricPRoughPath hp a b x hx) s t =
      smoothFullSignature x s.1 t.1 := by
  refine (roughSignature_unique (smoothGeometricPRoughPath hp a b x hx)
    (fun u v ↦ smoothFullSignature x u.1 v.1)
    (fun u v ↦ by funext k w; rfl)
    (fun u v z ↦ smoothFullSignature_chen hx u.1 v.1 z.1)
    RoughPath.timeControl (RoughPath.isControlOn_timeControl _)
    RoughPath.continuous_timeControl.continuousOn (fun k hk1 ↦ ?_) s t).symm
  by_cases hab : a ≤ b
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hx.continuous_deriv le_rfl).continuousOn (s := Set.Icc a b)
    set C := max M 0
    have hC : 0 ≤ C := le_max_right M 0
    have hbound : ∀ r ∈ Set.Icc a b, ‖deriv x r‖ ≤ C := fun r hr ↦
      (hM r hr).trans (le_max_left M 0)
    set D : ℝ := max (b - a) 1
    have hD : 0 ≤ D := zero_le_one.trans (le_max_right _ _)
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    -- On `s ≤ t` in `[a, b]`: `‖smoothSignatureLevel x k s t‖ ≤ C^k (t - s)^k` and
    -- `(t - s)^k = (t - s)^(k - k/p) * (t - s)^(k/p) ≤ D^k * (t - s)^(k/p)` since `1 ≤ p`.
    refine ⟨C ^ k * D ^ k, by positivity, fun {u v} huv ↦ ?_⟩
    have h1 := norm_smoothSignature_le_of_deriv_le hx hC hbound k u.2.1 huv v.2.2
    have hvu0 : 0 ≤ v.1 - u.1 := sub_nonneg.mpr huv
    have hvu_D : v.1 - u.1 ≤ D := (by linarith [u.2.1, v.2.2] : v.1 - u.1 ≤ b - a).trans
      (le_max_left _ _)
    have hexp1 : 0 ≤ (k : ℝ) - (k : ℝ) / p := by
      have : (k : ℝ) / p ≤ (k : ℝ) := div_le_self (Nat.cast_nonneg k) hp
      linarith
    have hexp_le : (k : ℝ) - (k : ℝ) / p ≤ (k : ℝ) := by
      have : 0 ≤ (k : ℝ) / p := by positivity
      linarith
    have hpow_le : (v.1 - u.1) ^ ((k : ℝ) - (k : ℝ) / p) ≤ D ^ k := by
      have hD1 : 1 ≤ D := le_max_right _ _
      calc (v.1 - u.1) ^ ((k : ℝ) - (k : ℝ) / p)
          ≤ D ^ ((k : ℝ) - (k : ℝ) / p) := Real.rpow_le_rpow hvu0 hvu_D hexp1
        _ ≤ D ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 hexp_le
        _ = D ^ k := Real.rpow_natCast D k
    have hsplit : (v.1 - u.1) ^ k =
        (v.1 - u.1) ^ ((k : ℝ) - (k : ℝ) / p) * (v.1 - u.1) ^ ((k : ℝ) / p) := by
      rw [← Real.rpow_natCast (v.1 - u.1) k]
      rcases hvu0.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (Nat.cast_ne_zero.mpr (by omega)),
          Real.zero_rpow (by positivity : (k : ℝ) / p ≠ 0), mul_zero]
      · rw [← Real.rpow_add hpos]; congr 1; ring
    rw [RoughPath.timeControl_of_le huv]
    refine h1.trans ?_
    rw [hsplit]
    calc C ^ k * ((v.1 - u.1) ^ ((k : ℝ) - (k : ℝ) / p) * (v.1 - u.1) ^ ((k : ℝ) / p))
        ≤ C ^ k * (D ^ k * (v.1 - u.1) ^ ((k : ℝ) / p)) := by
          gcongr
      _ = C ^ k * D ^ k * (v.1 - u.1) ^ ((k : ℝ) / p) := by ring
  · refine ⟨0, le_rfl, fun {u _} _ ↦ absurd (u.2.1.trans u.2.2) hab⟩

end LyonsExtensionTheorem

end ProbabilityTheory
