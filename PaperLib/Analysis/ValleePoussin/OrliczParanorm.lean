module

public import PaperLib.Analysis.ValleePoussin.OrliczSpace

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Positivity

/-!
# F-Norm (Paranorm) and Joint Scalar Continuity on Vallée-Poussin Orlicz Spaces

This module defines the Musielak–Orlicz F-norm `ValleePoussin.vpOrliczFNorm`
\[
  g(x) = \inf\Bigl\{r > 0 \;\Big|\; \forall n,\;
    \bigl(t_n^{B,\lambda}(M, p, r; x)\bigr)^{1 / \max(1, \sup_k p_k)} \le r\Bigr\}
\]
on generalized de la Vallée-Poussin Orlicz sequence spaces, establishing nonnegativity, symmetry,
the triangle inequality on `[V, λ, M, p]_∞`, definiteness when `0 < lam n` and every coordinate
belongs to some block, scalar submultiplicativity `g(c • x) ≤ max 1 ‖c‖ * g(x)`, and joint
continuity of scalar multiplication `(c, x) ↦ c • x` on `[V, λ, M, p]₀`.

## Main declarations

* `ValleePoussin.vpOrliczFNorm`, `ValleePoussin.vpOrliczFNorm_nonneg`,
  `ValleePoussin.vpOrliczFNorm_neg`, `ValleePoussin.vpOrliczFNorm_zero`,
  `ValleePoussin.vpOrliczFNorm_le_of_forall_le`,
  `ValleePoussin.nonempty_vpOrliczFNormSet_of_memVpOrliczBounded`,
  `ValleePoussin.vpOrliczMean_rpow_le_of_vpOrliczFNorm_lt`.
* `ValleePoussin.vpOrliczFNorm_add_le`, `ValleePoussin.vpOrliczFNorm_eq_zero_iff`,
  `ValleePoussin.vpOrliczFNorm_eq_zero_iff_of_memVpOrliczZero`,
  `ValleePoussin.vpOrliczFNorm_smul_le_max`.
* `ValleePoussin.tendsto_vpOrliczFNorm_smul_zero_of_memVpOrliczZero`,
  `ValleePoussin.exists_vpOrliczFNorm_smul_sub_smul_lt`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace ValleePoussin

/-! ### The Vallée-Poussin Orlicz F-norm -/

section FNorm

variable {E : Type*}

section FNormBasic

variable [SeminormedAddCommGroup E] (block : ℕ → Finset ℕ) (lam : ℕ → ℝ)
  (M : PaperLib.MusielakOrliczSeq.OrliczFun) (p : ℕ → ℝ) (x : ℕ → E)

/-- The Vallée-Poussin Orlicz F-norm (paranorm)
`inf {r > 0 | ∀ n, (vpOrliczMean block lam M p r x n) ^ (1 / max 1 (sSup (Set.range p))) ≤ r}`.
-/
noncomputable def vpOrliczFNorm : ℝ :=
  sInf {r : ℝ | 0 < r ∧
    ∀ n, (vpOrliczMean block lam M p r x n) ^ (1 / max 1 (sSup (Set.range p))) ≤ r}

theorem vpOrliczFNorm_def : vpOrliczFNorm block lam M p x =
    sInf {r : ℝ | 0 < r ∧
      ∀ n, (vpOrliczMean block lam M p r x n) ^ (1 / max 1 (sSup (Set.range p))) ≤ r} := rfl

private lemma one_le_max_one_sSup : 1 ≤ max 1 (sSup (Set.range p)) := le_max_left _ _

private lemma inv_max_one_sSup_pos : 0 < 1 / max 1 (sSup (Set.range p)) :=
  one_div_pos.2 (lt_of_lt_of_le zero_lt_one (one_le_max_one_sSup p))

/-- Nonnegativity of `vpOrliczFNorm`. -/
theorem vpOrliczFNorm_nonneg : 0 ≤ vpOrliczFNorm block lam M p x :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- Negation invariance of `vpOrliczFNorm`. -/
@[simp, grind =] theorem vpOrliczFNorm_neg :
    vpOrliczFNorm block lam M p (-x) = vpOrliczFNorm block lam M p x := by
  simp only [vpOrliczFNorm_def, vpOrliczMean_neg]

/-- The F-norm of the zero sequence vanishes whenever `∀ k, p k ≠ 0`. -/
@[simp, grind =] theorem vpOrliczFNorm_zero {p : ℕ → ℝ} (hp : ∀ k, p k ≠ 0) :
    vpOrliczFNorm block lam M p (0 : ℕ → E) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (vpOrliczFNorm_nonneg block lam M p 0)
  rw [zero_add]
  refine csInf_le ⟨0, fun _ h' ↦ h'.1.le⟩ ⟨hε, fun n ↦ ?_⟩
  rw [vpOrliczMean_zero block lam M hp, Real.zero_rpow (inv_max_one_sSup_pos p).ne']
  exact hε.le

end FNormBasic

/-- Any positive radius `r` witnessing the defining bound bounds `vpOrliczFNorm` above. -/
theorem vpOrliczFNorm_le_of_forall_le [SeminormedAddCommGroup E] {block : ℕ → Finset ℕ}
    {lam : ℕ → ℝ} {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ} {x : ℕ → E} {r : ℝ}
    (hr : 0 < r)
    (h : ∀ n, (vpOrliczMean block lam M p r x n) ^ (1 / max 1 (sSup (Set.range p))) ≤ r) :
    vpOrliczFNorm block lam M p x ≤ r :=
  csInf_le ⟨0, fun _ h' ↦ h'.1.le⟩ ⟨hr, h⟩

section FNormProp

variable [SeminormedAddCommGroup E] {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
  {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ} {x y : ℕ → E}

private lemma fNormSet_mono (hlam : ∀ n, 0 ≤ lam n) (hp_pos : ∀ k, 0 < p k)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    (h1 : ∀ n, (vpOrliczMean block lam M p r₁ x n) ^ (1 / max 1 (sSup (Set.range p))) ≤ r₁) :
    ∀ n, (vpOrliczMean block lam M p r₂ x n) ^ (1 / max 1 (sSup (Set.range p))) ≤ r₂ := fun n ↦ by
  have hmean := vpOrliczMean_anti_radius (hlam n) block M (fun k ↦ (hp_pos k).le) hr₁ hle x
  have hpow := Real.rpow_le_rpow (vpOrliczMean_nonneg (hlam n) block M p (hr₁.trans_le hle).le x)
    hmean (inv_max_one_sSup_pos p).le
  exact hpow.trans ((h1 n).trans hle)

/-- Every sequence in `[V, λ, M, p]_∞` has a nonempty F-norm defining set. -/
theorem nonempty_vpOrliczFNormSet_of_memVpOrliczBounded (hlam : ∀ n, 0 ≤ lam n)
    (hp_pos : ∀ k, 0 < p k) (hx : MemVpOrliczBounded block lam M p x) :
    {r : ℝ | 0 < r ∧
      ∀ n, (vpOrliczMean block lam M p r x n) ^ (1 / max 1 (sSup (Set.range p))) ≤ r}.Nonempty := by
  obtain ⟨ρ₀, hρ₀, B, hB⟩ := hx
  set H : ℝ := max 1 (sSup (Set.range p))
  have hH1 : 1 ≤ H := one_le_max_one_sSup p
  set r : ℝ := max ρ₀ (max 1 B)
  have hr_pos : 0 < r := lt_of_lt_of_le hρ₀ (le_max_left _ _)
  have hr1 : 1 ≤ r := (le_max_left 1 B).trans (le_max_right ρ₀ _)
  have hrB : B ≤ r := (le_max_right 1 B).trans (le_max_right ρ₀ _)
  refine ⟨r, hr_pos, fun n ↦ ?_⟩
  have hmean : vpOrliczMean block lam M p r x n ≤ r :=
    (vpOrliczMean_anti_radius (hlam n) block M (fun k ↦ (hp_pos k).le) hρ₀
      (le_max_left _ _) x).trans ((hB ⟨n, rfl⟩).trans hrB)
  have hrpow := Real.rpow_le_rpow (vpOrliczMean_nonneg (hlam n) block M p hr_pos.le x) hmean
    (inv_max_one_sSup_pos p).le
  exact hrpow.trans ((Real.rpow_le_rpow_of_exponent_le hr1
    (div_le_one_of_le₀ hH1 (zero_le_one.trans hH1))).trans_eq (Real.rpow_one r))

/-- If `x ∈ [V, λ, M, p]_∞` and `vpOrliczFNorm ... x < r`, then `r` witnesses the defining
inequality for every `n`. -/
theorem vpOrliczMean_rpow_le_of_vpOrliczFNorm_lt (hlam : ∀ n, 0 ≤ lam n)
    (hp_pos : ∀ k, 0 < p k) (hx : MemVpOrliczBounded block lam M p x) {r : ℝ}
    (hr : vpOrliczFNorm block lam M p x < r) :
    ∀ n, (vpOrliczMean block lam M p r x n) ^ (1 / max 1 (sSup (Set.range p))) ≤ r := by
  have hne := nonempty_vpOrliczFNormSet_of_memVpOrliczBounded hlam hp_pos hx
  obtain ⟨r', hr'mem, hr'lt⟩ := exists_lt_of_csInf_lt hne (by simpa [vpOrliczFNorm_def] using hr)
  exact fNormSet_mono hlam hp_pos hr'mem.1 hr'lt.le hr'mem.2

private lemma vpOrliczMean_le_rpow_of_mem (hlam : ∀ n, 0 ≤ lam n) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n, (vpOrliczMean block lam M p r x n) ^ (1 / max 1 (sSup (Set.range p))) ≤ r)
    (n : ℕ) : vpOrliczMean block lam M p r x n ≤ r ^ max 1 (sSup (Set.range p)) := by
  set H : ℝ := max 1 (sSup (Set.range p))
  have hHpos : 0 < H := zero_lt_one.trans_le (one_le_max_one_sSup p)
  have h1 := Real.rpow_le_rpow
    (Real.rpow_nonneg (vpOrliczMean_nonneg (hlam n) block M p hr x) _) (h n) hHpos.le
  rwa [← Real.rpow_mul (vpOrliczMean_nonneg (hlam n) block M p hr x),
    one_div_mul_cancel hHpos.ne', Real.rpow_one] at h1

/-- Triangle inequality for `vpOrliczFNorm` on `[V, λ, M, p]_∞` (in particular on
`[V, λ, M, p]₀`). -/
theorem vpOrliczFNorm_add_le (hlam : ∀ n, 0 ≤ lam n) (hp_pos : ∀ k, 0 < p k)
    (hx : MemVpOrliczBounded block lam M p x) (hy : MemVpOrliczBounded block lam M p y) :
    vpOrliczFNorm block lam M p (x + y) ≤
      vpOrliczFNorm block lam M p x + vpOrliczFNorm block lam M p y := by
  set H : ℝ := max 1 (sSup (Set.range p))
  have hH1 : 1 ≤ H := one_le_max_one_sSup p
  have hHpos : 0 < H := zero_lt_one.trans_le hH1
  let Sx := {r : ℝ | 0 < r ∧ ∀ n, (vpOrliczMean block lam M p r x n) ^ (1 / H) ≤ r}
  let Sy := {r : ℝ | 0 < r ∧ ∀ n, (vpOrliczMean block lam M p r y n) ^ (1 / H) ≤ r}
  have hSx : Sx.Nonempty := nonempty_vpOrliczFNormSet_of_memVpOrliczBounded hlam hp_pos hx
  have hSy : Sy.Nonempty := nonempty_vpOrliczFNormSet_of_memVpOrliczBounded hlam hp_pos hy
  have hadd_mem : ∀ r₁ ∈ Sx, ∀ r₂ ∈ Sy,
      ∀ n, (vpOrliczMean block lam M p (r₁ + r₂) (x + y) n) ^ (1 / H) ≤ r₁ + r₂ := by
    intro r₁ hr₁ r₂ hr₂ n
    have hmean1 := vpOrliczMean_le_rpow_of_mem hlam hr₁.1.le hr₁.2 n
    have hmean2 := vpOrliczMean_le_rpow_of_mem hlam hr₂.1.le hr₂.2 n
    have hsum : vpOrliczMean block lam M p (r₁ + r₂) (x + y) n ≤ r₁ ^ H + r₂ ^ H :=
      (vpOrliczMean_add_le_sum (hlam n) block M (fun k ↦ (hp_pos k).le) hr₁.1 hr₂.1 x y).trans
        (add_le_add hmean1 hmean2)
    have hrpow := Real.rpow_le_rpow (vpOrliczMean_nonneg (hlam n) block M p
      (add_pos hr₁.1 hr₂.1).le _) hsum (one_div_nonneg.2 hHpos.le)
    exact hrpow.trans (Real.rpow_add_rpow_le_add hr₁.1.le hr₂.1.le hH1)
  have h1 : ∀ r₂ ∈ Sy, vpOrliczFNorm block lam M p (x + y) - r₂ ≤
      vpOrliczFNorm block lam M p x := fun r₂ hr₂ ↦ by
    rw [vpOrliczFNorm_def]
    exact le_csInf hSx fun r₁ hr₁ ↦ sub_le_iff_le_add.2 <|
      vpOrliczFNorm_le_of_forall_le (add_pos hr₁.1 hr₂.1) (hadd_mem r₁ hr₁ r₂ hr₂)
  have h2 : vpOrliczFNorm block lam M p (x + y) - vpOrliczFNorm block lam M p x ≤
      vpOrliczFNorm block lam M p y := by
    rw [vpOrliczFNorm_def]
    exact le_csInf hSy fun r₂ hr₂ ↦ sub_le_comm.1 (h1 r₂ hr₂)
  linarith

end FNormProp

/-- Definiteness of `vpOrliczFNorm` on `[V, λ, M, p]_∞` when every coordinate lies in some block
and `0 < lam n` for all `n`. -/
theorem vpOrliczFNorm_eq_zero_iff [NormedAddCommGroup E] {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 < lam n) (hblock : ∀ k, ∃ n, k ∈ block n)
    {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k) {x : ℕ → E}
    (hx : MemVpOrliczBounded block lam M p x) :
    vpOrliczFNorm block lam M p x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ funext fun k ↦ ?_,
    fun h ↦ by subst h; exact vpOrliczFNorm_zero _ _ _ (fun k ↦ (hp_pos k).ne')⟩
  by_contra hxk
  have hxk_pos : 0 < ‖x k‖ := norm_pos_iff.2 hxk
  obtain ⟨n, hn⟩ := hblock k
  set H : ℝ := max 1 (sSup (Set.range p))
  have hHpos : 0 < H := zero_lt_one.trans_le (one_le_max_one_sSup p)
  have hM1 : 0 < M 1 := M.pos_of_pos zero_lt_one
  have hc_pos : 0 < (lam n)⁻¹ * (M 1) ^ (p k) :=
    mul_pos (inv_pos.2 (hlam n)) (Real.rpow_pos_of_pos hM1 _)
  set r : ℝ := min ‖x k‖ (((lam n)⁻¹ * (M 1) ^ (p k) / 2) ^ (1 / H))
  have hr_pos : 0 < r := lt_min hxk_pos (Real.rpow_pos_of_pos (half_pos hc_pos) _)
  have hlt : vpOrliczFNorm block lam M p x < r := by rw [h0]; exact hr_pos
  have hbound := vpOrliczMean_rpow_le_of_vpOrliczFNorm_lt (fun m ↦ (hlam m).le) hp_pos hx hlt
  have hrH := vpOrliczMean_le_rpow_of_mem (fun m ↦ (hlam m).le) hr_pos.le hbound n
  have hM_ge := M.monotoneOn zero_le_one (div_nonneg hxk_pos.le hr_pos.le)
    ((one_le_div hr_pos).2 (min_le_left _ _))
  have hpow_ge : (M 1) ^ (p k) ≤ (M (‖x k‖ / r)) ^ (p k) :=
    Real.rpow_le_rpow hM1.le hM_ge (hp_pos k).le
  have hsingle : (M (‖x k‖ / r)) ^ (p k) ≤ ∑ j ∈ block n, (M (‖x j‖ / r)) ^ (p j) :=
    Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg
      (M.nonneg (div_nonneg (norm_nonneg _) hr_pos.le)) _) hn
  have hc_le : (lam n)⁻¹ * (M 1) ^ (p k) ≤ vpOrliczMean block lam M p r x n := by
    rw [vpOrliczMean_def]
    exact mul_le_mul_of_nonneg_left (hpow_ge.trans hsingle) (inv_nonneg.2 (hlam n).le)
  have hrH_le : r ^ H ≤ (lam n)⁻¹ * (M 1) ^ (p k) / 2 := by
    calc r ^ H ≤ (((lam n)⁻¹ * (M 1) ^ (p k) / 2) ^ (1 / H)) ^ H :=
          Real.rpow_le_rpow hr_pos.le (min_le_right _ _) hHpos.le
      _ = (lam n)⁻¹ * (M 1) ^ (p k) / 2 := by
          rw [← Real.rpow_mul (half_pos hc_pos).le, one_div_mul_cancel hHpos.ne', Real.rpow_one]
  linarith

/-- Definiteness of `vpOrliczFNorm` on `[V, λ, M, p]₀`. -/
theorem vpOrliczFNorm_eq_zero_iff_of_memVpOrliczZero [NormedAddCommGroup E]
    {block : ℕ → Finset ℕ} {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n)
    (hblock : ∀ k, ∃ n, k ∈ block n) {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ}
    (hp_pos : ∀ k, 0 < p k) {x : ℕ → E} (hx : MemVpOrliczZero block lam M p x) :
    vpOrliczFNorm block lam M p x = 0 ↔ x = 0 :=
  vpOrliczFNorm_eq_zero_iff hlam hblock hp_pos hx.memVpOrliczBounded

/-- Scalar submultiplicativity bound `vpOrliczFNorm (c • x) ≤ max 1 ‖c‖ * vpOrliczFNorm x`. -/
theorem vpOrliczFNorm_smul_le_max {𝕜 : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {block : ℕ → Finset ℕ} {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n)
    {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k)
    (c : 𝕜) (x : ℕ → E) :
    vpOrliczFNorm block lam M p (c • x) ≤ max 1 ‖c‖ * vpOrliczFNorm block lam M p x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [vpOrliczFNorm_zero block lam M (fun k ↦ (hp_pos k).ne'),
      vpOrliczFNorm_nonneg block lam M p x]
  · set K : ℝ := max 1 ‖c‖
    have hK : 1 ≤ K := le_max_left _ _
    have hK_pos : 0 < K := zero_lt_one.trans_le hK
    set Sx := {r : ℝ | 0 < r ∧
      ∀ n, (vpOrliczMean block lam M p r x n) ^ (1 / max 1 (sSup (Set.range p))) ≤ r}
    by_cases hne : Sx.Nonempty
    · rw [vpOrliczFNorm_def]
      change vpOrliczFNorm block lam M p (c • x) ≤ K * sInf Sx
      have hmul_mem : ∀ r ∈ Sx, ∀ n, (vpOrliczMean block lam M p (K * r) (c • x) n) ^
          (1 / max 1 (sSup (Set.range p))) ≤ K * r := fun r hr n ↦ by
        have hmean : vpOrliczMean block lam M p (K * r) (c • x) n ≤
            vpOrliczMean block lam M p r x n := by
          rw [vpOrliczMean_def, vpOrliczMean_def]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
            (inv_nonneg.2 (hlam n))
          have hdiv_k : ‖(c • x) k‖ / (K * r) ≤ ‖x k‖ / r := by
            rw [Pi.smul_apply, norm_smul]
            calc ‖c‖ * ‖x k‖ / (K * r) ≤ (K * ‖x k‖) / (K * r) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
                    (mul_pos hK_pos hr.1).le
              _ = ‖x k‖ / r := mul_div_mul_left _ _ hK_pos.ne'
          have hMk := M.monotoneOn (div_nonneg (norm_nonneg _) (mul_pos hK_pos hr.1).le)
            (div_nonneg (norm_nonneg _) hr.1.le) hdiv_k
          exact Real.rpow_le_rpow (M.nonneg (div_nonneg (norm_nonneg _) (mul_pos hK_pos hr.1).le))
            hMk (hp_pos k).le
        have hrpow := Real.rpow_le_rpow
          (vpOrliczMean_nonneg (hlam n) block M p (mul_pos hK_pos hr.1).le _) hmean
          (inv_max_one_sSup_pos p).le
        exact hrpow.trans ((hr.2 n).trans (le_mul_of_one_le_left hr.1.le hK))
      have hdiv_le : vpOrliczFNorm block lam M p (c • x) / K ≤ sInf Sx := by
        refine le_csInf hne fun r hr ↦ ?_
        rw [div_le_iff₀ hK_pos, mul_comm]
        exact vpOrliczFNorm_le_of_forall_le (mul_pos hK_pos hr.1) (hmul_mem r hr)
      exact (div_le_iff₀ hK_pos).1 hdiv_le |>.trans_eq (mul_comm _ _)
    · have hSempty : Sx = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
      have hNotBdd : ¬ MemVpOrliczBounded block lam M p x := fun hbdd ↦
        hne (nonempty_vpOrliczFNormSet_of_memVpOrliczBounded hlam hp_pos hbdd)
      have hNotBdd_smul : ¬ MemVpOrliczBounded block lam M p (c • x) := fun hsmul ↦ by
        apply hNotBdd; rw [show x = c⁻¹ • (c • x) by ext k; simp [inv_smul_smul₀ hc]]
        exact hsmul.smul hp_pos c⁻¹
      have hSempty_smul : {r : ℝ | 0 < r ∧ ∀ n, (vpOrliczMean block lam M p r (c • x) n) ^
          (1 / max 1 (sSup (Set.range p))) ≤ r} = ∅ := by
        by_contra hne_smul
        obtain ⟨r, hr_pos, hr_bd⟩ := Set.nonempty_iff_ne_empty.2 hne_smul
        exact hNotBdd_smul ⟨r, hr_pos, r ^ max 1 (sSup (Set.range p)), by
          rintro _ ⟨n, rfl⟩; exact vpOrliczMean_le_rpow_of_mem hlam hr_pos.le hr_bd n⟩
      rw [vpOrliczFNorm_def, vpOrliczFNorm_def, hSempty_smul]
      change sInf ∅ ≤ K * sInf Sx; rw [hSempty, Real.sInf_empty, mul_zero]

/-- Continuity of `c ↦ c • x` at `0` in `vpOrliczFNorm` for every `x ∈ [V, λ, M, p]₀`. -/
theorem tendsto_vpOrliczFNorm_smul_zero_of_memVpOrliczZero {𝕜 : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam n) {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ}
    (hp_pos : ∀ k, 0 < p k) {x : ℕ → E} (hx : MemVpOrliczZero block lam M p x) :
    Tendsto (fun c : 𝕜 ↦ vpOrliczFNorm block lam M p (c • x)) (𝓝 0) (𝓝 0) := by
  obtain ⟨ρ, hρ, htx⟩ := hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  set H : ℝ := max 1 (sSup (Set.range p))
  have hHpos : 0 < H := zero_lt_one.trans_le (one_le_max_one_sSup p)
  set r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hrH : 0 < r ^ H := Real.rpow_pos_of_pos hr H
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htx (Iio_mem_nhds hrH))
  have hfin : ∀ n ∈ Finset.range N, ∃ δn > (0 : ℝ), ∀ c : 𝕜, ‖c‖ < δn →
      vpOrliczMean block lam M p r (c • x) n ≤ r ^ H := by
    intro n _
    have hsum_tend : Tendsto (fun c : 𝕜 ↦ ∑ k ∈ block n, (M (‖c‖ * ‖x k‖ / r)) ^ (p k)) (𝓝 0)
        (𝓝 (∑ k ∈ block n, (M (‖(0 : 𝕜)‖ * ‖x k‖ / r)) ^ (p k))) := by
      refine tendsto_finsetSum (block n) fun k _ ↦ ?_
      have hM_tend : Tendsto (fun c : 𝕜 ↦ M (‖c‖ * ‖x k‖ / r)) (𝓝 0)
          (𝓝 (M (‖(0 : 𝕜)‖ * ‖x k‖ / r))) :=
        (M.continuousOn _ (Set.mem_Ici.2 (by positivity))).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((continuous_norm.mul continuous_const).div_const r).continuousAt.tendsto)
            (Eventually.of_forall fun _ ↦ Set.mem_Ici.2 (by positivity)))
      exact ((Real.continuous_rpow_const (hp_pos k).le).tendsto _).comp hM_tend
    have htend : Tendsto (fun c : 𝕜 ↦ vpOrliczMean block lam M p r (c • x) n) (𝓝 0) (𝓝 0) := by
      have hzero : (lam n)⁻¹ * ∑ k ∈ block n, (M (‖(0 : 𝕜)‖ * ‖x k‖ / r)) ^ (p k) = 0 := by
        simp [M.map_zero, Real.zero_rpow (hp_pos _).ne']
      rw [← hzero]
      refine (hsum_tend.const_mul (lam n)⁻¹).congr fun c ↦ ?_
      rw [vpOrliczMean_def]
      refine congrArg ((lam n)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      simp [Pi.smul_apply, norm_smul]
    obtain ⟨δn, hδn, hball⟩ := Metric.mem_nhds_iff.1 (htend (Iio_mem_nhds hrH))
    exact ⟨δn, hδn, fun c hc ↦ (hball (by simpa [Metric.mem_ball, dist_zero_right] using hc)).le⟩
  choose! δf hδf_pos hδf_bd using hfin
  let δ₁ : ℝ := if hN0 : (Finset.range N).Nonempty then (Finset.range N).inf' hN0 δf else 1
  have hδ₁_pos : 0 < δ₁ := by
    by_cases hN0 : (Finset.range N).Nonempty
    · simp only [δ₁, dite_eq_left hN0, Finset.lt_inf'_iff]; exact fun n hn ↦ hδf_pos n hn
    · simp only [δ₁, dite_eq_right hN0]; exact zero_lt_one
  set δ : ℝ := min (r / ρ) δ₁
  have hδ_pos : 0 < δ := lt_min (div_pos hr hρ) hδ₁_pos
  refine Metric.mem_nhds_iff.2 ⟨δ, hδ_pos, fun c hc ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hc
  change dist (vpOrliczFNorm block lam M p (c • x)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (vpOrliczFNorm_nonneg block lam M p _)]
  have hmean_all : ∀ n, (vpOrliczMean block lam M p r (c • x) n) ^ (1 / H) ≤ r := fun n ↦ by
    have hmean_le : vpOrliczMean block lam M p r (c • x) n ≤ r ^ H := by
      by_cases hn : n < N
      · have hmem : n ∈ Finset.range N := Finset.mem_range.2 hn
        have hne : (Finset.range N).Nonempty := ⟨n, hmem⟩
        exact hδf_bd n hmem c (hc.trans_le ((min_le_right _ _).trans (by
          simp only [δ₁, dite_eq_left hne]; exact Finset.inf'_le _ hmem)))
      · have hdiv : ‖c‖ / r ≤ ρ⁻¹ := (div_le_iff₀ hr).2 (by
          calc ‖c‖ ≤ r / ρ := hc.le.trans (min_le_left _ _)
            _ = ρ⁻¹ * r := by ring)
        have hmono : vpOrliczMean block lam M p r (c • x) n ≤
            vpOrliczMean block lam M p ρ x n := by
          rw [vpOrliczMean_def, vpOrliczMean_def]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
            (inv_nonneg.2 (hlam n))
          have harg : ‖(c • x) k‖ / r ≤ ‖x k‖ / ρ := by
            rw [Pi.smul_apply, norm_smul, div_eq_mul_inv, mul_assoc, mul_comm ‖x k‖ r⁻¹,
              ← mul_assoc, ← div_eq_mul_inv ‖c‖ r, div_eq_mul_inv ‖x k‖ ρ, mul_comm ‖x k‖ ρ⁻¹]
            exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
          exact Real.rpow_le_rpow (M.nonneg (div_nonneg (norm_nonneg _) hr.le))
            (M.monotoneOn (div_nonneg (norm_nonneg _) hr.le)
              (div_nonneg (norm_nonneg _) hρ.le) harg) (hp_pos k).le
        exact hmono.trans (hN n (not_lt.1 hn)).le
    calc (vpOrliczMean block lam M p r (c • x) n) ^ (1 / H)
        ≤ (r ^ H) ^ (1 / H) :=
          Real.rpow_le_rpow (vpOrliczMean_nonneg (hlam n) block M p hr.le _) hmean_le
            (one_div_nonneg.2 hHpos.le)
      _ = r := by rw [← Real.rpow_mul hr.le, mul_one_div_cancel hHpos.ne', Real.rpow_one]
  exact (vpOrliczFNorm_le_of_forall_le hr hmean_all).trans_lt (half_lt_self hε)

/-- Joint continuity of scalar multiplication `(c, x) ↦ c • x` on `[V, λ, M, p]₀`. -/
theorem exists_vpOrliczFNorm_smul_sub_smul_lt {𝕜 : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam n) {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p : ℕ → ℝ}
    (hp_pos : ∀ k, 0 < p k) (c₀ : 𝕜) {x₀ : ℕ → E} (hx₀ : MemVpOrliczZero block lam M p x₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ (c : 𝕜) (x : ℕ → E), MemVpOrliczZero block lam M p x →
      ‖c - c₀‖ < δ → vpOrliczFNorm block lam M p (x - x₀) < δ →
      vpOrliczFNorm block lam M p (c • x - c₀ • x₀) < ε := by
  have ht := tendsto_vpOrliczFNorm_smul_zero_of_memVpOrliczZero (𝕜 := 𝕜) hlam hp_pos hx₀
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.1
    (Metric.tendsto_nhds.1 ht (ε / 3) (by positivity))
  set K : ℝ := 1 + max 1 ‖c₀‖
  have hK : 1 ≤ K := by linarith [le_max_left (1 : ℝ) ‖c₀‖]
  set δ : ℝ := min 1 (min δ₁ (ε / (3 * K)))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min hδ₁ (by positivity))
  refine ⟨δ, hδ, fun c x hx hc hxy ↦ ?_⟩
  have hdiff : c • x - c₀ • x₀ = (c - c₀) • (x - x₀) + (c - c₀) • x₀ + c₀ • (x - x₀) := by
    ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; module
  have hx_sub : MemVpOrliczZero block lam M p (x - x₀) := hx.sub hlam hp_pos hx₀
  have h1 : vpOrliczFNorm block lam M p ((c - c₀) • (x - x₀)) < ε / 3 := by
    have hle := vpOrliczFNorm_smul_le_max (block := block) (M := M) hlam hp_pos (c - c₀) (x - x₀)
    rw [max_eq_left (hc.le.trans (min_le_left _ _)), one_mul] at hle
    exact hle.trans_lt ((hxy.trans_le ((min_le_right _ _).trans (min_le_right _ _))).trans_le
      (div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)))
  have h2 : vpOrliczFNorm block lam M p ((c - c₀) • x₀) < ε / 3 := by
    have hmem : c - c₀ ∈ Metric.ball 0 δ₁ := by
      simpa [Metric.mem_ball, dist_zero_right] using
        hc.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hb := hball hmem
    change dist (vpOrliczFNorm block lam M p ((c - c₀) • x₀)) 0 < ε / 3 at hb
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (vpOrliczFNorm_nonneg block lam M p _)] at hb
  have h3 : vpOrliczFNorm block lam M p (c₀ • (x - x₀)) < ε / 3 := by
    have hle := vpOrliczFNorm_smul_le_max (block := block) (M := M) hlam hp_pos c₀ (x - x₀)
    have hxy_lt := hxy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hKpos : 0 < max 1 ‖c₀‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmul := mul_lt_mul_of_pos_left hxy_lt hKpos
    have hbound : max 1 ‖c₀‖ * (ε / (3 * K)) ≤ ε / 3 := by
      rw [show max 1 ‖c₀‖ * (ε / (3 * K)) = (max 1 ‖c₀‖ / K) * (ε / 3) by field_simp]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    exact hle.trans_lt (hmul.trans_le hbound)
  have htri1 := vpOrliczFNorm_add_le hlam hp_pos
    (((hx_sub.smul hp_pos (c - c₀)).add hlam hp_pos (hx₀.smul hp_pos (c - c₀))).memVpOrliczBounded)
    (hx_sub.smul hp_pos c₀).memVpOrliczBounded
  have htri2 := vpOrliczFNorm_add_le hlam hp_pos
    (hx_sub.smul hp_pos (c - c₀)).memVpOrliczBounded (hx₀.smul hp_pos (c - c₀)).memVpOrliczBounded
  rw [hdiff]; linarith

end FNorm

end ValleePoussin
