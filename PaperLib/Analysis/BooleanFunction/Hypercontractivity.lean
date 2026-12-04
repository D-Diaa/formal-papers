module

public import PaperLib.Analysis.BooleanFunction.NoiseOperator

import PaperLib.Analysis.BooleanFunction.TwoPoint

/-!
# Bonami–Beckner Hypercontractivity and Bounded-Degree Moment Bounds

Tensorized Bonami–Beckner hypercontractivity for the Beckner–Ornstein–Uhlenbeck noise operator
$T_\rho$ on $(\iota \to \mathrm{Bool}) \to \mathbb{R}$, sharpness above the critical correlation
threshold $\sqrt{(p - 1) / (q - 1)}$, moment equivalence for bounded-degree Walsh–Fourier
polynomials, level-$k$ Fourier weight concentration for $\{0, 1\}$-valued indicators, and the
hypercontractive coordinate-influence–spectrum decomposition underlying Friedgut's junta theorem
and the Kahn–Kalai–Linial theorem.

## Main declarations

- `BooleanFunction.cubeLpNorm_noiseOp_bonami_beckner`, `BooleanFunction.cubeLpNorm_two_noiseOp_le`,
  `BooleanFunction.noiseStab_sq_le_cubeLpNorm_sq`, `BooleanFunction.noiseStab_le_cubeLpNorm_sq`,
  `BooleanFunction.cubeLpNorm_noiseOp_le_two`,
  `BooleanFunction.abs_cubeInner_noiseOp_le_cubeLpNorm_mul`: Bonami–Beckner hypercontractivity
  $\|T_\rho f\|_q \le \|f\|_p$ across $1 < p \le 2 \le q$ for $|\rho| \le \sqrt{(p - 1)/(q - 1)}$,
  with $(p, 2)$, $(2, q)$, noise-stability, and symmetric bilinear specializations.
- `BooleanFunction.exists_cubeLpNorm_lt_noiseOp_of_gt_sqrt`,
  `BooleanFunction.exists_cubeLpNorm_lt_noiseOp_of_card_pos`,
  `BooleanFunction.cubeLpNorm_noiseOp_le_iff_of_nonempty`: sharpness of $\sqrt{(p - 1)/(q - 1)}$
  on nonempty hypercubes and exact `iff` characterization.
- `BooleanFunction.fourierWeight_eq_zero_of_card_lt`,
  `BooleanFunction.HasFourierDegreeLE.fourierWeight_eq_zero_of_lt`,
  `BooleanFunction.HasFourierDegreeLE.noiseStab_eq_sum_fourierWeight`,
  `BooleanFunction.HasFourierDegreeLE.sum_fourierWeight_eq`: degree-$d$ truncated noise-stability
  and Parseval weight formulas.
- `BooleanFunction.HasFourierDegreeLE.cubeLpNorm_le_two`,
  `BooleanFunction.HasFourierDegreeLE.cubeLpNorm_four_le_two`,
  `BooleanFunction.HasFourierDegreeLE.cubeExpect_pow_four_le`,
  `BooleanFunction.HasFourierDegreeLE.cubeLpNorm_two_le`,
  `BooleanFunction.HasFourierDegreeLE.cubeLpNorm_two_le_one`,
  `BooleanFunction.HasFourierDegreeLE.cubeLpNorm_le_cubeLpNorm`: bounded-degree moment bounds.
- `BooleanFunction.fourierWeight_le_of_zero_one_valued`,
  `BooleanFunction.fourierWeight_le_inv_pow_mul_rpow_of_zero_one_valued`,
  `BooleanFunction.fourierWeight_le_three_pow_mul_rpow_of_zero_one_valued`: level-$k$ Fourier weight
  concentration for $\{0, 1\}$-valued functions.
- `BooleanFunction.noiseStab_coordDiff_eq_sum_fourierCoeff_sq`,
  `BooleanFunction.IsBoolValued.sum_inv_three_pow_fourierCoeff_sq_le_coordInf`,
  `BooleanFunction.IsBoolValued.sum_three_zpow_fourierCoeff_sq_le_coordInf`,
  `BooleanFunction.IsBoolValued.sum_card_le_fourierCoeff_sq_le_three_pow_mul_coordInf`,
  `BooleanFunction.IsBoolValued.sum_fourierWeight_le_sum_coordInf_rpow`,
  `BooleanFunction.IsBoolValued.cubeVar_le_div_add_three_pow_mul_sum_coordInf`,
  `BooleanFunction.IsBoolValued.sum_not_subset_fourierCoeff_sq_le`: hypercontractive
  influence–spectrum inequalities for Boolean-valued functions.
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators BooleanFunction
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Tensorized Bonami–Beckner Hypercontractivity and Sharpness -/

section BonamiBecknerAux

private lemma cubeLpNorm_div_abs_rpow {ι : Type*} [Fintype ι] {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (g : Ω[ι] → ℝ) :
    cubeLpNorm (q / p) (fun y ↦ |g y| ^ p) = cubeLpNorm q g ^ p := by
  have hqp_ne : q / p ≠ 0 := div_ne_zero hq.ne' hp.ne'
  have hfun : (fun y : Ω[ι] ↦ |(|g y| ^ p)| ^ (q / p)) = fun y ↦ |g y| ^ q := funext fun y ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (g y)) p),
      ← Real.rpow_mul (abs_nonneg (g y)), mul_div_cancel₀ q hp.ne']
  have hnn : 0 ≤ cubeExpect (fun y : Ω[ι] ↦ |g y| ^ q) :=
    cubeExpect_nonneg fun y ↦ Real.rpow_nonneg (abs_nonneg (g y)) q
  rw [cubeLpNorm_def, hfun, cubeLpNorm_def, ← Real.rpow_mul hnn]
  congr 1; field_simp [hp.ne', hq.ne', hqp_ne]

private lemma cubeLpNorm_noiseOp_le_sliceBool {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {p q ρ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 2 ≤ q)
    (hρ : |ρ| ≤ √((p - 1) / (q - 1))) (f : Ω[ι] → ℝ)
    (h₀ : cubeLpNorm q (noiseOp ρ (fun z ↦ f (sliceBool i false z))) ≤
      cubeLpNorm p (fun z ↦ f (sliceBool i false z)))
    (h₁ : cubeLpNorm q (noiseOp ρ (fun z ↦ f (sliceBool i true z))) ≤
      cubeLpNorm p (fun z ↦ f (sliceBool i true z))) :
    cubeLpNorm q (noiseOp ρ f) ≤ cubeLpNorm p f := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := by linarith
  let r : ℝ := q / p
  have hr1 : 1 ≤ r := (one_le_div hp0).mpr (hp2.trans hq)
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  let U₀ : ({j : ι // j ≠ i} → Bool) → ℝ := fun y ↦
    |noiseOp ρ (fun z ↦ f (sliceBool i false z)) y| ^ p
  let U₁ : ({j : ι // j ≠ i} → Bool) → ℝ := fun y ↦
    |noiseOp ρ (fun z ↦ f (sliceBool i true z)) y| ^ p
  have hpt : ∀ y : {j : ι // j ≠ i} → Bool,
      (|noiseOp ρ f (sliceBool i false y)| ^ q + |noiseOp ρ f (sliceBool i true y)| ^ q) / 2 ≤
        ((U₀ y + U₁ y) / 2) ^ r := fun y ↦ by
    let g₀ := noiseOp ρ (fun z ↦ f (sliceBool i false z)) y
    let g₁ := noiseOp ρ (fun z ↦ f (sliceBool i true z)) y
    have hbb := twoPoint_bonami_beckner_rpow hp1 hp2 hq hρ ((g₀ + g₁) / 2) ((g₀ - g₁) / 2)
    rw [show (g₀ + g₁) / 2 + (g₀ - g₁) / 2 = g₀ by ring,
      show (g₀ + g₁) / 2 - (g₀ - g₁) / 2 = g₁ by ring] at hbb
    rwa [noiseOp_sliceBool_false i ρ f y, noiseOp_sliceBool_true i ρ f y]
  have havg : (cubeExpect (fun y ↦ |noiseOp ρ f (sliceBool i false y)| ^ q) +
      cubeExpect (fun y ↦ |noiseOp ρ f (sliceBool i true y)| ^ q)) / 2 =
      cubeExpect (fun y ↦ (|noiseOp ρ f (sliceBool i false y)| ^ q +
        |noiseOp ρ f (sliceBool i true y)| ^ q) / 2) := by
    rw [show (fun y : {j : ι // j ≠ i} → Bool ↦ (|noiseOp ρ f (sliceBool i false y)| ^ q +
        |noiseOp ρ f (sliceBool i true y)| ^ q) / 2) = fun y ↦ (1 / 2 : ℝ) *
        (|noiseOp ρ f (sliceBool i false y)| ^ q + |noiseOp ρ f (sliceBool i true y)| ^ q) from
      funext fun _ ↦ by ring, cubeExpect_smul, cubeExpect_add]
    ring
  have hexp_q : cubeLpNorm q (noiseOp ρ f) ^ q ≤
      cubeLpNorm r (fun y ↦ (1 / 2 : ℝ) * (U₀ + U₁) y) ^ r := by
    rw [cubeLpNorm_rpow hq0, cubeExpect_eq_avg_sliceBool i, havg, cubeLpNorm_rpow hr0]
    refine (cubeExpect_mono hpt).trans_eq (congr_arg cubeExpect (funext fun y ↦ ?_))
    have hnn : 0 ≤ (U₀ y + U₁ y) / 2 := div_nonneg (add_nonneg
      (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) p)) zero_le_two
    rw [show (1 / 2 : ℝ) * (U₀ + U₁) y = (U₀ y + U₁ y) / 2 by
      change (1 / 2 : ℝ) * (U₀ y + U₁ y) = (U₀ y + U₁ y) / 2; ring, abs_of_nonneg hnn]
  have hrpow_inv := Real.rpow_le_rpow
    (Real.rpow_nonneg (cubeLpNorm_nonneg q (noiseOp ρ f)) q) hexp_q (by positivity : 0 ≤ 1 / r)
  rw [← Real.rpow_mul (cubeLpNorm_nonneg q (noiseOp ρ f)),
    ← Real.rpow_mul (cubeLpNorm_nonneg r _), mul_one_div_cancel hr0.ne', Real.rpow_one,
    show q * (1 / r) = p by dsimp [r]; field_simp [hp0.ne', hq0.ne']] at hrpow_inv
  have hmink : cubeLpNorm r (fun y ↦ (1 / 2 : ℝ) * (U₀ + U₁) y) ≤
      (cubeLpNorm q (noiseOp ρ (fun z ↦ f (sliceBool i false z))) ^ p +
        cubeLpNorm q (noiseOp ρ (fun z ↦ f (sliceBool i true z))) ^ p) / 2 := by
    calc cubeLpNorm r (fun y ↦ (1 / 2 : ℝ) * (U₀ + U₁) y)
        = (1 / 2 : ℝ) * cubeLpNorm r (U₀ + U₁) := by
          rw [cubeLpNorm_smul hr0, abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (cubeLpNorm r U₀ + cubeLpNorm r U₁) :=
          mul_le_mul_of_nonneg_left (cubeLpNorm_add_le hr1 U₀ U₁) (by norm_num)
      _ = (cubeLpNorm q (noiseOp ρ (fun z ↦ f (sliceBool i false z))) ^ p +
            cubeLpNorm q (noiseOp ρ (fun z ↦ f (sliceBool i true z))) ^ p) / 2 := by
          rw [cubeLpNorm_div_abs_rpow hp0 hq0, cubeLpNorm_div_abs_rpow hp0 hq0]; ring
  have h₀_pow : cubeLpNorm q (noiseOp ρ (fun z ↦ f (sliceBool i false z))) ^ p ≤
      cubeExpect (fun z ↦ |f (sliceBool i false z)| ^ p) :=
    (Real.rpow_le_rpow (cubeLpNorm_nonneg q _) h₀ hp0.le).trans_eq (cubeLpNorm_rpow hp0 _)
  have h₁_pow : cubeLpNorm q (noiseOp ρ (fun z ↦ f (sliceBool i true z))) ^ p ≤
      cubeExpect (fun z ↦ |f (sliceBool i true z)| ^ p) :=
    (Real.rpow_le_rpow (cubeLpNorm_nonneg q _) h₁ hp0.le).trans_eq (cubeLpNorm_rpow hp0 _)
  have hp_pow : cubeLpNorm q (noiseOp ρ f) ^ p ≤ cubeLpNorm p f ^ p := by
    rw [cubeLpNorm_rpow hp0 f, cubeExpect_eq_avg_sliceBool i (fun x ↦ |f x| ^ p)]
    linarith [hrpow_inv.trans hmink]
  have hfinal := Real.rpow_le_rpow
    (Real.rpow_nonneg (cubeLpNorm_nonneg q _) p) hp_pow (by positivity : 0 ≤ 1 / p)
  simpa only [← Real.rpow_mul (cubeLpNorm_nonneg q _), ← Real.rpow_mul (cubeLpNorm_nonneg p _),
    mul_one_div_cancel hp0.ne', Real.rpow_one] using hfinal

private lemma cubeLpNorm_noiseOp_bonami_beckner_aux.{u} {p q ρ : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 2 ≤ q) (hρ : |ρ| ≤ √((p - 1) / (q - 1))) :
    ∀ (n : ℕ) {ι : Type u} [Fintype ι], Fintype.card ι = n →
      ∀ (f : Ω[ι] → ℝ), cubeLpNorm q (noiseOp ρ f) ≤ cubeLpNorm p f := by
  intro n; induction n with
  | zero =>
    intro ι _ hcard f
    have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have hf_const : f = fun _ : Ω[ι] ↦ f isEmptyElim :=
      funext fun _ ↦ congr_arg f (funext fun i ↦ hempty.elim i)
    rw [hf_const, noiseOp_const, cubeLpNorm_const (by linarith),
      cubeLpNorm_const (zero_lt_one.trans hp1)]
  | succ n ih =>
    intro ι _ hcard f
    classical
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hcard_compl : Fintype.card {j : ι // j ≠ i} = n := by
      have heq : Fintype.card {j : ι // j = i} = 1 := Fintype.card_unique
      have hadd : Fintype.card {j : ι // j ≠ i} + 1 = Fintype.card ι := by
        rw [Fintype.card_subtype_compl, heq]
        exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)
      omega
    exact cubeLpNorm_noiseOp_le_sliceBool i hp1 hp2 hq hρ f (ih hcard_compl _) (ih hcard_compl _)

end BonamiBecknerAux

section BonamiBeckner

variable {ι : Type*} [Fintype ι]

/-- **Bonami–Beckner Hypercontractivity on the Boolean Hypercube**: for any finite index type
$\iota$, exponents $1 < p \le 2 \le q$, correlation $\rho \in \mathbb{R}$ satisfying
$|\rho| \le \sqrt{(p - 1) / (q - 1)}$, and $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$,
$\|T_\rho f\|_q \le \|f\|_p$. -/
theorem cubeLpNorm_noiseOp_bonami_beckner {p q ρ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 2 ≤ q)
    (hρ : |ρ| ≤ √((p - 1) / (q - 1))) (f : Ω[ι] → ℝ) :
    cubeLpNorm q (noiseOp ρ f) ≤ cubeLpNorm p f :=
  cubeLpNorm_noiseOp_bonami_beckner_aux hp1 hp2 hq hρ (Fintype.card ι) rfl f

/-- **$(p, 2)$ Bonami–Beckner Hypercontractivity**: for $1 < p \le 2$ and $|\rho| \le \sqrt{p - 1}$,
$\|T_\rho f\|_2 \le \|f\|_p$. -/
theorem cubeLpNorm_two_noiseOp_le {p ρ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hρ : |ρ| ≤ √(p - 1))
    (f : Ω[ι] → ℝ) :
    cubeLpNorm 2 (noiseOp ρ f) ≤ cubeLpNorm p f :=
  cubeLpNorm_noiseOp_bonami_beckner hp1 hp2 le_rfl
    (by simpa only [show (2 : ℝ) - 1 = 1 by norm_num, div_one] using hρ) f

/-- Squared $(p, 2)$ Bonami–Beckner inequality in terms of noise stability: for $1 < p \le 2$ and
$|\rho| \le \sqrt{p - 1}$, $\mathrm{Stab}_{\rho^2}(f) \le \|f\|_p^2$. -/
theorem noiseStab_sq_le_cubeLpNorm_sq {p ρ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hρ : |ρ| ≤ √(p - 1))
    (f : Ω[ι] → ℝ) :
    noiseStab (ρ ^ 2) f ≤ cubeLpNorm p f ^ 2 := by
  rw [← cubeLpNorm_two_noiseOp_sq]
  exact pow_le_pow_left₀ (cubeLpNorm_nonneg 2 _) (cubeLpNorm_two_noiseOp_le hp1 hp2 hρ f) 2

/-- Direct noise-stability hypercontractivity bound: for $1 < p \le 2$ and $0 \le \tau \le p - 1$,
$\mathrm{Stab}_\tau(f) \le \|f\|_p^2$. -/
theorem noiseStab_le_cubeLpNorm_sq {p τ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ p - 1) (f : Ω[ι] → ℝ) :
    noiseStab τ f ≤ cubeLpNorm p f ^ 2 := by
  have hρ : |√τ| ≤ √(p - 1) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg τ)]; exact Real.sqrt_le_sqrt hτ
  simpa only [Real.sq_sqrt hτ0] using noiseStab_sq_le_cubeLpNorm_sq hp1 hp2 hρ f

/-- **$(2, q)$ Bonami–Beckner Hypercontractivity**: for $2 \le q$ and
$|\rho| \le 1 / \sqrt{q - 1}$, $\|T_\rho f\|_q \le \|f\|_2$. -/
theorem cubeLpNorm_noiseOp_le_two {q ρ : ℝ} (hq : 2 ≤ q) (hρ : |ρ| ≤ 1 / √(q - 1))
    (f : Ω[ι] → ℝ) :
    cubeLpNorm q (noiseOp ρ f) ≤ cubeLpNorm 2 f := by
  refine cubeLpNorm_noiseOp_bonami_beckner one_lt_two le_rfl hq ?_ f
  rwa [show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Symmetric bilinear Bonami–Beckner inequality: for $1 < r, s \le 2$ and
$|\rho| \le \sqrt{(r - 1)(s - 1)}$, $|\langle f, T_\rho g \rangle| \le \|f\|_r\,\|g\|_s$. -/
theorem abs_cubeInner_noiseOp_le_cubeLpNorm_mul {r s ρ : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hs1 : 1 < s) (hs2 : s ≤ 2) (hρ : |ρ| ≤ √((r - 1) * (s - 1))) (f g : Ω[ι] → ℝ) :
    |cubeInner f (noiseOp ρ g)| ≤ cubeLpNorm r f * cubeLpNorm s g := by
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hr_sub : 0 < r - 1 := sub_pos.mpr hr1
  let r' : ℝ := r / (r - 1)
  have hr'2 : 2 ≤ r' := (le_div_iff₀ hr_sub).mpr (by linarith)
  have hr'1 : 1 < r' := by linarith
  have hconj : 1 / r + 1 / r' = 1 := by dsimp [r']; field_simp [hr_pos.ne', hr_sub.ne']; ring
  have hρ' : |ρ| ≤ √((s - 1) / (r' - 1)) := by
    have hsub : (s - 1) / (r' - 1) = (r - 1) * (s - 1) := by
      dsimp [r']; field_simp [hr_sub.ne']; ring
    rwa [hsub]
  calc |cubeInner f (noiseOp ρ g)|
      ≤ cubeLpNorm r f * cubeLpNorm r' (noiseOp ρ g) :=
        abs_cubeInner_le_cubeLpNorm_mul hr1 hr'1 hconj f (noiseOp ρ g)
    _ ≤ cubeLpNorm r f * cubeLpNorm s g :=
        mul_le_mul_of_nonneg_left
          (cubeLpNorm_noiseOp_bonami_beckner hs1 hs2 hr'2 hρ' g) (cubeLpNorm_nonneg r f)

/-- **Sharpness of Bonami–Beckner Hypercontractivity** on any nonempty finite index type: for
$1 < p \le 2 \le q$ and $|\rho| > \sqrt{(p - 1) / (q - 1)}$, there exists
$f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ such that $\|f\|_p < \|T_\rho f\|_q$. -/
theorem exists_cubeLpNorm_lt_noiseOp_of_gt_sqrt [Nonempty ι] {p q ρ : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 2 ≤ q) (hρ : √((p - 1) / (q - 1)) < |ρ|) :
    ∃ f : Ω[ι] → ℝ, cubeLpNorm p f < cubeLpNorm q (noiseOp ρ f) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨δ, _, hlt⟩ := exists_affine_singleton_cubeLpNorm_lt_of_gt_sqrt i₀ hp1 hp2 hq hρ
  refine ⟨fun x ↦ 1 + δ * walshChar {i₀} x, ?_⟩
  have hop : noiseOp ρ (fun x : Ω[ι] ↦ 1 + δ * walshChar {i₀} x) =
      fun x ↦ 1 + (ρ * δ) * walshChar {i₀} x := by
    rw [noiseOp_add, noiseOp_const, noiseOp_smul, noiseOp_walshChar]
    funext x; simp only [Finset.card_singleton, pow_one]; ring
  rwa [hop]

/-- Cardinality-guarded sharpness of Bonami–Beckner hypercontractivity: if $1 \le |\iota|$,
$1 < p \le 2 \le q$, and $|\rho| > \sqrt{(p - 1) / (q - 1)}$, there exists
$f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ such that $\|f\|_p < \|T_\rho f\|_q$. -/
theorem exists_cubeLpNorm_lt_noiseOp_of_card_pos (hcard : 1 ≤ Fintype.card ι) {p q ρ : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 2 ≤ q) (hρ : √((p - 1) / (q - 1)) < |ρ|) :
    ∃ f : Ω[ι] → ℝ, cubeLpNorm p f < cubeLpNorm q (noiseOp ρ f) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp hcard
  exact exists_cubeLpNorm_lt_noiseOp_of_gt_sqrt hp1 hp2 hq hρ

/-- Exact hypercontractivity characterization on a nonempty Boolean hypercube: for
$1 < p \le 2 \le q$, $\|T_\rho f\|_q \le \|f\|_p$ holds for all
$f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ if and only if
$|\rho| \le \sqrt{(p - 1) / (q - 1)}$. -/
theorem cubeLpNorm_noiseOp_le_iff_of_nonempty [Nonempty ι] {p q ρ : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 2 ≤ q) :
    (∀ f : Ω[ι] → ℝ, cubeLpNorm q (noiseOp ρ f) ≤ cubeLpNorm p f) ↔
      |ρ| ≤ √((p - 1) / (q - 1)) := by
  refine ⟨fun hall ↦ ?_, fun hρ f ↦ cubeLpNorm_noiseOp_bonami_beckner hp1 hp2 hq hρ f⟩
  by_contra hnot
  obtain ⟨f, hf⟩ := exists_cubeLpNorm_lt_noiseOp_of_gt_sqrt (ι := ι) hp1 hp2 hq
    (lt_of_not_ge hnot)
  exact (hall f).not_gt hf

end BonamiBeckner

/-! ### Bounded-Degree Moment Equivalence and Level-$k$ Concentration -/

section BoundedDegreeMoments

variable {ι : Type*} [Fintype ι]

/-- Above dimension $|\iota|$, the homogeneous level-$k$ Fourier weight vanishes identically. -/
theorem fourierWeight_eq_zero_of_card_lt {k : ℕ} (hk : Fintype.card ι < k) (f : Ω[ι] → ℝ) :
    fourierWeight k f = 0 := by
  rw [fourierWeight_def]
  exact Finset.sum_eq_zero fun S hS ↦
    absurd ((Finset.mem_powersetCard.mp hS).2 ▸ S.card_le_univ) (not_le_of_gt hk)

/-- If $f$ has Walsh–Fourier degree at most $d$, every Fourier level weight $W^k[f]$ with $d < k$
vanishes. -/
theorem HasFourierDegreeLE.fourierWeight_eq_zero_of_lt {d k : ℕ} {f : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE d f) (hk : d < k) :
    fourierWeight k f = 0 := by
  rw [fourierWeight_def]
  exact Finset.sum_eq_zero fun S hS ↦ by
    rw [hasFourierDegreeLE_iff.mp hf S ((Finset.mem_powersetCard.mp hS).2 ▸ hk), sq, zero_mul]

/-- Truncated noise-stability weight formula for functions of Walsh–Fourier degree at most $d$:
$\mathrm{Stab}_\rho(f) = \sum_{k = 0}^d \rho^k\,W^k[f]$. -/
theorem HasFourierDegreeLE.noiseStab_eq_sum_fourierWeight {d : ℕ} {f : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE d f) (ρ : ℝ) :
    noiseStab ρ f = ∑ k ∈ Finset.range (d + 1), ρ ^ k * fourierWeight k f := by
  rw [BooleanFunction.noiseStab_eq_sum_fourierWeight ρ f]
  let N : ℕ := max d (Fintype.card ι) + 1
  have h1 : (∑ k ∈ Finset.range (Fintype.card ι + 1), ρ ^ k * fourierWeight k f) =
      ∑ k ∈ Finset.range N, ρ ^ k * fourierWeight k f :=
    Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right d _))) fun k _ hnot ↦ by
      rw [fourierWeight_eq_zero_of_card_lt (by simp only [Finset.mem_range] at hnot; omega) f,
        mul_zero]
  have h2 : (∑ k ∈ Finset.range (d + 1), ρ ^ k * fourierWeight k f) =
      ∑ k ∈ Finset.range N, ρ ^ k * fourierWeight k f :=
    Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left d _))) fun k _ hnot ↦ by
      rw [hf.fourierWeight_eq_zero_of_lt (by simp only [Finset.mem_range] at hnot; omega),
        mul_zero]
  exact h1.trans h2.symm

/-- Truncated Parseval weight identity for functions of Walsh–Fourier degree at most $d$:
$\sum_{k = 0}^d W^k[f] = \mathbb{E}[f^2]$. -/
theorem HasFourierDegreeLE.sum_fourierWeight_eq {d : ℕ} {f : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE d f) :
    (∑ k ∈ Finset.range (d + 1), fourierWeight k f) = cubeExpect (fun x ↦ f x ^ 2) := by
  simpa only [noiseStab_one, one_pow, one_mul] using (hf.noiseStab_eq_sum_fourierWeight 1).symm

/-- **Bounded-Degree Upper Moment Bound ($q \ge 2$)**: if
$f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ has Walsh–Fourier degree at most $d$, then for
every $q \ge 2$, $\|f\|_q \le (q - 1)^{d / 2}\,\|f\|_2$. -/
theorem HasFourierDegreeLE.cubeLpNorm_le_two {d : ℕ} {f : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE d f) {q : ℝ} (hq : 2 ≤ q) :
    cubeLpNorm q f ≤ (q - 1) ^ ((d : ℝ) / 2) * cubeLpNorm 2 f := by
  have hq_pos : 0 < q - 1 := by linarith
  have hsq_pos : 0 < √(q - 1) := Real.sqrt_pos.mpr hq_pos
  let ρ : ℝ := (√(q - 1))⁻¹
  let g : Ω[ι] → ℝ := BooleanFunction.noiseOp (√(q - 1)) f
  have hbb : cubeLpNorm q f ≤ cubeLpNorm 2 g := by
    have hrec : BooleanFunction.noiseOp ρ g = f := by
      dsimp [g, ρ]; rw [noiseOp_noiseOp, inv_mul_cancel₀ hsq_pos.ne', noiseOp_one]
    rw [← hrec]
    exact cubeLpNorm_noiseOp_le_two hq
      (by dsimp [ρ]; rw [abs_of_pos (inv_pos.mpr hsq_pos), one_div]) g
  have hg_sq : cubeLpNorm 2 g ^ 2 ≤ ((q - 1) ^ ((d : ℝ) / 2) * cubeLpNorm 2 f) ^ 2 := by
    have hd_pow : ((q - 1) ^ ((d : ℝ) / 2)) ^ 2 = (q - 1) ^ d := by
      rw [← Real.rpow_two, ← Real.rpow_mul hq_pos.le, div_mul_cancel₀ _ two_ne_zero,
        Real.rpow_natCast]
    dsimp [g]
    rw [cubeLpNorm_two_noiseOp_sq, Real.sq_sqrt hq_pos.le, hf.noiseStab_eq_sum_fourierWeight,
      mul_pow, hd_pow, cubeLpNorm_two_sq, ← hf.sum_fourierWeight_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      (fourierWeight_nonneg k f)
  have hrhs_nn : 0 ≤ (q - 1) ^ ((d : ℝ) / 2) * cubeLpNorm 2 f :=
    mul_nonneg (Real.rpow_nonneg hq_pos.le _) (cubeLpNorm_nonneg 2 f)
  exact hbb.trans (by nlinarith [cubeLpNorm_nonneg 2 g])

/-- Fourth-norm specialization for degree-$\le d$ polynomials:
$\|f\|_4 \le 3^{d / 2}\,\|f\|_2$. -/
theorem HasFourierDegreeLE.cubeLpNorm_four_le_two {d : ℕ} {f : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE d f) :
    cubeLpNorm 4 f ≤ (3 : ℝ) ^ ((d : ℝ) / 2) * cubeLpNorm 2 f := by
  simpa only [show (4 : ℝ) - 1 = 3 by norm_num] using hf.cubeLpNorm_le_two (q := 4) (by norm_num)

/-- Raw fourth-moment hypercontractive bound for degree-$\le d$ polynomials:
$\mathbb{E}[f^4] \le 9^d\,(\mathbb{E}[f^2])^2$. -/
theorem HasFourierDegreeLE.cubeExpect_pow_four_le {d : ℕ} {f : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE d f) :
    cubeExpect (fun x ↦ f x ^ 4) ≤ (9 : ℝ) ^ d * cubeExpect (fun x ↦ f x ^ 2) ^ 2 := by
  have h4 : cubeExpect (fun x ↦ f x ^ 4) = cubeLpNorm 4 f ^ 4 := by
    have hr := (cubeLpNorm_rpow (p := 4) (by norm_num) f).symm
    rw [Real.rpow_ofNat] at hr
    refine (congr_arg cubeExpect (funext fun x ↦ ?_)).trans hr
    rw [Real.rpow_ofNat]
    linear_combination -(|f x| ^ 2 + f x ^ 2) * sq_abs (f x)
  have hpow := pow_le_pow_left₀ (cubeLpNorm_nonneg 4 f) hf.cubeLpNorm_four_le_two 4
  have h3_9 : ((3 : ℝ) ^ ((d : ℝ) / 2)) ^ 4 = (9 : ℝ) ^ d := by
    rw [← Real.rpow_ofNat ((3 : ℝ) ^ ((d : ℝ) / 2)) 4, ← Real.rpow_mul (by norm_num),
      show (d : ℝ) / 2 * 4 = ((2 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]
    norm_num
  have h2_4 : cubeLpNorm 2 f ^ 4 = cubeExpect (fun x ↦ f x ^ 2) ^ 2 := by
    rw [← cubeLpNorm_two_sq]; ring
  rw [h4]
  calc cubeLpNorm 4 f ^ 4
      ≤ ((3 : ℝ) ^ ((d : ℝ) / 2) * cubeLpNorm 2 f) ^ 4 := hpow
    _ = (9 : ℝ) ^ d * cubeExpect (fun x ↦ f x ^ 2) ^ 2 := by rw [mul_pow, h3_9, h2_4]

/-- **Bounded-Degree Lower Moment Bound ($1 < p \le 2$)**: if
$f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ has Walsh–Fourier degree at most $d$, then for every
$1 < p \le 2$, $\|f\|_2 \le (p - 1)^{-d / 2}\,\|f\|_p$. -/
theorem HasFourierDegreeLE.cubeLpNorm_two_le {d : ℕ} {f : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE d f) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    cubeLpNorm 2 f ≤ (p - 1) ^ (-((d : ℝ) / 2)) * cubeLpNorm p f := by
  have hp_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hp_le1 : p - 1 ≤ 1 := by linarith
  have hstab : (p - 1) ^ d * cubeLpNorm 2 f ^ 2 ≤ cubeLpNorm p f ^ 2 := by
    calc (p - 1) ^ d * cubeLpNorm 2 f ^ 2
        = ∑ k ∈ Finset.range (d + 1), (p - 1) ^ d * fourierWeight k f := by
          rw [cubeLpNorm_two_sq, ← hf.sum_fourierWeight_eq, Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range (d + 1), (p - 1) ^ k * fourierWeight k f :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hp_pos.le hp_le1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
            (fourierWeight_nonneg k f)
      _ = noiseStab (p - 1) f := (hf.noiseStab_eq_sum_fourierWeight (p - 1)).symm
      _ ≤ cubeLpNorm p f ^ 2 := noiseStab_le_cubeLpNorm_sq hp1 hp2 hp_pos.le le_rfl f
  have hmul_sq : ((p - 1) ^ ((d : ℝ) / 2) * cubeLpNorm 2 f) ^ 2 ≤ cubeLpNorm p f ^ 2 := by
    rwa [mul_pow, ← Real.rpow_two, ← Real.rpow_mul hp_pos.le, div_mul_cancel₀ _ two_ne_zero,
      Real.rpow_natCast]
  have hmul_le : (p - 1) ^ ((d : ℝ) / 2) * cubeLpNorm 2 f ≤ cubeLpNorm p f := by
    have hnn := mul_nonneg (Real.rpow_nonneg hp_pos.le ((d : ℝ) / 2)) (cubeLpNorm_nonneg 2 f)
    nlinarith [cubeLpNorm_nonneg p f]
  rw [show cubeLpNorm 2 f =
      (p - 1) ^ (-((d : ℝ) / 2)) * ((p - 1) ^ ((d : ℝ) / 2) * cubeLpNorm 2 f) by
    rw [← mul_assoc, ← Real.rpow_add hp_pos, neg_add_cancel, Real.rpow_zero, one_mul]]
  exact mul_le_mul_of_nonneg_left hmul_le (Real.rpow_nonneg hp_pos.le _)

/-- **$L^2$–$L^1$ Norm Equivalence for Bounded-Degree Polynomials**: if
$f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ has Walsh–Fourier degree at most $d$, then
$\|f\|_2 \le 3^d\,\|f\|_1$. -/
theorem HasFourierDegreeLE.cubeLpNorm_two_le_one {d : ℕ} {f : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE d f) :
    cubeLpNorm 2 f ≤ (3 : ℝ) ^ d * cubeLpNorm 1 f := by
  let g₁ : Ω[ι] → ℝ := fun x ↦ |f x| ^ ((2 : ℝ) / 3)
  let g₂ : Ω[ι] → ℝ := fun x ↦ |f x| ^ ((4 : ℝ) / 3)
  have hinner : cubeInner g₁ g₂ = cubeLpNorm 2 f ^ 2 := by
    rw [cubeLpNorm_two_sq, cubeInner_def]
    refine congr_arg cubeExpect (funext fun x ↦ ?_)
    dsimp [g₁, g₂]
    rcases eq_or_lt_of_le (abs_nonneg (f x)) with h0 | hpos
    · simp [abs_eq_zero.mp h0.symm]
    · rw [← Real.rpow_add hpos, show (2 : ℝ) / 3 + 4 / 3 = 2 by ring, Real.rpow_two, sq_abs]
  have hg₁_norm : cubeLpNorm (3 / 2) g₁ = cubeLpNorm 1 f ^ ((2 : ℝ) / 3) := by
    rw [cubeLpNorm_def, cubeLpNorm_one, show (fun x : Ω[ι] ↦ |g₁ x| ^ (3 / 2 : ℝ)) =
      fun x ↦ |f x| from funext fun x ↦ by
        dsimp [g₁]; rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) / 3 * (3 / 2) = 1 by ring, Real.rpow_one]]
    congr 1; norm_num
  have hg₂_norm : cubeLpNorm 3 g₂ = cubeLpNorm 4 f ^ ((4 : ℝ) / 3) := by
    rw [cubeLpNorm_def, show (fun x : Ω[ι] ↦ |g₂ x| ^ (3 : ℝ)) = fun x ↦ |f x| ^ (4 : ℝ) from
      funext fun x ↦ by dsimp [g₂]; rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), show (4 : ℝ) / 3 * 3 = 4 by ring],
      ← cubeLpNorm_rpow (p := 4) (by norm_num) f, ← Real.rpow_mul (cubeLpNorm_nonneg 4 f),
      show (4 : ℝ) * (1 / 3) = 4 / 3 by ring]
  have hhold : cubeLpNorm 2 f ^ 2 ≤ cubeLpNorm (3 / 2) g₁ * cubeLpNorm 3 g₂ := by
    have habs : |cubeInner g₁ g₂| = cubeLpNorm 2 f ^ 2 := by
      rw [hinner, abs_of_nonneg (sq_nonneg (cubeLpNorm 2 f))]
    rw [← habs]
    exact abs_cubeInner_le_cubeLpNorm_mul (p := 3 / 2) (q := 3) (by norm_num) (by norm_num)
      (by norm_num) g₁ g₂
  have h4_bound : cubeLpNorm 4 f ^ ((4 : ℝ) / 3) ≤
      ((3 : ℝ) ^ d) ^ ((2 : ℝ) / 3) * cubeLpNorm 2 f ^ ((4 : ℝ) / 3) := by
    calc cubeLpNorm 4 f ^ ((4 : ℝ) / 3)
        ≤ ((3 : ℝ) ^ ((d : ℝ) / 2) * cubeLpNorm 2 f) ^ ((4 : ℝ) / 3) :=
          Real.rpow_le_rpow (cubeLpNorm_nonneg 4 f) hf.cubeLpNorm_four_le_two (by positivity)
      _ = ((3 : ℝ) ^ ((d : ℝ) / 2)) ^ ((4 : ℝ) / 3) * cubeLpNorm 2 f ^ ((4 : ℝ) / 3) :=
          Real.mul_rpow (by positivity) (cubeLpNorm_nonneg 2 f)
      _ = ((3 : ℝ) ^ d) ^ ((2 : ℝ) / 3) * cubeLpNorm 2 f ^ ((4 : ℝ) / 3) := by
          congr 1; rw [← Real.rpow_natCast (3 : ℝ) d, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num)]; congr 1; ring
  let A : ℝ := cubeLpNorm 2 f
  let B : ℝ := (3 : ℝ) ^ d * cubeLpNorm 1 f
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (cubeLpNorm_nonneg 1 f)
  rcases eq_or_lt_of_le (cubeLpNorm_nonneg 2 f) with hA0 | hA_pos
  · exact hA0.symm.trans_le hB_nn
  · have hcomb : A ^ ((2 : ℝ) / 3) * A ^ ((4 : ℝ) / 3) ≤
        B ^ ((2 : ℝ) / 3) * A ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_add hA_pos, show (2 : ℝ) / 3 + 4 / 3 = 2 by ring, Real.rpow_two]
      calc A ^ 2 ≤ cubeLpNorm 1 f ^ ((2 : ℝ) / 3) * cubeLpNorm 4 f ^ ((4 : ℝ) / 3) := by
            simpa only [A, hg₁_norm, hg₂_norm] using hhold
        _ ≤ cubeLpNorm 1 f ^ ((2 : ℝ) / 3) *
              (((3 : ℝ) ^ d) ^ ((2 : ℝ) / 3) * A ^ ((4 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left h4_bound (Real.rpow_nonneg (cubeLpNorm_nonneg 1 f) _)
        _ = B ^ ((2 : ℝ) / 3) * A ^ ((4 : ℝ) / 3) := by
            rw [show cubeLpNorm 1 f ^ ((2 : ℝ) / 3) * (((3 : ℝ) ^ d) ^ ((2 : ℝ) / 3) *
                A ^ ((4 : ℝ) / 3)) = (((3 : ℝ) ^ d) ^ ((2 : ℝ) / 3) *
                cubeLpNorm 1 f ^ ((2 : ℝ) / 3)) * A ^ ((4 : ℝ) / 3) by ring,
              ← Real.mul_rpow (by positivity) (cubeLpNorm_nonneg 1 f)]
    have hle_23 : A ^ ((2 : ℝ) / 3) ≤ B ^ ((2 : ℝ) / 3) :=
      le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hA_pos _)
    have hrpow := Real.rpow_le_rpow
      (Real.rpow_nonneg hA_pos.le _) hle_23 (by positivity : 0 ≤ (3 : ℝ) / 2)
    simpa only [← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hB_nn,
      show (2 : ℝ) / 3 * (3 / 2) = 1 by ring, Real.rpow_one] using hrpow

/-- General $(p, q)$ moment equivalence for degree-$\le d$ polynomials across $1 < p \le 2 \le q$:
$\|f\|_q \le \bigl((q - 1) / (p - 1)\bigr)^{d / 2}\,\|f\|_p$. -/
theorem HasFourierDegreeLE.cubeLpNorm_le_cubeLpNorm {d : ℕ} {f : Ω[ι] → ℝ}
    (hf : HasFourierDegreeLE d f) {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 2 ≤ q) :
    cubeLpNorm q f ≤ ((q - 1) / (p - 1)) ^ ((d : ℝ) / 2) * cubeLpNorm p f := by
  have hp_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hq_nn : 0 ≤ q - 1 := by linarith
  calc cubeLpNorm q f ≤ (q - 1) ^ ((d : ℝ) / 2) * cubeLpNorm 2 f := hf.cubeLpNorm_le_two hq
    _ ≤ (q - 1) ^ ((d : ℝ) / 2) * ((p - 1) ^ (-((d : ℝ) / 2)) * cubeLpNorm p f) :=
        mul_le_mul_of_nonneg_left (hf.cubeLpNorm_two_le hp1 hp2) (Real.rpow_nonneg hq_nn _)
    _ = ((q - 1) / (p - 1)) ^ ((d : ℝ) / 2) * cubeLpNorm p f := by
        rw [← mul_assoc, Real.div_rpow hq_nn hp_pos.le, Real.rpow_neg hp_pos.le, ← div_eq_mul_inv]

/-- **Level-$k$ Fourier Weight Concentration for $\{0, 1\}$-Valued Functions**: if
$h : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ takes values in $\{0, 1\}$, then for every
$k \in \mathbb{N}$ and every $1 < p \le 2$,
$W^k[h] \le (p - 1)^{-k}\,(\mathbb{E}[h])^{2 / p}$. -/
theorem fourierWeight_le_of_zero_one_valued {h : Ω[ι] → ℝ} (hh : ∀ x, h x = 0 ∨ h x = 1)
    (k : ℕ) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    fourierWeight k h ≤ (p - 1) ^ (-(k : ℝ)) * (cubeExpect h) ^ (2 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ by rcases hh x with h0 | h1 <;> [simp [h0]; simp [h1]]
  have hα_nn : 0 ≤ cubeExpect h := cubeExpect_nonneg hh_nn
  rcases lt_or_ge (Fintype.card ι) k with hgt | hle
  · rw [fourierWeight_eq_zero_of_card_lt hgt h]
    exact mul_nonneg (Real.rpow_nonneg hp_sub.le _) (Real.rpow_nonneg hα_nn _)
  · have hlp : cubeLpNorm p h ^ 2 = (cubeExpect h) ^ (2 / p) := by
      have hp_eq : (fun x : Ω[ι] ↦ |h x| ^ p) = h := funext fun x ↦ by
        rcases hh x with h0 | h1 <;> [simp [h0, Real.zero_rpow hp0.ne']; simp [h1]]
      rw [cubeLpNorm_def, hp_eq, ← Real.rpow_two, ← Real.rpow_mul hα_nn, one_div_mul_eq_div]
    have hsingle : (p - 1) ^ k * fourierWeight k h ≤ (cubeExpect h) ^ (2 / p) := by
      calc (p - 1) ^ k * fourierWeight k h
          ≤ ∑ j ∈ Finset.range (Fintype.card ι + 1), (p - 1) ^ j * fourierWeight j h :=
            Finset.single_le_sum
              (fun j _ ↦ mul_nonneg (pow_nonneg hp_sub.le j) (fourierWeight_nonneg j h))
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        _ = noiseStab (p - 1) h := (noiseStab_eq_sum_fourierWeight (p - 1) h).symm
        _ ≤ cubeLpNorm p h ^ 2 := noiseStab_le_cubeLpNorm_sq hp1 hp2 hp_sub.le le_rfl h
        _ = (cubeExpect h) ^ (2 / p) := hlp
    rw [show fourierWeight k h = (p - 1) ^ (-(k : ℝ)) * ((p - 1) ^ k * fourierWeight k h) by
      rw [← mul_assoc, ← Real.rpow_natCast (p - 1) k, ← Real.rpow_add hp_sub,
        neg_add_cancel, Real.rpow_zero, one_mul]]
    exact mul_le_mul_of_nonneg_left hsingle (Real.rpow_nonneg hp_sub.le _)

/-- Natural-power form of `BooleanFunction.fourierWeight_le_of_zero_one_valued`: for
$\{0, 1\}$-valued $h$ and $1 < p \le 2$, $W^k[h] \le ((p - 1)^{-1})^k\,(\mathbb{E}[h])^{2 / p}$. -/
theorem fourierWeight_le_inv_pow_mul_rpow_of_zero_one_valued {h : Ω[ι] → ℝ}
    (hh : ∀ x, h x = 0 ∨ h x = 1) (k : ℕ) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    fourierWeight k h ≤ (p - 1)⁻¹ ^ k * (cubeExpect h) ^ (2 / p) := by
  have hp_sub : 0 ≤ p - 1 := (sub_pos.mpr hp1).le
  simpa only [Real.rpow_neg hp_sub, Real.rpow_natCast, inv_pow] using
    fourierWeight_le_of_zero_one_valued hh k hp1 hp2

/-- Specialization of level-$k$ concentration to $p = 4 / 3$: for any $\{0, 1\}$-valued
$h : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ and any $k \in \mathbb{N}$,
$W^k[h] \le 3^k\,(\mathbb{E}[h])^{3 / 2}$. -/
theorem fourierWeight_le_three_pow_mul_rpow_of_zero_one_valued {h : Ω[ι] → ℝ}
    (hh : ∀ x, h x = 0 ∨ h x = 1) (k : ℕ) :
    fourierWeight k h ≤ (3 : ℝ) ^ k * (cubeExpect h) ^ ((3 : ℝ) / 2) := by
  simpa only [show ((4 / 3 : ℝ) - 1)⁻¹ = 3 by norm_num,
    show 2 / (4 / 3 : ℝ) = (3 : ℝ) / 2 by norm_num] using
    fourierWeight_le_inv_pow_mul_rpow_of_zero_one_valued hh k (p := 4 / 3)
      (by norm_num) (by norm_num)

end BoundedDegreeMoments

/-! ### Hypercontractive Influence–Spectrum Decomposition -/

section InfluenceSpectrum

variable {ι : Type*} [Fintype ι]

/-- Exact spectral expansion of the noise stability of a coordinate derivative:
$\mathrm{Stab}_\rho(D_i f) = \sum_{S \ni i} \rho^{|S| - 1}\,\widehat{f}(S)^2$. -/
theorem noiseStab_coordDiff_eq_sum_fourierCoeff_sq [DecidableEq ι] (ρ : ℝ) (i : ι)
    (f : Ω[ι] → ℝ) :
    noiseStab ρ (coordDiff i f) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S),
        ρ ^ (S.card - 1) * fourierCoeff f S ^ 2 := by
  rw [noiseStab_eq_sum_fourierCoeff_sq]
  simp_rw [fourierCoeff_coordDiff]
  have hite : ∀ T : Finset ι,
      ρ ^ T.card * (if i ∈ T then (0 : ℝ) else fourierCoeff f (insert i T)) ^ 2 =
        if i ∉ T then ρ ^ T.card * fourierCoeff f (insert i T) ^ 2 else 0 := fun T ↦ by
    by_cases hi : i ∈ T <;> simp [hi]
  simp_rw [hite]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij (fun T _ ↦ insert i T)
    (fun T _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩)
    (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_)
    (fun S hS ↦ ⟨S.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩,
      Finset.insert_erase (Finset.mem_filter.mp hS).2⟩)
    (fun T hT ↦ ?_)
  · simpa only [Finset.erase_insert (Finset.mem_filter.mp hT₁).2,
      Finset.erase_insert (Finset.mem_filter.mp hT₂).2] using congr_arg (fun U ↦ U.erase i) hEq
  · rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hT).2, Nat.add_sub_cancel]

/-- **Hypercontractive Coordinate Influence–Spectrum Bound** (natural-power form): for any
Boolean-valued $f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$ and coordinate $i \in \iota$,
$\sum_{S \ni i} (3^{-1})^{|S| - 1}\,\widehat{f}(S)^2 \le \mathrm{Inf}_i[f]^{3 / 2}$. -/
theorem IsBoolValued.sum_inv_three_pow_fourierCoeff_sq_le_coordInf [DecidableEq ι]
    {f : Ω[ι] → ℝ} (hf : IsBoolValued f) (i : ι) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S),
      (3⁻¹ : ℝ) ^ (S.card - 1) * fourierCoeff f S ^ 2 ≤ (coordInf i f) ^ ((3 : ℝ) / 2) := by
  rw [← noiseStab_coordDiff_eq_sum_fourierCoeff_sq]
  calc noiseStab (3⁻¹ : ℝ) (coordDiff i f) ≤ cubeLpNorm (4 / 3) (coordDiff i f) ^ 2 :=
      noiseStab_le_cubeLpNorm_sq (p := 4 / 3) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (coordDiff i f)
    _ = (coordInf i f) ^ ((3 : ℝ) / 2) := by
      rw [hf.cubeLpNorm_coordDiff (p := 4 / 3) (by norm_num) i, ← Real.rpow_two,
        ← Real.rpow_mul (coordInf_nonneg i f)]; congr 1; norm_num

/-- **Hypercontractive Coordinate Influence–Spectrum Bound** (`ℤ`-power form): for any
Boolean-valued $f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$ and coordinate $i \in \iota$,
$\sum_{S \ni i} 3^{1 - |S|}\,\widehat{f}(S)^2 \le \mathrm{Inf}_i[f]^{3 / 2}$. -/
theorem IsBoolValued.sum_three_zpow_fourierCoeff_sq_le_coordInf [DecidableEq ι]
    {f : Ω[ι] → ℝ} (hf : IsBoolValued f) (i : ι) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S),
      (3 : ℝ) ^ (1 - (S.card : ℤ)) * fourierCoeff f S ^ 2 ≤ (coordInf i f) ^ ((3 : ℝ) / 2) := by
  refine (le_of_eq ?_).trans (hf.sum_inv_three_pow_fourierCoeff_sq_le_coordInf i)
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have h1 : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i, (Finset.mem_filter.mp hS).2⟩
  rw [show (1 - (S.card : ℤ)) = -((S.card - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]

/-- Truncated degree-$d$ coordinate influence–spectrum bound: for Boolean-valued $f$, degree cutoff
$d \in \mathbb{N}$, and coordinate $i \in \iota$,
$\sum_{S \ni i,\, |S| \le d} \widehat{f}(S)^2 \le 3^d\,\mathrm{Inf}_i[f]^{3 / 2}$. -/
theorem IsBoolValued.sum_card_le_fourierCoeff_sq_le_three_pow_mul_coordInf [DecidableEq ι]
    {f : Ω[ι] → ℝ} (hf : IsBoolValued f) (d : ℕ) (i : ι) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S ∧ S.card ≤ d), fourierCoeff f S ^ 2 ≤
      (3 : ℝ) ^ d * (coordInf i f) ^ ((3 : ℝ) / 2) := by
  have hsub : Finset.univ.filter (fun S : Finset ι ↦ i ∈ S ∧ S.card ≤ d) ⊆
      Finset.univ.filter (fun S : Finset ι ↦ i ∈ S) := fun S hS ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ S, (Finset.mem_filter.mp hS).2.1⟩
  calc ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S ∧ S.card ≤ d), fourierCoeff f S ^ 2
      ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S ∧ S.card ≤ d),
          (3 : ℝ) ^ d * ((3⁻¹ : ℝ) ^ (S.card - 1) * fourierCoeff f S ^ 2) := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        have hSd : S.card ≤ d := (Finset.mem_filter.mp hS).2.2
        have hpow : (3 : ℝ) ^ (S.card - 1) ≤ (3 : ℝ) ^ d :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ d * (3⁻¹ : ℝ) ^ (S.card - 1) :=
          (show (1 : ℝ) = (3 : ℝ) ^ (S.card - 1) * (3⁻¹ : ℝ) ^ (S.card - 1) by
            rw [← mul_pow]; norm_num).trans_le (mul_le_mul_of_nonneg_right hpow (by positivity))
        simpa only [one_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right h1 (sq_nonneg (fourierCoeff f S))
    _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S),
          (3 : ℝ) ^ d * ((3⁻¹ : ℝ) ^ (S.card - 1) * fourierCoeff f S ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (3 : ℝ) ^ d * ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S),
          (3⁻¹ : ℝ) ^ (S.card - 1) * fourierCoeff f S ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (3 : ℝ) ^ d * (coordInf i f) ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left
          (hf.sum_inv_three_pow_fourierCoeff_sq_le_coordInf i) (by positivity)

/-- **Global Level-Weight Influence–Spectrum Inequality**: for any Boolean-valued
$f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$,
$\sum_{k = 1}^{|\iota|} k\,3^{1 - k}\,W^k[f] \le \sum_{i \in \iota} \mathrm{Inf}_i[f]^{3 / 2}$. -/
theorem IsBoolValued.sum_fourierWeight_le_sum_coordInf_rpow {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) :
    ∑ k ∈ Finset.Icc 1 (Fintype.card ι), (k : ℝ) * (3 : ℝ) ^ (1 - (k : ℤ)) * fourierWeight k f ≤
      ∑ i : ι, (coordInf i f) ^ ((3 : ℝ) / 2) := by
  classical
  have hsum_coord := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun i _ ↦
    hf.sum_three_zpow_fourierCoeff_sq_le_coordInf i
  have hswap : (∑ i : ι, ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S),
      (3 : ℝ) ^ (1 - (S.card : ℤ)) * fourierCoeff f S ^ 2) =
      ∑ S : Finset ι, (S.card : ℝ) * (3 : ℝ) ^ (1 - (S.card : ℤ)) * fourierCoeff f S ^ 2 := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_assoc]
  have hfib : (∑ S : Finset ι, (S.card : ℝ) * (3 : ℝ) ^ (1 - (S.card : ℤ)) * fourierCoeff f S ^ 2) =
      ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
        (k : ℝ) * (3 : ℝ) ^ (1 - (k : ℤ)) * fourierWeight k f := by
    rw [← Finset.sum_fiberwise_of_maps_to
        (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le S.card_le_univ)) _,
      show Finset.range (Fintype.card ι + 1) = insert 0 (Finset.Icc 1 (Fintype.card ι)) by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp),
      Finset.sum_eq_zero fun S hS ↦ by simp [(Finset.mem_filter.mp hS).2], zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fourierWeight_def, Finset.mul_sum, ← Finset.univ_filter_card_eq]
    exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
  exact (hfib.symm.trans hswap.symm).trans_le hsum_coord

/-- **Hypercontractive Variance–Influence Cutoff Inequality**: for any Boolean-valued
$f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$ and any degree cutoff $d \in \mathbb{N}$,
$\mathrm{Var}[f] \le \frac{\mathbf{I}[f]}{d + 1} +
3^d \sum_{i \in \iota} \mathrm{Inf}_i[f]^{3 / 2}$. -/
theorem IsBoolValued.cubeVar_le_div_add_three_pow_mul_sum_coordInf {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) (d : ℕ) :
    cubeVar f ≤
      totalInf f / ((d : ℝ) + 1) + (3 : ℝ) ^ d * ∑ i : ι, (coordInf i f) ^ ((3 : ℝ) / 2) := by
  let I₁ := Finset.Icc 1 (Fintype.card ι)
  rw [cubeVar_eq_sum_fourierWeight,
    ← Finset.sum_filter_add_sum_filter_not I₁ (fun k : ℕ ↦ k ≤ d) (fun k ↦ fourierWeight k f),
    add_comm]
  refine add_le_add ?_ ?_
  · have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    rw [totalInf_eq_sum_fourierWeight, div_eq_mul_inv, Finset.sum_mul]
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (fourierWeight_nonneg k f)) (by positivity))
    have hle_r : (d : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hk).2)
    have hmul := mul_le_mul_of_nonneg_right
      ((one_le_div hd_pos).mpr hle_r) (fourierWeight_nonneg k f)
    rwa [one_mul, div_eq_mul_inv, mul_right_comm] at hmul
  · calc ∑ k ∈ I₁.filter (fun k : ℕ ↦ k ≤ d), fourierWeight k f
        ≤ ∑ k ∈ I₁.filter (fun k : ℕ ↦ k ≤ d),
            (3 : ℝ) ^ d * ((k : ℝ) * (3 : ℝ) ^ (1 - (k : ℤ)) * fourierWeight k f) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨hkI, hkd⟩ := Finset.mem_filter.mp hk
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hkI).1
          have hzpow : (3 : ℝ) ^ ((k : ℤ) - 1) ≤ (3 : ℝ) ^ d := by
            rw [← zpow_natCast (3 : ℝ) d]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
          have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ d * ((k : ℝ) * (3 : ℝ) ^ (1 - (k : ℤ))) :=
            (show (1 : ℝ) = (3 : ℝ) ^ ((k : ℤ) - 1) * (3 : ℝ) ^ (1 - (k : ℤ)) by
              rw [← zpow_add₀ (by norm_num)]; simp).trans_le
              ((mul_le_mul_of_nonneg_right hzpow (by positivity)).trans
                (mul_le_mul_of_nonneg_left
                  (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hk1 (by positivity))
                  (by positivity)))
          simpa only [one_mul, mul_assoc] using
            mul_le_mul_of_nonneg_right h1 (fourierWeight_nonneg k f)
      _ ≤ ∑ k ∈ I₁, (3 : ℝ) ^ d * ((k : ℝ) * (3 : ℝ) ^ (1 - (k : ℤ)) * fourierWeight k f) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
            mul_nonneg (by positivity)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (by positivity))
                (fourierWeight_nonneg k f))
      _ = (3 : ℝ) ^ d * ∑ k ∈ I₁, (k : ℝ) * (3 : ℝ) ^ (1 - (k : ℤ)) * fourierWeight k f :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (3 : ℝ) ^ d * ∑ i : ι, (coordInf i f) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hf.sum_fourierWeight_le_sum_coordInf_rpow (by positivity)

/-- Hypercontractive junta-tail bound: for any Boolean-valued
$f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$, subset $J \subseteq \iota$, and degree cutoff
$d \in \mathbb{N}$, the spectral energy outside $J$ satisfies
$\sum_{S \not\subseteq J} \widehat{f}(S)^2 \le
\frac{\mathbf{I}[f]}{d + 1} + 3^d \sum_{i \notin J} \mathrm{Inf}_i[f]^{3 / 2}$. -/
theorem IsBoolValued.sum_not_subset_fourierCoeff_sq_le [DecidableEq ι] {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) (J : Finset ι) (d : ℕ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ ¬ S ⊆ J), fourierCoeff f S ^ 2 ≤
      totalInf f / ((d : ℝ) + 1) +
        (3 : ℝ) ^ d * ∑ i ∈ Finset.univ \ J, (coordInf i f) ^ ((3 : ℝ) / 2) := by
  let U := Finset.univ.filter (fun S : Finset ι ↦ ¬ S ⊆ J)
  rw [← Finset.sum_filter_add_sum_filter_not U (fun S : Finset ι ↦ S.card ≤ d)
      (fun S ↦ fourierCoeff f S ^ 2), add_comm]
  refine add_le_add ?_ ?_
  · have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    rw [totalInf_eq_sum_card_mul_fourierCoeff_sq, div_eq_mul_inv, Finset.sum_mul]
    refine (Finset.sum_le_sum fun S hS ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun S _ _ ↦ by positivity)
    have hle_r : (d : ℝ) + 1 ≤ (S.card : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hS).2)
    have hmul := mul_le_mul_of_nonneg_right
      ((one_le_div hd_pos).mpr hle_r) (sq_nonneg (fourierCoeff f S))
    rwa [one_mul, div_eq_mul_inv, mul_right_comm] at hmul
  · calc ∑ S ∈ U.filter (fun S : Finset ι ↦ S.card ≤ d), fourierCoeff f S ^ 2
        ≤ ∑ S ∈ U.filter (fun S : Finset ι ↦ S.card ≤ d),
            ∑ i ∈ Finset.univ \ J, (if i ∈ S then fourierCoeff f S ^ 2 else 0) :=
          Finset.sum_le_sum fun S hS ↦ by
            obtain ⟨i, hiS, hiJ⟩ :=
              Finset.not_subset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
            simpa only [hiS, ↓reduceIte] using Finset.single_le_sum
              (f := fun j ↦ if j ∈ S then fourierCoeff f S ^ 2 else 0)
              (fun _ _ ↦ by split_ifs <;> positivity)
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiJ⟩)
      _ = ∑ i ∈ Finset.univ \ J, ∑ S ∈ U.filter (fun S : Finset ι ↦ S.card ≤ d),
            (if i ∈ S then fourierCoeff f S ^ 2 else 0) := Finset.sum_comm
      _ ≤ ∑ i ∈ Finset.univ \ J,
            ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S ∧ S.card ≤ d),
              fourierCoeff f S ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS ↦ ?_) fun _ _ _ ↦ sq_nonneg _
          obtain ⟨hSU, hiS⟩ := Finset.mem_filter.mp hS
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, hiS, (Finset.mem_filter.mp hSU).2⟩
      _ ≤ ∑ i ∈ Finset.univ \ J, (3 : ℝ) ^ d * (coordInf i f) ^ ((3 : ℝ) / 2) :=
          Finset.sum_le_sum fun i _ ↦
            hf.sum_card_le_fourierCoeff_sq_le_three_pow_mul_coordInf d i
      _ = (3 : ℝ) ^ d * ∑ i ∈ Finset.univ \ J, (coordInf i f) ^ ((3 : ℝ) / 2) :=
          (Finset.mul_sum _ _ _).symm

end InfluenceSpectrum

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2 → Bool` -/

section Witnesses

/-- Non-vacuity witness on `Fin 2 → Bool`: the degree-$2$ parity character
$\chi_{\{0, 1\}}$ is Boolean-valued of exact Fourier degree $2$, and `noiseOp (1 / √3)` strictly
contracts its $L^4$ norm below its $L^2$ norm (`1 / 3 < 1`). -/
lemma exists_bonami_beckner_parity_witness_fin_two :
    ∃ f : Ω[Fin 2] → ℝ, IsBoolValued f ∧ HasFourierDegreeLE 2 f ∧ ¬ HasFourierDegreeLE 1 f ∧
      cubeLpNorm 4 (noiseOp (1 / √3) f) < cubeLpNorm 2 f := by
  let f : Ω[Fin 2] → ℝ := walshChar Finset.univ
  refine ⟨f, walshChar_eq_one_or_neg_one _, hasFourierDegreeLE_walshChar (by simp),
    fun h ↦ by simpa [f, fourierCoeff_walshChar] using h Finset.univ (by simp), ?_⟩
  have hsq : cubeLpNorm 2 f ^ 2 = 1 := by
    rw [cubeLpNorm_two_sq]; simp_rw [f, walshChar_sq, cubeExpect_const]
  have hop : noiseOp (1 / √3) f = fun x ↦ (1 / 3 : ℝ) * f x := by
    dsimp [f]; rw [noiseOp_walshChar]; funext x; congr 1
    rw [Finset.card_univ, Fintype.card_fin, one_div_pow, Real.sq_sqrt (by norm_num)]
  have h4_f : cubeLpNorm 4 f = 1 := by
    rw [cubeLpNorm_def]; simp_rw [f, abs_walshChar, Real.one_rpow, cubeExpect_const, Real.one_rpow]
  rw [hop, cubeLpNorm_smul (by norm_num) (1 / 3) f, h4_f]
  nlinarith [cubeLpNorm_nonneg 2 f, show |(1 / 3 : ℝ)| = 1 / 3 by norm_num]

/-- Sharpness witness on `Fin 2 → Bool`: above the critical correlation
$\sqrt{((3/2) - 1) / (3 - 1)} = 1 / 2$, `noiseOp 1` strictly violates $(3/2, 3)$
hypercontractivity. -/
lemma exists_hypercontractivity_sharpness_witness_fin_two :
    ∃ f : Ω[Fin 2] → ℝ, cubeLpNorm (3 / 2) f < cubeLpNorm 3 (noiseOp 1 f) := by
  refine exists_cubeLpNorm_lt_noiseOp_of_gt_sqrt (ι := Fin 2) (p := 3 / 2) (q := 3) (ρ := 1)
    (by norm_num) (by norm_num) (by norm_num) ?_
  rw [show ((3 / 2 : ℝ) - 1) / ((3 : ℝ) - 1) = (1 / 2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num), abs_one]
  norm_num

/-- Active $\{0, 1\}$-valued indicator witness on `Fin 2 → Bool`: the parity indicator
$(1 + \chi_{\{0, 1\}}) / 2$ has mean $1 / 2 \in (0, 1)$, positive degree-$2$ Fourier weight
$1 / 4$, and satisfies $W^2[h] \le 3^2\,(\mathbb{E}[h])^{3 / 2}$. -/
lemma exists_zero_one_indicator_fourierWeight_witness_fin_two :
    ∃ h : Ω[Fin 2] → ℝ, (∀ x, h x = 0 ∨ h x = 1) ∧ 0 < cubeExpect h ∧ cubeExpect h < 1 ∧
      0 < fourierWeight 2 h ∧
      fourierWeight 2 h ≤ (3 : ℝ) ^ 2 * (cubeExpect h) ^ ((3 : ℝ) / 2) := by
  let h : Ω[Fin 2] → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * walshChar ∅ x + (1 / 2 : ℝ) * walshChar Finset.univ x
  have hh01 : ∀ x : Ω[Fin 2], h x = 0 ∨ h x = 1 := fun x ↦ by
    dsimp [h]; rw [walshChar_empty]
    rcases walshChar_eq_one_or_neg_one (Finset.univ : Finset (Fin 2)) x with hu | hu <;>
      rw [hu] <;> norm_num
  have hue : (Finset.univ : Finset (Fin 2)) ≠ ∅ := by decide
  have hmean : cubeExpect h = 1 / 2 := by
    rw [← fourierCoeff_empty]; dsimp [h]
    rw [fourierCoeff_add, fourierCoeff_smul, fourierCoeff_smul, fourierCoeff_walshChar,
      fourierCoeff_walshChar]
    simp [hue]
  have hw2 : fourierWeight 2 h = 1 / 4 := by
    have hc2 : fourierCoeff h Finset.univ = 1 / 2 := by
      dsimp [h]
      rw [fourierCoeff_add, fourierCoeff_smul, fourierCoeff_smul, fourierCoeff_walshChar,
        fourierCoeff_walshChar]
      simp [hue.symm]
    rw [fourierWeight_def, show (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} by
      decide, Finset.sum_singleton, hc2]
    norm_num
  exact ⟨h, hh01, by linarith, by linarith, by linarith,
    fourierWeight_le_three_pow_mul_rpow_of_zero_one_valued hh01 2⟩

/-- Active Boolean-valued influence–spectrum witness on `Fin 2 → Bool` with positive variance and
positive total influence. -/
lemma exists_influence_spectrum_witness_fin_two :
    ∃ f : Ω[Fin 2] → ℝ, IsBoolValued f ∧ 0 < cubeVar f ∧ 0 < totalInf f ∧
      cubeVar f ≤ totalInf f / (((1 : ℕ) : ℝ) + 1) +
        (3 : ℝ) ^ 1 * ∑ i : Fin 2, (coordInf i f) ^ ((3 : ℝ) / 2) := by
  let f : Ω[Fin 2] → ℝ := walshChar Finset.univ
  have hf : IsBoolValued f := walshChar_eq_one_or_neg_one _
  have hvar : cubeVar f = 1 := by rw [hf.cubeVar_eq, cubeExpect_walshChar]; simp
  have hinf : totalInf f = 2 := by
    rw [totalInf_eq_sum_card_mul_fourierCoeff_sq,
      Finset.sum_eq_single (Finset.univ : Finset (Fin 2))
        (fun S _ hS ↦ by simp [f, fourierCoeff_walshChar, Ne.symm hS])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [f, fourierCoeff_walshChar]
  exact ⟨f, hf, by linarith, by linarith, hf.cubeVar_le_div_add_three_pow_mul_sum_coordInf 1⟩

end Witnesses

end BooleanFunction
