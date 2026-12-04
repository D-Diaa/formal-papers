module

public import PaperLib.Analysis.BooleanFunction.BanachCube
public import PaperLib.Analysis.BanachLocalTheory.Kahane

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Pisier's Heat-Semigroup Analyticity Theorem for Rademacher $K$-Convex Banach Spaces

In his 1982 *Annals of Mathematics* paper *Holomorphic semigroups and the geometry of Banach
spaces*, Gilles Pisier proved that a Banach space $E$ is Rademacher $K$-convex if and only if
the hypercube heat semigroup $(e^{-t\Delta_E})_{t > 0}$ is uniformly boundedly analytic on
$L^p(\Omega_n; E)$ for every $1 < p < \infty$, i.e. satisfies
$$
  \|t\,\Delta_E e^{-t\Delta_E} f\|_{L^p(\Omega_n; E)}
    \le C(p, K)\,\|f\|_{L^p(\Omega_n; E)}
$$
uniformly across all dimensions $n \in \mathbb{N}$ and times $t > 0$. Combining Pisier's theorem
with `BooleanFunction.eskenazisIvanisviliConjecture1For_iff_conjecture2For` yields the
**unconditional** equivalence between the global Eskenazis–Ivanisvili Conjectures 1 and 2 over
Rademacher $K$-convex Banach spaces (`eskenazisIvanisviliConjecture1_iff_conjecture2`),
eliminating any inline Pisier hypothesis binder.

## Proof architecture (standard Lean axioms only)

1. **Rademacher projection vs. Khintchine–Kahane moments**: Identifying $\Omega_\iota$ with the
   sign cube $\iota \to \mathbb{Z}^\times$ equates `cubeLpNormB p (rademacherProjB f)` with
   `TauCeti.rademacherMomentKhintchine p (fun i ↦ fourierCoeffB f {i})`. Applying
   `PaperLib.BanachLocalTheory.kahane_rademacherMoment_bounds` gives
   $\|\mathrm{Rad}_1 f\|_p \le B_p\,\|\mathrm{Rad}_1 f\|_2$ on every real normed space.
2. **Dual $K$-convexity and $L^p$ Rademacher projection bounds**: By finite expectation duality
   and $(1 - \delta)$-almost-norming vectors in $E$, if $E$ has Rademacher $K$-convexity
   constant $K$, then its continuous dual $E \toL[\mathbb{R}] \mathbb{R}$ also has Rademacher
   $K$-convexity constant $K$. Combining direct Kahane + $L^2 \le L^p$ ($p \ge 2$) with
   Hahn–Banach duality at the conjugate exponent $q = p / (p - 1) > 2$ ($1 < p < 2$) yields
   $\|\mathrm{Rad}_1 f\|_p \le C_{\mathrm{Rad}}(p, K)\,\|f\|_p$ for all $1 < p < \infty$.
3. **Pisier's Bernoulli-mask identity**: For every $t > 0$, set $\alpha = 1 - e^{-t} \in (0, 1)$
   and define for each mask $\xi \in \Omega_\iota$ the degree-$|S \cap \mathrm{supp}(\xi)| = 1$
   projection $M_\xi f(x) := \sum_{S : |S \cap \mathrm{supp}(\xi)| = 1} \chi_S(x)\,\widehat{f}(S)$.
   Observing that $M_\xi f(x) = (\mathrm{Rad}_1 g_{x \oplus (\xi \land y), \xi})(y)$ for
   $g_{u,\xi}(y) := f(u \oplus (\xi \land y))$ and every $y \in \Omega_\iota$, Fubini +
   translation invariance gives $\|M_\xi f\|_p \le C_{\mathrm{Rad}}(p, K)\,\|f\|_p$ uniformly in
   $\xi$. Averaging $M_\xi f$ against the $\mathrm{Bernoulli}(\alpha)^{\otimes \iota}$ product
   weight $w_\alpha(\xi)$ yields
   $$
     \sum_{\xi \in \Omega_\iota} w_\alpha(\xi)\,M_\xi f
       = (e^t - 1)\,\Delta_E(e^{-t\Delta_E} f),
   $$
   and $t \le e^t - 1$ for all $t > 0$ immediately concludes
   $\|t\,\Delta_E e^{-t\Delta_E} f\|_p \le C_{\mathrm{Rad}}(p, K)\,\|f\|_p$.

## Main declarations

- `BooleanFunction.cubeLpNormB_rademacherProjB_eq_rademacherMoment`,
  `BooleanFunction.cubeLpNormB_rademacherProjB_le_two`: Khintchine–Kahane identification and
  universal $L^p$–$L^2$ upper bound for $\mathrm{Rad}_1$.
- `BooleanFunction.HasRademacherKConvexity.dual`, `BooleanFunction.IsRademacherKConvex.dual`:
  duality stability of Rademacher $K$-convexity on $E \toL[\mathbb{R}] \mathbb{R}$.
- `BooleanFunction.pisierRadConst`,
  `BooleanFunction.HasRademacherKConvexity.cubeLpNormB_rademacherProjB_lp_le`: explicit $L^p$
  boundedness of $\mathrm{Rad}_1$ across all $1 < p < \infty$.
- `BooleanFunction.HasRademacherKConvexity.hasCubeHeatAnalyticBound`,
  `BooleanFunction.IsRademacherKConvex.exists_hasCubeHeatAnalyticBound`: Pisier's uniform $L^p$
  heat-semigroup analyticity theorem on Rademacher $K$-convex spaces.
- `BooleanFunction.IsRademacherKConvex.eskenazisIvanisviliConjecture1For_iff_conjecture2For`,
  `BooleanFunction.eskenazisIvanisviliConjecture1_iff_conjecture2`: unconditional equivalence of
  the Eskenazis–Ivanisvili conjectures over Rademacher $K$-convex Banach spaces.
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open Filter
open scoped BigOperators Topology BooleanFunction
open CommunicationComplexity (boolSign boolSign_false boolSign_true)
open PaperLib.BanachLocalTheory

local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Section 1: Khintchine–Kahane Moments and $L^p$–$L^2$ Comparison for $\mathrm{Rad}_1$ -/

section KahaneBridge

private lemma sum_fintype_congr {α β : Type*} [AddCommMonoid β] (I₁ I₂ : Fintype α) (g : α → β) :
    (@Finset.sum α β _ (@Finset.univ α I₁) g) = (@Finset.sum α β _ (@Finset.univ α I₂) g) := by
  have h : I₁ = I₂ := Subsingleton.elim I₁ I₂
  subst h; rfl

private def boolEquivUnitsInt : Bool ≃ ℤˣ where
  toFun b := if b then -1 else 1
  invFun u := decide (u = -1)
  left_inv b := by cases b <;> decide
  right_inv u := by
    have hu : u ∈ ({1, -1} : Finset ℤˣ) := TauCeti.univ_units_int ▸ Finset.mem_univ u
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · decide
    · rw [Finset.mem_singleton.mp hu']; decide

private def cubeEquivUnitsCube (ι : Type*) : Ω[ι] ≃ (ι → ℤˣ) :=
  Equiv.piCongrRight fun _ ↦ boolEquivUnitsInt

private lemma units_smul_eq_walshChar_singleton_smul {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : Ω[ι]) (i : ι) (v : E) :
    (cubeEquivUnitsCube ι x i) • v = walshChar {i} x • v := by
  rw [walshChar_singleton]
  by_cases hxi : x i = true
  · simp [cubeEquivUnitsCube, boolEquivUnitsInt, hxi, boolSign_true]
  · have hxf : x i = false := Bool.eq_false_of_ne_true hxi
    simp [cubeEquivUnitsCube, boolEquivUnitsInt, hxf, boolSign_false]

/-- On any real normed space $E$, the $L^p$ norm of the Rademacher projection $\mathrm{Rad}_1 f$
equals the Rademacher $p$-th moment `TauCeti.rademacherMomentKhintchine` of its singleton Fourier
coefficients $(\widehat{f}(\{i\}))_{i \in \iota}$. -/
theorem cubeLpNormB_rademacherProjB_eq_rademacherMoment {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ}
    (f : Ω[ι] → E) :
    cubeLpNormB p (rademacherProjB f) =
      TauCeti.rademacherMomentKhintchine p (fun i : ι ↦ fourierCoeffB f {i}) := by
  rw [cubeLpNormB_eq_rpow_cubeExpect, TauCeti.rademacherMoment_def_khintchine, cubeExpect_def,
    Fintype.expect_eq_sum_div_card, one_div]
  have hcard : ((2 : ℝ) ^ Fintype.card ι) = (Fintype.card (ι → ℤˣ) : ℝ) := by
    have hc : Fintype.card (ι → ℤˣ) = 2 ^ Fintype.card ι := by
      rw [Fintype.card_fun, show Fintype.card ℤˣ = 2 by decide]
    exact_mod_cast hc.symm
  have hsum :
      (∑ x : Ω[ι], ‖rademacherProjB f x‖ ^ p) =
        ∑ ε : ι → ℤˣ, ‖∑ i : ι, ε i • fourierCoeffB f {i}‖ ^ p := by
    rw [← (cubeEquivUnitsCube ι).sum_comp
      (fun ε : ι → ℤˣ ↦ ‖∑ i : ι, ε i • fourierCoeffB f {i}‖ ^ p)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 2
    rw [rademacherProjB_def]
    exact Finset.sum_congr rfl fun i _ ↦ (units_smul_eq_walshChar_singleton_smul x i _).symm
  congr 1
  rw [← hcard]
  congr 1
  exact (sum_fintype_congr _ _ _).trans hsum

/-- **Universal Khintchine–Kahane $L^p$–$L^2$ upper bound for $\mathrm{Rad}_1$**: for every
$p \ge 1$ and every $f : \Omega_\iota \to E$ into any real normed space $E$,
$\|\mathrm{Rad}_1 f\|_p \le B_p\,\|\mathrm{Rad}_1 f\|_2$ with
$B_p = \text{`PaperLib.BanachLocalTheory.khintchineUpperConst p`}$. -/
theorem cubeLpNormB_rademacherProjB_le_two {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p)
    (f : Ω[ι] → E) :
    cubeLpNormB p (rademacherProjB f) ≤
      khintchineUpperConst p * cubeLpNormB 2 (rademacherProjB f) := by
  classical
  rw [cubeLpNormB_rademacherProjB_eq_rademacherMoment f,
    cubeLpNormB_rademacherProjB_eq_rademacherMoment f,
    TauCeti.rademacherMoment_two_eq_rademacherSecondMoment]
  have hkah := (kahane_rademacherMoment_bounds hp (fun i : ι ↦ fourierCoeffB f {i})).2
  have hconst : √(max 1 (2 * (⌈p / 2⌉₊ : ℝ) - 1)) = khintchineUpperConst p := by
    rw [khintchineUpperConst_def]
    split_ifs with hp2
    · have hceil : ⌈p / 2⌉₊ = 1 := le_antisymm (Nat.ceil_le.2 (by linarith))
        (Nat.one_le_iff_ne_zero.2 (Nat.ceil_eq_zero.not.2 (by linarith)))
      rw [hceil]; norm_num
    · push Not at hp2
      have hm : 1 ≤ ⌈p / 2⌉₊ :=
        Nat.one_le_iff_ne_zero.2 (Nat.ceil_eq_zero.not.2 (by linarith))
      have hmR : (1 : ℝ) ≤ (⌈p / 2⌉₊ : ℝ) := Nat.one_le_cast.2 hm
      rw [max_eq_right (by linarith)]
  rwa [hconst] at hkah

end KahaneBridge

/-! ### Section 2: Duality of Rademacher $K$-Convexity and $L^p$ Bounds on $\mathrm{Rad}_1$ -/

section DualityAndLpRad

private lemma clm_apply_cubeExpectB {ι : Type*} [Fintype ι] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (f : Ω[ι] → E) :
    L (cubeExpectB f) = cubeExpectB (fun x ↦ L (f x)) := by
  rw [cubeExpectB_def, cubeExpectB_def, map_smul, map_sum]

private lemma dual_pairing_rademacherProjB_symm {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Ω[ι] → (E →L[ℝ] ℝ)) (f : Ω[ι] → E) :
    cubeExpect (fun x ↦ rademacherProjB g x (f x)) =
      cubeExpect (fun x ↦ g x (rademacherProjB f x)) := by
  have hL : (fun x ↦ rademacherProjB g x (f x)) =
      fun x ↦ ∑ i : ι, (fourierCoeffB g {i}) (walshChar {i} x • f x) := by
    ext x; rw [rademacherProjB_def, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, map_smul, smul_eq_mul]
  have hR : (fun x ↦ g x (rademacherProjB f x)) =
      fun x ↦ ∑ i : ι, (walshChar {i} x • g x) (fourierCoeffB f {i}) := by
    ext x; rw [rademacherProjB_def, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply]
  have hexpect_eq : ∀ h : Ω[ι] → ℝ, cubeExpect h = cubeExpectB h := fun h ↦ by
    rw [cubeExpect_def, cubeExpectB_def, smul_eq_mul, inv_mul_eq_div]
  rw [hexpect_eq, hexpect_eq, hL, hR, cubeExpectB_sum, cubeExpectB_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← clm_apply_cubeExpectB (fourierCoeffB g {i}), ← fourierCoeffB_def]
  have hR_term :
      cubeExpectB (fun x ↦ (walshChar {i} x • g x) (fourierCoeffB f {i})) =
        (fourierCoeffB g {i}) (fourierCoeffB f {i}) := by
    rw [fourierCoeffB_def g {i}]
    have hev : (ContinuousLinearMap.apply ℝ ℝ (fourierCoeffB f {i}))
        (cubeExpectB fun x ↦ walshChar {i} x • g x) =
          cubeExpectB fun x ↦ (walshChar {i} x • g x) (fourierCoeffB f {i}) :=
      clm_apply_cubeExpectB (ContinuousLinearMap.apply ℝ ℝ (fourierCoeffB f {i})) _
    exact hev.symm
  exact hR_term.symm

private lemma exists_approx_norm_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : E, ‖v‖ ≤ 1 ∧ ‖φ‖ - δ ≤ φ v := by
  by_cases hφ : ‖φ‖ ≤ δ
  · exact ⟨0, by simp, by simp; linarith⟩
  · push Not at hφ
    have hlt : ‖φ‖ - δ < sInf {c : ℝ | 0 ≤ c ∧ ∀ x : E, ‖φ x‖ ≤ c * ‖x‖} := by
      rw [← ContinuousLinearMap.norm_def]; linarith
    have hnot : (‖φ‖ - δ) ∉ {c : ℝ | 0 ≤ c ∧ ∀ x : E, ‖φ x‖ ≤ c * ‖x‖} :=
      notMem_of_lt_csInf hlt ContinuousLinearMap.bounds_bddBelow
    simp only [Set.mem_ofPred_eq, not_and, not_forall, not_le] at hnot
    obtain ⟨x, hx⟩ := hnot (by linarith)
    have hx_ne : ‖x‖ ≠ 0 := by
      intro hx0; rw [hx0, mul_zero] at hx
      have hfx0 : φ x = 0 := by
        have := φ.le_opNorm x; rw [hx0, mul_zero, norm_le_zero_iff] at this; exact this
      rw [hfx0, norm_zero] at hx; exact lt_irrefl 0 hx
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx_ne)
    let u : E := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hx_ne]
    have hu_val : ‖φ‖ - δ < |φ u| := by
      rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm, inv_mul_eq_div, lt_div_iff₀ hx_pos]
      simpa only [Real.norm_eq_abs] using hx
    by_cases hsign : 0 ≤ φ u
    · refine ⟨u, hu_norm.le, ?_⟩
      rw [abs_of_nonneg hsign] at hu_val; exact hu_val.le
    · refine ⟨-u, by rw [norm_neg]; exact hu_norm.le, ?_⟩
      push Not at hsign
      rw [abs_of_neg hsign] at hu_val; rw [map_neg]; exact hu_val.le

private lemma cubeExpect_mul_le_cubeLpNormB_mul {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) (g : Ω[ι] → (E →L[ℝ] ℝ)) (f : Ω[ι] → E) :
    |cubeExpect (fun x ↦ g x (f x))| ≤ cubeLpNormB q g * cubeLpNormB p f := by
  have hle : |cubeExpect (fun x ↦ g x (f x))| ≤
      |cubeInner (fun x ↦ ‖g x‖) (fun x ↦ ‖f x‖)| := by
    have hnn : 0 ≤ cubeInner (fun x ↦ ‖g x‖) (fun x ↦ ‖f x‖) :=
      cubeExpect_nonneg fun x ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [abs_of_nonneg hnn, cubeInner_def, cubeExpect_def, cubeExpect_def,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι)]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x _ ↦ ?_)) (by positivity)
    simpa only [Real.norm_eq_abs] using (g x).le_opNorm (f x)
  exact hle.trans (abs_cubeInner_le_cubeLpNorm_mul hq hp
    (by rw [add_comm]; exact hpq) (fun x ↦ ‖g x‖) (fun x ↦ ‖f x‖))

/-- **Duality of Rademacher $K$-convexity**: if a real normed space $E$ has Rademacher
$K$-convexity constant $K$, then its continuous dual $E \toL[\mathbb{R}] \mathbb{R}$ also has
Rademacher $K$-convexity constant $K$. -/
theorem HasRademacherKConvexity.dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ} (hK : HasRademacherKConvexity E K) :
    HasRademacherKConvexity (E →L[ℝ] ℝ) K := by
  refine ⟨hK.1, fun n g ↦ ?_⟩
  set R : ℝ := cubeLpNormB 2 (rademacherProjB g)
  by_cases hR0 : R = 0
  · exact hR0.trans_le (mul_nonneg hK.1 (cubeLpNormB_nonneg 2 g))
  have hR_pos : 0 < R := lt_of_le_of_ne (cubeLpNormB_nonneg 2 _) (Ne.symm hR0)
  suffices hsq : ∀ ε : ℝ, 0 < ε → R ^ 2 - ε * R ≤ K * cubeLpNormB 2 g * R by
    by_contra! hgt
    have := hsq ((R - K * cubeLpNormB 2 g) / 2) (by linarith)
    nlinarith
  intro ε hε
  choose u hu_norm hu_val using fun x : Ω[Fin n] ↦
    exists_approx_norm_vector (rademacherProjB g x) hε
  let f : Ω[Fin n] → E := fun x ↦ ‖rademacherProjB g x‖ • u x
  have hf_pt : ∀ x, ‖f x‖ ≤ ‖rademacherProjB g x‖ := fun x ↦ by
    dsimp [f]
    rw [norm_smul, Real.norm_eq_abs, abs_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) (hu_norm x)
  have hf_norm : cubeLpNormB 2 f ≤ R := by
    change cubeLpNormB 2 f ≤ cubeLpNormB 2 (rademacherProjB g)
    rw [cubeLpNormB_eq_rpow_cubeExpect, cubeLpNormB_eq_rpow_cubeExpect]
    refine Real.rpow_le_rpow (cubeExpect_nonneg fun x ↦ by positivity)
      (cubeExpect_mono fun x ↦ ?_) (by positivity)
    exact Real.rpow_le_rpow (norm_nonneg _) (hf_pt x) zero_le_two
  have hlow : R ^ 2 - ε * R ≤ cubeExpect (fun x ↦ rademacherProjB g x (f x)) := by
    have hpt : ∀ x : Ω[Fin n],
        ‖rademacherProjB g x‖ ^ 2 - ε * ‖rademacherProjB g x‖ ≤ rademacherProjB g x (f x) :=
      fun x ↦ by
        dsimp [f]
        rw [map_smul, smul_eq_mul]
        have hm := mul_le_mul_of_nonneg_left (hu_val x) (norm_nonneg (rademacherProjB g x))
        linarith
    have hex := cubeExpect_mono hpt
    have hdecomp :
        cubeExpect (fun x ↦ ‖rademacherProjB g x‖ ^ 2 - ε * ‖rademacherProjB g x‖) =
          cubeExpect (fun x ↦ ‖rademacherProjB g x‖ ^ 2) -
            ε * cubeExpect (fun x ↦ ‖rademacherProjB g x‖) := by
      rw [show (fun x ↦ ‖rademacherProjB g x‖ ^ 2 - ε * ‖rademacherProjB g x‖) =
          (fun x ↦ ‖rademacherProjB g x‖ ^ 2 + (-ε) * ‖rademacherProjB g x‖) from
        funext fun x ↦ by ring]
      rw [cubeExpect_add, cubeExpect_smul]
      ring
    rw [hdecomp, ← cubeLpNormB_two_sq, ← cubeLpNormB_one] at hex
    have h12 : cubeLpNormB 1 (rademacherProjB g) ≤ R :=
      cubeLpNormB_mono zero_lt_one one_le_two (rademacherProjB g)
    nlinarith
  have hup : cubeExpect (fun x ↦ rademacherProjB g x (f x)) ≤ K * cubeLpNormB 2 g * R := by
    rw [dual_pairing_rademacherProjB_symm]
    have hhold := (le_abs_self _).trans
      (cubeExpect_mul_le_cubeLpNormB_mul one_lt_two one_lt_two (by norm_num) g (rademacherProjB f))
    have hf2 : cubeLpNormB 2 (rademacherProjB f) ≤ K * cubeLpNormB 2 f := hK.2 n f
    calc cubeExpect (fun x ↦ g x (rademacherProjB f x))
        ≤ cubeLpNormB 2 g * cubeLpNormB 2 (rademacherProjB f) := hhold
      _ ≤ cubeLpNormB 2 g * (K * cubeLpNormB 2 f) :=
          mul_le_mul_of_nonneg_left hf2 (cubeLpNormB_nonneg 2 g)
      _ ≤ cubeLpNormB 2 g * (K * R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf_norm hK.1)
            (cubeLpNormB_nonneg 2 g)
      _ = K * cubeLpNormB 2 g * R := by ring
  exact hlow.trans hup

/-- Rademacher $K$-convexity passes to the continuous dual $E \toL[\mathbb{R}] \mathbb{R}$. -/
theorem IsRademacherKConvex.dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hK : IsRademacherKConvex E) : IsRademacherKConvex (E →L[ℝ] ℝ) :=
  let ⟨K, hKE⟩ := hK; ⟨K, hKE.dual⟩

/-- Explicit $L^p$ Rademacher-projection constant on a Rademacher $K$-convex space:
`PaperLib.BanachLocalTheory.khintchineUpperConst p * K` for `2 ≤ p`, and by duality
`PaperLib.BanachLocalTheory.khintchineUpperConst (p / (p - 1)) * K` for `1 < p < 2`. -/
def pisierRadConst (p K : ℝ) : ℝ :=
  if 2 ≤ p then khintchineUpperConst p * K
  else khintchineUpperConst (p / (p - 1)) * K

lemma pisierRadConst_def (p K : ℝ) :
    pisierRadConst p K =
      if 2 ≤ p then khintchineUpperConst p * K
      else khintchineUpperConst (p / (p - 1)) * K := rfl

lemma pisierRadConst_nonneg (p : ℝ) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ pisierRadConst p K := by
  rw [pisierRadConst_def]
  split_ifs
  · exact mul_nonneg (khintchineUpperConst_pos p).le hK
  · exact mul_nonneg (khintchineUpperConst_pos _).le hK

/-- **Uniform $L^p$ boundedness of the Rademacher projection** on any Rademacher $K$-convex
normed space $E$: for all $1 < p < \infty$, finite index sets $\iota$, and $f : \Omega_\iota \to E$,
$$
  \|\mathrm{Rad}_1 f\|_{L^p(\Omega_\iota; E)}
    \le \mathrm{pisierRadConst}(p, K)\,\|f\|_{L^p(\Omega_\iota; E)}.
$$
-/
theorem HasRademacherKConvexity.cubeLpNormB_rademacherProjB_lp_le {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K p : ℝ}
    (hK : HasRademacherKConvexity E K) (hp : 1 < p) (f : Ω[ι] → E) :
    cubeLpNormB p (rademacherProjB f) ≤ pisierRadConst p K * cubeLpNormB p f := by
  by_cases hp2 : 2 ≤ p
  · rw [pisierRadConst_def, ite_eq_left hp2]
    calc cubeLpNormB p (rademacherProjB f)
        ≤ khintchineUpperConst p * cubeLpNormB 2 (rademacherProjB f) :=
          cubeLpNormB_rademacherProjB_le_two (one_le_two.trans hp2) f
      _ ≤ khintchineUpperConst p * (K * cubeLpNormB 2 f) :=
          mul_le_mul_of_nonneg_left (hK.cubeLpNormB_rademacherProjB_le f)
            (khintchineUpperConst_pos p).le
      _ ≤ khintchineUpperConst p * (K * cubeLpNormB p f) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (cubeLpNormB_mono zero_lt_two hp2 f) hK.1)
            (khintchineUpperConst_pos p).le
      _ = khintchineUpperConst p * K * cubeLpNormB p f := by ring
  · rw [pisierRadConst_def, ite_eq_right hp2]
    set h : Ω[ι] → E := rademacherProjB f
    set M : ℝ := cubeLpNormB p h
    have hp0 : 0 < p := zero_lt_one.trans hp
    by_cases hM0 : M = 0
    · change M ≤ _
      rw [hM0]
      exact mul_nonneg (mul_nonneg (khintchineUpperConst_pos _).le hK.1)
        (cubeLpNormB_nonneg p f)
    have hM_pos : 0 < M := lt_of_le_of_ne (cubeLpNormB_nonneg p h) (Ne.symm hM0)
    set q : ℝ := p / (p - 1)
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hq_ge2 : 2 ≤ q := by
      dsimp [q]; rw [le_div_iff₀ hp1]; linarith
    have hq1 : 1 < q := lt_of_lt_of_le one_lt_two hq_ge2
    have hq0 : 0 < q := zero_lt_one.trans hq1
    have hpq : 1 / p + 1 / q = 1 := by
      dsimp [q]; field_simp [hp0.ne', hp1.ne']; ring
    choose φ hφ_norm hφ_val using fun x : Ω[ι] ↦ exists_dual_vector'' ℝ (h x)
    let g : Ω[ι] → (E →L[ℝ] ℝ) := fun x ↦ (‖h x‖ ^ (p - 1)) • φ x
    have hg_norm_le : ∀ x : Ω[ι], ‖g x‖ ≤ ‖h x‖ ^ (p - 1) := fun x ↦ by
      dsimp [g]
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) (p - 1))]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) (p - 1)) (hφ_norm x)
    have hp1q : (p - 1) * q = p := by
      dsimp [q]; field_simp [hp1.ne']
    have hg_q_pow : cubeLpNormB q g ^ q ≤ M ^ p := by
      rw [cubeLpNormB_rpow hq0, cubeLpNormB_rpow hp0]
      refine cubeExpect_mono fun x ↦ ?_
      have h2 := Real.rpow_le_rpow (norm_nonneg (g x)) (hg_norm_le x) hq0.le
      rw [← Real.rpow_mul (norm_nonneg (h x)), hp1q] at h2
      exact h2
    have hg_q_le : cubeLpNormB q g ≤ M ^ (p - 1) := by
      have hp_q : p / q = p - 1 := by
        dsimp [q]; field_simp [hp0.ne', hp1.ne']
      calc cubeLpNormB q g
          = (cubeLpNormB q g ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul (cubeLpNormB_nonneg q g), mul_one_div_cancel hq0.ne',
              Real.rpow_one]
        _ ≤ (M ^ p) ^ (1 / q) := Real.rpow_le_rpow
            (Real.rpow_nonneg (cubeLpNormB_nonneg q g) q) hg_q_pow (by positivity)
        _ = M ^ (p - 1) := by
            rw [← Real.rpow_mul hM_pos.le, mul_one_div, hp_q]
    have hpairing : M ^ p = cubeExpect (fun x ↦ g x (h x)) := by
      rw [cubeLpNormB_rpow hp0]
      congr 1; ext x; dsimp [g]
      rw [smul_apply, smul_eq_mul, hφ_val x]
      by_cases hx : ‖h x‖ = 0
      · simp [hx, hp0.ne', hp1.ne']
      · have hx_pos : 0 < ‖h x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
        conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hx_pos, Real.rpow_one]
        simp
    have hrad_g : cubeLpNormB q (rademacherProjB g) ≤
        khintchineUpperConst q * K * cubeLpNormB q g := by
      calc cubeLpNormB q (rademacherProjB g)
          ≤ khintchineUpperConst q * cubeLpNormB 2 (rademacherProjB g) :=
            cubeLpNormB_rademacherProjB_le_two (one_le_two.trans hq_ge2) g
        _ ≤ khintchineUpperConst q * (K * cubeLpNormB 2 g) :=
            mul_le_mul_of_nonneg_left (hK.dual.cubeLpNormB_rademacherProjB_le g)
              (khintchineUpperConst_pos q).le
        _ ≤ khintchineUpperConst q * (K * cubeLpNormB q g) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (cubeLpNormB_mono zero_lt_two hq_ge2 g) hK.1)
              (khintchineUpperConst_pos q).le
        _ = khintchineUpperConst q * K * cubeLpNormB q g := by ring
    have hpow : M ^ p ≤ khintchineUpperConst q * K * M ^ (p - 1) * cubeLpNormB p f := by
      rw [hpairing,
        show cubeExpect (fun x ↦ g x (h x)) = cubeExpect (fun x ↦ rademacherProjB g x (f x))
          from (dual_pairing_rademacherProjB_symm g f).symm]
      have hhold := (le_abs_self _).trans
        (cubeExpect_mul_le_cubeLpNormB_mul hp hq1 hpq (rademacherProjB g) f)
      calc cubeExpect (fun x ↦ rademacherProjB g x (f x))
          ≤ cubeLpNormB q (rademacherProjB g) * cubeLpNormB p f := hhold
        _ ≤ (khintchineUpperConst q * K * cubeLpNormB q g) * cubeLpNormB p f :=
            mul_le_mul_of_nonneg_right hrad_g (cubeLpNormB_nonneg p f)
        _ ≤ (khintchineUpperConst q * K * M ^ (p - 1)) * cubeLpNormB p f :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hg_q_le
                (mul_nonneg (khintchineUpperConst_pos q).le hK.1))
              (cubeLpNormB_nonneg p f)
        _ = khintchineUpperConst q * K * M ^ (p - 1) * cubeLpNormB p f := by ring
    have hM1_pos : 0 < M ^ (p - 1) := Real.rpow_pos_of_pos hM_pos (p - 1)
    have hMp_eq : M ^ p = M * M ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hM_pos, Real.rpow_one]
    rw [hMp_eq,
      show khintchineUpperConst q * K * M ^ (p - 1) * cubeLpNormB p f =
          (khintchineUpperConst q * K * cubeLpNormB p f) * M ^ (p - 1) by ring] at hpow
    exact le_of_mul_le_mul_right hpow hM1_pos

end DualityAndLpRad

/-! ### Section 3: Pisier's Bernoulli-Mask Representation and Analyticity Theorem -/

section BernoulliMask

private def cubeXor {ι : Type*} (x y : Ω[ι]) : Ω[ι] := fun i ↦ Bool.xor (x i) (y i)

private def cubeAnd {ι : Type*} (ξ y : Ω[ι]) : Ω[ι] := fun i ↦ ξ i && y i

private def cubeXor_equiv {ι : Type*} (z : Ω[ι]) : Ω[ι] ≃ Ω[ι] where
  toFun x := cubeXor x z
  invFun x := cubeXor x z
  left_inv x := by ext i; simp [cubeXor]
  right_inv x := by ext i; simp [cubeXor]

private def boolSupp {ι : Type*} [Fintype ι] (ξ : Ω[ι]) : Finset ι :=
  Finset.univ.filter fun i ↦ ξ i = true

private lemma mem_boolSupp {ι : Type*} [Fintype ι] {ξ : Ω[ι]} {i : ι} :
    i ∈ boolSupp ξ ↔ ξ i = true := by simp [boolSupp]

private lemma walshChar_cubeXor {ι : Type*} (S : Finset ι) (x y : Ω[ι]) :
    walshChar S (cubeXor x y) = walshChar S x * walshChar S y := by
  simp_rw [walshChar_def, cubeXor, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases x i <;> cases y i <;> norm_num [boolSign_false, boolSign_true]

private lemma walshChar_cubeAnd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (ξ y : Ω[ι]) :
    walshChar S (cubeAnd ξ y) = walshChar (S ∩ boolSupp ξ) y := by
  classical
  rw [walshChar_def, walshChar_def]
  have hpart :
      (∏ i ∈ S, (boolSign (cubeAnd ξ y i) : ℝ)) =
        (∏ i ∈ S ∩ boolSupp ξ, (boolSign (cubeAnd ξ y i) : ℝ)) *
          (∏ i ∈ S \ boolSupp ξ, (boolSign (cubeAnd ξ y i) : ℝ)) :=
    (Finset.prod_inter_mul_prod_sdiff S (boolSupp ξ) _).symm
  rw [hpart]
  have h1 :
      (∏ i ∈ S ∩ boolSupp ξ, (boolSign (cubeAnd ξ y i) : ℝ)) =
        ∏ i ∈ S ∩ boolSupp ξ, (boolSign (y i) : ℝ) :=
    Finset.prod_congr rfl fun i hi ↦ by
      dsimp [cubeAnd]
      rw [mem_boolSupp.mp (Finset.mem_inter.mp hi).2, Bool.true_and]
  have h0 : (∏ i ∈ S \ boolSupp ξ, (boolSign (cubeAnd ξ y i) : ℝ)) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      dsimp [cubeAnd]
      have hxf : ξ i = false :=
        Bool.eq_false_of_ne_true (fun h ↦ (Finset.mem_sdiff.mp hi).2 (mem_boolSupp.mpr h))
      simp [hxf, boolSign_false]
  rw [h1, h0, mul_one]

private def maskedRadOp {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ξ : Ω[ι]) (f : Ω[ι] → E) (x : Ω[ι]) : E :=
  ∑ S : Finset ι,
    (if (S ∩ boolSupp ξ).card = 1 then (1 : ℝ) else 0) • walshChar S x • fourierCoeffB f S

private lemma fourierCoeffB_maskedSlice {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Ω[ι] → E) (u ξ : Ω[ι]) (i : ι) :
    fourierCoeffB (fun y ↦ f (cubeXor u (cubeAnd ξ y))) {i} =
      ∑ S : Finset ι,
        (if S ∩ boolSupp ξ = {i} then walshChar S u • fourierCoeffB f S else 0) := by
  have hfun : (fun y : Ω[ι] ↦ f (cubeXor u (cubeAnd ξ y))) =
      fun y ↦ ∑ S : Finset ι,
        walshChar (S ∩ boolSupp ξ) y • (walshChar S u • fourierCoeffB f S) := by
    ext y
    rw [fourier_inversion_B f (cubeXor u (cubeAnd ξ y))]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [walshChar_cubeXor, walshChar_cubeAnd, mul_smul, smul_comm (walshChar S u)]
  rw [hfun, fourierCoeffB_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeffB_walshChar_smul]

private lemma maskedRadOp_eq_rademacherProjB_slice {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ξ : Ω[ι]) (f : Ω[ι] → E)
    (x y : Ω[ι]) :
    maskedRadOp ξ f x =
      rademacherProjB (fun z ↦ f (cubeXor (cubeXor x (cubeAnd ξ y)) (cubeAnd ξ z))) y := by
  rw [rademacherProjB_def]
  simp_rw [fourierCoeffB_maskedSlice, Finset.smul_sum]
  rw [Finset.sum_comm, maskedRadOp]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hcard : (S ∩ boolSupp ξ).card = 1
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
    rw [ite_eq_left hcard, one_smul]
    rw [Finset.sum_eq_single i₀]
    · rw [ite_eq_left hi₀, walshChar_cubeXor, walshChar_cubeAnd, hi₀,
        smul_smul,
        show walshChar {i₀} y * (walshChar S x * walshChar {i₀} y) =
          walshChar S x * (walshChar {i₀} y * walshChar {i₀} y) by ring,
        walshChar_singleton, CommunicationComplexity.boolSign_mul_self, mul_one]
    · intro j _ hj
      have hne : S ∩ boolSupp ξ ≠ {j} := fun h ↦
        hj (Finset.singleton_injective (h.symm.trans hi₀))
      rw [ite_eq_right hne, smul_zero]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  · rw [ite_eq_right hcard, zero_smul, Finset.sum_eq_zero]
    intro j _
    have hne : S ∩ boolSupp ξ ≠ {j} := fun h ↦ hcard (by rw [h, Finset.card_singleton])
    rw [ite_eq_right hne, smul_zero]

private lemma cubeLpNormB_maskedRadOp_le {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K p : ℝ} (hK : HasRademacherKConvexity E K)
    (hp : 1 < p) (ξ : Ω[ι]) (f : Ω[ι] → E) :
    cubeLpNormB p (maskedRadOp ξ f) ≤ pisierRadConst p K * cubeLpNormB p f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hC0 : 0 ≤ pisierRadConst p K := pisierRadConst_nonneg p hK.1
  let g : Ω[ι] → Ω[ι] → E := fun u z ↦ f (cubeXor u (cubeAnd ξ z))
  have hslice_eq : ∀ y : Ω[ι],
      cubeExpect (fun x ↦ ‖maskedRadOp ξ f x‖ ^ p) =
        cubeExpect (fun x ↦ ‖rademacherProjB (g x) y‖ ^ p) := fun y ↦ by
    have hpt : (fun x ↦ ‖maskedRadOp ξ f x‖ ^ p) =
        fun x ↦ ‖rademacherProjB (g (cubeXor x (cubeAnd ξ y))) y‖ ^ p :=
      funext fun x ↦ by rw [maskedRadOp_eq_rademacherProjB_slice ξ f x y]
    rw [hpt]
    exact cubeExpect_comp_equiv (cubeXor_equiv (cubeAnd ξ y))
      (fun u ↦ ‖rademacherProjB (g u) y‖ ^ p)
  have hswap : ∀ F : Ω[ι] → Ω[ι] → ℝ,
      cubeExpect (fun x ↦ cubeExpect (fun y ↦ F x y)) =
        cubeExpect (fun y ↦ cubeExpect (fun x ↦ F x y)) := fun F ↦ by
    simp_rw [cubeExpect_def, Finset.sum_div]
    rw [Finset.sum_comm]
  have havg :
      cubeExpect (fun x ↦ ‖maskedRadOp ξ f x‖ ^ p) =
        cubeExpect (fun x ↦ cubeLpNormB p (rademacherProjB (g x)) ^ p) := by
    have h1 : cubeExpect (fun x ↦ ‖maskedRadOp ξ f x‖ ^ p) =
        cubeExpect (fun y ↦ cubeExpect (fun x ↦ ‖rademacherProjB (g x) y‖ ^ p)) := by
      calc cubeExpect (fun x ↦ ‖maskedRadOp ξ f x‖ ^ p)
          = cubeExpect (fun _ : Ω[ι] ↦ cubeExpect (fun x ↦ ‖maskedRadOp ξ f x‖ ^ p)) :=
            (cubeExpect_const _).symm
        _ = cubeExpect (fun y ↦ cubeExpect (fun x ↦ ‖rademacherProjB (g x) y‖ ^ p)) := by
            congr 1; ext y; exact hslice_eq y
    rw [h1, hswap]
    congr 1; ext x; exact (cubeLpNormB_rpow hp0 _).symm
  have hbound :
      cubeExpect (fun x ↦ cubeLpNormB p (rademacherProjB (g x)) ^ p) ≤
        pisierRadConst p K ^ p * cubeLpNormB p f ^ p := by
    have hpt : ∀ x : Ω[ι],
        cubeLpNormB p (rademacherProjB (g x)) ^ p ≤
          pisierRadConst p K ^ p * cubeLpNormB p (g x) ^ p := fun x ↦ by
      rw [← Real.mul_rpow hC0 (cubeLpNormB_nonneg p (g x))]
      exact Real.rpow_le_rpow (cubeLpNormB_nonneg p _)
        (hK.cubeLpNormB_rademacherProjB_lp_le hp (g x)) hp0.le
    calc cubeExpect (fun x ↦ cubeLpNormB p (rademacherProjB (g x)) ^ p)
        ≤ cubeExpect (fun x ↦ pisierRadConst p K ^ p * cubeLpNormB p (g x) ^ p) :=
          cubeExpect_mono hpt
      _ = pisierRadConst p K ^ p * cubeExpect (fun x ↦ cubeLpNormB p (g x) ^ p) :=
          cubeExpect_smul _ _
      _ = pisierRadConst p K ^ p *
            cubeExpect (fun y ↦ cubeExpect (fun x ↦ ‖f (cubeXor x (cubeAnd ξ y))‖ ^ p)) := by
          congr 1
          simp_rw [cubeLpNormB_rpow hp0]
          exact hswap (fun x y ↦ ‖g x y‖ ^ p)
      _ = pisierRadConst p K ^ p * cubeExpect (fun _ : Ω[ι] ↦ cubeLpNormB p f ^ p) := by
          congr 2; ext y
          exact (cubeExpect_comp_equiv (cubeXor_equiv (cubeAnd ξ y))
            (fun u ↦ ‖f u‖ ^ p)).trans (cubeLpNormB_rpow hp0 f).symm
      _ = pisierRadConst p K ^ p * cubeLpNormB p f ^ p := by rw [cubeExpect_const]
  calc cubeLpNormB p (maskedRadOp ξ f)
      = (cubeExpect (fun x ↦ ‖maskedRadOp ξ f x‖ ^ p)) ^ (1 / p) :=
        cubeLpNormB_eq_rpow_cubeExpect p _
    _ = (cubeExpect (fun x ↦ cubeLpNormB p (rademacherProjB (g x)) ^ p)) ^ (1 / p) := by
        rw [havg]
    _ ≤ (pisierRadConst p K ^ p * cubeLpNormB p f ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (cubeExpect_nonneg fun _ ↦ Real.rpow_nonneg (cubeLpNormB_nonneg p _) p)
          hbound (by positivity)
    _ = ((pisierRadConst p K * cubeLpNormB p f) ^ p) ^ (1 / p) := by
        rw [Real.mul_rpow hC0 (cubeLpNormB_nonneg p f)]
    _ = pisierRadConst p K * cubeLpNormB p f := by
        rw [← Real.rpow_mul (mul_nonneg hC0 (cubeLpNormB_nonneg p f)),
          mul_one_div_cancel hp0.ne', Real.rpow_one]

private def bernoulliWeight {ι : Type*} [Fintype ι] (α : ℝ) (ξ : Ω[ι]) : ℝ :=
  ∏ i : ι, if ξ i then α else 1 - α

private lemma bernoulliWeight_nonneg {ι : Type*} [Fintype ι] {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (ξ : Ω[ι]) : 0 ≤ bernoulliWeight α ξ :=
  Finset.prod_nonneg fun i _ ↦ by split_ifs <;> linarith

private lemma sum_bernoulliWeight {ι : Type*} [Fintype ι] (α : ℝ) :
    (∑ ξ : Ω[ι], bernoulliWeight α ξ) = 1 := by
  classical
  rw [sum_fintype_congr _ Pi.instFintype]
  exact (Fintype.prod_sum (fun (_ : ι) (b : Bool) ↦ if b then α else 1 - α)).symm.trans
    (Finset.prod_eq_one fun _ _ ↦ by simp)

private lemma sum_bernoulliWeight_card_inter_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (S : Finset ι) :
    (∑ ξ : Ω[ι], bernoulliWeight α ξ * if (S ∩ boolSupp ξ).card = 1 then 1 else 0) =
      (S.card : ℝ) * α * (1 - α) ^ (S.card - 1) := by
  have hind : ∀ ξ : Ω[ι],
      (if (S ∩ boolSupp ξ).card = 1 then (1 : ℝ) else 0) =
        ∑ i ∈ S, (if ξ i then (1 : ℝ) else 0) *
          ∏ j ∈ S.erase i, (if ξ j then (0 : ℝ) else 1) := fun ξ ↦ by
    by_cases hcard : (S ∩ boolSupp ξ).card = 1
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
      have hi₀_mem : i₀ ∈ S := (Finset.mem_inter.mp (hi₀ ▸ Finset.mem_singleton_self i₀)).1
      have hi₀_true : ξ i₀ = true :=
        mem_boolSupp.mp (Finset.mem_inter.mp (hi₀ ▸ Finset.mem_singleton_self i₀)).2
      rw [ite_eq_left hcard, Finset.sum_eq_single i₀]
      · rw [ite_eq_left hi₀_true, one_mul]
        symm
        refine Finset.prod_eq_one fun j hj ↦ ?_
        rw [Finset.mem_erase] at hj
        have hjn : j ∉ boolSupp ξ := fun hmem ↦
          hj.1 (Finset.mem_singleton.mp (hi₀ ▸ Finset.mem_inter.mpr ⟨hj.2, hmem⟩))
        have hjf : ξ j = false := Bool.eq_false_of_ne_true fun h ↦ hjn (mem_boolSupp.mpr h)
        simp [hjf]
      · intro j hjS hjne
        by_cases hj_true : ξ j = true
        · have hmem : j ∈ S ∩ boolSupp ξ := Finset.mem_inter.mpr ⟨hjS, mem_boolSupp.mpr hj_true⟩
          rw [hi₀, Finset.mem_singleton] at hmem
          exact absurd hmem hjne
        · have hjf : ξ j = false := Bool.eq_false_of_ne_true hj_true
          simp [hjf]
      · intro h; exact absurd hi₀_mem h
    · rw [ite_eq_right hcard]
      symm
      refine Finset.sum_eq_zero fun i hiS ↦ ?_
      by_cases hi_true : ξ i = true
      · have hne : (S ∩ boolSupp ξ) ≠ {i} := fun h ↦
          hcard (by rw [h, Finset.card_singleton])
        have him : i ∈ S ∩ boolSupp ξ := Finset.mem_inter.mpr ⟨hiS, mem_boolSupp.mpr hi_true⟩
        obtain ⟨j, hjmem, hjne⟩ : ∃ j ∈ S ∩ boolSupp ξ, j ≠ i := by
          by_contra! hall
          exact hne (Finset.eq_singleton_iff_unique_mem.mpr ⟨him, hall⟩)
        rw [Finset.mem_inter, mem_boolSupp] at hjmem
        have hprod0 : ∏ k ∈ S.erase i, (if ξ k then (0 : ℝ) else 1) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjne, hjmem.1⟩) (by simp [hjmem.2])
        rw [hprod0, mul_zero]
      · have hif : ξ i = false := Bool.eq_false_of_ne_true hi_true
        simp [hif]
  simp_rw [hind, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsingle : ∀ i ∈ S,
      (∑ ξ : Ω[ι], bernoulliWeight α ξ *
        ((if ξ i then (1 : ℝ) else 0) * ∏ j ∈ S.erase i, (if ξ j then (0 : ℝ) else 1))) =
        α * (1 - α) ^ (S.card - 1) := fun i hiS ↦ by
    let factor : ι → Bool → ℝ := fun k b ↦
      if k = i then (if b then α else 0)
      else if k ∈ S.erase i then (if b then 0 else 1 - α)
      else (if b then α else 1 - α)
    have hsplit_univ : ∀ g : ι → ℝ,
        ∏ k : ι, g k =
          (g i * ∏ k ∈ S.erase i, g k) *
            ∏ k ∈ Finset.univ \ insert i (S.erase i), g k := fun g ↦ by
      have h1 := (Finset.prod_sdiff (Finset.subset_univ (insert i (S.erase i))) (f := g)).symm
      rw [Finset.prod_insert (Finset.notMem_erase i S)] at h1
      rw [h1]; ring
    have hprod_eq : ∀ ξ : Ω[ι],
        bernoulliWeight α ξ *
          ((if ξ i then (1 : ℝ) else 0) * ∏ j ∈ S.erase i, (if ξ j then (0 : ℝ) else 1)) =
          ∏ k : ι, factor k (ξ k) := fun ξ ↦ by
      rw [bernoulliWeight]
      have hfactor_i : factor i (ξ i) =
          (if ξ i then α else 1 - α) * (if ξ i then 1 else 0) := by
        dsimp [factor]; rw [ite_eq_left rfl]; cases ξ i <;> simp
      have hmid :
          ∏ k ∈ S.erase i, factor k (ξ k) =
            (∏ k ∈ S.erase i, (if ξ k then α else 1 - α)) *
              (∏ j ∈ S.erase i, (if ξ j then 0 else 1)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hne : k ≠ i := (Finset.mem_erase.mp hk).1
        dsimp [factor]
        rw [ite_eq_right hne, ite_eq_left hk]
        cases ξ k <;> simp
      have htail :
          ∏ k ∈ Finset.univ \ insert i (S.erase i), factor k (ξ k) =
            ∏ k ∈ Finset.univ \ insert i (S.erase i), (if ξ k then α else 1 - α) := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hnot : k ∉ insert i (S.erase i) := (Finset.mem_sdiff.mp hk).2
        rw [Finset.mem_insert, not_or] at hnot
        dsimp [factor]
        rw [ite_eq_right hnot.1, ite_eq_right hnot.2]
      rw [hsplit_univ (fun k ↦ factor k (ξ k)), hsplit_univ (fun k ↦ if ξ k then α else 1 - α),
        hfactor_i, hmid, htail]
      ring
    simp_rw [hprod_eq]
    rw [sum_fintype_congr _ Pi.instFintype, ← Fintype.prod_sum factor]
    have hsum_i : ∑ b : Bool, factor i b = α := by
      simp [factor]
    have hsum_er : ∀ k ∈ S.erase i, ∑ b : Bool, factor k b = 1 - α := fun k hk ↦ by
      have hne : k ≠ i := (Finset.mem_erase.mp hk).1
      rw [Fintype.sum_bool]
      dsimp [factor]
      simp [hne, hk]
    have hsum_tl : ∀ k ∈ Finset.univ \ insert i (S.erase i), ∑ b : Bool, factor k b = 1 :=
      fun k hk ↦ by
        have hnot : k ∉ insert i (S.erase i) := (Finset.mem_sdiff.mp hk).2
        rw [Finset.mem_insert, not_or] at hnot
        rw [Fintype.sum_bool]
        dsimp [factor]
        simp [hnot.1, hnot.2]
    rw [hsplit_univ (fun k ↦ ∑ b : Bool, factor k b), hsum_i,
      Finset.prod_congr rfl hsum_er, Finset.prod_congr rfl hsum_tl,
      Finset.prod_const, Finset.prod_const_one, mul_one, Finset.card_erase_of_mem hiS]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma bernoulliWeight_sum_maskedRadOp_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ}
    (f : Ω[ι] → E) (x : Ω[ι]) :
    (∑ ξ : Ω[ι], bernoulliWeight (1 - Real.exp (-t)) ξ • maskedRadOp ξ f x) =
      (Real.exp t - 1) • cubeLaplacianB (cubeHeatOpB t f) x := by
  simp_rw [maskedRadOp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, cubeLaplacianB_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.sum_smul, fourierCoeffB_cubeHeatOpB, smul_smul, smul_smul, smul_smul]
  congr 1
  have hsum := sum_bernoulliWeight_card_inter_eq_one (1 - Real.exp (-t)) S
  have hcoef :
      (S.card : ℝ) * (1 - Real.exp (-t)) * (1 - (1 - Real.exp (-t))) ^ (S.card - 1) =
        (Real.exp t - 1) * ((S.card : ℝ) * Real.exp (-t * (S.card : ℝ))) := by
    rw [sub_sub_cancel]
    by_cases hS : S.card = 0
    · simp [hS]
    · have hS1 : 1 ≤ S.card := Nat.pos_of_ne_zero hS
      have hexp : Real.exp (-t * (S.card : ℝ)) = Real.exp (-t) ^ S.card := by
        rw [← Real.exp_nat_mul, mul_comm (S.card : ℝ) (-t)]
      rw [hexp, ← Nat.sub_add_cancel hS1, pow_add, pow_one, Nat.sub_add_cancel hS1]
      have hid : (Real.exp t - 1) * Real.exp (-t) = 1 - Real.exp (-t) := by
        rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      calc (S.card : ℝ) * (1 - Real.exp (-t)) * Real.exp (-t) ^ (S.card - 1)
          = (1 - Real.exp (-t)) * ((S.card : ℝ) * Real.exp (-t) ^ (S.card - 1)) := by ring
        _ = ((Real.exp t - 1) * Real.exp (-t)) *
              ((S.card : ℝ) * Real.exp (-t) ^ (S.card - 1)) := by rw [hid]
        _ = (Real.exp t - 1) * ((S.card : ℝ) * (Real.exp (-t) ^ (S.card - 1) *
              Real.exp (-t))) := by ring
  calc (∑ ξ : Ω[ι], bernoulliWeight (1 - Real.exp (-t)) ξ *
          ((if (S ∩ boolSupp ξ).card = 1 then (1 : ℝ) else 0) * walshChar S x))
      = (∑ ξ : Ω[ι], bernoulliWeight (1 - Real.exp (-t)) ξ *
          if (S ∩ boolSupp ξ).card = 1 then (1 : ℝ) else 0) * walshChar S x := by
        simp_rw [← mul_assoc]
        exact (Finset.sum_mul _ _ _).symm
    _ = ((Real.exp t - 1) * ((S.card : ℝ) * Real.exp (-t * (S.card : ℝ)))) * walshChar S x := by
        rw [hsum, hcoef]
    _ = (Real.exp t - 1) * (S.card : ℝ) * walshChar S x * Real.exp (-t * (S.card : ℝ)) := by
        ring

/-- **Pisier's uniform $L^p$ heat-semigroup analyticity theorem**: if a real normed space $E$ has
Rademacher $K$-convexity constant $K$, then for every $p > 1$, $E$ satisfies
`BooleanFunction.HasCubeHeatAnalyticBound E p (pisierRadConst p K)`. -/
theorem HasRademacherKConvexity.hasCubeHeatAnalyticBound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K p : ℝ} (hK : HasRademacherKConvexity E K) (hp : 1 < p) :
    HasCubeHeatAnalyticBound E p (pisierRadConst p K) := by
  refine ⟨pisierRadConst_nonneg p hK.1, fun n t ht f ↦ ?_⟩
  let α : ℝ := 1 - Real.exp (-t)
  have hα0 : 0 ≤ α := by
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hα1 : α ≤ 1 := by linarith [Real.exp_pos (-t)]
  have hexp_ge : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  have hfun_eq :
      (fun x : Ω[Fin n] ↦ (Real.exp t - 1) • cubeLaplacianB (cubeHeatOpB t f) x) =
        fun x ↦ ∑ ξ : Ω[Fin n], bernoulliWeight α ξ • maskedRadOp ξ f x :=
    funext fun x ↦ (bernoulliWeight_sum_maskedRadOp_eq f x).symm
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbound_exp :
      cubeLpNormB p (fun x ↦ (Real.exp t - 1) • cubeLaplacianB (cubeHeatOpB t f) x) ≤
        pisierRadConst p K * cubeLpNormB p f := by
    rw [hfun_eq]
    calc cubeLpNormB p (fun x ↦ ∑ ξ : Ω[Fin n], bernoulliWeight α ξ • maskedRadOp ξ f x)
        ≤ ∑ ξ : Ω[Fin n], cubeLpNormB p (fun x ↦ bernoulliWeight α ξ • maskedRadOp ξ f x) :=
          cubeLpNormB_sum_le hp.le Finset.univ _
      _ = ∑ ξ : Ω[Fin n], bernoulliWeight α ξ * cubeLpNormB p (maskedRadOp ξ f) := by
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [cubeLpNormB_smul hp0, abs_of_nonneg (bernoulliWeight_nonneg hα0 hα1 ξ)]
      _ ≤ ∑ ξ : Ω[Fin n], bernoulliWeight α ξ * (pisierRadConst p K * cubeLpNormB p f) := by
          refine Finset.sum_le_sum fun ξ _ ↦ mul_le_mul_of_nonneg_left
            (cubeLpNormB_maskedRadOp_le hK hp ξ f) (bernoulliWeight_nonneg hα0 hα1 ξ)
      _ = (∑ ξ : Ω[Fin n], bernoulliWeight α ξ) * (pisierRadConst p K * cubeLpNormB p f) := by
          rw [Finset.sum_mul]
      _ = pisierRadConst p K * cubeLpNormB p f := by
          have h1 : (∑ ξ : Ω[Fin n], bernoulliWeight α ξ) = 1 :=
            (sum_fintype_congr _ _ _).trans (sum_bernoulliWeight (ι := Fin n) α)
          rw [h1, one_mul]
  rw [cubeLpNormB_smul hp0, abs_of_pos (by linarith)] at hbound_exp
  rw [cubeLpNormB_smul hp0, abs_of_pos ht]
  exact (mul_le_mul_of_nonneg_right hexp_ge (cubeLpNormB_nonneg p _)).trans hbound_exp

/-- **Pisier's uniform $L^p$ heat-semigroup analyticity theorem** (existential form): every
Rademacher $K$-convex real normed space $E$ satisfies
`∃ C : ℝ, HasCubeHeatAnalyticBound E p C` for all $p > 1$. -/
theorem IsRademacherKConvex.exists_hasCubeHeatAnalyticBound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hK : IsRademacherKConvex E) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, HasCubeHeatAnalyticBound E p C :=
  let ⟨K, hKE⟩ := hK; ⟨pisierRadConst p K, hKE.hasCubeHeatAnalyticBound hp⟩

/-- **Unconditional object-wise equivalence**: on any Rademacher $K$-convex real normed space $E$,
Eskenazis–Ivanisvili Conjecture 1 (`EskenazisIvanisviliConjecture1For E`) and Conjecture 2
(`EskenazisIvanisviliConjecture2For E`) are equivalent under standard Lean axioms. -/
theorem IsRademacherKConvex.eskenazisIvanisviliConjecture1For_iff_conjecture2For {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hK : IsRademacherKConvex E) :
    EskenazisIvanisviliConjecture1For E ↔ EskenazisIvanisviliConjecture2For E :=
  BooleanFunction.eskenazisIvanisviliConjecture1For_iff_conjecture2For fun _ hp ↦
    hK.exists_hasCubeHeatAnalyticBound hp

universe u

/-- **Unconditional global equivalence of the Eskenazis–Ivanisvili conjectures**: by Pisier's
uniform $L^p$ heat-semigroup analyticity theorem, the global Eskenazis–Ivanisvili Conjectures 1 and
2 over Rademacher $K$-convex Banach spaces are equivalent. -/
theorem eskenazisIvanisviliConjecture1_iff_conjecture2 :
    EskenazisIvanisviliConjecture1.{u} ↔ EskenazisIvanisviliConjecture2.{u} :=
  ⟨eskenazisIvanisviliConjecture2_of_conjecture1, fun h2 E _ _ _ hK ↦
    hK.eskenazisIvanisviliConjecture1For_iff_conjecture2For.mpr (h2 E hK)⟩

end BernoulliMask

end BooleanFunction
