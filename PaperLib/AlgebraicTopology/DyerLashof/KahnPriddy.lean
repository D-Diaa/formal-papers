module

public import PaperLib.AlgebraicTopology.DyerLashof.Nishida

import PaperLib.AlgebraicTopology.DyerLashof.BullettMacdonald
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Lucas Complement Congruence and Kudo–Araki Structure on the Kahn–Priddy Transfer Model

Mod-$2$ Lucas complement binomial congruence $\binom{2^L - 1 - v}{2^L - u} \equiv \binom{u - 1}{v}
\pmod 2$, the numerical Kudo–Araki–May Adem binomial identity deduced by dyadic shift from the
Steenrod Adem identity, and the `IsKudoArakiModule` structure on the Kahn–Priddy projective
suspension model $(\mathbb{N} \to_0 \mathbb{Z}/2\mathbb{Z}, Q_{\mathrm{KP}}^\bullet)$.

## Main declarations
- `choose_two_pow_sub_one_sub_eq_choose_sub_one_zmod_two`: mod-$2$ Lucas complement congruence.
- `choose_sub_one_mul_choose_eq_sum_kudoArakiCoeff`: numerical Kudo–Araki–May Adem binomial
  convolution over $\mathbb{Z}/2\mathbb{Z}$.
- `kahnPriddyQ_zero`, `kahnPriddyQ_single_one_of_one_le`, `kahnPriddyQ_adem`,
  `kahnPriddyOps_kudoArakiQ`, `isKudoArakiModule_kahnPriddy`,
  `kahnPriddyQ_four_one_single_zero`, `kahnPriddyQ_four_one_single_zero_ne_zero`
  (in `namespace AlgebraicTopology`).
-/

@[expose] public section

namespace AlgebraicTopology

section LucasComplement

/-- **Mod-$2$ Lucas complement congruence**: for $1 \le u \le 2^L$ and $v < 2^L$,
$\binom{2^L - 1 - v}{2^L - u} \equiv \binom{u - 1}{v} \pmod 2$. -/
theorem choose_two_pow_sub_one_sub_eq_choose_sub_one_zmod_two {L u v : ℕ}
    (hu1 : 1 ≤ u) (hu2 : u ≤ 2 ^ L) (hv : v < 2 ^ L) :
    ((2 ^ L - 1 - v).choose (2 ^ L - u) : ZMod 2) = ((u - 1).choose v : ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction L generalizing u v with
  | zero =>
    simp only [pow_zero] at hu2 hv
    obtain ⟨rfl, rfl⟩ : u = 1 ∧ v = 0 := ⟨by omega, by omega⟩
    simp
  | succ L ih =>
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    have hmod₁ := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 2 ^ (L + 1) - 1 - v) (k := 2 ^ (L + 1) - u) (p := 2)
    have hmod₂ := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := u - 1) (k := v) (p := 2)
    rw [(ZMod.natCast_eq_natCast_iff _ _ 2).mpr hmod₁,
      (ZMod.natCast_eq_natCast_iff _ _ 2).mpr hmod₂, Nat.cast_mul, Nat.cast_mul]
    have hbit : ((2 ^ (L + 1) - 1 - v) % 2).choose ((2 ^ (L + 1) - u) % 2) =
        ((u - 1) % 2).choose (v % 2) := by
      rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1' <;>
        rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv1'
      · rw [(by omega : (2 ^ (L + 1) - 1 - v) % 2 = 1), (by omega : (2 ^ (L + 1) - u) % 2 = 0),
          (by omega : (u - 1) % 2 = 1), hv0]
      · rw [(by omega : (2 ^ (L + 1) - 1 - v) % 2 = 0), (by omega : (2 ^ (L + 1) - u) % 2 = 0),
          (by omega : (u - 1) % 2 = 1), hv1']; rfl
      · rw [(by omega : (2 ^ (L + 1) - 1 - v) % 2 = 1), (by omega : (2 ^ (L + 1) - u) % 2 = 1),
          (by omega : (u - 1) % 2 = 0), hv0]; rfl
      · rw [(by omega : (2 ^ (L + 1) - 1 - v) % 2 = 0), (by omega : (2 ^ (L + 1) - u) % 2 = 1),
          (by omega : (u - 1) % 2 = 0), hv1']
    have hdiv := ih (u := (u + 1) / 2) (v := v / 2) (by omega) (by omega) (by omega)
    rw [hbit, (by omega : (2 ^ (L + 1) - 1 - v) / 2 = 2 ^ L - 1 - v / 2),
      (by omega : (2 ^ (L + 1) - u) / 2 = 2 ^ L - (u + 1) / 2),
      (by omega : (u - 1) / 2 = (u + 1) / 2 - 1), hdiv]

/-- **Numerical mod-$2$ Kudo–Araki binomial identity**: for $1 \le s$, $2 s < r$, and any
$d \in \mathbb{N}$,
$\binom{s - 1}{d} \binom{r - 1}{s + d} \equiv \sum_{j=0}^{r+s} c_{\mathrm{KA}}(r, s, j)
\binom{j - 1}{d} \binom{r + s - j - 1}{j + d} \pmod 2$. -/
theorem choose_sub_one_mul_choose_eq_sum_kudoArakiCoeff {r s : ℕ} (hs : 1 ≤ s) (hrs : 2 * s < r)
    (d : ℕ) :
    ((s - 1).choose d : ZMod 2) * ((r - 1).choose (s + d) : ZMod 2) =
      ∑ j ∈ Finset.range (r + s + 1), kudoArakiCoeff r s j *
        (((j - 1).choose d : ZMod 2) * ((r + s - j - 1).choose (j + d) : ZMod 2)) := by
  let L : ℕ := r + s + d + 1
  let M : ℕ := 2 ^ L
  have hM : r + s + d < M := by have := @Nat.lt_two_pow_self L; dsimp [M, L] at *; omega
  have h2M : 2 ^ (L + 1) = 2 * M := by dsimp [M]; ring
  let m : ℕ := M - 1 - d
  let a : ℕ := 2 * M - r
  let b : ℕ := M - s
  have hbs : ((s - 1).choose d : ZMod 2) = (m.choose b : ZMod 2) :=
    (choose_two_pow_sub_one_sub_eq_choose_sub_one_zmod_two (L := L) hs (by omega) (by omega)).symm
  have har : ((r - 1).choose (s + d) : ZMod 2) = ((m + b).choose a : ZMod 2) := by
    rw [← choose_two_pow_sub_one_sub_eq_choose_sub_one_zmod_two (L := L + 1)
      (by omega : 1 ≤ r) (by omega : r ≤ 2 ^ (L + 1)) (by omega : s + d < 2 ^ (L + 1))]
    congr 2 <;> dsimp only [m, a, b] <;> omega
  rw [hbs, har, choose_mul_choose_eq_sum_ademCoeff m (by dsimp [a]; omega)
    (by dsimp [a, b]; omega)]
  have hflt : ∀ (S : Finset ℕ) (g F : ℕ → ZMod 2),
      (∑ x ∈ S, g x * F x) = ∑ x ∈ S.filter (fun x ↦ g x ≠ 0), g x * F x := fun S g F ↦
    (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ by
      rw [Finset.mem_filter, not_and, not_not] at hnot; rw [hnot hx, zero_mul]).symm
  rw [hflt (Finset.range _) (ademCoeff a b), hflt (Finset.range _) (kudoArakiCoeff r s)]
  have hc_prop : ∀ c ∈ (Finset.range (a / 2 + 1)).filter (fun c ↦ ademCoeff a b c ≠ 0),
      M - c ≤ r + s ∧ c < M ∧ kudoArakiCoeff r s (M - c) = ademCoeff a b c := fun c hc ↦ by
    obtain ⟨hc_lt, hc_ne⟩ := Finset.mem_filter.mp hc; rw [Finset.mem_range] at hc_lt
    have hge : a - 2 * c ≤ b - 1 - c := by
      by_contra hlt; exact hc_ne (ademCoeff_of_lt (by omega))
    have hcm : c < M - s := by dsimp [a, b] at *; omega
    have hshift := kudoArakiCoeff_eq_ademCoeff_shift hrs (by omega : r + s < M)
      (by dsimp [a, b] at *; omega : M - c ≤ r + s) (by dsimp [a] at *; omega : r ≤ 2 * (M - c))
    rw [(by omega : M - (M - c) = c)] at hshift
    exact ⟨by dsimp [a, b] at *; omega, by omega, hshift⟩
  refine Finset.sum_nbij' (fun c ↦ M - c) (fun j ↦ M - j)
    (fun c hc ↦ by
      obtain ⟨hle, _, hshift⟩ := hc_prop c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        hshift ▸ (Finset.mem_filter.mp hc).2⟩)
    (fun j hj ↦ by
      obtain ⟨hj_lt, hj_ne⟩ := Finset.mem_filter.mp hj; rw [Finset.mem_range] at hj_lt
      have hrj := le_two_mul_of_kudoArakiCoeff_ne_zero hj_ne
      have hshift := kudoArakiCoeff_eq_ademCoeff_shift hrs (by omega : r + s < M) (by omega) hrj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [a]; omega), hshift ▸ hj_ne⟩)
    (fun c hc ↦ by have := (hc_prop c hc).2.1; omega)
    (fun j hj ↦ by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega)
    fun c hc ↦ ?_
  obtain ⟨hle, hcm, hshift⟩ := hc_prop c hc
  have hj_ne : kudoArakiCoeff r s (M - c) ≠ 0 := hshift ▸ (Finset.mem_filter.mp hc).2
  have hj1 : 1 ≤ M - c := by have := succ_le_of_kudoArakiCoeff_ne_zero hj_ne; omega
  have hjlt : M - c < r + s := lt_add_of_kudoArakiCoeff_ne_zero hj_ne
  have h1 : (m.choose c : ZMod 2) = ((M - c - 1).choose d : ZMod 2) := by
    simpa [m, show 2 ^ L - (M - c) = c by dsimp [M]; omega] using
      choose_two_pow_sub_one_sub_eq_choose_sub_one_zmod_two (L := L) hj1
        (by dsimp [M] at *; omega) (by dsimp [M] at *; omega)
  have h2 : ((m + c).choose (a + b - c) : ZMod 2) =
      ((r + s - (M - c) - 1).choose (M - c + d) : ZMod 2) := by
    rw [← choose_two_pow_sub_one_sub_eq_choose_sub_one_zmod_two (L := L + 1)
      (by omega : 1 ≤ r + s - (M - c)) (by omega : r + s - (M - c) ≤ 2 ^ (L + 1))
      (by omega : M - c + d < 2 ^ (L + 1)),
      show 2 ^ (L + 1) - 1 - (M - c + d) = m + c by dsimp [m]; omega,
      show 2 ^ (L + 1) - (r + s - (M - c)) = a + b - c by dsimp [a, b]; omega]
  rw [hshift, h1, h2]

end LucasComplement

section KahnPriddyKudoAraki

/-- At degree $0$, the Kahn–Priddy suspension operation vanishes: $Q_{\mathrm{KP}}^0 = 0$. -/
@[simp, grind =] theorem kahnPriddyQ_zero : kahnPriddyQ 0 = 0 :=
  LinearMap.ext fun x ↦ Finsupp.induction_linear x (by simp)
    (fun _ _ hu hv ↦ by simp [hu, hv]) fun _ _ ↦ by simp

/-- For $1 \le s$ and all $d \in \mathbb{N}$, $Q_{\mathrm{KP}}^s(e_d) = \binom{s - 1}{d} e_{s + d}$
in $\mathbb{N} \to_0 \mathbb{Z}/2\mathbb{Z}$ (vanishing automatically when $s \le d$). -/
@[grind =] theorem kahnPriddyQ_single_one_of_one_le {s : ℕ} (hs : 1 ≤ s) (d : ℕ) :
    kahnPriddyQ s (Finsupp.single d (1 : ZMod 2)) =
      ((s - 1).choose d : ZMod 2) • Finsupp.single (s + d) (1 : ZMod 2) := by
  rw [kahnPriddyQ_single_one]; split_ifs with hds
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : s - 1 < d), Nat.cast_zero, zero_smul]

/-- **Kudo–Araki–May Adem relation for `kahnPriddyQ`**: for $2 s < r$ and any
$x \in \mathbb{N} \to_0 \mathbb{Z}/2\mathbb{Z}$,
$Q_{\mathrm{KP}}^r(Q_{\mathrm{KP}}^s(x)) = \sum_{j=0}^{r+s} c_{\mathrm{KA}}(r, s, j)\,
Q_{\mathrm{KP}}^{r+s-j}(Q_{\mathrm{KP}}^j(x))$. -/
theorem kahnPriddyQ_adem {r s : ℕ} (hrs : 2 * s < r) (x : ℕ →₀ ZMod 2) :
    kahnPriddyQ r (kahnPriddyQ s x) =
      ∑ j ∈ Finset.range (r + s + 1),
        kudoArakiCoeff r s j • kahnPriddyQ (r + s - j) (kahnPriddyQ j x) := by
  refine Finsupp.induction_linear x (by simp) (fun _ _ hu hv ↦ by
    rw [map_add, map_add, hu, hv, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, map_add, smul_add]) fun d c ↦ ?_
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl
  · simp
  · rcases eq_or_ne s 0 with rfl | hs0
    · rw [kahnPriddyQ_zero, LinearMap.zero_apply, map_zero]; symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : kudoArakiCoeff r 0 j = 0
      · rw [hj, zero_smul]
      · have hrj := le_two_mul_of_kudoArakiCoeff_ne_zero hj
        rw [kahnPriddyQ_single_one]; split_ifs with hdj
        · rw [map_smul, kahnPriddyQ_single_one, ite_eq_right (by omega : ¬ j + d < r + 0 - j),
            smul_zero, smul_zero]
        · rw [map_zero, smul_zero]
    · have hs : 1 ≤ s := Nat.pos_of_ne_zero hs0
      have hr : 1 ≤ r := by omega
      rw [kahnPriddyQ_single_one_of_one_le hs, map_smul, kahnPriddyQ_single_one_of_one_le hr,
        smul_smul, ← add_assoc,
        choose_sub_one_mul_choose_eq_sum_kudoArakiCoeff hs hrs d, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : kudoArakiCoeff r s j = 0
      · simp [hj]
      · have hj1 : 1 ≤ j := by have := succ_le_of_kudoArakiCoeff_ne_zero hj; omega
        have hjlt : j < r + s := lt_add_of_kudoArakiCoeff_ne_zero hj
        rw [kahnPriddyQ_single_one_of_one_le hj1, map_smul,
          kahnPriddyQ_single_one_of_one_le (by omega : 1 ≤ r + s - j), smul_smul, smul_smul,
          (by omega : r + s - j + (j + d) = r + s + d), mul_assoc]

attribute [local instance] kahnPriddyOps in
/-- Under `kahnPriddyOps`, the $s$-th Kudo–Araki operation on
$\mathbb{N} \to_0 \mathbb{Z}/2\mathbb{Z}$ is `kahnPriddyQ s`. -/
@[simp, grind =] theorem kahnPriddyOps_kudoArakiQ (s : ℕ) :
    kudoArakiQ (M := ℕ →₀ ZMod 2) s = kahnPriddyQ s := rfl

attribute [local instance] kahnPriddyOps in
/-- The Kahn–Priddy projective suspension model $(\mathbb{N} \to_0 \mathbb{Z}/2\mathbb{Z},
Q_{\mathrm{KP}}^\bullet)$ is a Kudo–Araki module over $\mathbb{Z}/2\mathbb{Z}$. -/
theorem isKudoArakiModule_kahnPriddy : IsKudoArakiModule (ℕ →₀ ZMod 2) where
  kudoAraki_adem hrs x := kahnPriddyQ_adem hrs x

/-- Explicit Kudo–Araki Adem evaluation witness on $\mathbb{N} \to_0 \mathbb{Z}/2\mathbb{Z}$:
$Q_{\mathrm{KP}}^4(Q_{\mathrm{KP}}^1(e_0)) = Q_{\mathrm{KP}}^3(Q_{\mathrm{KP}}^2(e_0)) = e_5$. -/
theorem kahnPriddyQ_four_one_single_zero :
    kahnPriddyQ 4 (kahnPriddyQ 1 (Finsupp.single 0 (1 : ZMod 2))) =
      Finsupp.single 5 (1 : ZMod 2) ∧
    kahnPriddyQ 3 (kahnPriddyQ 2 (Finsupp.single 0 (1 : ZMod 2))) =
      Finsupp.single 5 (1 : ZMod 2) := by
  have h41 : kahnPriddyQ 4 (kahnPriddyQ 1 (Finsupp.single 0 (1 : ZMod 2))) =
      kahnPriddyQ 3 (kahnPriddyQ 2 (Finsupp.single 0 (1 : ZMod 2))) := by
    let _ : KudoArakiOps (ℕ →₀ ZMod 2) := kahnPriddyOps
    have : IsKudoArakiModule (ℕ →₀ ZMod 2) := isKudoArakiModule_kahnPriddy
    exact kudoArakiQ_four_one_apply (Finsupp.single 0 (1 : ZMod 2))
  have hc : (((3 - 1).choose 2 : ℕ) : ZMod 2) = 1 := by decide
  have h32 : kahnPriddyQ 3 (kahnPriddyQ 2 (Finsupp.single 0 (1 : ZMod 2))) =
      Finsupp.single 5 (1 : ZMod 2) := by
    rw [kahnPriddyQ_single_zero (by decide), kahnPriddyQ_single_one, ite_eq_left (by decide), hc,
      one_smul]
  exact ⟨h41.trans h32, h32⟩

/-- Non-vanishing witness for the Kudo–Araki Adem relation on `kahnPriddyQ`:
$Q_{\mathrm{KP}}^4(Q_{\mathrm{KP}}^1(e_0)) \neq 0$. -/
theorem kahnPriddyQ_four_one_single_zero_ne_zero :
    kahnPriddyQ 4 (kahnPriddyQ 1 (Finsupp.single 0 (1 : ZMod 2))) ≠ 0 := by
  rw [kahnPriddyQ_four_one_single_zero.1]
  exact Finsupp.single_ne_zero.mpr one_ne_zero

end KahnPriddyKudoAraki

end AlgebraicTopology
