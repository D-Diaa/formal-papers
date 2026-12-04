module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Tuple.Reflection

/-!
# Local Unramified Satake Parameters and Gan–Gross–Prasad $L$-Value Ratios

This module formalizes unramified Satake parameter tuples and the exact local unramified
Gan–Gross–Prasad (GGP) $L$-value ratio
$$\mathcal{L}_{\mathrm{GGP}}(\pi_v, \sigma_v) = \Delta_{U_{m+1}} \cdot
  L(1/2, \pi_v \times \sigma_v) / \bigl(L(1, \pi_v, \mathrm{Ad}) L(1, \sigma_v, \mathrm{Ad})\bigr)$$
for spherical representations of unitary groups $U_m \times U_{m+1}$ over a non-Archimedean local
field $F$ of residue cardinality $q > 1$, covering both the **split case** ($E = F \times F$,
$\eta = +1$, $U_m(E/F) \simeq \mathrm{GL}_m(F)$) and the **inert unramified quadratic case** ($E/F$
unramified quadratic, $\eta = -1$, $q_E = q_F^2$), following Y. Liu (*J. Reine Angew. Math.* 717
(2016), 133–194, §1.2 & §2.2 Thm. 2.10) and R. N. Harris (*IMRN* 2014, 303–389, §2.4–2.5 Thm. 2.12).

## Main declarations

* Satake tuples, temperedness, contragredients, and Weyl permutations: `SatakeParams`,
  `trivialSatake`, `trivialSatake_apply`, `IsTemperedSatake`, `isTemperedSatake_iff`,
  `isTemperedSatake_trivialSatake`, `IsTemperedSatake.norm_coe_inv_eq_one`,
  `inv_eq_star_of_norm_eq_one`, `coe_inv_eq_star_of_norm_eq_one`,
  `IsTemperedSatake.coe_inv_eq_star`, `dualSatake`, `dualSatake_apply`, `dualSatake_dualSatake`,
  `dualSatake_trivialSatake`, `isTemperedSatake_dualSatake_iff`, `permuteSatake`,
  `permuteSatake_apply`, `permuteSatake_dualSatake`, `isTemperedSatake_permuteSatake_iff`.
* Conjugate-self-dual base-change Satake tuples for inert unitary groups $U_m(E/F)$:
  `IsRevSelfDualSatake`, `isRevSelfDualSatake_iff`, `isRevSelfDualSatake_trivialSatake`,
  `IsRevSelfDualSatake.permuteSatake_revPerm`, `IsRevSelfDualSatake.coe_rev_eq_star`,
  `IsRevSelfDualSatake.coe_eq_one_or_neg_one`, `inertU1BCSatake`, `inertU1BCSatake_zero`,
  `inertU2BCSatake`, `inertU2BCSatake_zero`, `inertU2BCSatake_one`, `inertEvenBCSatake`,
  `inertEvenBCSatake_apply_of_lt`, `inertEvenBCSatake_apply_of_not_lt`, `inertOddBCSatake`,
  `inertOddBCSatake_apply_of_lt`, `inertOddBCSatake_apply_mid`,
  `isRevSelfDualSatake_inertU1BCSatake`, `isRevSelfDualSatake_inertU2BCSatake`,
  `isRevSelfDualSatake_inertEvenBCSatake`, `isRevSelfDualSatake_inertOddBCSatake`,
  `isTemperedSatake_inertU1BCSatake`, `isTemperedSatake_inertU2BCSatake_iff`,
  `isTemperedSatake_inertEvenBCSatake_iff`, `isTemperedSatake_inertOddBCSatake_iff`.
* Local unitary group factor $\Delta_{U_N}(q, \eta)$: `unitaryGroupDeltaInv`, `unitaryGroupDelta`,
  `unitaryGroupDeltaInv_zero`, `unitaryGroupDelta_zero`, `unitaryGroupDeltaInv_succ`,
  `unitaryGroupDeltaInv_one`, `unitaryGroupDeltaInv_two`, `unitaryGroupDeltaInv_three`,
  `unitaryGroupDeltaInv_eq_prod_range`, `unitaryGroupDeltaInv_ne_zero_of_one_lt`,
  `unitaryGroupDelta_ne_zero_of_one_lt`.
* Split unitary Euler factors ($\eta = +1$): `splitRankinSelbergHalfInv`, `splitRankinSelbergHalf`,
  `splitAdjointOneInv`, `splitAdjointOne`, `splitGGPLRatio`, `splitGGPLRatio_eq_div_inv`,
  `splitRankinSelbergHalfInv_dualSatake`, `splitAdjointOneInv_dualSatake`,
  `splitGGPLRatio_dualSatake`, `splitRankinSelbergHalfInv_comm`,
  `splitRankinSelbergHalfInv_permuteSatake`, `splitRankinSelbergHalf_permuteSatake`,
  `splitAdjointOneInv_permuteSatake`, `splitAdjointOne_permuteSatake`,
  `splitGGPLRatio_permuteSatake`.
* Inert unitary Euler factors ($\eta = -1$), Asai factorization, and $U_1 \times U_2$ cancellation:
  `inertRankinSelbergHalfInv`, `inertRankinSelbergHalf`, `asaiPlusInv`, `asaiMinusInv`,
  `inertAdjointOneInv`, `inertAdjointOne`, `inertGGPLRatio`, `inertGGPLRatio_eq_div_inv`,
  `inertAdjointOneInv_even`, `inertAdjointOneInv_odd`, `asaiPlusInv_mul_asaiMinusInv`,
  `asaiPlus_mul_asaiMinus_eq_splitAdjoint`, `inertRankinSelbergHalfInv_permuteSatake`,
  `inertAdjointOneInv_permuteSatake`, `inertGGPLRatio_permuteSatake`, `inertAdjointOneInv_u1`,
  `inertAdjointOneInv_u2`, `inertRankinSelbergHalfInv_u1_u2`, `unitaryGroupDeltaInv_inert_two`,
  `inertGGPLRatio_u1_u2`, `inertGGPLRatio_u1_u2_of_one_lt`, `inertGGPLRatio_u1_u2_of_tempered`.
* Tempered non-vanishing, strict real positivity, numerical checks, and untempered poles:
  `splitRankinSelbergHalfInv_ne_zero`, `splitAdjointOneInv_ne_zero`,
  `unitaryGroupDelta_split_ne_zero`, `splitGGPLRatio_ne_zero_of_tempered`,
  `splitGGPLRatio_im_eq_zero_of_tempered`, `splitGGPLRatio_re_pos_of_tempered`,
  `inertRankinSelbergHalfInv_ne_zero`, `inertAdjointOneInv_ne_zero`,
  `inertGGPLRatio_ne_zero_of_tempered`, `inertGGPLRatio_im_eq_zero_of_tempered`,
  `inertGGPLRatio_re_pos_of_tempered`, `splitGGPLRatio_trivial_one_two`,
  `splitGGPLRatio_q4_m1_trivial`, `splitGGPLRatio_q4_m2_trivial`, `splitGGPLRatio_q2_m1_trivial`,
  `splitGGPLRatio_q3_m1_trivial`, `inertGGPLRatio_q2_m2_trivial`, `inertGGPLRatio_q3_m2_trivial`,
  `inertGGPLRatio_q5_m2_trivial`, `untemperedPoleSatake`, `untemperedPoleSatake_zero`,
  `not_isTempered_untemperedPoleSatake`, `splitRankinSelbergHalfInv_pole`.
-/

@[expose] public section

namespace ClassicalGroups.UnramifiedBesselRatio.SatakeEulerFactor

/-! ### 1. Unramified Satake parameters, contragredients, Weyl action, and conjugate-self-duality -/

/-- Unramified Satake parameter tuple of rank $m$ in $(\mathbb{C}^\times)^m$. -/
abbrev SatakeParams (m : ℕ) : Type := Fin m → ℂˣ

/-- The trivial Satake parameter tuple $(1, \dots, 1) \in (\mathbb{C}^\times)^m$. -/
def trivialSatake (m : ℕ) : SatakeParams m := fun _ ↦ 1

/-- Every coordinate of `trivialSatake m` equals `1`. -/
@[simp]
theorem trivialSatake_apply {m : ℕ} (i : Fin m) : trivialSatake m i = 1 := rfl

/-- A Satake tuple $\alpha$ is **tempered** if $\|\alpha_i\| = 1$ for every coordinate $i$. -/
def IsTemperedSatake {m : ℕ} (α : SatakeParams m) : Prop := ∀ i : Fin m, ‖(α i : ℂ)‖ = 1

/-- Definitional unfolding of `IsTemperedSatake`. -/
theorem isTemperedSatake_iff {m : ℕ} {α : SatakeParams m} :
    IsTemperedSatake α ↔ ∀ i : Fin m, ‖(α i : ℂ)‖ = 1 := Iff.rfl

/-- `trivialSatake m` is tempered for every rank $m$. -/
theorem isTemperedSatake_trivialSatake (m : ℕ) : IsTemperedSatake (trivialSatake m) :=
  fun _ ↦ by simp [trivialSatake]

/-- The inverse of each coordinate of a tempered Satake tuple has complex norm $1$. -/
theorem IsTemperedSatake.norm_coe_inv_eq_one {m : ℕ} {α : SatakeParams m}
    (hα : IsTemperedSatake α) (i : Fin m) : ‖(((α i)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
  rw [Units.val_inv_eq_inv_val, norm_inv, hα i, inv_one]

/-- On the unit circle $\|u\| = 1$, multiplicative inversion coincides with `star`. -/
theorem inv_eq_star_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : u⁻¹ = star u := by
  have hsq : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
  have hmul : u * star u = 1 := by rw [Complex.star_def, Complex.mul_conj, hsq, Complex.ofReal_one]
  exact inv_eq_of_mul_eq_one_right hmul

/-- For $u \in \mathbb{C}^\times$ of unit norm, $(u^{-1} : \mathbb{C}) = \mathrm{star}(u)$. -/
theorem coe_inv_eq_star_of_norm_eq_one {u : ℂˣ} (hu : ‖(u : ℂ)‖ = 1) :
    ((u⁻¹ : ℂˣ) : ℂ) = star (u : ℂ) :=
  (Units.val_inv_eq_inv_val u).trans (inv_eq_star_of_norm_eq_one hu)

/-- For a tempered Satake tuple $\alpha$, inverting $\alpha_i$ coerces to `star (α i : ℂ)`. -/
theorem IsTemperedSatake.coe_inv_eq_star {m : ℕ} {α : SatakeParams m}
    (hα : IsTemperedSatake α) (i : Fin m) : (((α i)⁻¹ : ℂˣ) : ℂ) = star (α i : ℂ) :=
  coe_inv_eq_star_of_norm_eq_one (hα i)

/-- Contragredient Satake parameter tuple $\alpha^\vee_i = \alpha_i^{-1}$ of $\tilde{\pi}$. -/
def dualSatake {m : ℕ} (α : SatakeParams m) : SatakeParams m := fun i ↦ (α i)⁻¹

/-- Coordinate formula for `dualSatake`. -/
@[simp]
theorem dualSatake_apply {m : ℕ} (α : SatakeParams m) (i : Fin m) : dualSatake α i = (α i)⁻¹ := rfl

/-- `dualSatake` is an involution on `SatakeParams m`. -/
@[simp]
theorem dualSatake_dualSatake {m : ℕ} (α : SatakeParams m) : dualSatake (dualSatake α) = α :=
  funext fun _ ↦ inv_inv _

/-- `trivialSatake m` is fixed by `dualSatake`. -/
@[simp]
theorem dualSatake_trivialSatake (m : ℕ) : dualSatake (trivialSatake m) = trivialSatake m :=
  funext fun _ ↦ inv_one

/-- `dualSatake α` is tempered if and only if `α` is tempered. -/
@[simp]
theorem isTemperedSatake_dualSatake_iff {m : ℕ} {α : SatakeParams m} :
    IsTemperedSatake (dualSatake α) ↔ IsTemperedSatake α :=
  ⟨fun h i ↦ by simpa [dualSatake] using h.norm_coe_inv_eq_one i,
    fun h i ↦ h.norm_coe_inv_eq_one i⟩

/-- Weyl permutation action of $w \in \mathrm{Sym}_m$ on `SatakeParams m`. -/
def permuteSatake {m : ℕ} (w : Equiv.Perm (Fin m)) (α : SatakeParams m) : SatakeParams m :=
  fun i ↦ α (w i)

/-- Coordinate formula for `permuteSatake`. -/
@[simp]
theorem permuteSatake_apply {m : ℕ} (w : Equiv.Perm (Fin m)) (α : SatakeParams m) (i : Fin m) :
    permuteSatake w α i = α (w i) := rfl

/-- `permuteSatake` commutes with `dualSatake`. -/
theorem permuteSatake_dualSatake {m : ℕ} (w : Equiv.Perm (Fin m)) (α : SatakeParams m) :
    permuteSatake w (dualSatake α) = dualSatake (permuteSatake w α) := rfl

/-- Temperedness of Satake parameters is invariant under the Weyl group $\mathrm{Sym}_m$. -/
@[simp]
theorem isTemperedSatake_permuteSatake_iff {m : ℕ} (w : Equiv.Perm (Fin m))
    {α : SatakeParams m} : IsTemperedSatake (permuteSatake w α) ↔ IsTemperedSatake α :=
  ⟨fun h i ↦ by simpa [permuteSatake] using h (w.symm i), fun h i ↦ h (w i)⟩

/-- A Satake tuple $A \in (\mathbb{C}^\times)^m$ is **reversal-self-dual** ($A_{m-1-i} = A_i^{-1}$),
encoding Galois-conjugate-self-dual unramified base change from $U_m(E/F)$ to $\mathrm{GL}_m(E)$. -/
def IsRevSelfDualSatake {m : ℕ} (A : SatakeParams m) : Prop := ∀ i : Fin m, A i.rev = (A i)⁻¹

/-- Definitional unfolding of `IsRevSelfDualSatake`. -/
theorem isRevSelfDualSatake_iff {m : ℕ} {A : SatakeParams m} :
    IsRevSelfDualSatake A ↔ ∀ i : Fin m, A i.rev = (A i)⁻¹ := Iff.rfl

/-- `trivialSatake m` is reversal-self-dual for every rank $m$. -/
theorem isRevSelfDualSatake_trivialSatake (m : ℕ) : IsRevSelfDualSatake (trivialSatake m) :=
  fun _ ↦ inv_one.symm

/-- If $A$ is reversal-self-dual, `dualSatake A` lies in the Weyl orbit of $A$ via `Fin.revPerm`. -/
theorem IsRevSelfDualSatake.permuteSatake_revPerm {m : ℕ} {A : SatakeParams m}
    (hA : IsRevSelfDualSatake A) : permuteSatake Fin.revPerm A = dualSatake A := funext hA

/-- If $A$ is tempered and reversal-self-dual, then $(A_{m-1-i} : \mathbb{C}) = \overline{A_i}$. -/
theorem IsRevSelfDualSatake.coe_rev_eq_star {m : ℕ} {A : SatakeParams m}
    (hA : IsRevSelfDualSatake A) (ht : IsTemperedSatake A) (i : Fin m) :
    (A i.rev : ℂ) = star (A i : ℂ) := by rw [hA i, ht.coe_inv_eq_star i]

/-- At any reversal-fixed index `i.rev = i`, a reversal-self-dual coordinate lies in $\{1, -1\}$. -/
theorem IsRevSelfDualSatake.coe_eq_one_or_neg_one {m : ℕ} {A : SatakeParams m}
    (hA : IsRevSelfDualSatake A) {i : Fin m} (hi : i.rev = i) :
    (A i : ℂ) = 1 ∨ (A i : ℂ) = -1 := by
  have hunit : A i = (A i)⁻¹ := (congrArg A hi.symm).trans (hA i)
  have hmul : A i * A i = 1 := by
    nth_rw 2 [hunit]
    exact mul_inv_cancel (A i)
  exact sq_eq_one_iff.mp ((sq (A i : ℂ)).trans (congrArg Units.val hmul))

/-- Unramified base-change Satake tuple $(1)$ of the compact rank-$1$ unitary group $U_1(E/F)$. -/
def inertU1BCSatake : SatakeParams 1 := ![1]

/-- Evaluation of `inertU1BCSatake` at $0$. -/
@[simp]
theorem inertU1BCSatake_zero : inertU1BCSatake 0 = 1 := rfl

/-- Unramified base-change Satake tuple $(b, b^{-1})$ on $\mathrm{GL}_2(E)$ for $U_2(E/F)$. -/
def inertU2BCSatake (b : ℂˣ) : SatakeParams 2 := ![b, b⁻¹]

/-- First coordinate of `inertU2BCSatake b`. -/
@[simp]
theorem inertU2BCSatake_zero (b : ℂˣ) : inertU2BCSatake b 0 = b := rfl

/-- Second coordinate of `inertU2BCSatake b`. -/
@[simp]
theorem inertU2BCSatake_one (b : ℂˣ) : inertU2BCSatake b 1 = b⁻¹ := rfl

/-- Unramified base-change Satake tuple $(\gamma_0, \dots, \gamma_{r-1}, \gamma_{r-1}^{-1}, \dots,
\gamma_0^{-1})$ on $\mathrm{GL}_{2r}(E)$ attached to split-torus parameters $\gamma$ of $U_{2r}$. -/
def inertEvenBCSatake {r : ℕ} (γ : SatakeParams r) : SatakeParams (2 * r) :=
  fun i ↦ if h : (i : ℕ) < r then γ ⟨i, h⟩ else (γ ⟨i.rev, by
    rw [Fin.val_rev]
    omega⟩)⁻¹

/-- On $(i : \mathbb{N}) < r$, `inertEvenBCSatake γ i` equals `γ ⟨i, h⟩`. -/
@[simp]
theorem inertEvenBCSatake_apply_of_lt {r : ℕ} (γ : SatakeParams r) (i : Fin (2 * r))
    (h : (i : ℕ) < r) : inertEvenBCSatake γ i = γ ⟨i, h⟩ := by simp [inertEvenBCSatake, h]

/-- On $\neg ((i : \mathbb{N}) < r)$, `inertEvenBCSatake γ i` equals `(γ ⟨i.rev, _⟩)⁻¹`. -/
theorem inertEvenBCSatake_apply_of_not_lt {r : ℕ} (γ : SatakeParams r) (i : Fin (2 * r))
    (h : ¬ (i : ℕ) < r) :
    inertEvenBCSatake γ i = (γ ⟨i.rev, by
      rw [Fin.val_rev]
      omega⟩)⁻¹ := by simp [inertEvenBCSatake, h]

/-- Unramified base-change Satake tuple $(\gamma_0, \dots, \gamma_{r-1}, 1, \gamma_{r-1}^{-1},
\dots, \gamma_0^{-1})$ on $\mathrm{GL}_{2r+1}(E)$ for split-torus parameters $\gamma$ of
$U_{2r+1}(E/F)$. -/
def inertOddBCSatake {r : ℕ} (γ : SatakeParams r) : SatakeParams (2 * r + 1) :=
  fun i ↦ if h : (i : ℕ) < r then γ ⟨i, h⟩ else if h' : (i.rev : ℕ) < r then (γ ⟨i.rev, h'⟩)⁻¹
    else 1

/-- On $(i : \mathbb{N}) < r$, `inertOddBCSatake γ i` equals `γ ⟨i, h⟩`. -/
@[simp]
theorem inertOddBCSatake_apply_of_lt {r : ℕ} (γ : SatakeParams r) (i : Fin (2 * r + 1))
    (h : (i : ℕ) < r) : inertOddBCSatake γ i = γ ⟨i, h⟩ := by simp [inertOddBCSatake, h]

/-- At the middle index $r \in \mathrm{Fin}(2r+1)$, `inertOddBCSatake γ` evaluates to $1$. -/
@[simp]
theorem inertOddBCSatake_apply_mid {r : ℕ} (γ : SatakeParams r) :
    inertOddBCSatake γ ⟨r, by omega⟩ = 1 := by
  have h1 : ¬ ((⟨r, by omega⟩ : Fin (2 * r + 1)) : ℕ) < r := lt_irrefl r
  have h2 : ¬ ((⟨r, by omega⟩ : Fin (2 * r + 1)).rev : ℕ) < r := by
    simp only [Fin.val_rev]
    omega
  simp only [inertOddBCSatake, h1, h2, ↓reduceDIte]

/-- `inertU1BCSatake` is reversal-self-dual. -/
theorem isRevSelfDualSatake_inertU1BCSatake : IsRevSelfDualSatake inertU1BCSatake := fun i ↦ by
  fin_cases i
  simp [inertU1BCSatake]

/-- `inertU2BCSatake b` is reversal-self-dual for every $b \in \mathbb{C}^\times$. -/
theorem isRevSelfDualSatake_inertU2BCSatake (b : ℂˣ) :
    IsRevSelfDualSatake (inertU2BCSatake b) := fun i ↦ by
  fin_cases i
  · rfl
  · simp [inertU2BCSatake]

/-- `inertEvenBCSatake γ` is reversal-self-dual for every $\gamma \in (\mathbb{C}^\times)^r$. -/
theorem isRevSelfDualSatake_inertEvenBCSatake {r : ℕ} (γ : SatakeParams r) :
    IsRevSelfDualSatake (inertEvenBCSatake γ) := fun i ↦ by
  by_cases h : (i : ℕ) < r
  · have hrev : ¬ (i.rev : ℕ) < r := by
      rw [Fin.val_rev]
      omega
    rw [inertEvenBCSatake_apply_of_lt γ i h, inertEvenBCSatake_apply_of_not_lt γ i.rev hrev]
    simp only [Fin.rev_rev]
  · have hrev : (i.rev : ℕ) < r := by
      rw [Fin.val_rev]
      omega
    rw [inertEvenBCSatake_apply_of_not_lt γ i h, inertEvenBCSatake_apply_of_lt γ i.rev hrev,
      inv_inv]

/-- `inertOddBCSatake γ` is reversal-self-dual for every $\gamma \in (\mathbb{C}^\times)^r$. -/
theorem isRevSelfDualSatake_inertOddBCSatake {r : ℕ} (γ : SatakeParams r) :
    IsRevSelfDualSatake (inertOddBCSatake γ) := fun i ↦ by
  by_cases h : (i : ℕ) < r
  · have hrev_not : ¬ (i.rev : ℕ) < r := by
      rw [Fin.val_rev]
      omega
    simp only [inertOddBCSatake, h, hrev_not, ↓reduceDIte, Fin.rev_rev]
  · by_cases h' : (i.rev : ℕ) < r
    · simp only [inertOddBCSatake, h, h', ↓reduceDIte, inv_inv]
    · simp only [inertOddBCSatake, h, h', ↓reduceDIte, Fin.rev_rev, inv_one]

/-- `inertU1BCSatake` is tempered. -/
theorem isTemperedSatake_inertU1BCSatake : IsTemperedSatake inertU1BCSatake := fun i ↦ by
  fin_cases i
  simp [inertU1BCSatake]

/-- `inertU2BCSatake b` is tempered if and only if $\|(b : \mathbb{C})\| = 1$. -/
@[simp]
theorem isTemperedSatake_inertU2BCSatake_iff {b : ℂˣ} :
    IsTemperedSatake (inertU2BCSatake b) ↔ ‖(b : ℂ)‖ = 1 := by
  refine ⟨fun h ↦ h 0, fun hb i ↦ ?_⟩
  fin_cases i
  · exact hb
  · simp [inertU2BCSatake, hb]

/-- `inertEvenBCSatake γ` is tempered if and only if $\gamma$ is tempered. -/
@[simp]
theorem isTemperedSatake_inertEvenBCSatake_iff {r : ℕ} {γ : SatakeParams r} :
    IsTemperedSatake (inertEvenBCSatake γ) ↔ IsTemperedSatake γ := by
  refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
  · exact inertEvenBCSatake_apply_of_lt γ ⟨j.1, by omega⟩ j.isLt ▸ h ⟨j.1, by omega⟩
  · by_cases hi : (i : ℕ) < r
    · exact inertEvenBCSatake_apply_of_lt γ i hi ▸ h ⟨i, hi⟩
    · exact inertEvenBCSatake_apply_of_not_lt γ i hi ▸ h.norm_coe_inv_eq_one _

/-- `inertOddBCSatake γ` is tempered if and only if $\gamma$ is tempered. -/
@[simp]
theorem isTemperedSatake_inertOddBCSatake_iff {r : ℕ} {γ : SatakeParams r} :
    IsTemperedSatake (inertOddBCSatake γ) ↔ IsTemperedSatake γ := by
  refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
  · exact inertOddBCSatake_apply_of_lt γ ⟨j.1, by omega⟩ j.isLt ▸ h ⟨j.1, by omega⟩
  · by_cases hi : (i : ℕ) < r
    · exact inertOddBCSatake_apply_of_lt γ i hi ▸ h ⟨i, hi⟩
    · by_cases hi' : (i.rev : ℕ) < r
      · simp only [inertOddBCSatake, hi, hi', ↓reduceDIte]
        exact h.norm_coe_inv_eq_one ⟨i.rev, hi'⟩
      · simp only [inertOddBCSatake, hi, hi', ↓reduceDIte, Units.val_one, norm_one]

/-! ### 2. Local unitary group factor $\Delta_{U_N}(q, \eta)$ and non-vanishing -/

/-- Inverse local Euler factor $\Delta_{U_N}(q, \eta)^{-1} = \prod_{k = 1}^{N} (1 - \eta^k q^{-k})$
of the Gross motive of $U_N$ ($\eta = 1$ split, $\eta = -1$ inert unramified). -/
noncomputable def unitaryGroupDeltaInv (q η : ℂ) (N : ℕ) : ℂ :=
  ∏ k ∈ Finset.Icc 1 N, (1 - η ^ k * q ^ (-(k : ℤ)))

/-- Local group $L$-factor $\Delta_{U_N}(q, \eta) = \prod_{k = 1}^{N} (1 - \eta^k q^{-k})^{-1}$. -/
noncomputable def unitaryGroupDelta (q η : ℂ) (N : ℕ) : ℂ := (unitaryGroupDeltaInv q η N)⁻¹

/-- At rank $N = 0$, `unitaryGroupDeltaInv q η 0 = 1`. -/
@[simp]
theorem unitaryGroupDeltaInv_zero (q η : ℂ) : unitaryGroupDeltaInv q η 0 = 1 := by
  simp [unitaryGroupDeltaInv]

/-- At rank $N = 0$, `unitaryGroupDelta q η 0 = 1`. -/
@[simp]
theorem unitaryGroupDelta_zero (q η : ℂ) : unitaryGroupDelta q η 0 = 1 := by
  simp [unitaryGroupDelta]

/-- Multiplicative step recurrence for `unitaryGroupDeltaInv` from $N$ to $N + 1$. -/
theorem unitaryGroupDeltaInv_succ (q η : ℂ) (N : ℕ) :
    unitaryGroupDeltaInv q η (N + 1) =
      unitaryGroupDeltaInv q η N * (1 - η ^ (N + 1) * q ^ (-((N + 1 : ℕ) : ℤ))) := by
  unfold unitaryGroupDeltaInv
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.prod_insert (by simp), mul_comm]

/-- Explicit formula for `unitaryGroupDeltaInv` at $N = 1$. -/
theorem unitaryGroupDeltaInv_one (q η : ℂ) : unitaryGroupDeltaInv q η 1 = 1 - η * q⁻¹ := by
  rw [unitaryGroupDeltaInv_succ, unitaryGroupDeltaInv_zero, one_mul, pow_one]
  simp

/-- Explicit formula for `unitaryGroupDeltaInv` at $N = 2$. -/
theorem unitaryGroupDeltaInv_two (q η : ℂ) :
    unitaryGroupDeltaInv q η 2 = (1 - η * q⁻¹) * (1 - η ^ 2 * (q ^ 2)⁻¹) := by
  rw [unitaryGroupDeltaInv_succ, unitaryGroupDeltaInv_one]
  norm_cast

/-- Explicit formula for `unitaryGroupDeltaInv` at $N = 3$. -/
theorem unitaryGroupDeltaInv_three (q η : ℂ) :
    unitaryGroupDeltaInv q η 3 =
      (1 - η * q⁻¹) * (1 - η ^ 2 * (q ^ 2)⁻¹) * (1 - η ^ 3 * (q ^ 3)⁻¹) := by
  rw [unitaryGroupDeltaInv_succ, unitaryGroupDeltaInv_two]
  norm_cast

/-- Rewriting `unitaryGroupDeltaInv` as a product over `Finset.range N` in powers of $q^{-1}$. -/
theorem unitaryGroupDeltaInv_eq_prod_range (q η : ℂ) (N : ℕ) :
    unitaryGroupDeltaInv q η N = ∏ j ∈ Finset.range N, (1 - η ^ (j + 1) * (q⁻¹) ^ (j + 1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [unitaryGroupDeltaInv_succ, Finset.prod_range_succ, ih, zpow_neg, zpow_natCast, inv_pow]

private lemma one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  simp [(sub_eq_zero.mp h).symm] at hz

/-- For real residue cardinality $q > 1$ and $\|\eta\| = 1$, $\Delta_{U_N}(q, \eta)^{-1} \ne 0$. -/
theorem unitaryGroupDeltaInv_ne_zero_of_one_lt {q : ℝ} (hq : 1 < q) {η : ℂ} (hη : ‖η‖ = 1)
    (N : ℕ) : unitaryGroupDeltaInv (q : ℂ) η N ≠ 0 := by
  rw [unitaryGroupDeltaInv_eq_prod_range]
  refine Finset.prod_ne_zero_iff.mpr (fun j _ ↦ one_sub_ne_zero_of_norm_lt_one ?_)
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  rw [norm_mul, norm_pow, hη, one_pow, one_mul, norm_pow, norm_inv,
    Complex.norm_of_nonneg (le_of_lt hq_pos)]
  exact pow_lt_one₀ (inv_nonneg.mpr (le_of_lt hq_pos)) (inv_lt_one_of_one_lt₀ hq)
    (Nat.succ_ne_zero j)

/-- For real residue cardinality $q > 1$ and $\|\eta\| = 1$, $\Delta_{U_N}(q, \eta) \ne 0$. -/
theorem unitaryGroupDelta_ne_zero_of_one_lt {q : ℝ} (hq : 1 < q) {η : ℂ} (hη : ‖η‖ = 1)
    (N : ℕ) : unitaryGroupDelta (q : ℂ) η N ≠ 0 :=
  inv_ne_zero (unitaryGroupDeltaInv_ne_zero_of_one_lt hq hη N)

/-! ### 3. Split unitary local Euler factors ($\eta = +1$) and split GGP $L$-ratio -/

/-- Inverse base-change Rankin–Selberg numerator at $s = 1/2$ (`qHalfInv` $= q^{-1/2}$) in the
split case, equal to $L(1/2, \pi \times \sigma)^{-1} L(1/2, \tilde{\pi} \times
\tilde{\sigma})^{-1}$. -/
noncomputable def splitRankinSelbergHalfInv (qHalfInv : ℂ) {m n : ℕ}
    (α : SatakeParams m) (β : SatakeParams n) : ℂ :=
  ∏ i : Fin m, ∏ j : Fin n,
    (1 - (α i : ℂ) * (β j : ℂ) * qHalfInv) *
      (1 - (((α i)⁻¹ : ℂˣ) : ℂ) * (((β j)⁻¹ : ℂˣ) : ℂ) * qHalfInv)

/-- Split local Rankin–Selberg numerator at $s = 1/2$. -/
noncomputable def splitRankinSelbergHalf (qHalfInv : ℂ) {m n : ℕ}
    (α : SatakeParams m) (β : SatakeParams n) : ℂ := (splitRankinSelbergHalfInv qHalfInv α β)⁻¹

/-- Inverse local adjoint $L$-factor $\prod_{i, j} (1 - \alpha_i \alpha_j^{-1} q^{-1})$. -/
noncomputable def splitAdjointOneInv (qInv : ℂ) {m : ℕ} (α : SatakeParams m) : ℂ :=
  ∏ i : Fin m, ∏ j : Fin m, (1 - (α i : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * qInv)

/-- Local adjoint $L$-factor $L(1, \pi, \mathrm{Ad})$ on $\mathrm{GL}_m(F)$ at $s = 1$. -/
noncomputable def splitAdjointOne (qInv : ℂ) {m : ℕ} (α : SatakeParams m) : ℂ :=
  (splitAdjointOneInv qInv α)⁻¹

/-- **Split local Gan–Gross–Prasad $L$-value ratio** on $\mathrm{GL}_m \times \mathrm{GL}_{m+1}$. -/
noncomputable def splitGGPLRatio (qHalfInv : ℂ) {m : ℕ}
    (α : SatakeParams m) (β : SatakeParams (m + 1)) : ℂ :=
  unitaryGroupDelta (qHalfInv⁻¹ ^ 2) 1 (m + 1) * splitRankinSelbergHalf qHalfInv α β /
    (splitAdjointOne (qHalfInv ^ 2) α * splitAdjointOne (qHalfInv ^ 2) β)

/-- Rewrite of `splitGGPLRatio` directly as a quotient of polynomial inverse Euler factors. -/
theorem splitGGPLRatio_eq_div_inv (qHalfInv : ℂ) {m : ℕ}
    (α : SatakeParams m) (β : SatakeParams (m + 1)) :
    splitGGPLRatio qHalfInv α β =
      (splitAdjointOneInv (qHalfInv ^ 2) α * splitAdjointOneInv (qHalfInv ^ 2) β) /
        (unitaryGroupDeltaInv (qHalfInv⁻¹ ^ 2) 1 (m + 1) *
          splitRankinSelbergHalfInv qHalfInv α β) := by
  unfold splitGGPLRatio unitaryGroupDelta splitRankinSelbergHalf splitAdjointOne
  rw [← mul_inv, ← mul_inv, div_inv_eq_mul, inv_mul_eq_div]

/-- Contragredient invariance of `splitRankinSelbergHalfInv`. -/
@[simp]
theorem splitRankinSelbergHalfInv_dualSatake (qHalfInv : ℂ) {m n : ℕ}
    (α : SatakeParams m) (β : SatakeParams n) :
    splitRankinSelbergHalfInv qHalfInv (dualSatake α) (dualSatake β) =
      splitRankinSelbergHalfInv qHalfInv α β := by
  unfold splitRankinSelbergHalfInv dualSatake
  refine Finset.prod_congr rfl (fun i _ ↦ Finset.prod_congr rfl (fun j _ ↦ ?_))
  simp only [inv_inv]
  ring

/-- Contragredient invariance of `splitAdjointOneInv`. -/
@[simp]
theorem splitAdjointOneInv_dualSatake (qInv : ℂ) {m : ℕ} (α : SatakeParams m) :
    splitAdjointOneInv qInv (dualSatake α) = splitAdjointOneInv qInv α := by
  unfold splitAdjointOneInv
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl (fun j _ ↦ Finset.prod_congr rfl (fun i _ ↦ by
    simp [dualSatake, mul_comm]))

/-- Contragredient invariance of `splitGGPLRatio`. -/
@[simp]
theorem splitGGPLRatio_dualSatake (qHalfInv : ℂ) {m : ℕ}
    (α : SatakeParams m) (β : SatakeParams (m + 1)) :
    splitGGPLRatio qHalfInv (dualSatake α) (dualSatake β) = splitGGPLRatio qHalfInv α β := by
  simp [splitGGPLRatio, splitRankinSelbergHalf, splitAdjointOne]

/-- Factor-swap symmetry of `splitRankinSelbergHalfInv` in $(\alpha, \beta)$. -/
theorem splitRankinSelbergHalfInv_comm (qHalfInv : ℂ) {m n : ℕ}
    (α : SatakeParams m) (β : SatakeParams n) :
    splitRankinSelbergHalfInv qHalfInv α β = splitRankinSelbergHalfInv qHalfInv β α := by
  unfold splitRankinSelbergHalfInv
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl (fun _ _ ↦ Finset.prod_congr rfl (fun _ _ ↦ by ring))

/-- Weyl invariance of `splitRankinSelbergHalfInv` under $\mathrm{Sym}_m \times \mathrm{Sym}_n$. -/
@[simp]
theorem splitRankinSelbergHalfInv_permuteSatake (qHalfInv : ℂ) {m n : ℕ}
    (w₁ : Equiv.Perm (Fin m)) (w₂ : Equiv.Perm (Fin n)) (α : SatakeParams m) (β : SatakeParams n) :
    splitRankinSelbergHalfInv qHalfInv (permuteSatake w₁ α) (permuteSatake w₂ β) =
      splitRankinSelbergHalfInv qHalfInv α β := by
  unfold splitRankinSelbergHalfInv permuteSatake
  refine Equiv.prod_comp w₁ (fun i ↦ ∏ j : Fin n,
    (1 - (α i : ℂ) * (β (w₂ j) : ℂ) * qHalfInv) *
      (1 - (((α i)⁻¹ : ℂˣ) : ℂ) * (((β (w₂ j))⁻¹ : ℂˣ) : ℂ) * qHalfInv)) |>.trans ?_
  exact Finset.prod_congr rfl (fun i _ ↦ Equiv.prod_comp w₂ (fun j ↦
    (1 - (α i : ℂ) * (β j : ℂ) * qHalfInv) *
      (1 - (((α i)⁻¹ : ℂˣ) : ℂ) * (((β j)⁻¹ : ℂˣ) : ℂ) * qHalfInv)))

/-- Weyl group invariance of `splitRankinSelbergHalf`. -/
@[simp]
theorem splitRankinSelbergHalf_permuteSatake (qHalfInv : ℂ) {m n : ℕ}
    (w₁ : Equiv.Perm (Fin m)) (w₂ : Equiv.Perm (Fin n)) (α : SatakeParams m) (β : SatakeParams n) :
    splitRankinSelbergHalf qHalfInv (permuteSatake w₁ α) (permuteSatake w₂ β) =
      splitRankinSelbergHalf qHalfInv α β := by simp [splitRankinSelbergHalf]

/-- Weyl group invariance of `splitAdjointOneInv` under $\mathrm{Sym}_m$. -/
@[simp]
theorem splitAdjointOneInv_permuteSatake (qInv : ℂ) {m : ℕ}
    (w : Equiv.Perm (Fin m)) (α : SatakeParams m) :
    splitAdjointOneInv qInv (permuteSatake w α) = splitAdjointOneInv qInv α := by
  unfold splitAdjointOneInv permuteSatake
  refine Equiv.prod_comp w (fun i ↦ ∏ j : Fin m,
    (1 - (α i : ℂ) * (((α (w j))⁻¹ : ℂˣ) : ℂ) * qInv)) |>.trans ?_
  exact Finset.prod_congr rfl (fun i _ ↦
    Equiv.prod_comp w (fun j ↦ (1 - (α i : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * qInv)))

/-- Weyl group invariance of `splitAdjointOne` under $\mathrm{Sym}_m$. -/
@[simp]
theorem splitAdjointOne_permuteSatake (qInv : ℂ) {m : ℕ}
    (w : Equiv.Perm (Fin m)) (α : SatakeParams m) :
    splitAdjointOne qInv (permuteSatake w α) = splitAdjointOne qInv α := by simp [splitAdjointOne]

/-- **Weyl symmetry of `splitGGPLRatio`** under $\mathrm{Sym}_m \times \mathrm{Sym}_{m+1}$. -/
@[simp]
theorem splitGGPLRatio_permuteSatake (qHalfInv : ℂ) {m : ℕ} (w₁ : Equiv.Perm (Fin m))
    (w₂ : Equiv.Perm (Fin (m + 1))) (α : SatakeParams m) (β : SatakeParams (m + 1)) :
    splitGGPLRatio qHalfInv (permuteSatake w₁ α) (permuteSatake w₂ β) =
      splitGGPLRatio qHalfInv α β := by simp [splitGGPLRatio]

/-! ### 4. Inert unramified unitary Euler factors ($\eta = -1$) and $U_1 \times U_2$ cancellation -/

/-- Inverse base-change Rankin–Selberg Euler factor over unramified quadratic $E/F$ at $s = 1/2$. -/
noncomputable def inertRankinSelbergHalfInv (qInv : ℂ) {m n : ℕ}
    (A : SatakeParams m) (B : SatakeParams n) : ℂ :=
  ∏ i : Fin m, ∏ j : Fin n, (1 - (A i : ℂ) * (B j : ℂ) * qInv)

/-- Base-change Rankin–Selberg Euler factor at $s = 1/2$ over unramified quadratic $E/F$. -/
noncomputable def inertRankinSelbergHalf (qInv : ℂ) {m n : ℕ}
    (A : SatakeParams m) (B : SatakeParams n) : ℂ := (inertRankinSelbergHalfInv qInv A B)⁻¹

/-- Untwisted Asai inverse Euler factor $L(1, \Pi, \mathrm{Asai}^+)^{-1}$ at $z = q_F^{-1}$. -/
noncomputable def asaiPlusInv (qInv : ℂ) {m : ℕ} (A : SatakeParams m) : ℂ :=
  (∏ i : Fin m, (1 - (A i : ℂ) * qInv)) *
    ∏ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2),
      (1 - (A p.1 : ℂ) * (A p.2 : ℂ) * qInv ^ 2)

/-- Twisted Asai inverse Euler factor $L(1, \Pi, \mathrm{Asai}^-)^{-1}$ at $z = q_F^{-1}$. -/
noncomputable def asaiMinusInv (qInv : ℂ) {m : ℕ} (A : SatakeParams m) : ℂ :=
  (∏ i : Fin m, (1 + (A i : ℂ) * qInv)) *
    ∏ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2),
      (1 - (A p.1 : ℂ) * (A p.2 : ℂ) * qInv ^ 2)

/-- Inverse local adjoint Euler factor $L(1, \pi, \mathrm{Ad}_{U_m})^{-1}$ for inert $U_m(E/F)$. -/
noncomputable def inertAdjointOneInv (qInv : ℂ) {m : ℕ} (A : SatakeParams m) : ℂ :=
  (∏ i : Fin m, (1 - (-1 : ℂ) ^ m * (A i : ℂ) * qInv)) *
    ∏ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2),
      (1 - (A p.1 : ℂ) * (A p.2 : ℂ) * qInv ^ 2)

/-- Local adjoint Euler factor $L(1, \pi, \mathrm{Ad}_{U_m})$ for inert $U_m(E/F)$ at $s = 1$. -/
noncomputable def inertAdjointOne (qInv : ℂ) {m : ℕ} (A : SatakeParams m) : ℂ :=
  (inertAdjointOneInv qInv A)⁻¹

/-- **Inert unramified local Gan–Gross–Prasad $L$-value ratio** on $U_m \times U_{m+1}$. -/
noncomputable def inertGGPLRatio (qInv : ℂ) {m : ℕ}
    (A : SatakeParams m) (B : SatakeParams (m + 1)) : ℂ :=
  unitaryGroupDelta qInv⁻¹ (-1) (m + 1) * inertRankinSelbergHalf qInv A B /
    (inertAdjointOne qInv A * inertAdjointOne qInv B)

/-- Rewrite of `inertGGPLRatio` directly as a quotient of polynomial inverse Euler factors. -/
theorem inertGGPLRatio_eq_div_inv (qInv : ℂ) {m : ℕ}
    (A : SatakeParams m) (B : SatakeParams (m + 1)) :
    inertGGPLRatio qInv A B =
      (inertAdjointOneInv qInv A * inertAdjointOneInv qInv B) /
        (unitaryGroupDeltaInv qInv⁻¹ (-1) (m + 1) * inertRankinSelbergHalfInv qInv A B) := by
  unfold inertGGPLRatio unitaryGroupDelta inertRankinSelbergHalf inertAdjointOne
  rw [← mul_inv, ← mul_inv, div_inv_eq_mul, inv_mul_eq_div]

/-- For even rank $2r$, `inertAdjointOneInv` coincides with `asaiPlusInv`. -/
theorem inertAdjointOneInv_even (qInv : ℂ) {r : ℕ} (A : SatakeParams (2 * r)) :
    inertAdjointOneInv qInv A = asaiPlusInv qInv A := by
  unfold inertAdjointOneInv asaiPlusInv
  congr 1
  refine Finset.prod_congr rfl (fun _ _ ↦ ?_)
  rw [pow_mul, neg_one_sq, one_pow, one_mul]

/-- For odd rank $2r + 1$, `inertAdjointOneInv` coincides with `asaiMinusInv`. -/
theorem inertAdjointOneInv_odd (qInv : ℂ) {r : ℕ} (A : SatakeParams (2 * r + 1)) :
    inertAdjointOneInv qInv A = asaiMinusInv qInv A := by
  unfold inertAdjointOneInv asaiMinusInv
  congr 1
  refine Finset.prod_congr rfl (fun _ _ ↦ ?_)
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  ring

/-- Product identity $L(1, \Pi, \mathrm{Asai}^+)^{-1} L(1, \Pi, \mathrm{Asai}^-)^{-1} =
\prod_{i, j} (1 - A_i A_j q^{-2})$ for arbitrary Satake tuples $A \in (\mathbb{C}^\times)^m$. -/
theorem asaiPlusInv_mul_asaiMinusInv (qInv : ℂ) {m : ℕ} (A : SatakeParams m) :
    asaiPlusInv qInv A * asaiMinusInv qInv A =
      ∏ i : Fin m, ∏ j : Fin m, (1 - (A i : ℂ) * (A j : ℂ) * qInv ^ 2) := by
  unfold asaiPlusInv asaiMinusInv
  let sEq := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 = p.2)
  let sLt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2)
  let sGt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.2 < p.1)
  let g : Fin m × Fin m → ℂ := fun p ↦ 1 - (A p.1 : ℂ) * (A p.2 : ℂ) * qInv ^ 2
  have hdiag : (∏ i : Fin m, (1 - (A i : ℂ) * qInv)) * (∏ i : Fin m, (1 + (A i : ℂ) * qInv)) =
      ∏ p ∈ sEq, g p := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_bij (fun i _ ↦ (i, i)) (fun i _ ↦ by simp [sEq])
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) (fun p hp ↦ ?_) (fun i _ ↦ ?_)
    · simp only [sEq, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p.1, Finset.mem_univ p.1, Prod.ext rfl hp⟩
    · simp only [g]
      ring
  have hswap : (∏ p ∈ sLt, g p) = ∏ p ∈ sGt, g p := by
    refine Finset.prod_bij (fun p _ ↦ p.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ?_) (fun p _ ↦ ?_)
    · intro p hp
      simp only [sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · simp only [sGt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, Prod.swap_swap p⟩
    · simp only [g, Prod.fst_swap, Prod.snd_swap, mul_comm (A p.2 : ℂ) (A p.1 : ℂ)]
  have hd1 : Disjoint sLt sGt := Finset.disjoint_filter.mpr (fun _ _ h1 h2 ↦ lt_asymm h1 h2)
  have hd2 : Disjoint sEq (sLt ∪ sGt) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [sEq, sLt, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp1 hp2
    exact hp2.elim (fun hlt ↦ ne_of_lt hlt hp1) (fun hgt ↦ ne_of_gt hgt hp1)
  have huniv : sEq ∪ (sLt ∪ sGt) = Finset.univ := by
    ext p
    simp only [sEq, sLt, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · exact Or.inl heq
    · exact Or.inr (Or.inr hgt)
  calc
    ((∏ i : Fin m, (1 - (A i : ℂ) * qInv)) * ∏ p ∈ sLt, g p) *
        ((∏ i : Fin m, (1 + (A i : ℂ) * qInv)) * ∏ p ∈ sLt, g p)
      = ((∏ i : Fin m, (1 - (A i : ℂ) * qInv)) * (∏ i : Fin m, (1 + (A i : ℂ) * qInv))) *
          ((∏ p ∈ sLt, g p) * (∏ p ∈ sLt, g p)) := by ring
    _ = (∏ p ∈ sEq, g p) * ((∏ p ∈ sLt, g p) * (∏ p ∈ sGt, g p)) := by
          rw [hdiag]
          nth_rw 2 [hswap]
    _ = ∏ i : Fin m, ∏ j : Fin m, g (i, j) := by
          rw [← Finset.prod_union hd1, ← Finset.prod_union hd2, huniv,
            ← Finset.univ_product_univ, Finset.prod_product]

/-- **Base-change Asai factorization**: for reversal-self-dual parameters $A$, the
$\mathrm{GL}_m(E)$ adjoint inverse Euler factor at $q_E^{-1} = q_F^{-2}$ equals
`asaiPlusInv * asaiMinusInv`. -/
theorem asaiPlus_mul_asaiMinus_eq_splitAdjoint (qInv : ℂ) {m : ℕ} {A : SatakeParams m}
    (hA : IsRevSelfDualSatake A) :
    asaiPlusInv qInv A * asaiMinusInv qInv A = splitAdjointOneInv (qInv ^ 2) A := by
  rw [asaiPlusInv_mul_asaiMinusInv]
  unfold splitAdjointOneInv
  refine Finset.prod_congr rfl (fun i _ ↦ ?_)
  refine (Equiv.prod_comp Fin.revPerm (fun j ↦ (1 - (A i : ℂ) * (A j : ℂ) * qInv ^ 2))).symm.trans
    (Finset.prod_congr rfl (fun j _ ↦ ?_))
  simp only [Fin.revPerm_apply, hA j]

/-- Weyl permutation invariance of `inertRankinSelbergHalfInv` under $\mathrm{Sym}_m \times
\mathrm{Sym}_n$. -/
@[simp]
theorem inertRankinSelbergHalfInv_permuteSatake (qInv : ℂ) {m n : ℕ}
    (w₁ : Equiv.Perm (Fin m)) (w₂ : Equiv.Perm (Fin n))
    (A : SatakeParams m) (B : SatakeParams n) :
    inertRankinSelbergHalfInv qInv (permuteSatake w₁ A) (permuteSatake w₂ B) =
      inertRankinSelbergHalfInv qInv A B := by
  unfold inertRankinSelbergHalfInv permuteSatake
  refine Equiv.prod_comp w₁ (fun i ↦ ∏ j : Fin n,
    (1 - (A i : ℂ) * (B (w₂ j) : ℂ) * qInv)) |>.trans ?_
  exact Finset.prod_congr rfl (fun i _ ↦
    Equiv.prod_comp w₂ (fun j ↦ (1 - (A i : ℂ) * (B j : ℂ) * qInv)))

/-- Symmetric-group invariance of `inertAdjointOneInv` under $\mathrm{Sym}_m$. -/
@[simp]
theorem inertAdjointOneInv_permuteSatake (qInv : ℂ) {m : ℕ}
    (w : Equiv.Perm (Fin m)) (A : SatakeParams m) :
    inertAdjointOneInv qInv (permuteSatake w A) = inertAdjointOneInv qInv A := by
  unfold inertAdjointOneInv
  congr 1
  · exact Equiv.prod_comp w (fun i ↦ 1 - (-1 : ℂ) ^ m * (A i : ℂ) * qInv)
  · let ordPair : Fin m × Fin m → Fin m × Fin m :=
      fun p ↦ if w p.1 < w p.2 then (w p.1, w p.2) else (w p.2, w p.1)
    refine Finset.prod_bij (fun p _ ↦ ordPair p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_cases hlt : w p.1 < w p.2
      · simp [ordPair, hlt]
      · simp [ordPair, hlt, lt_of_le_of_ne (not_lt.mp hlt) (w.injective.ne (ne_of_lt hp)).symm]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      by_cases h1 : w p₁.1 < w p₁.2
      · by_cases h2 : w p₂.1 < w p₂.2
        · simp only [ordPair, h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
          exact Prod.ext (w.injective heq.1) (w.injective heq.2)
        · simp only [ordPair, h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
          exact False.elim (lt_asymm hp₂ (by rwa [← w.injective heq.1, ← w.injective heq.2]))
      · by_cases h2 : w p₂.1 < w p₂.2
        · simp only [ordPair, h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
          exact False.elim (lt_asymm hp₁ (by rwa [w.injective heq.1, w.injective heq.2]))
        · simp only [ordPair, h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
          exact Prod.ext (w.injective heq.2) (w.injective heq.1)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      by_cases hsym : w.symm q.1 < w.symm q.2
      · refine ⟨(w.symm q.1, w.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsym⟩, ?_⟩
        simp [ordPair, hq]
      · have hgt := lt_of_le_of_ne (not_lt.mp hsym) (w.symm.injective.ne (ne_of_lt hq)).symm
        refine ⟨(w.symm q.2, w.symm q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
        simp [ordPair, not_lt_of_gt hq]
    · intro p _
      by_cases hlt : w p.1 < w p.2
      · simp [ordPair, hlt, permuteSatake]
      · simp [ordPair, hlt, permuteSatake, mul_comm (A (w p.1) : ℂ) (A (w p.2) : ℂ)]

/-- Weyl permutation invariance of `inertGGPLRatio` under $\mathrm{Sym}_m \times
\mathrm{Sym}_{m+1}$. -/
@[simp]
theorem inertGGPLRatio_permuteSatake (qInv : ℂ) {m : ℕ}
    (w₁ : Equiv.Perm (Fin m)) (w₂ : Equiv.Perm (Fin (m + 1)))
    (A : SatakeParams m) (B : SatakeParams (m + 1)) :
    inertGGPLRatio qInv (permuteSatake w₁ A) (permuteSatake w₂ B) = inertGGPLRatio qInv A B := by
  simp [inertGGPLRatio, inertRankinSelbergHalf, inertAdjointOne]

/-- Explicit $U_1(E/F)$ inverse adjoint Euler factor: $L(1, \pi_1, \mathrm{Ad}_{U_1})^{-1} =
1 + q^{-1}$. -/
@[simp]
theorem inertAdjointOneInv_u1 (qInv : ℂ) : inertAdjointOneInv qInv inertU1BCSatake = 1 + qInv := by
  have hemp : ((Finset.univ : Finset (Fin 1 × Fin 1)).filter (fun p ↦ p.1 < p.2)) = ∅ := by decide
  unfold inertAdjointOneInv
  rw [hemp, Finset.prod_empty, mul_one, Fin.prod_univ_one, inertU1BCSatake_zero]
  simp only [pow_one, Units.val_one, mul_one]
  ring

/-- Explicit $U_2(E/F)$ inverse adjoint Euler factor for base-change parameters $(b, b^{-1})$. -/
theorem inertAdjointOneInv_u2 (qInv : ℂ) (b : ℂˣ) :
    inertAdjointOneInv qInv (inertU2BCSatake b) =
      (1 + qInv) * (1 - qInv) * (1 - (b : ℂ) * qInv) * (1 - ((b⁻¹ : ℂˣ) : ℂ) * qInv) := by
  have hpair : ((Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 < p.2)) = {(0, 1)} := by
    decide
  unfold inertAdjointOneInv
  rw [hpair, Finset.prod_singleton, Fin.prod_univ_two, inertU2BCSatake_zero, inertU2BCSatake_one]
  simp only [Units.val_inv_eq_inv_val]
  calc
    (1 - (-1 : ℂ) ^ 2 * (b : ℂ) * qInv) * (1 - (-1 : ℂ) ^ 2 * (b : ℂ)⁻¹ * qInv) *
        (1 - (b : ℂ) * (b : ℂ)⁻¹ * qInv ^ 2)
      = (1 - (b : ℂ) * qInv) * (1 - (b : ℂ)⁻¹ * qInv) * (1 - 1 * qInv ^ 2) := by
          rw [mul_inv_cancel₀ (Units.ne_zero b)]
          ring
    _ = (1 + qInv) * (1 - qInv) * (1 - (b : ℂ) * qInv) * (1 - (b : ℂ)⁻¹ * qInv) := by ring

/-- Explicit $U_1 \times U_2$ Rankin–Selberg inverse Euler factor over $E$. -/
theorem inertRankinSelbergHalfInv_u1_u2 (qInv : ℂ) (b : ℂˣ) :
    inertRankinSelbergHalfInv qInv inertU1BCSatake (inertU2BCSatake b) =
      (1 - (b : ℂ) * qInv) * (1 - ((b⁻¹ : ℂˣ) : ℂ) * qInv) := by
  unfold inertRankinSelbergHalfInv
  rw [Fin.prod_univ_one, Fin.prod_univ_two, inertU1BCSatake_zero, inertU2BCSatake_zero,
    inertU2BCSatake_one]
  simp

/-- Explicit formula for $\Delta_{U_2}(q, -1)^{-1} = (1 + q^{-1})(1 - q^{-2})$. -/
theorem unitaryGroupDeltaInv_inert_two (qInv : ℂ) :
    unitaryGroupDeltaInv qInv⁻¹ (-1) 2 = (1 + qInv) * (1 - qInv ^ 2) := by
  rw [unitaryGroupDeltaInv_two, inv_inv, inv_pow, inv_inv]
  ring

/-- **Exact anisotropic $U_1 \times U_2$ Gan–Gross–Prasad $L$-ratio cancellation identity**. -/
theorem inertGGPLRatio_u1_u2 {qInv : ℂ} (hq1 : qInv ≠ 1) (hqneg1 : qInv ≠ -1)
    {b : ℂˣ} (hb1 : (b : ℂ) * qInv ≠ 1) (hb2 : ((b⁻¹ : ℂˣ) : ℂ) * qInv ≠ 1) :
    inertGGPLRatio qInv inertU1BCSatake (inertU2BCSatake b) = 1 := by
  rw [inertGGPLRatio_eq_div_inv, inertAdjointOneInv_u1, inertAdjointOneInv_u2,
    unitaryGroupDeltaInv_inert_two, inertRankinSelbergHalfInv_u1_u2]
  have h1plus : 1 + qInv ≠ 0 := fun h ↦ hqneg1 (by linear_combination h)
  have h1minusq2 : 1 - qInv ^ 2 ≠ 0 := by
    rw [show 1 - qInv ^ 2 = (1 + qInv) * (1 - qInv) by ring]
    exact mul_ne_zero h1plus (sub_ne_zero.mpr hq1.symm)
  have hden_ne : (1 + qInv) * (1 - qInv ^ 2) *
      ((1 - (b : ℂ) * qInv) * (1 - ((b⁻¹ : ℂˣ) : ℂ) * qInv)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1plus h1minusq2)
      (mul_ne_zero (sub_ne_zero.mpr hb1.symm) (sub_ne_zero.mpr hb2.symm))
  rw [show (1 + qInv) * ((1 + qInv) * (1 - qInv) * (1 - (b : ℂ) * qInv) *
        (1 - ((b⁻¹ : ℂˣ) : ℂ) * qInv)) =
      (1 + qInv) * (1 - qInv ^ 2) *
        ((1 - (b : ℂ) * qInv) * (1 - ((b⁻¹ : ℂˣ) : ℂ) * qInv)) by ring]
  exact div_self hden_ne

/-- Specialization of `inertGGPLRatio_u1_u2` to real residue cardinality $q > 1$ and arbitrary
Satake parameter $b \in \mathbb{C}^\times$ avoiding the Arthur poles $b = q^{\pm 1}$. -/
theorem inertGGPLRatio_u1_u2_of_one_lt {q : ℝ} (hq : 1 < q) {b : ℂˣ}
    (hb_ne_q : (b : ℂ) ≠ (q : ℂ)) (hb_ne_qinv : (b : ℂ) ≠ (q : ℂ)⁻¹) :
    inertGGPLRatio (q : ℂ)⁻¹ inertU1BCSatake (inertU2BCSatake b) = 1 := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hq_c_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq_pos)
  have hqinv_ne_one : (q : ℂ)⁻¹ ≠ 1 :=
    fun h1 ↦ (ne_of_gt hq) (Complex.ofReal_inj.mp (inv_eq_one.mp h1))
  have hqinv_ne_neg_one : (q : ℂ)⁻¹ ≠ -1 := by
    intro h1
    have hre := congrArg Complex.re h1
    rw [← Complex.ofReal_inv, Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
    linarith [inv_pos.mpr hq_pos]
  have hb2 : ((b⁻¹ : ℂˣ) : ℂ) * (q : ℂ)⁻¹ ≠ 1 := by
    intro h1
    rw [Units.val_inv_eq_inv_val] at h1
    apply hb_ne_qinv
    rw [← (mul_inv_eq_one₀ hq_c_ne).mp h1, inv_inv]
  exact inertGGPLRatio_u1_u2 hqinv_ne_one hqinv_ne_neg_one
    (fun h1 ↦ hb_ne_q ((mul_inv_eq_one₀ hq_c_ne).mp h1)) hb2

/-- For every $q > 1$ and every **tempered** parameter $b \in \mathbb{C}^\times$ ($\|b\| = 1$),
the inert $U_1 \times U_2$ GGP $L$-ratio equals $1$ unconditionally. -/
theorem inertGGPLRatio_u1_u2_of_tempered {q : ℝ} (hq : 1 < q) {b : ℂˣ} (hb : ‖(b : ℂ)‖ = 1) :
    inertGGPLRatio (q : ℂ)⁻¹ inertU1BCSatake (inertU2BCSatake b) = 1 := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  refine inertGGPLRatio_u1_u2_of_one_lt hq (fun heq ↦ ?_) (fun heq ↦ ?_)
  · have hn := congrArg norm heq
    rw [hb, Complex.norm_of_nonneg (le_of_lt hq_pos)] at hn
    linarith
  · have hn := congrArg norm heq
    rw [hb, norm_inv, Complex.norm_of_nonneg (le_of_lt hq_pos)] at hn
    linarith [inv_lt_one_of_one_lt₀ hq]

/-! ### 5. Holomorphy, non-vanishing, and strict real positivity on the tempered torus -/

private lemma exists_pos_real_of_eq_star {z : ℂ} (hstar : z = star z) (hre : 0 < z.re) :
    ∃ c : ℝ, 0 < c ∧ z = (c : ℂ) := by
  refine ⟨z.re, hre, Complex.ext (by simp) ?_⟩
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at him ⊢
  linarith

private lemma exists_pos_real_prod_of_involutive {ι : Type*} (s : Finset ι)
    (σ : ι → ι) (f : ι → ℂ)
    (hσ_mem : ∀ x ∈ s, σ x ∈ s) (hσ_inv : ∀ x ∈ s, σ (σ x) = x)
    (hf_star : ∀ x ∈ s, f (σ x) = star (f x)) (hf_ne : ∀ x ∈ s, f x ≠ 0)
    (hf_fix : ∀ x ∈ s, σ x = x → 0 < (f x).re) :
    ∃ c : ℝ, 0 < c ∧ (∏ x ∈ s, f x) = (c : ℂ) := by
  classical
  have hmain : ∀ (n : ℕ) (t : Finset ι), t.card = n →
      (∀ x ∈ t, σ x ∈ t) → (∀ x ∈ t, σ (σ x) = x) →
      (∀ x ∈ t, f (σ x) = star (f x)) → (∀ x ∈ t, f x ≠ 0) →
      (∀ x ∈ t, σ x = x → 0 < (f x).re) →
      ∃ c : ℝ, 0 < c ∧ (∏ x ∈ t, f x) = (c : ℂ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t hcard ht_mem ht_inv ht_star ht_ne ht_fix
      rcases t.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact ⟨1, zero_lt_one, by simp⟩
      · by_cases hfix : σ a = a
        · let t' := t.erase a
          have hsub : t' ⊆ t := Finset.erase_subset a t
          have ht_mem' : ∀ x ∈ t', σ x ∈ t' := by
            intro x hx
            obtain ⟨hne, hxt⟩ := Finset.mem_erase.mp hx
            exact Finset.mem_erase.mpr
              ⟨fun hσeq ↦ hne ((ht_inv x hxt).symm.trans ((congrArg σ hσeq).trans hfix)),
                ht_mem x hxt⟩
          obtain ⟨c', hc'_pos, hc'_eq⟩ :=
            ih t'.card (hcard ▸ Finset.card_erase_lt_of_mem ha) t' rfl ht_mem'
              (fun x hx ↦ ht_inv x (hsub hx)) (fun x hx ↦ ht_star x (hsub hx))
              (fun x hx ↦ ht_ne x (hsub hx)) (fun x hx ↦ ht_fix x (hsub hx))
          have hfa_star : f a = star (f a) := by
            have hs := ht_star a ha
            rwa [hfix] at hs
          obtain ⟨ca, hca_pos, hca_eq⟩ := exists_pos_real_of_eq_star hfa_star (ht_fix a ha hfix)
          refine ⟨ca * c', mul_pos hca_pos hc'_pos, ?_⟩
          rw [← Finset.mul_prod_erase t f ha, hca_eq, hc'_eq, Complex.ofReal_mul]
        · let b := σ a
          have hb_t1 : b ∈ t.erase a := Finset.mem_erase.mpr ⟨hfix, ht_mem a ha⟩
          let t'' := (t.erase a).erase b
          have hcard'' : t''.card < n :=
            hcard ▸ lt_trans (Finset.card_erase_lt_of_mem hb_t1) (Finset.card_erase_lt_of_mem ha)
          have hsub : t'' ⊆ t :=
            Finset.Subset.trans (Finset.erase_subset b (t.erase a)) (Finset.erase_subset a t)
          have ht_mem'' : ∀ x ∈ t'', σ x ∈ t'' := by
            intro x hx
            obtain ⟨hneb, hx1⟩ := Finset.mem_erase.mp hx
            obtain ⟨hnea, hxt⟩ := Finset.mem_erase.mp hx1
            exact Finset.mem_erase.mpr
              ⟨fun hσb ↦ hnea ((ht_inv x hxt).symm.trans ((congrArg σ hσb).trans (ht_inv a ha))),
                Finset.mem_erase.mpr
                  ⟨fun hσa ↦ hneb ((ht_inv x hxt).symm.trans (congrArg σ hσa)), ht_mem x hxt⟩⟩
          obtain ⟨c'', hc''_pos, hc''_eq⟩ :=
            ih t''.card hcard'' t'' rfl ht_mem''
              (fun x hx ↦ ht_inv x (hsub hx)) (fun x hx ↦ ht_star x (hsub hx))
              (fun x hx ↦ ht_ne x (hsub hx)) (fun x hx ↦ ht_fix x (hsub hx))
          have hpair : f a * f b = (Complex.normSq (f a) : ℂ) := by
            rw [show f b = star (f a) from ht_star a ha, Complex.star_def, Complex.mul_conj]
          refine ⟨Complex.normSq (f a) * c'',
            mul_pos (Complex.normSq_pos.mpr (ht_ne a ha)) hc''_pos, ?_⟩
          rw [← Finset.mul_prod_erase t f ha, ← Finset.mul_prod_erase (t.erase a) f hb_t1,
            ← mul_assoc, hpair, hc''_eq, Complex.ofReal_mul]
  exact hmain s.card s rfl hσ_mem hσ_inv hf_star hf_ne hf_fix

private lemma one_sub_unit_mul_ofReal_ne_zero {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) : 1 - u * (r : ℂ) ≠ 0 := by
  refine one_sub_ne_zero_of_norm_lt_one ?_
  rw [norm_mul, hu, one_mul, Complex.norm_of_nonneg hr0]
  exact hr1

private lemma mul_pm_one {x y : ℂ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 :=
  sq_eq_one_iff.mp (by rw [mul_pow, sq_eq_one_iff.mpr hx, sq_eq_one_iff.mpr hy, mul_one])

private lemma one_sub_pm_one_mul_re_pos {z : ℂ} (hz : z = 1 ∨ z = -1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) : 0 < (1 - z * (r : ℂ)).re := by
  rcases hz with rfl | rfl
  · simp only [one_mul, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    linarith
  · simp only [neg_one_mul, sub_neg_eq_add, Complex.add_re, Complex.one_re, Complex.ofReal_re]
    linarith

private lemma exists_pos_real_unitaryGroupDeltaInv_sign {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {η : ℂ} (hη : η = 1 ∨ η = -1) (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ unitaryGroupDeltaInv (r : ℂ)⁻¹ η N = (c : ℂ) := by
  rw [unitaryGroupDeltaInv_eq_prod_range, inv_inv]
  induction N with
  | zero => exact ⟨1, zero_lt_one, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc_pos, hc_eq⟩ := ih
    have hrpow_lt : r ^ (n + 1) < 1 := pow_lt_one₀ (le_of_lt hr0) hr1 (Nat.succ_ne_zero n)
    have hrpow_pos : 0 < r ^ (n + 1) := pow_pos hr0 (n + 1)
    have hpow : η ^ (n + 1) = 1 ∨ η ^ (n + 1) = -1 :=
      sq_eq_one_iff.mp (by rw [← pow_mul, mul_comm, pow_mul, sq_eq_one_iff.mpr hη, one_pow])
    rcases hpow with h1 | hneg1
    · refine ⟨c * (1 - r ^ (n + 1)), mul_pos hc_pos (sub_pos.mpr hrpow_lt), ?_⟩
      rw [Finset.prod_range_succ, hc_eq, h1, one_mul]
      push_cast
      rfl
    · refine ⟨c * (1 + r ^ (n + 1)), mul_pos hc_pos (by linarith), ?_⟩
      rw [Finset.prod_range_succ, hc_eq, hneg1]
      push_cast
      ring

private lemma exists_pos_real_splitRankinSelbergHalfInv {qHalfInv : ℝ}
    (hq0 : 0 < qHalfInv) (hq1 : qHalfInv < 1) {m n : ℕ}
    {α : SatakeParams m} {β : SatakeParams n}
    (hα : IsTemperedSatake α) (hβ : IsTemperedSatake β) :
    ∃ c : ℝ, 0 < c ∧ splitRankinSelbergHalfInv (qHalfInv : ℂ) α β = (c : ℂ) := by
  let pTerm : Fin m → Fin n → ℝ :=
    fun i j ↦ Complex.normSq (1 - (α i : ℂ) * (β j : ℂ) * (qHalfInv : ℂ))
  have hp_pos : ∀ i j, 0 < pTerm i j := fun i j ↦
    Complex.normSq_pos.mpr (one_sub_unit_mul_ofReal_ne_zero
      (by rw [norm_mul, hα i, hβ j, one_mul]) (le_of_lt hq0) hq1)
  refine ⟨∏ i : Fin m, ∏ j : Fin n, pTerm i j,
    Finset.prod_pos (fun i _ ↦ Finset.prod_pos (fun j _ ↦ hp_pos i j)), ?_⟩
  unfold splitRankinSelbergHalfInv
  simp only [Complex.ofReal_prod]
  refine Finset.prod_congr rfl (fun i _ ↦ Finset.prod_congr rfl (fun j _ ↦ ?_))
  rw [hα.coe_inv_eq_star i, hβ.coe_inv_eq_star j]
  have hconj : 1 - star (α i : ℂ) * star (β j : ℂ) * (qHalfInv : ℂ) =
      star (1 - (α i : ℂ) * (β j : ℂ) * (qHalfInv : ℂ)) := by
    simp only [Complex.star_def, map_sub, map_one, map_mul, Complex.conj_ofReal]
  rw [hconj, Complex.star_def, Complex.mul_conj]

private lemma exists_pos_real_splitAdjointOneInv {qInv : ℝ}
    (hq0 : 0 < qInv) (hq1 : qInv < 1) {m : ℕ}
    {α : SatakeParams m} (hα : IsTemperedSatake α) :
    ∃ c : ℝ, 0 < c ∧ splitAdjointOneInv (qInv : ℂ) α = (c : ℂ) := by
  have hprod : splitAdjointOneInv (qInv : ℂ) α =
      ∏ p : Fin m × Fin m, (1 - (α p.1 : ℂ) * (((α p.2)⁻¹ : ℂˣ) : ℂ) * (qInv : ℂ)) := by
    unfold splitAdjointOneInv
    rw [← Finset.univ_product_univ, Finset.prod_product]
  rw [hprod]
  refine exists_pos_real_prod_of_involutive Finset.univ Prod.swap
    (fun p ↦ 1 - (α p.1 : ℂ) * (((α p.2)⁻¹ : ℂˣ) : ℂ) * (qInv : ℂ))
    (fun _ _ ↦ Finset.mem_univ _) (fun p _ ↦ Prod.swap_swap p)
    (fun p _ ↦ ?_) (fun p _ ↦ ?_) (fun p _ hp ↦ ?_)
  · rw [Prod.fst_swap, Prod.snd_swap, hα.coe_inv_eq_star p.1, hα.coe_inv_eq_star p.2]
    simp only [Complex.star_def, map_sub, map_one, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  · refine one_sub_unit_mul_ofReal_ne_zero ?_ (le_of_lt hq0) hq1
    rw [norm_mul, hα p.1, hα.norm_coe_inv_eq_one p.2, one_mul]
  · rw [(Prod.mk.inj hp).1, Units.val_inv_eq_inv_val,
      mul_inv_cancel₀ (Units.ne_zero (α p.1)), one_mul]
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    linarith

/-- Non-vanishing of `splitRankinSelbergHalfInv` on the tempered torus for $0 < q^{-1/2} < 1$. -/
theorem splitRankinSelbergHalfInv_ne_zero {qHalfInv : ℝ} (hq0 : 0 < qHalfInv) (hq1 : qHalfInv < 1)
    {m n : ℕ} {α : SatakeParams m} {β : SatakeParams n}
    (hα : IsTemperedSatake α) (hβ : IsTemperedSatake β) :
    splitRankinSelbergHalfInv (qHalfInv : ℂ) α β ≠ 0 :=
  let ⟨_, hc_pos, hc_eq⟩ := exists_pos_real_splitRankinSelbergHalfInv hq0 hq1 hα hβ
  hc_eq ▸ Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)

/-- Non-vanishing of `splitAdjointOneInv` on the tempered torus for $0 < q^{-1} < 1$. -/
theorem splitAdjointOneInv_ne_zero {qInv : ℝ} (hq0 : 0 < qInv) (hq1 : qInv < 1) {m : ℕ}
    {α : SatakeParams m} (hα : IsTemperedSatake α) : splitAdjointOneInv (qInv : ℂ) α ≠ 0 :=
  let ⟨_, hc_pos, hc_eq⟩ := exists_pos_real_splitAdjointOneInv hq0 hq1 hα
  hc_eq ▸ Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)

/-- Non-vanishing of `unitaryGroupDelta (((qHalfInv : ℂ)⁻¹) ^ 2) 1 N` for $0 < q^{-1/2} < 1$. -/
theorem unitaryGroupDelta_split_ne_zero {qHalfInv : ℝ}
    (hq0 : 0 < qHalfInv) (hq1 : qHalfInv < 1) (N : ℕ) :
    unitaryGroupDelta (((qHalfInv : ℂ)⁻¹) ^ 2) 1 N ≠ 0 := by
  have hcast : (((qHalfInv : ℂ)⁻¹) ^ 2) = (((qHalfInv⁻¹ ^ 2 : ℝ)) : ℂ) := by
    push_cast
    rfl
  rw [hcast]
  have hgt : 1 < qHalfInv⁻¹ := one_lt_inv₀ hq0 |>.mpr hq1
  exact unitaryGroupDelta_ne_zero_of_one_lt (by nlinarith) norm_one N

private lemma exists_pos_real_splitGGPLRatio {qHalfInv : ℝ}
    (hq0 : 0 < qHalfInv) (hq1 : qHalfInv < 1) {m : ℕ}
    {α : SatakeParams m} {β : SatakeParams (m + 1)}
    (hα : IsTemperedSatake α) (hβ : IsTemperedSatake β) :
    ∃ c : ℝ, 0 < c ∧ splitGGPLRatio (qHalfInv : ℂ) α β = (c : ℂ) := by
  have hsq0 : 0 < qHalfInv ^ 2 := sq_pos_of_pos hq0
  have hsq1 : qHalfInv ^ 2 < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
  have hcast_inv : (((qHalfInv : ℂ)⁻¹) ^ 2) = (((qHalfInv ^ 2 : ℝ) : ℂ))⁻¹ := by
    push_cast
    exact inv_pow (qHalfInv : ℂ) 2
  have hcast_sq : ((qHalfInv : ℂ) ^ 2) = ((qHalfInv ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  obtain ⟨cd, hcd_pos, hcd_eq⟩ :=
    exists_pos_real_unitaryGroupDeltaInv_sign hsq0 hsq1 (Or.inl rfl) (m + 1)
  obtain ⟨crs, hcrs_pos, hcrs_eq⟩ := exists_pos_real_splitRankinSelbergHalfInv hq0 hq1 hα hβ
  obtain ⟨ca, hca_pos, hca_eq⟩ := exists_pos_real_splitAdjointOneInv hsq0 hsq1 hα
  obtain ⟨cb, hcb_pos, hcb_eq⟩ := exists_pos_real_splitAdjointOneInv hsq0 hsq1 hβ
  refine ⟨(ca * cb) / (cd * crs), div_pos (mul_pos hca_pos hcb_pos) (mul_pos hcd_pos hcrs_pos), ?_⟩
  rw [splitGGPLRatio_eq_div_inv, hcast_inv, hcast_sq, hcd_eq, hcrs_eq, hca_eq, hcb_eq]
  push_cast
  rfl

/-- Non-vanishing of `splitGGPLRatio` on the tempered torus for $0 < q^{-1/2} < 1$. -/
theorem splitGGPLRatio_ne_zero_of_tempered {qHalfInv : ℝ} (hq0 : 0 < qHalfInv) (hq1 : qHalfInv < 1)
    {m : ℕ} {α : SatakeParams m} {β : SatakeParams (m + 1)}
    (hα : IsTemperedSatake α) (hβ : IsTemperedSatake β) :
    splitGGPLRatio (qHalfInv : ℂ) α β ≠ 0 :=
  let ⟨_, hc_pos, hc_eq⟩ := exists_pos_real_splitGGPLRatio hq0 hq1 hα hβ
  hc_eq ▸ Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)

/-- **Real-valuedness of `splitGGPLRatio` on the tempered torus** ($0 < q^{-1/2} < 1$). -/
theorem splitGGPLRatio_im_eq_zero_of_tempered {qHalfInv : ℝ}
    (hq0 : 0 < qHalfInv) (hq1 : qHalfInv < 1) {m : ℕ} {α : SatakeParams m}
    {β : SatakeParams (m + 1)} (hα : IsTemperedSatake α) (hβ : IsTemperedSatake β) :
    (splitGGPLRatio (qHalfInv : ℂ) α β).im = 0 :=
  let ⟨_, _, hc_eq⟩ := exists_pos_real_splitGGPLRatio hq0 hq1 hα hβ
  hc_eq ▸ Complex.ofReal_im _

/-- **Strict real positivity of `splitGGPLRatio` on the tempered torus** ($0 < q^{-1/2} < 1$). -/
theorem splitGGPLRatio_re_pos_of_tempered {qHalfInv : ℝ}
    (hq0 : 0 < qHalfInv) (hq1 : qHalfInv < 1) {m : ℕ} {α : SatakeParams m}
    {β : SatakeParams (m + 1)} (hα : IsTemperedSatake α) (hβ : IsTemperedSatake β) :
    0 < (splitGGPLRatio (qHalfInv : ℂ) α β).re :=
  let ⟨_, hc_pos, hc_eq⟩ := exists_pos_real_splitGGPLRatio hq0 hq1 hα hβ
  hc_eq ▸ (Complex.ofReal_re _).symm ▸ hc_pos

private lemma exists_pos_real_inertRankinSelbergHalfInv {qInv : ℝ}
    (hq0 : 0 < qInv) (hq1 : qInv < 1) {m n : ℕ}
    {A : SatakeParams m} {B : SatakeParams n}
    (hAt : IsTemperedSatake A) (hAr : IsRevSelfDualSatake A)
    (hBt : IsTemperedSatake B) (hBr : IsRevSelfDualSatake B) :
    ∃ c : ℝ, 0 < c ∧ inertRankinSelbergHalfInv (qInv : ℂ) A B = (c : ℂ) := by
  have hprod : inertRankinSelbergHalfInv (qInv : ℂ) A B =
      ∏ p : Fin m × Fin n, (1 - (A p.1 : ℂ) * (B p.2 : ℂ) * (qInv : ℂ)) := by
    unfold inertRankinSelbergHalfInv
    rw [← Finset.univ_product_univ, Finset.prod_product]
  rw [hprod]
  refine exists_pos_real_prod_of_involutive Finset.univ (fun p ↦ (p.1.rev, p.2.rev))
    (fun p ↦ 1 - (A p.1 : ℂ) * (B p.2 : ℂ) * (qInv : ℂ))
    (fun _ _ ↦ Finset.mem_univ _) (fun p _ ↦ Prod.ext (Fin.rev_rev p.1) (Fin.rev_rev p.2))
    (fun p _ ↦ ?_) (fun p _ ↦ ?_) (fun p _ hp ↦ ?_)
  · rw [hAr.coe_rev_eq_star hAt p.1, hBr.coe_rev_eq_star hBt p.2]
    simp only [Complex.star_def, map_sub, map_one, map_mul, Complex.conj_ofReal]
  · refine one_sub_unit_mul_ofReal_ne_zero ?_ (le_of_lt hq0) hq1
    rw [norm_mul, hAt p.1, hBt p.2, one_mul]
  · obtain ⟨hp1, hp2⟩ := Prod.mk.inj hp
    exact one_sub_pm_one_mul_re_pos
      (mul_pm_one (hAr.coe_eq_one_or_neg_one hp1) (hBr.coe_eq_one_or_neg_one hp2)) hq0 hq1

private lemma exists_pos_real_inertAdjointOneInv {qInv : ℝ}
    (hq0 : 0 < qInv) (hq1 : qInv < 1) {m : ℕ}
    {A : SatakeParams m} (hAt : IsTemperedSatake A) (hAr : IsRevSelfDualSatake A) :
    ∃ c : ℝ, 0 < c ∧ inertAdjointOneInv (qInv : ℂ) A = (c : ℂ) := by
  obtain ⟨c1, hc1_pos, hc1_eq⟩ : ∃ c1 : ℝ, 0 < c1 ∧
      (∏ i : Fin m, (1 - (-1 : ℂ) ^ m * (A i : ℂ) * (qInv : ℂ))) = (c1 : ℂ) := by
    refine exists_pos_real_prod_of_involutive Finset.univ Fin.rev
      (fun i ↦ 1 - (-1 : ℂ) ^ m * (A i : ℂ) * (qInv : ℂ))
      (fun _ _ ↦ Finset.mem_univ _) (fun i _ ↦ Fin.rev_rev i)
      (fun i _ ↦ ?_) (fun i _ ↦ ?_) (fun i _ hi ↦ ?_)
    · rw [hAr.coe_rev_eq_star hAt i]
      simp only [Complex.star_def, map_sub, map_one, map_mul, map_pow, map_neg,
        Complex.conj_ofReal]
    · refine one_sub_unit_mul_ofReal_ne_zero ?_ (le_of_lt hq0) hq1
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hAt i]
    · exact one_sub_pm_one_mul_re_pos
        (mul_pm_one (neg_one_pow_eq_or ℂ m) (hAr.coe_eq_one_or_neg_one hi)) hq0 hq1
  have hsq0 : 0 < qInv ^ 2 := sq_pos_of_pos hq0
  have hsq1 : qInv ^ 2 < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
  let sLt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2)
  obtain ⟨c2, hc2_pos, hc2_eq⟩ : ∃ c2 : ℝ, 0 < c2 ∧
      (∏ p ∈ sLt, (1 - (A p.1 : ℂ) * (A p.2 : ℂ) * (qInv : ℂ) ^ 2)) = (c2 : ℂ) := by
    have hcast : ((qInv : ℂ) ^ 2) = ((qInv ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    simp only [hcast]
    refine exists_pos_real_prod_of_involutive sLt (fun p ↦ (p.2.rev, p.1.rev))
      (fun p ↦ 1 - (A p.1 : ℂ) * (A p.2 : ℂ) * ((qInv ^ 2 : ℝ) : ℂ))
      (fun p hp ↦ ?_) (fun p _ ↦ Prod.ext (Fin.rev_rev p.1) (Fin.rev_rev p.2))
      (fun p _ ↦ ?_) (fun p _ ↦ ?_) (fun p _ hp ↦ ?_)
    · simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact Fin.rev_lt_rev.mpr hp
    · rw [hAr.coe_rev_eq_star hAt p.2, hAr.coe_rev_eq_star hAt p.1]
      simp only [Complex.star_def, map_sub, map_one, map_mul, Complex.conj_ofReal]
      ring
    · refine one_sub_unit_mul_ofReal_ne_zero ?_ (le_of_lt hsq0) hsq1
      rw [norm_mul, hAt p.1, hAt p.2, one_mul]
    · have hmul : (A p.1 : ℂ) * (A p.2 : ℂ) = 1 := by
        rw [← (Prod.mk.inj hp).1, hAr p.2, Units.val_inv_eq_inv_val]
        exact inv_mul_cancel₀ (Units.ne_zero (A p.2))
      rw [hmul]
      exact one_sub_pm_one_mul_re_pos (Or.inl rfl) hsq0 hsq1
  refine ⟨c1 * c2, mul_pos hc1_pos hc2_pos, ?_⟩
  unfold inertAdjointOneInv
  rw [hc1_eq, hc2_eq, Complex.ofReal_mul]

/-- Non-vanishing of `inertRankinSelbergHalfInv` on the tempered reversal-self-dual torus. -/
theorem inertRankinSelbergHalfInv_ne_zero {qInv : ℝ} (hq0 : 0 < qInv) (hq1 : qInv < 1) {m n : ℕ}
    {A : SatakeParams m} {B : SatakeParams n} (hAt : IsTemperedSatake A)
    (hAr : IsRevSelfDualSatake A) (hBt : IsTemperedSatake B) (hBr : IsRevSelfDualSatake B) :
    inertRankinSelbergHalfInv (qInv : ℂ) A B ≠ 0 :=
  let ⟨_, hc_pos, hc_eq⟩ := exists_pos_real_inertRankinSelbergHalfInv hq0 hq1 hAt hAr hBt hBr
  hc_eq ▸ Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)

/-- Non-vanishing of `inertAdjointOneInv` on the tempered reversal-self-dual torus. -/
theorem inertAdjointOneInv_ne_zero {qInv : ℝ} (hq0 : 0 < qInv) (hq1 : qInv < 1) {m : ℕ}
    {A : SatakeParams m} (hAt : IsTemperedSatake A) (hAr : IsRevSelfDualSatake A) :
    inertAdjointOneInv (qInv : ℂ) A ≠ 0 :=
  let ⟨_, hc_pos, hc_eq⟩ := exists_pos_real_inertAdjointOneInv hq0 hq1 hAt hAr
  hc_eq ▸ Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)

private lemma exists_pos_real_inertGGPLRatio {qInv : ℝ} (hq0 : 0 < qInv) (hq1 : qInv < 1) {m : ℕ}
    {A : SatakeParams m} {B : SatakeParams (m + 1)} (hAt : IsTemperedSatake A)
    (hAr : IsRevSelfDualSatake A) (hBt : IsTemperedSatake B) (hBr : IsRevSelfDualSatake B) :
    ∃ c : ℝ, 0 < c ∧ inertGGPLRatio (qInv : ℂ) A B = (c : ℂ) := by
  obtain ⟨cd, hcd_pos, hcd_eq⟩ :=
    exists_pos_real_unitaryGroupDeltaInv_sign hq0 hq1 (Or.inr rfl) (m + 1)
  obtain ⟨crs, hcrs_pos, hcrs_eq⟩ :=
    exists_pos_real_inertRankinSelbergHalfInv hq0 hq1 hAt hAr hBt hBr
  obtain ⟨ca, hca_pos, hca_eq⟩ := exists_pos_real_inertAdjointOneInv hq0 hq1 hAt hAr
  obtain ⟨cb, hcb_pos, hcb_eq⟩ := exists_pos_real_inertAdjointOneInv hq0 hq1 hBt hBr
  refine ⟨(ca * cb) / (cd * crs), div_pos (mul_pos hca_pos hcb_pos) (mul_pos hcd_pos hcrs_pos), ?_⟩
  rw [inertGGPLRatio_eq_div_inv, hcd_eq, hcrs_eq, hca_eq, hcb_eq]
  push_cast
  rfl

/-- Non-vanishing of `inertGGPLRatio` on the tempered conjugate-self-dual torus. -/
theorem inertGGPLRatio_ne_zero_of_tempered {qInv : ℝ} (hq0 : 0 < qInv) (hq1 : qInv < 1) {m : ℕ}
    {A : SatakeParams m} {B : SatakeParams (m + 1)} (hAt : IsTemperedSatake A)
    (hAr : IsRevSelfDualSatake A) (hBt : IsTemperedSatake B) (hBr : IsRevSelfDualSatake B) :
    inertGGPLRatio (qInv : ℂ) A B ≠ 0 :=
  let ⟨_, hc_pos, hc_eq⟩ := exists_pos_real_inertGGPLRatio hq0 hq1 hAt hAr hBt hBr
  hc_eq ▸ Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)

/-- **Real-valuedness of `inertGGPLRatio` on the tempered conjugate-self-dual torus**. -/
theorem inertGGPLRatio_im_eq_zero_of_tempered {qInv : ℝ} (hq0 : 0 < qInv) (hq1 : qInv < 1) {m : ℕ}
    {A : SatakeParams m} {B : SatakeParams (m + 1)} (hAt : IsTemperedSatake A)
    (hAr : IsRevSelfDualSatake A) (hBt : IsTemperedSatake B) (hBr : IsRevSelfDualSatake B) :
    (inertGGPLRatio (qInv : ℂ) A B).im = 0 :=
  let ⟨_, _, hc_eq⟩ := exists_pos_real_inertGGPLRatio hq0 hq1 hAt hAr hBt hBr
  hc_eq ▸ Complex.ofReal_im _

/-- **Strict real positivity of `inertGGPLRatio` on the tempered conjugate-self-dual torus**. -/
theorem inertGGPLRatio_re_pos_of_tempered {qInv : ℝ} (hq0 : 0 < qInv) (hq1 : qInv < 1) {m : ℕ}
    {A : SatakeParams m} {B : SatakeParams (m + 1)} (hAt : IsTemperedSatake A)
    (hAr : IsRevSelfDualSatake A) (hBt : IsTemperedSatake B) (hBr : IsRevSelfDualSatake B) :
    0 < (inertGGPLRatio (qInv : ℂ) A B).re :=
  let ⟨_, hc_pos, hc_eq⟩ := exists_pos_real_inertGGPLRatio hq0 hq1 hAt hAr hBt hBr
  hc_eq ▸ (Complex.ofReal_re _).symm ▸ hc_pos

/-! ### 6. Concrete numerical evaluations ($q \in \{2, 3, 4, 5\}$) and untempered poles -/

/-- Closed formula for `splitGGPLRatio qHalfInv (trivialSatake 1) (trivialSatake 2)` on
$\mathrm{GL}_1 \times \mathrm{GL}_2$: $(1 + r)^4 / (1 - r^4)$ for $r = q^{-1/2}$ ($r^4 \ne 1$). -/
theorem splitGGPLRatio_trivial_one_two {qHalfInv : ℂ} (hq4 : qHalfInv ^ 4 ≠ 1) :
    splitGGPLRatio qHalfInv (trivialSatake 1) (trivialSatake 2) =
      (1 + qHalfInv) ^ 4 / (1 - qHalfInv ^ 4) := by
  rw [splitGGPLRatio_eq_div_inv]
  have hdelta : unitaryGroupDeltaInv (qHalfInv⁻¹ ^ 2) 1 2 =
      (1 - qHalfInv ^ 2) * (1 - qHalfInv ^ 4) := by
    rw [unitaryGroupDeltaInv_two]
    simp only [one_mul, one_pow, inv_pow, inv_inv]
    ring
  have had1 : splitAdjointOneInv (qHalfInv ^ 2) (trivialSatake 1) = 1 - qHalfInv ^ 2 := by
    simp [splitAdjointOneInv, trivialSatake]
  have had2 : splitAdjointOneInv (qHalfInv ^ 2) (trivialSatake 2) = (1 - qHalfInv ^ 2) ^ 4 := by
    simp only [splitAdjointOneInv, Fin.prod_univ_two, trivialSatake_apply, inv_one,
      Units.val_one, one_mul]
    ring
  have hrs : splitRankinSelbergHalfInv qHalfInv (trivialSatake 1) (trivialSatake 2) =
      (1 - qHalfInv) ^ 4 := by
    simp only [splitRankinSelbergHalfInv, Fin.prod_univ_one, Fin.prod_univ_two,
      trivialSatake_apply, inv_one, Units.val_one, one_mul]
    ring
  rw [had1, had2, hdelta, hrs]
  have h1sub4 : 1 - qHalfInv ^ 4 ≠ 0 := sub_ne_zero.mpr hq4.symm
  have h1sub1 : 1 - qHalfInv ≠ 0 := fun h ↦ h1sub4 (by
    rw [show 1 - qHalfInv ^ 4 = (1 - qHalfInv) * (1 + qHalfInv + qHalfInv ^ 2 + qHalfInv ^ 3)
      by ring, h, zero_mul])
  have h1sub2 : 1 - qHalfInv ^ 2 ≠ 0 := fun h ↦ h1sub4 (by
    rw [show 1 - qHalfInv ^ 4 = (1 - qHalfInv ^ 2) * (1 + qHalfInv ^ 2) by ring, h, zero_mul])
  field_simp
  ring

/-- Exact rational evaluation of `splitGGPLRatio` at $q = 4$ (`qHalfInv = 1/2`), $m = 1$: $27/5$. -/
theorem splitGGPLRatio_q4_m1_trivial :
    splitGGPLRatio (1 / 2 : ℂ) (trivialSatake 1) (trivialSatake 2) = 27 / 5 := by
  rw [splitGGPLRatio_trivial_one_two (by norm_num)]
  norm_num

/-- Exact rational evaluation of `splitGGPLRatio` at $q = 4$ (`qHalfInv = 1/2`), $m = 2$. -/
theorem splitGGPLRatio_q4_m2_trivial :
    splitGGPLRatio (1 / 2 : ℂ) (trivialSatake 2) (trivialSatake 3) = 19683 / 140 := by
  rw [splitGGPLRatio_eq_div_inv, unitaryGroupDeltaInv_three]
  simp only [splitAdjointOneInv, splitRankinSelbergHalfInv, Fin.prod_univ_two, trivialSatake_apply,
    inv_one, Units.val_one]
  norm_num

private lemma splitGGPLRatio_sqrt_m1_trivial {d : ℝ} (hd : 1 < d) :
    splitGGPLRatio ((Real.sqrt d : ℂ)⁻¹) (trivialSatake 1) (trivialSatake 2) =
      ((Real.sqrt d : ℂ) + 1) ^ 4 / ((d : ℂ) ^ 2 - 1) := by
  have hd0 : 0 < d := lt_trans zero_lt_one hd
  have hs_ne : (Real.sqrt d : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hd0))
  have hs_sq : (Real.sqrt d : ℂ) ^ 2 = (d : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (le_of_lt hd0)
  have hs4 : (Real.sqrt d : ℂ) ^ 4 = (d : ℂ) ^ 2 := by
    linear_combination ((Real.sqrt d : ℂ) ^ 2 + (d : ℂ)) * hs_sq
  have hd2_ne : (d : ℂ) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by
    have hd2 : d ^ 2 = 1 := by exact_mod_cast h
    nlinarith)
  have hinv4_ne : ((Real.sqrt d : ℂ)⁻¹) ^ 4 ≠ 1 := by
    rw [inv_pow, hs4]
    exact fun h ↦ hd2_ne (sub_eq_zero.mpr (inv_eq_one.mp h))
  rw [splitGGPLRatio_trivial_one_two hinv4_ne, div_eq_div_iff (sub_ne_zero.mpr hinv4_ne.symm)
    hd2_ne, ← hs4]
  field_simp [hs_ne]

/-- Exact $\mathbb{Q}(\sqrt{2})$ evaluation of `splitGGPLRatio` at $q = 2$, $m = 1$:
$(17 + 12\sqrt{2}) / 3$. -/
theorem splitGGPLRatio_q2_m1_trivial :
    splitGGPLRatio ((Real.sqrt 2 : ℂ)⁻¹) (trivialSatake 1) (trivialSatake 2) =
      (17 + 12 * (Real.sqrt 2 : ℂ)) / 3 := by
  have hs2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [splitGGPLRatio_sqrt_m1_trivial (by norm_num), Complex.ofReal_ofNat]
  linear_combination (((Real.sqrt 2 : ℂ) ^ 2 + 4 * (Real.sqrt 2 : ℂ) + 8) / 3) * hs2_sq

/-- Exact $\mathbb{Q}(\sqrt{3})$ evaluation of `splitGGPLRatio` at $q = 3$, $m = 1$:
$(7 + 4\sqrt{3}) / 2$. -/
theorem splitGGPLRatio_q3_m1_trivial :
    splitGGPLRatio ((Real.sqrt 3 : ℂ)⁻¹) (trivialSatake 1) (trivialSatake 2) =
      (7 + 4 * (Real.sqrt 3 : ℂ)) / 2 := by
  have hs3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [splitGGPLRatio_sqrt_m1_trivial (by norm_num), Complex.ofReal_ofNat]
  linear_combination (((Real.sqrt 3 : ℂ) ^ 2 + 4 * (Real.sqrt 3 : ℂ) + 9) / 8) * hs3_sq

private lemma inertGGPLRatio_trivial_two_three {qInv : ℂ}
    (h1 : 1 - qInv ≠ 0) (h2 : 1 + qInv ≠ 0) (h3 : 1 + qInv ^ 3 ≠ 0) :
    inertGGPLRatio qInv (trivialSatake 2) (trivialSatake 3) =
      (1 + qInv) ^ 2 * (1 - qInv ^ 2) ^ 3 / ((1 + qInv ^ 3) * (1 - qInv) ^ 4) := by
  rw [inertGGPLRatio_eq_div_inv]
  have hdelta : unitaryGroupDeltaInv qInv⁻¹ (-1) 3 =
      (1 + qInv) * (1 - qInv ^ 2) * (1 + qInv ^ 3) := by
    rw [unitaryGroupDeltaInv_three, inv_inv, inv_pow, inv_inv, inv_pow, inv_inv]
    ring
  have hcard2 : ((Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 < p.2)).card = 1 := by
    decide
  have hcard3 : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2)).card = 3 := by
    decide
  have had2 : inertAdjointOneInv qInv (trivialSatake 2) = (1 - qInv) ^ 2 * (1 - qInv ^ 2) := by
    unfold inertAdjointOneInv
    simp only [trivialSatake_apply, Units.val_one, mul_one, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hcard2]
    ring
  have had3 : inertAdjointOneInv qInv (trivialSatake 3) =
      (1 + qInv) ^ 3 * (1 - qInv ^ 2) ^ 3 := by
    unfold inertAdjointOneInv
    simp only [trivialSatake_apply, Units.val_one, mul_one, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hcard3]
    ring
  have hrs : inertRankinSelbergHalfInv qInv (trivialSatake 2) (trivialSatake 3) =
      (1 - qInv) ^ 6 := by
    unfold inertRankinSelbergHalfInv
    simp only [trivialSatake_apply, Units.val_one, one_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    ring
  have h1subq2 : 1 - qInv ^ 2 ≠ 0 := by
    rw [show 1 - qInv ^ 2 = (1 - qInv) * (1 + qInv) by ring]
    exact mul_ne_zero h1 h2
  rw [had2, had3, hdelta, hrs]
  field_simp [h1, h2, h3, h1subq2]

/-- Exact numerical verification on inert $U_2 \times U_3$ at $q = 2$ (`qInv = 1/2`): $27 / 2$. -/
theorem inertGGPLRatio_q2_m2_trivial :
    inertGGPLRatio (1 / 2 : ℂ) (trivialSatake 2) (trivialSatake 3) = 27 / 2 := by
  rw [inertGGPLRatio_trivial_two_three (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Exact numerical verification on inert $U_2 \times U_3$ at $q = 3$ (`qInv = 1/3`): $128 / 21$. -/
theorem inertGGPLRatio_q3_m2_trivial :
    inertGGPLRatio (1 / 3 : ℂ) (trivialSatake 2) (trivialSatake 3) = 128 / 21 := by
  rw [inertGGPLRatio_trivial_two_three (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Exact numerical verification on inert $U_2 \times U_3$ at $q = 5$ (`qInv = 1/5`): $108 / 35$. -/
theorem inertGGPLRatio_q5_m2_trivial :
    inertGGPLRatio (1 / 5 : ℂ) (trivialSatake 2) (trivialSatake 3) = 108 / 35 := by
  rw [inertGGPLRatio_trivial_two_three (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Explicit **untempered Satake parameter tuple** $(q^{1/2}, 1, \dots, 1) \in
(\mathbb{C}^\times)^{m+1}$ exhibiting a local Rankin–Selberg pole at $s = 1/2$. -/
noncomputable def untemperedPoleSatake (qHalfInv : ℂ) (hq : qHalfInv ≠ 0) (m : ℕ) :
    SatakeParams (m + 1) :=
  Fin.cons (Units.mk0 qHalfInv⁻¹ (inv_ne_zero hq)) (trivialSatake m)

/-- The $0$-th coordinate of `untemperedPoleSatake` coerces to `qHalfInv⁻¹` ($= q^{1/2}$). -/
@[simp]
theorem untemperedPoleSatake_zero (qHalfInv : ℂ) (hq : qHalfInv ≠ 0) (m : ℕ) :
    ((untemperedPoleSatake qHalfInv hq m 0 : ℂˣ) : ℂ) = qHalfInv⁻¹ := rfl

/-- Whenever $0 < \mathrm{qHalfInv} < 1$ ($q > 1$), `untemperedPoleSatake` is not tempered. -/
theorem not_isTempered_untemperedPoleSatake {qHalfInv : ℝ}
    (hq0 : 0 < qHalfInv) (hq1 : qHalfInv < 1) (m : ℕ) :
    ¬ IsTemperedSatake
      (untemperedPoleSatake (qHalfInv : ℂ) (Complex.ofReal_ne_zero.mpr (ne_of_gt hq0)) m) := by
  intro ht
  have h0 := ht 0
  rw [untemperedPoleSatake_zero, norm_inv, Complex.norm_of_nonneg (le_of_lt hq0)] at h0
  linarith [one_lt_inv₀ hq0 |>.mpr hq1]

/-- **Sharpness of temperedness (split Rankin–Selberg pole)**: at $\alpha_0 = q^{1/2}$ and
$\beta_0 = 1$, `splitRankinSelbergHalfInv` vanishes identically (`= 0`). -/
theorem splitRankinSelbergHalfInv_pole {qHalfInv : ℂ} (hq : qHalfInv ≠ 0) (m n : ℕ) :
    splitRankinSelbergHalfInv qHalfInv
      (untemperedPoleSatake qHalfInv hq m) (trivialSatake (n + 1)) = 0 := by
  unfold splitRankinSelbergHalfInv
  refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) ?_
  refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1))) ?_
  rw [untemperedPoleSatake_zero, trivialSatake_apply, Units.val_one, mul_one, inv_mul_cancel₀ hq,
    sub_self, zero_mul]

end ClassicalGroups.UnramifiedBesselRatio.SatakeEulerFactor
