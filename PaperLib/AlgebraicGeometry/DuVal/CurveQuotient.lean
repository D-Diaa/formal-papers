module

public import PaperLib.AlgebraicGeometry.DuVal.Basic

/-!
# Du Val Curve Quotients and Prime-Power Defect Bounds

Local group-theoretic invariants of surface Du Val singularities along singular curves of
threefolds and the Chen--Jiang prime-power defect inequality:

1. **Local fundamental and divisor class group orders (`TauCeti.AffineDynkinType`)**:
   `localFundGroupOrder` ($g_C$, the order of the local fundamental group / binary polyhedral
   group $G_\Gamma \subset \mathrm{SL}_2(\mathbb{C})$) and `localClassGroupOrder` ($j_C$, the
   order of the local Weil divisor class group
   $\mathrm{Cl}(S_\Gamma) \cong G_\Gamma^{\mathrm{ab}}$),
   with divisibility $j_C \mid g_C$, node bound $j_C \le e_C$, and the sharp defect inequality
   $j_C - 1 / j_C \le e_C - 1 / g_C$ (with equality if and only if $\Gamma = A_n$).
2. **Chen--Jiang prime-power defect inequality (`AlgebraicGeometry`)**: monotonicity and
   superadditivity of $n \mapsto n - 1 / n$ on positive integers, finite-product superadditivity,
   and the prime-power factorization bound
   $\sum_{p \mid J} (p^{v_p(J)} - p^{-v_p(J)}) \le \sum_c (j_c - 1 / j_c)$ whenever every
   prime-power factor of $J$ divides some $j_c$
   (in particular whenever $J \mid \mathrm{lcm}_c\, j_c$).

## Main declarations

* `TauCeti.AffineDynkinType.localFundGroupOrder`,
  `TauCeti.AffineDynkinType.two_le_localFundGroupOrder`,
  `TauCeti.AffineDynkinType.localFundGroupOrder_pos`.
* `TauCeti.AffineDynkinType.localClassGroupOrder`,
  `TauCeti.AffineDynkinType.localClassGroupOrder_pos`,
  `TauCeti.AffineDynkinType.localClassGroupOrder_dvd_localFundGroupOrder`,
  `TauCeti.AffineDynkinType.localClassGroupOrder_le_localFundGroupOrder`,
  `TauCeti.AffineDynkinType.localClassGroupOrder_le_nodes`.
* `TauCeti.AffineDynkinType.localClassGroupOrder_sub_inv_le_nodes_sub_inv_fundGroupOrder`,
  `TauCeti.AffineDynkinType.localClassGroupOrder_sub_inv_lt_nodes_sub_inv_fundGroupOrder`,
  `TauCeti.AffineDynkinType.localClassGroupOrder_sub_inv_eq_nodes_sub_inv_fundGroupOrder_iff`.
* `AlgebraicGeometry.sub_inv_nonneg`, `AlgebraicGeometry.sub_inv_strictMono`,
  `AlgebraicGeometry.sub_inv_mono`, `AlgebraicGeometry.sub_inv_add_sub_inv_lt_mul`,
  `AlgebraicGeometry.sub_inv_add_sub_inv_le_mul`,
  `AlgebraicGeometry.sub_inv_add_sub_inv_lt_mul_iff`,
  `AlgebraicGeometry.sum_sub_inv_le_prod_sub_inv`,
  `AlgebraicGeometry.sum_primeFactors_pow_sub_inv_le_sum`,
  `AlgebraicGeometry.sum_primeFactors_pow_sub_inv_le_sum_of_dvd_lcm`,
  `AlgebraicGeometry.exists_nontrivial_duVal_curveQuotient_witnesses`.
-/

@[expose] public section

namespace TauCeti.AffineDynkinType

/-! ### Local fundamental group and Weil divisor class group orders -/

/-- The order $g_\Gamma$ of the local fundamental group (binary polyhedral subgroup of
$\mathrm{SL}_2(\mathbb{C})$) of a Du Val surface singularity of type $\Gamma$:
$n + 1$ for $A_n$, $4m - 8$ for $D_m$, $24$ for $E_6$, $48$ for $E_7$, and $120$ for $E_8$. -/
def localFundGroupOrder : AffineDynkinType → ℕ
  | .A n => n + 1
  | .D m => 4 * m - 8
  | .E6 => 24
  | .E7 => 48
  | .E8 => 120

/-- Definitional unfolding of `TauCeti.AffineDynkinType.localFundGroupOrder`. -/
theorem localFundGroupOrder_def (t : AffineDynkinType) :
    t.localFundGroupOrder =
      match t with
      | .A n => n + 1 | .D m => 4 * m - 8 | .E6 => 24 | .E7 => 48 | .E8 => 120 := (rfl)

/-- Local fundamental group order of `A n`. -/
@[simp] theorem localFundGroupOrder_A (n : ℕ) : (A n).localFundGroupOrder = n + 1 := (rfl)

/-- Local fundamental group order of `D m`. -/
@[simp] theorem localFundGroupOrder_D (m : ℕ) : (D m).localFundGroupOrder = 4 * m - 8 := (rfl)

/-- Local fundamental group order of `E6`. -/
@[simp] theorem localFundGroupOrder_E6 : E6.localFundGroupOrder = 24 := (rfl)

/-- Local fundamental group order of `E7`. -/
@[simp] theorem localFundGroupOrder_E7 : E7.localFundGroupOrder = 48 := (rfl)

/-- Local fundamental group order of `E8`. -/
@[simp] theorem localFundGroupOrder_E8 : E8.localFundGroupOrder = 120 := (rfl)

/-- Every valid affine simply-laced Dynkin type has local fundamental group order at least `2`. -/
theorem two_le_localFundGroupOrder {t : AffineDynkinType} (ht : t.Valid) :
    2 ≤ t.localFundGroupOrder := by
  cases t <;> simp at ht ⊢ <;> omega

/-- Every valid affine simply-laced Dynkin type has strictly positive local fundamental group
order. -/
theorem localFundGroupOrder_pos {t : AffineDynkinType} (ht : t.Valid) :
    0 < t.localFundGroupOrder := by
  have h := two_le_localFundGroupOrder ht
  omega

/-- The order $j_\Gamma$ of the local Weil divisor class group (abelianization of the local
fundamental group) of a Du Val surface singularity of type $\Gamma$:
$n + 1$ for $A_n$, $4$ for $D_m$, $3$ for $E_6$, $2$ for $E_7$, and $1$ for $E_8$. -/
def localClassGroupOrder : AffineDynkinType → ℕ
  | .A n => n + 1
  | .D _ => 4
  | .E6 => 3
  | .E7 => 2
  | .E8 => 1

/-- Definitional unfolding of `TauCeti.AffineDynkinType.localClassGroupOrder`. -/
theorem localClassGroupOrder_def (t : AffineDynkinType) :
    t.localClassGroupOrder =
      match t with
      | .A n => n + 1 | .D _ => 4 | .E6 => 3 | .E7 => 2 | .E8 => 1 := (rfl)

/-- Local Weil divisor class group order of `A n`. -/
@[simp] theorem localClassGroupOrder_A (n : ℕ) : (A n).localClassGroupOrder = n + 1 := (rfl)

/-- Local Weil divisor class group order of `D m`. -/
@[simp] theorem localClassGroupOrder_D (m : ℕ) : (D m).localClassGroupOrder = 4 := (rfl)

/-- Local Weil divisor class group order of `E6`. -/
@[simp] theorem localClassGroupOrder_E6 : E6.localClassGroupOrder = 3 := (rfl)

/-- Local Weil divisor class group order of `E7`. -/
@[simp] theorem localClassGroupOrder_E7 : E7.localClassGroupOrder = 2 := (rfl)

/-- Local Weil divisor class group order of `E8`. -/
@[simp] theorem localClassGroupOrder_E8 : E8.localClassGroupOrder = 1 := (rfl)

/-- Every affine simply-laced Dynkin type has strictly positive local Weil divisor class group
order. -/
theorem localClassGroupOrder_pos (t : AffineDynkinType) : 0 < t.localClassGroupOrder := by
  cases t <;> simp

/-- The local Weil divisor class group order divides the local fundamental group order. -/
theorem localClassGroupOrder_dvd_localFundGroupOrder (t : AffineDynkinType) :
    t.localClassGroupOrder ∣ t.localFundGroupOrder := by
  cases t with
  | A n => exact dvd_refl _
  | D m =>
    refine ⟨m - 2, ?_⟩
    simp only [localFundGroupOrder_D, localClassGroupOrder_D]
    omega
  | E6 => decide
  | E7 => decide
  | E8 => decide

/-- For every valid affine simply-laced Dynkin type, the local Weil divisor class group order is
at most the local fundamental group order. -/
theorem localClassGroupOrder_le_localFundGroupOrder {t : AffineDynkinType} (ht : t.Valid) :
    t.localClassGroupOrder ≤ t.localFundGroupOrder :=
  Nat.le_of_dvd (localFundGroupOrder_pos ht) (localClassGroupOrder_dvd_localFundGroupOrder t)

/-- For every valid affine simply-laced Dynkin type, the local Weil divisor class group order is
at most `t.nodes` ($e_\Gamma$). -/
theorem localClassGroupOrder_le_nodes {t : AffineDynkinType} (ht : t.Valid) :
    t.localClassGroupOrder ≤ t.nodes := by
  cases t <;> simp at ht ⊢; omega

/-! ### Comparison between class-group defect and resolution-node defect -/

/-- For every valid Du Val type except `A n`, the strict defect inequality
$j_\Gamma - 1 / j_\Gamma < e_\Gamma - 1 / g_\Gamma$ holds. -/
theorem localClassGroupOrder_sub_inv_lt_nodes_sub_inv_fundGroupOrder
    {t : AffineDynkinType} (ht : t.Valid) (hA : ∀ n, t ≠ .A n) :
    (t.localClassGroupOrder : ℚ) - 1 / (t.localClassGroupOrder : ℚ) <
      (t.nodes : ℚ) - 1 / (t.localFundGroupOrder : ℚ) := by
  cases t with
  | A n => exact False.elim (hA n rfl)
  | D m =>
    simp only [valid_D] at ht
    simp only [localClassGroupOrder_D, nodes_D, localFundGroupOrder_D]
    have h4m : ((4 * m - 8 : ℕ) : ℚ) = 4 * (m : ℚ) - 8 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hm : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast ht
    have hpos : (0 : ℚ) < 4 * (m : ℚ) - 8 := by linarith
    rw [h4m]
    push_cast
    have hinv : 1 / (4 * (m : ℚ) - 8) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  | E6 | E7 | E8 =>
    simp
    norm_num

/-- For every valid Du Val type, $j_\Gamma - 1 / j_\Gamma \le e_\Gamma - 1 / g_\Gamma$. -/
theorem localClassGroupOrder_sub_inv_le_nodes_sub_inv_fundGroupOrder
    {t : AffineDynkinType} (ht : t.Valid) :
    (t.localClassGroupOrder : ℚ) - 1 / (t.localClassGroupOrder : ℚ) ≤
      (t.nodes : ℚ) - 1 / (t.localFundGroupOrder : ℚ) := by
  cases t with
  | A n => simp
  | D _ | E6 | E7 | E8 =>
    exact (localClassGroupOrder_sub_inv_lt_nodes_sub_inv_fundGroupOrder ht (by simp)).le

/-- Equality $j_\Gamma - 1 / j_\Gamma = e_\Gamma - 1 / g_\Gamma$ holds for a valid Du Val type
if and only if $\Gamma = A_n$ for some $n$. -/
theorem localClassGroupOrder_sub_inv_eq_nodes_sub_inv_fundGroupOrder_iff
    {t : AffineDynkinType} (ht : t.Valid) :
    (t.localClassGroupOrder : ℚ) - 1 / (t.localClassGroupOrder : ℚ) =
        (t.nodes : ℚ) - 1 / (t.localFundGroupOrder : ℚ) ↔
      ∃ n, t = .A n := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ by subst hn; simp⟩
  by_contra hnot
  have hlt := localClassGroupOrder_sub_inv_lt_nodes_sub_inv_fundGroupOrder ht
    (fun n hn ↦ hnot ⟨n, hn⟩)
  exact hlt.ne h

end TauCeti.AffineDynkinType

namespace AlgebraicGeometry

/-! ### Chen--Jiang arithmetic prime-power defect inequality -/

section PrimePowerDefect

/-- For every `a ≥ 1`, `(a : ℚ) - 1 / a ≥ 0`. -/
theorem sub_inv_nonneg {a : ℕ} (ha : 1 ≤ a) : (0 : ℚ) ≤ (a : ℚ) - 1 / (a : ℚ) := by
  have ha1 : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  have hinv : 1 / (a : ℚ) ≤ 1 := div_le_one_of_le₀ ha1 (by positivity)
  linarith

/-- Strict monotonicity of `a ↦ (a : ℚ) - 1 / a` on positive integers. -/
theorem sub_inv_strictMono {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    (a : ℚ) - 1 / (a : ℚ) < (b : ℚ) - 1 / (b : ℚ) := by
  have haq : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have habq : (a : ℚ) < (b : ℚ) := by exact_mod_cast hab
  have hinv : 1 / (b : ℚ) < 1 / (a : ℚ) := one_div_lt_one_div_of_lt haq habq
  linarith

/-- Monotonicity of `a ↦ (a : ℚ) - 1 / a` on positive integers. -/
theorem sub_inv_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a : ℚ) - 1 / (a : ℚ) ≤ (b : ℚ) - 1 / (b : ℚ) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (sub_inv_strictMono ha hlt).le

/-- Strict superadditivity of `a ↦ (a : ℚ) - 1 / a` for integers `a, b ≥ 2`. -/
theorem sub_inv_add_sub_inv_lt_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (a : ℚ) - 1 / (a : ℚ) + ((b : ℚ) - 1 / (b : ℚ)) <
      (a * b : ℚ) - 1 / (a * b : ℚ) := by
  have haq : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  have hbq : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
  have hprod : (0 : ℚ) ≤ ((a : ℚ) - 1) * ((b : ℚ) - 1) - 1 := by nlinarith
  have hrec : 1 / ((a : ℚ) * (b : ℚ)) < 1 / (a : ℚ) + 1 / (b : ℚ) := by
    have hpos : (0 : ℚ) < (a : ℚ) * (b : ℚ) := by positivity
    rw [one_div_add_one_div (by positivity) (by positivity), div_lt_div_iff_of_pos_right hpos]
    linarith
  linarith

/-- Superadditivity of `a ↦ (a : ℚ) - 1 / a` on positive integers `a, b ≥ 1`. -/
theorem sub_inv_add_sub_inv_le_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a : ℚ) - 1 / (a : ℚ) + ((b : ℚ) - 1 / (b : ℚ)) ≤
      (a * b : ℚ) - 1 / (a * b : ℚ) := by
  rcases eq_or_lt_of_le ha with rfl | ha2
  · simp
  rcases eq_or_lt_of_le hb with rfl | hb2
  · simp
  exact (sub_inv_add_sub_inv_lt_mul ha2 hb2).le

/-- Characterization of strict superadditivity of `a ↦ (a : ℚ) - 1 / a` on positive integers. -/
theorem sub_inv_add_sub_inv_lt_mul_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a : ℚ) - 1 / (a : ℚ) + ((b : ℚ) - 1 / (b : ℚ)) <
        (a * b : ℚ) - 1 / (a * b : ℚ) ↔
      2 ≤ a ∧ 2 ≤ b := by
  refine ⟨fun h ↦ ?_, fun ⟨ha2, hb2⟩ ↦ sub_inv_add_sub_inv_lt_mul ha2 hb2⟩
  by_contra hnot
  rcases Nat.eq_or_lt_of_le ha with rfl | ha2
  · simp at h
  rcases Nat.eq_or_lt_of_le hb with rfl | hb2
  · simp at h
  exact hnot ⟨ha2, hb2⟩

/-- Finite-product superadditivity of `a ↦ (a : ℚ) - 1 / a` on positive-integer families. -/
theorem sum_sub_inv_le_prod_sub_inv {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 1 ≤ f i) :
    ∑ i ∈ s, ((f i : ℚ) - 1 / (f i : ℚ)) ≤
      ((∏ i ∈ s, f i : ℕ) : ℚ) - 1 / ((∏ i ∈ s, f i : ℕ) : ℚ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has]
    have ha : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, 1 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod : 1 ≤ ∏ i ∈ s, f i := Finset.one_le_prod hs
    calc
      (f a : ℚ) - 1 / (f a : ℚ) + ∑ i ∈ s, ((f i : ℚ) - 1 / (f i : ℚ))
        ≤ (f a : ℚ) - 1 / (f a : ℚ) +
            (((∏ i ∈ s, f i : ℕ) : ℚ) - 1 / ((∏ i ∈ s, f i : ℕ) : ℚ)) := by
          gcongr; exact ih hs
      _ ≤ ((f a * ∏ i ∈ s, f i : ℕ) : ℚ) - 1 / ((f a * ∏ i ∈ s, f i : ℕ) : ℚ) := by
          simpa [Nat.cast_mul] using sub_inv_add_sub_inv_le_mul ha hprod

private lemma coprime_finset_prod_dvd {ι : Type*} (s : Finset ι) (f : ι → ℕ) {n : ℕ}
    (hcop : (s : Set ι).Pairwise fun x y ↦ Nat.Coprime (f x) (f y))
    (hdvd : ∀ x ∈ s, f x ∣ n) : (∏ x ∈ s, f x) ∣ n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have hs_cop : (s : Set ι).Pairwise fun x y ↦ Nat.Coprime (f x) (f y) :=
      hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have ha_cop : Nat.Coprime (f a) (∏ x ∈ s, f x) :=
      Nat.Coprime.prod_right fun x hx ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hx) (fun h ↦ has (h ▸ hx))
    exact ha_cop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih hs_cop fun x hx ↦ hdvd x (Finset.mem_insert_of_mem hx))

private lemma prime_pow_exists_dvd_of_dvd_lcm {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ x ∈ s, 1 ≤ f x) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hdvd : p ^ k ∣ s.lcm f) : ∃ x ∈ s, p ^ k ∣ f x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.lcm_empty] at hdvd
    have hgt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
    exact False.elim (hgt.not_ge (Nat.le_of_dvd one_pos hdvd))
  | @insert a s has ih =>
    rw [Finset.lcm_insert] at hdvd
    have ha : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have ha_ne : f a ≠ 0 := Nat.ne_of_gt ha
    have hs : ∀ x ∈ s, 1 ≤ f x := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    by_cases hfa : p ^ k ∣ f a
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    by_cases hsl : p ^ k ∣ s.lcm f
    · obtain ⟨x, hx, hfx⟩ := ih hs hsl
      exact ⟨x, Finset.mem_insert_of_mem hx, hfx⟩
    exfalso
    have hsl_ne : s.lcm f ≠ 0 := (Finset.lcm_ne_zero_iff).mpr fun x hx ↦ Nat.ne_of_gt (hs x hx)
    have hfa_lt : (f a).factorization p < k := by
      rwa [← not_le, ← hp.pow_dvd_iff_le_factorization ha_ne]
    have hsl_lt : (s.lcm f).factorization p < k := by
      rwa [← not_le, ← hp.pow_dvd_iff_le_factorization hsl_ne]
    let M : ℕ := p ^ (k - 1) * (ordCompl[p] (f a) * ordCompl[p] (s.lcm f))
    have hM_fa : f a ∣ M := by
      have h1 : ordProj[p] (f a) ∣ p ^ (k - 1) := Nat.pow_dvd_pow p (by omega)
      have h2 : ordCompl[p] (f a) ∣ ordCompl[p] (f a) * ordCompl[p] (s.lcm f) :=
        dvd_mul_right _ _
      simpa only [Nat.ordProj_mul_ordCompl_eq_self] using mul_dvd_mul h1 h2
    have hM_sl : s.lcm f ∣ M := by
      have h1 : ordProj[p] (s.lcm f) ∣ p ^ (k - 1) := Nat.pow_dvd_pow p (by omega)
      have h2 : ordCompl[p] (s.lcm f) ∣ ordCompl[p] (f a) * ordCompl[p] (s.lcm f) :=
        dvd_mul_left _ _
      simpa only [Nat.ordProj_mul_ordCompl_eq_self] using mul_dvd_mul h1 h2
    have hpk_M : p ^ k ∣ M := hdvd.trans (lcm_dvd hM_fa hM_sl)
    have hpow : p ^ k = p ^ (k - 1) * p := by
      conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ]
    rw [hpow] at hpk_M
    have hp_dvd : p ∣ ordCompl[p] (f a) * ordCompl[p] (s.lcm f) :=
      (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (k - 1))).mp hpk_M
    rcases hp.dvd_mul.mp hp_dvd with h | h
    · exact Nat.not_dvd_ordCompl hp ha_ne h
    · exact Nat.not_dvd_ordCompl hp hsl_ne h

/-- Chen--Jiang prime-power defect inequality: if every maximal prime-power factor
$p^{v_p(J)}$ of $J$ divides at least one $j_c$, then
$$\sum_{p \mid J} \left(p^{v_p(J)} - \frac{1}{p^{v_p(J)}}\right) \le
  \sum_{c=0}^{m-1} \left(j_c - \frac{1}{j_c}\right).$$ -/
theorem sum_primeFactors_pow_sub_inv_le_sum {m : ℕ} (j : Fin m → ℕ) (hj : ∀ c, 1 ≤ j c)
    {J : ℕ} (hdvd : ∀ p ∈ J.primeFactors, ∃ c, p ^ J.factorization p ∣ j c) :
    ∑ p ∈ J.primeFactors, ((p : ℚ) ^ J.factorization p - 1 / ((p : ℚ) ^ J.factorization p)) ≤
      ∑ c : Fin m, ((j c : ℚ) - 1 / (j c : ℚ)) := by
  classical
  let φ : {p : ℕ // p ∈ J.primeFactors} → Fin m := fun p ↦ Classical.choose (hdvd p.1 p.2)
  have hφ : ∀ p : {p : ℕ // p ∈ J.primeFactors}, p.1 ^ J.factorization p.1 ∣ j (φ p) :=
    fun p ↦ Classical.choose_spec (hdvd p.1 p.2)
  have hsum_eq :
      ∑ p ∈ J.primeFactors,
          ((p : ℚ) ^ J.factorization p - 1 / ((p : ℚ) ^ J.factorization p)) =
        ∑ c : Fin m, ∑ p ∈ J.primeFactors.attach with φ p = c,
          ((p.1 : ℚ) ^ J.factorization p.1 - 1 / ((p.1 : ℚ) ^ J.factorization p.1)) := by
    rw [← Finset.sum_attach J.primeFactors
      (fun p ↦ (p : ℚ) ^ J.factorization p - 1 / ((p : ℚ) ^ J.factorization p))]
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [hsum_eq]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  let S_c := J.primeFactors.attach.filter (fun p ↦ φ p = c)
  have hS_pos : ∀ p ∈ S_c, 1 ≤ p.1 ^ J.factorization p.1 := fun p _ ↦
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors p.2).pos
  have hS_prod_le := sum_sub_inv_le_prod_sub_inv S_c (fun p ↦ p.1 ^ J.factorization p.1) hS_pos
  have hS_cop : (S_c : Set {p : ℕ // p ∈ J.primeFactors}).Pairwise
      fun p q ↦ Nat.Coprime (p.1 ^ J.factorization p.1) (q.1 ^ J.factorization q.1) := by
    intro p _ q _ hpq
    have hpq_val : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.2)
      (Nat.prime_of_mem_primeFactors q.2)).mpr hpq_val).pow _ _
  have hS_dvd : (∏ p ∈ S_c, p.1 ^ J.factorization p.1) ∣ j c := by
    refine coprime_finset_prod_dvd S_c (fun p ↦ p.1 ^ J.factorization p.1) hS_cop fun p hp ↦ ?_
    have hmem : φ p = c := (Finset.mem_filter.mp hp).2
    simpa only [hmem] using hφ p
  have hP_pos : 1 ≤ ∏ p ∈ S_c, p.1 ^ J.factorization p.1 := Finset.one_le_prod hS_pos
  have hP_le : ∏ p ∈ S_c, p.1 ^ J.factorization p.1 ≤ j c := Nat.le_of_dvd (hj c) hS_dvd
  calc
    ∑ p ∈ S_c, ((p.1 : ℚ) ^ J.factorization p.1 - 1 / ((p.1 : ℚ) ^ J.factorization p.1))
      ≤ ((∏ p ∈ S_c, p.1 ^ J.factorization p.1 : ℕ) : ℚ) -
          1 / ((∏ p ∈ S_c, p.1 ^ J.factorization p.1 : ℕ) : ℚ) := by
        simpa only [Nat.cast_pow] using hS_prod_le
    _ ≤ (j c : ℚ) - 1 / (j c : ℚ) := sub_inv_mono hP_pos hP_le

/-- Chen--Jiang prime-power defect inequality for any divisor `J` of `Finset.univ.lcm j`. -/
theorem sum_primeFactors_pow_sub_inv_le_sum_of_dvd_lcm {m : ℕ} (j : Fin m → ℕ)
    (hj : ∀ c, 1 ≤ j c) {J : ℕ} (hJlcm : J ∣ Finset.univ.lcm j) :
    ∑ p ∈ J.primeFactors, ((p : ℚ) ^ J.factorization p - 1 / ((p : ℚ) ^ J.factorization p)) ≤
      ∑ c : Fin m, ((j c : ℚ) - 1 / (j c : ℚ)) := by
  refine sum_primeFactors_pow_sub_inv_le_sum j hj fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hJ_ne : J ≠ 0 := fun h ↦ by simp [h] at hp
  have hk_pos : 1 ≤ J.factorization p :=
    hp_prime.factorization_pos_of_dvd hJ_ne (Nat.dvd_of_mem_primeFactors hp)
  have hpow_dvd : p ^ J.factorization p ∣ Finset.univ.lcm j :=
    (Nat.ordProj_dvd J p).trans hJlcm
  obtain ⟨c, _, hc⟩ := prime_pow_exists_dvd_of_dvd_lcm Finset.univ j (fun c _ ↦ hj c)
    hp_prime hk_pos hpow_dvd
  exact ⟨c, hc⟩

end PrimePowerDefect

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity and sharpness witnesses for Du Val curve quotient invariants and the Chen--Jiang
prime-power defect inequality:
* valid types `A 1`, `D 4`, `E6`, `E7`, `E8` realize exact `(e_C, g_C, j_C)` triples, with
  equality at `A 1` and strict inequality for `D 4`, `E6`, `E7`, `E8`;
* invalid types `A 0` and `D 3` fail validity, and `D 2` violates `0 < g_C` and `j_C ≤ e_C`;
* `J = 6` with `j = ![2, 3]` realizes strict Chen--Jiang superadditivity
  `(2 - 1/2) + (3 - 1/3) < 6 - 1/6`. -/
theorem exists_nontrivial_duVal_curveQuotient_witnesses :
    ((TauCeti.AffineDynkinType.A 1).Valid ∧
      (TauCeti.AffineDynkinType.A 1).nodes = 2 ∧
      (TauCeti.AffineDynkinType.A 1).localFundGroupOrder = 2 ∧
      (TauCeti.AffineDynkinType.A 1).localClassGroupOrder = 2 ∧
      ((TauCeti.AffineDynkinType.A 1).localClassGroupOrder : ℚ) -
          1 / ((TauCeti.AffineDynkinType.A 1).localClassGroupOrder : ℚ) =
        ((TauCeti.AffineDynkinType.A 1).nodes : ℚ) -
          1 / ((TauCeti.AffineDynkinType.A 1).localFundGroupOrder : ℚ)) ∧
    ((TauCeti.AffineDynkinType.D 4).Valid ∧
      (TauCeti.AffineDynkinType.D 4).nodes = 5 ∧
      (TauCeti.AffineDynkinType.D 4).localFundGroupOrder = 8 ∧
      (TauCeti.AffineDynkinType.D 4).localClassGroupOrder = 4 ∧
      ((TauCeti.AffineDynkinType.D 4).localClassGroupOrder : ℚ) -
          1 / ((TauCeti.AffineDynkinType.D 4).localClassGroupOrder : ℚ) <
        ((TauCeti.AffineDynkinType.D 4).nodes : ℚ) -
          1 / ((TauCeti.AffineDynkinType.D 4).localFundGroupOrder : ℚ)) ∧
    (TauCeti.AffineDynkinType.E6.Valid ∧
      TauCeti.AffineDynkinType.E6.nodes = 7 ∧
      TauCeti.AffineDynkinType.E6.localFundGroupOrder = 24 ∧
      TauCeti.AffineDynkinType.E6.localClassGroupOrder = 3 ∧
      (TauCeti.AffineDynkinType.E6.localClassGroupOrder : ℚ) -
          1 / (TauCeti.AffineDynkinType.E6.localClassGroupOrder : ℚ) <
        (TauCeti.AffineDynkinType.E6.nodes : ℚ) -
          1 / (TauCeti.AffineDynkinType.E6.localFundGroupOrder : ℚ)) ∧
    (TauCeti.AffineDynkinType.E7.Valid ∧
      TauCeti.AffineDynkinType.E7.nodes = 8 ∧
      TauCeti.AffineDynkinType.E7.localFundGroupOrder = 48 ∧
      TauCeti.AffineDynkinType.E7.localClassGroupOrder = 2 ∧
      (TauCeti.AffineDynkinType.E7.localClassGroupOrder : ℚ) -
          1 / (TauCeti.AffineDynkinType.E7.localClassGroupOrder : ℚ) <
        (TauCeti.AffineDynkinType.E7.nodes : ℚ) -
          1 / (TauCeti.AffineDynkinType.E7.localFundGroupOrder : ℚ)) ∧
    (TauCeti.AffineDynkinType.E8.Valid ∧
      TauCeti.AffineDynkinType.E8.nodes = 9 ∧
      TauCeti.AffineDynkinType.E8.localFundGroupOrder = 120 ∧
      TauCeti.AffineDynkinType.E8.localClassGroupOrder = 1 ∧
      (TauCeti.AffineDynkinType.E8.localClassGroupOrder : ℚ) -
          1 / (TauCeti.AffineDynkinType.E8.localClassGroupOrder : ℚ) <
        (TauCeti.AffineDynkinType.E8.nodes : ℚ) -
          1 / (TauCeti.AffineDynkinType.E8.localFundGroupOrder : ℚ)) ∧
    (¬ (TauCeti.AffineDynkinType.A 0).Valid ∧
      ¬ (TauCeti.AffineDynkinType.D 3).Valid ∧
      (TauCeti.AffineDynkinType.A 0).localFundGroupOrder < 2 ∧
      (TauCeti.AffineDynkinType.D 2).localFundGroupOrder = 0 ∧
      (TauCeti.AffineDynkinType.D 2).nodes <
        (TauCeti.AffineDynkinType.D 2).localClassGroupOrder) ∧
    (∑ p ∈ (6 : ℕ).primeFactors,
        ((p : ℚ) ^ (6 : ℕ).factorization p - 1 / ((p : ℚ) ^ (6 : ℕ).factorization p)) <
      (6 : ℚ) - 1 / (6 : ℚ)) := by
  refine ⟨⟨by simp, rfl, rfl, rfl, by simp⟩,
    ⟨by simp, rfl, rfl, rfl, by simp; norm_num⟩,
    ⟨by simp, rfl, rfl, rfl, by simp; norm_num⟩,
    ⟨by simp, rfl, rfl, rfl, by simp; norm_num⟩,
    ⟨by simp, rfl, rfl, rfl, by simp; norm_num⟩,
    ⟨by simp, by simp, by simp, by simp, by simp⟩, ?_⟩
  have h6 : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    rfl
  have hf : (6 : ℕ).factorization = Finsupp.single 2 1 + Finsupp.single 3 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.prime_two.factorization, Nat.prime_three.factorization]
  rw [h6, Finset.sum_pair (by decide), hf]
  simp
  norm_num

end Witnesses

end AlgebraicGeometry
