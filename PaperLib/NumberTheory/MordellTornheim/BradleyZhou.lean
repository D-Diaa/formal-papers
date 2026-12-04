module

public import PaperLib.NumberTheory.MordellTornheim.DirichletSeries

/-!
# Higher-Depth Mordell--Tornheim Multiple Zeta Values and Bradley--Zhou Theorem

This module defines higher-depth positive-integer Mordell--Tornheim multiple zeta values
$\zeta_{\mathrm{MT}}(k_1, \dots, k_{r-1}; k_r)$ for $r \ge 2$ and proves their unconditional
absolute summability, depth-$2$ and depth-$3$ evaluations (including Tornheim's explicit
double-zeta expansion), and the Bradley--Zhou theorem that every positive-integer
Mordell--Tornheim multiple zeta value is an explicit $\mathbb{Z}_{\ge 0}$-linear combination of
convergent Euler--Zagier multiple zeta values of weight $k_1 + \cdots + k_r$ and hence belongs to
`MultipleZeta.mzvSubalgebra` $\mathcal{Z} \subseteq \mathbb{R}$.

## Main declarations

- `MultipleZeta.mordellTornheimMZV`, `MultipleZeta.mordellTornheimMZV_def`,
  `MultipleZeta.mordellTornheimMZV_eq_tsum`, `MultipleZeta.mordellTornheimMZV_of_length_lt_two`,
  `MultipleZeta.mordellTornheimMZV_of_exists_zero`, `MultipleZeta.summable_mordellTornheimMZV`:
  higher-depth positive-integer Mordell--Tornheim multiple zeta values and unconditional
  summability.
- `MultipleZeta.mordellTornheimMZV_pair`, `MultipleZeta.ofReal_mordellTornheimMZV_triple`,
  `MultipleZeta.mordellTornheimMZV_triple_eq_sum_mzv`,
  `MultipleZeta.mordellTornheimMZV_eq_sum_mzv_of_admissible`,
  `MultipleZeta.mordellTornheimMZV_mem_mzvSubalgebra`: depth-$2$ and depth-$3$ evaluations,
  Tornheim's double-zeta expansion, and the Bradley--Zhou theorem
  $\zeta_{\mathrm{MT}}(k_1, \dots, k_{r-1}; k_r) \in \mathcal{Z}$.
-/

@[expose] public section

namespace MultipleZeta

open Filter Finset
open scoped Topology

section HigherDepthMZV

/-- The higher-depth Mordell--Tornheim multiple zeta value
$\zeta_{\mathrm{MT}}(k_1, \dots, k_{r-1}; k_r) =
\sum_{n_1, \dots, n_{r-1} \ge 1}
\frac{1}{n_1^{k_1} \cdots n_{r-1}^{k_{r-1}} (n_1 + \cdots + n_{r-1})^{k_r}}$
for $r = \mathrm{length}(k) \ge 2$ and positive integer entries $k_j \ge 1$ (totalized to $0$ when
`k.length < 2` or some entry is `0`). -/
noncomputable def mordellTornheimMZV (k : List ℕ) : ℝ :=
  if hk : 2 ≤ k.length ∧ ∀ c ∈ k, 1 ≤ c then
    ∑' n : Fin (k.length - 1) → ℕ,
      (∏ j : Fin (k.length - 1), 1 / ((n j + 1 : ℝ) ^ k[j.1]'(by omega))) *
        (1 / ((∑ j : Fin (k.length - 1), (n j + 1 : ℝ)) ^ k[k.length - 1]'(by omega)))
  else 0

/-- Definitional expansion of `MultipleZeta.mordellTornheimMZV`. -/
lemma mordellTornheimMZV_def (k : List ℕ) :
    mordellTornheimMZV k = if hk : 2 ≤ k.length ∧ ∀ c ∈ k, 1 ≤ c then
      ∑' n : Fin (k.length - 1) → ℕ,
        (∏ j : Fin (k.length - 1), 1 / ((n j + 1 : ℝ) ^ k[j.1]'(by omega))) *
          (1 / ((∑ j : Fin (k.length - 1), (n j + 1 : ℝ)) ^ k[k.length - 1]'(by omega)))
    else 0 := rfl

/-- Explicit series expansion of `MultipleZeta.mordellTornheimMZV` on admissible weight tuples
with length $\ge 2$ and positive entries. -/
theorem mordellTornheimMZV_eq_tsum {k : List ℕ} (hlen : 2 ≤ k.length) (hk : ∀ c ∈ k, 1 ≤ c) :
    mordellTornheimMZV k = ∑' n : Fin (k.length - 1) → ℕ,
      (∏ j : Fin (k.length - 1), 1 / ((n j + 1 : ℝ) ^ k[j.1]'(by omega))) *
        (1 / ((∑ j : Fin (k.length - 1), (n j + 1 : ℝ)) ^ k[k.length - 1]'(by omega))) := by
  rw [mordellTornheimMZV_def, dite_eq_left ⟨hlen, hk⟩]

/-- Totalization of `MultipleZeta.mordellTornheimMZV` when `k.length < 2`. -/
theorem mordellTornheimMZV_of_length_lt_two {k : List ℕ} (hk : k.length < 2) :
    mordellTornheimMZV k = 0 := by rw [mordellTornheimMZV_def, dite_eq_right (by omega)]

/-- Totalization of `MultipleZeta.mordellTornheimMZV` when some entry of `k` is zero. -/
theorem mordellTornheimMZV_of_exists_zero {k : List ℕ} (hk : ¬ ∀ c ∈ k, 1 ≤ c) :
    mordellTornheimMZV k = 0 := by rw [mordellTornheimMZV_def, dite_eq_right (fun h ↦ hk h.2)]

private lemma summable_shift_nat_rpow_of_lt' {p : ℝ} (hp : p < -1) :
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ p) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)).congr fun _ ↦ by push_cast; rfl

private lemma list_getElem_congr {l : List ℕ} {a b : ℕ} (ha : a < l.length) (hb : b < l.length)
    (h : a = b) : l[a] = l[b] := by subst h; rfl

private lemma list_getElem_dropLast (l : List ℕ) (i : ℕ) (h : i < l.dropLast.length) :
    l.dropLast[i] = l[i]'(by simp at h; omega) := by
  simp only [List.dropLast_eq_take, List.getElem_take]

private def HybridDomain (p q : ℕ) : Type :=
  {x : (Fin p → ℕ) × (Fin q → ℕ) //
    StrictMono x.2 ∧ ∀ h : 0 < q, ∑ i : Fin p, (x.1 i + 1) < x.2 ⟨0, h⟩ + 1}

private def hybridDomainCast {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    HybridDomain p₁ q₁ ≃ HybridDomain p₂ q₂ where
  toFun x := ⟨(fun i ↦ x.1.1 (i.cast hp.symm), fun l ↦ x.1.2 (l.cast hq.symm)),
    fun _ _ hij ↦ x.2.1 hij, fun h ↦ by
      change ∑ i : Fin p₂, (x.1.1 (i.cast hp.symm) + 1) < x.1.2 ((⟨0, h⟩ : Fin q₂).cast hq.symm) + 1
      rw [show (⟨0, h⟩ : Fin q₂).cast hq.symm = ⟨0, hq ▸ h⟩ from Fin.ext rfl,
        show ∑ i : Fin p₂, (x.1.1 (i.cast hp.symm) + 1) = ∑ i : Fin p₁, (x.1.1 i + 1) by
          simpa only [finCongr_apply] using (finCongr hp.symm).sum_comp (fun i ↦ x.1.1 i + 1)]
      exact x.2.2 (hq ▸ h)⟩
  invFun y := ⟨(fun i ↦ y.1.1 (i.cast hp), fun l ↦ y.1.2 (l.cast hq)),
    fun _ _ hij ↦ y.2.1 hij, fun h ↦ by
      change ∑ i : Fin p₁, (y.1.1 (i.cast hp) + 1) < y.1.2 ((⟨0, h⟩ : Fin q₁).cast hq) + 1
      rw [show (⟨0, h⟩ : Fin q₁).cast hq = ⟨0, hq.symm ▸ h⟩ from Fin.ext rfl,
        show ∑ i : Fin p₁, (y.1.1 (i.cast hp) + 1) = ∑ i : Fin p₂, (y.1.1 i + 1) by
          simpa only [finCongr_apply] using (finCongr hp).sum_comp (fun i ↦ y.1.1 i + 1)]
      exact y.2.2 (hq.symm ▸ h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def hybridNilEquiv (p : ℕ) : HybridDomain p 0 ≃ (Fin p → ℕ) where
  toFun x := x.1.1
  invFun n := ⟨(n, Fin.elim0), fun i ↦ i.elim0, fun h ↦ absurd h (lt_irrefl 0)⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (funext fun i ↦ i.elim0))
  right_inv _ := rfl

private noncomputable def hybridMTTerm (a : List ℕ) (b₀ : ℕ) (b : List ℕ)
    (x : HybridDomain a.length b.length) : ℝ :=
  (∏ j : Fin a.length, 1 / ((x.1.1 j + 1 : ℝ) ^ a[j.1])) *
    (1 / ((∑ j : Fin a.length, (x.1.1 j + 1 : ℝ)) ^ b₀)) *
    (∏ i : Fin b.length, 1 / ((x.1.2 i + 1 : ℝ) ^ b[i.1]))

private noncomputable def hybridMTTermNil (a : List ℕ) (b₀ : ℕ) (n : Fin a.length → ℕ) : ℝ :=
  (∏ j : Fin a.length, 1 / ((n j + 1 : ℝ) ^ a[j.1])) *
    (1 / ((∑ j : Fin a.length, (n j + 1 : ℝ)) ^ b₀))

private lemma hybridMTTerm_nonneg (a : List ℕ) (b₀ : ℕ) (b : List ℕ)
    (x : HybridDomain a.length b.length) : 0 ≤ hybridMTTerm a b₀ b x := by
  dsimp [hybridMTTerm]; positivity

private lemma hybridMTTermNil_nonneg (a : List ℕ) (b₀ : ℕ) (n : Fin a.length → ℕ) :
    0 ≤ hybridMTTermNil a b₀ n := by dsimp [hybridMTTermNil]; positivity

private noncomputable def hybridMT (a : List ℕ) (b₀ : ℕ) (b : List ℕ) : ℝ :=
  ∑' x : HybridDomain a.length b.length, hybridMTTerm a b₀ b x

private def IsHybridAdmissible (a : List ℕ) (b₀ : ℕ) (b : List ℕ) : Prop :=
  1 ≤ a.length ∧ (∀ x ∈ a, 1 ≤ x) ∧ (∀ x ∈ b, 1 ≤ x) ∧
    (b = [] → 1 ≤ b₀) ∧ (∀ hne : b ≠ [], 2 ≤ b.getLast hne)

private lemma summable_pi_fin {p : ℕ} {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg : Summable g) :
    Summable (fun n : Fin p → ℕ ↦ ∏ j : Fin p, g (n j)) := by
  induction p with
  | zero => exact (hasSum_fintype _).summable
  | succ p ih =>
    let e : (Fin (p + 1) → ℕ) ≃ ℕ × (Fin p → ℕ) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ), invFun := fun z ↦ Fin.cons z.1 z.2,
        left_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i,
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← e.symm.summable_iff]
    refine (hg.mul_of_nonneg ih hg_nn fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hg_nn _).congr fun z ↦ ?_
    dsimp only [Function.comp_apply, e]; rw [Fin.prod_univ_succ]; rfl

private lemma sum_rpow_neg_le_prod {p : ℕ} (hp : 1 ≤ p) (n : Fin p → ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (∑ j : Fin p, (n j + 1 : ℝ)) ^ (-α) ≤ ∏ j : Fin p, (n j + 1 : ℝ) ^ (-(α / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hS_nn : 0 ≤ ∑ j : Fin p, (n j + 1 : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
  let j0 : Fin p := ⟨0, hp⟩
  have hS_pos : 0 < ∑ j : Fin p, (n j + 1 : ℝ) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < n j0 + 1)
      (Finset.single_le_sum (f := fun i : Fin p ↦ (n i + 1 : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ j0))
  have hpow : (∏ j : Fin p, (n j + 1 : ℝ) ^ (α / (p : ℝ))) ≤ (∑ j : Fin p, (n j + 1 : ℝ)) ^ α := by
    calc (∏ j : Fin p, (n j + 1 : ℝ) ^ (α / (p : ℝ)))
        ≤ ∏ _j : Fin p, (∑ i : Fin p, (n i + 1 : ℝ)) ^ (α / (p : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ Real.rpow_le_rpow
            (by positivity) (Finset.single_le_sum (f := fun i : Fin p ↦ (n i + 1 : ℝ))
              (fun _ _ ↦ by positivity) (Finset.mem_univ j)) (div_nonneg hα hp_pos.le)
      _ = (∑ i : Fin p, (n i + 1 : ℝ)) ^ α := by
          rw [Finset.prod_const, card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hS_nn,
            div_mul_cancel₀ _ hp_pos.ne']
  have hneg (j : Fin p) : (n j + 1 : ℝ) ^ (-(α / (p : ℝ))) =
      ((n j + 1 : ℝ) ^ (α / (p : ℝ)))⁻¹ := Real.rpow_neg (by positivity) (α / (p : ℝ))
  rw [Real.rpow_neg hS_pos.le]; simp_rw [hneg]; rw [Finset.prod_inv_distrib]
  exact inv_anti₀ (Finset.prod_pos fun _ _ ↦ by positivity) hpow

private lemma hybridMTTermNil_le {a : List ℕ} {b₀ : ℕ} (ha_len : 1 ≤ a.length)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb₀ : 1 ≤ b₀) (n : Fin a.length → ℕ) :
    hybridMTTermNil a b₀ n ≤ ∏ j : Fin a.length, (n j + 1 : ℝ) ^ (-(1 + 1 / (a.length : ℝ))) := by
  dsimp only [hybridMTTermNil]
  have hp1 : ∏ j : Fin a.length, 1 / ((n j + 1 : ℝ) ^ a[j.1]) ≤
      ∏ j : Fin a.length, (n j + 1 : ℝ) ^ (-1 : ℝ) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
    have h1 : (1 : ℝ) ≤ n j + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (n j)]
    have hpow := pow_le_pow_right₀ h1 (ha a[j.1] (List.getElem_mem _))
    rw [pow_one] at hpow; rw [one_div, Real.rpow_neg_one]; exact inv_anti₀ (by positivity) hpow
  let j0 : Fin a.length := ⟨0, ha_len⟩
  have hS1 : (1 : ℝ) ≤ ∑ j : Fin a.length, (n j + 1 : ℝ) :=
    (by linarith [Nat.cast_nonneg (α := ℝ) (n j0)] : (1 : ℝ) ≤ n j0 + 1).trans
      (Finset.single_le_sum (f := fun i : Fin a.length ↦ (n i + 1 : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ j0))
  have hSb : 1 / ((∑ j : Fin a.length, (n j + 1 : ℝ)) ^ b₀) ≤
      (∑ j : Fin a.length, (n j + 1 : ℝ)) ^ (-1 : ℝ) := by
    have hpow := pow_le_pow_right₀ hS1 hb₀
    rw [pow_one] at hpow; rw [one_div, Real.rpow_neg_one]; exact inv_anti₀ (by positivity) hpow
  refine (mul_le_mul hp1 (hSb.trans (sum_rpow_neg_le_prod ha_len n zero_le_one))
    (div_nonneg zero_le_one (pow_nonneg (le_trans zero_le_one hS1) b₀))
    (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) (-1))).trans_eq ?_
  rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Real.rpow_add (by positivity : (0 : ℝ) < n j + 1)]; congr 1; ring

private lemma summable_hybridMTTermNil {a : List ℕ} {b₀ : ℕ} (ha_len : 1 ≤ a.length)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb₀ : 1 ≤ b₀) : Summable (hybridMTTermNil a b₀) := by
  have hp_pos : (0 : ℝ) < a.length := Nat.cast_pos.mpr ha_len
  let g : ℕ → ℝ := fun m ↦ (m + 1 : ℝ) ^ (-(1 + 1 / (a.length : ℝ)))
  have hg : Summable g :=
    summable_shift_nat_rpow_of_lt' (by have := div_pos zero_lt_one hp_pos; linarith)
  have hmaj : Summable (fun n : Fin a.length → ℕ ↦ ∏ j : Fin a.length, g (n j)) :=
    summable_pi_fin (fun m ↦ Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ m + 1) _) hg
  exact Summable.of_nonneg_of_le (hybridMTTermNil_nonneg a b₀)
    (hybridMTTermNil_le ha_len ha hb₀) hmaj

private lemma summable_hybridMTTerm_nil {a : List ℕ} {b₀ : ℕ} (ha_len : 1 ≤ a.length)
    (ha : ∀ x ∈ a, 1 ≤ x) (hb₀ : 1 ≤ b₀) : Summable (hybridMTTerm a b₀ []) := by
  have heq : hybridMTTerm a b₀ [] =
      fun x : HybridDomain a.length 0 ↦ hybridMTTermNil a b₀ x.1.1 := by
    ext x; dsimp only [hybridMTTerm, hybridMTTermNil]
    rw [show (∏ i : Fin ([] : List ℕ).length,
      1 / ((x.1.2 i + 1 : ℝ) ^ ([] : List ℕ)[i.1])) = 1 from Fin.prod_univ_zero _, mul_one]
  rw [heq]
  exact (hybridNilEquiv a.length).summable_iff.mpr (summable_hybridMTTermNil ha_len ha hb₀)

private lemma sum_boundedAntitone_maj_le (p q' : ℕ) (n : Fin p → ℕ) (N : ℕ) :
    (∑ u : BoundedAntitone q' N, (∏ j : Fin p, (n j + 1 : ℝ) ^ (-1 : ℝ)) *
        ((∏ i : Fin q', 1 / ((u.1 i : ℕ) + 1 : ℝ)) * (1 / ((N + 1 : ℝ) ^ 2)))) ≤
      (∏ j : Fin p, (n j + 1 : ℝ) ^ (-1 : ℝ)) * (2 ^ q' * (N + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hsum_u : ∑ u : BoundedAntitone q' N,
        (∏ j : Fin p, (n j + 1 : ℝ) ^ (-1 : ℝ)) *
          ((∏ i : Fin q', 1 / ((u.1 i : ℕ) + 1 : ℝ)) * (1 / ((N + 1 : ℝ) ^ 2))) =
      (∏ j : Fin p, (n j + 1 : ℝ) ^ (-1 : ℝ)) * ((1 / (N + 1 : ℝ)) * boundedAntitoneSum N q') := by
    have h_fac (u : BoundedAntitone q' N) :
        (∏ j : Fin p, (n j + 1 : ℝ) ^ (-1 : ℝ)) *
          ((∏ i : Fin q', 1 / ((u.1 i : ℕ) + 1 : ℝ)) * (1 / ((N + 1 : ℝ) ^ 2))) =
        ((∏ j : Fin p, (n j + 1 : ℝ) ^ (-1 : ℝ)) * (1 / ((N + 1 : ℝ) ^ 2))) *
          (∏ i : Fin q', 1 / ((u.1 i : ℕ) + 1 : ℝ)) := by ring
    simp_rw [h_fac, ← Finset.mul_sum, boundedAntitoneSum_def, sq, one_div, mul_inv_rev]; ring
  rw [hsum_u]; refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hN_pos : (0 : ℝ) < N + 1 := by positivity
  have hpow_32 : (N + 1 : ℝ) * Real.sqrt (N + 1 : ℝ) = (N + 1 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hN_pos.le (by norm_num)]; norm_num
  calc (1 / (N + 1 : ℝ)) * boundedAntitoneSum N q'
      ≤ (1 / (N + 1 : ℝ)) * (2 ^ q' / Real.sqrt (N + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (boundedAntitoneSum_le q' N) (by positivity)
    _ = 2 ^ q' * ((N + 1 : ℝ)⁻¹ * (Real.sqrt (N + 1 : ℝ))⁻¹) := by
        rw [one_div, div_eq_mul_inv]; ring
    _ = 2 ^ q' * (N + 1 : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [← mul_inv, hpow_32, Real.rpow_neg hN_pos.le]

private noncomputable def hybridMajFun (p q' : ℕ)
    (z : (Fin p → ℕ) × (Σ N : ℕ, BoundedAntitone q' N)) : ℝ :=
  if (∑ j : Fin p, (z.1 j + 1)) ≤ z.2.1 then
    (∏ j : Fin p, (z.1 j + 1 : ℝ) ^ (-1 : ℝ)) *
      ((∏ i : Fin q', 1 / ((z.2.2.1 i : ℕ) + 1 : ℝ)) * (1 / ((z.2.1 + 1 : ℝ) ^ 2)))
  else 0

private lemma hybridMajFun_nonneg (p q' : ℕ)
    (z : (Fin p → ℕ) × (Σ N : ℕ, BoundedAntitone q' N)) : 0 ≤ hybridMajFun p q' z := by
  dsimp [hybridMajFun]; split_ifs <;> positivity

private lemma summable_hybridMajFun_row (p q' : ℕ) (n : Fin p → ℕ) :
    Summable (fun N : ℕ ↦ ∑' u : BoundedAntitone q' N, hybridMajFun p q' (n, ⟨N, u⟩)) := by
  have hN_maj : Summable (fun N : ℕ ↦
      (∏ j : Fin p, (n j + 1 : ℝ) ^ (-1 : ℝ)) * (2 ^ q' * (N + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    ((summable_shift_nat_rpow_of_lt' (by norm_num : -(3 / 2 : ℝ) < -1)).mul_left _).mul_left _
  refine Summable.of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ hybridMajFun_nonneg p q' _) (fun N ↦ ?_) hN_maj
  rw [tsum_fintype]
  by_cases hSN : (∑ j : Fin p, (n j + 1)) ≤ N
  · dsimp only [hybridMajFun]; simp_rw [ite_eq_left hSN]; exact sum_boundedAntitone_maj_le p q' n N
  · dsimp only [hybridMajFun]; simp_rw [ite_eq_right hSN]; rw [Finset.sum_const_zero]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
      (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))

private lemma summable_hybridMajFun {p : ℕ} (hp : 1 ≤ p) (q' : ℕ) :
    Summable (hybridMajFun p q') := by
  refine (summable_prod_of_nonneg (hybridMajFun_nonneg p q')).mpr ⟨fun n ↦
    (summable_sigma_of_nonneg fun z ↦ hybridMajFun_nonneg p q' (n, z)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, summable_hybridMajFun_row p q' n⟩, ?_⟩
  let C : ℝ := ∑' N : ℕ, (2 : ℝ) ^ q' * (N + 1 : ℝ) ^ (-(5 / 4 : ℝ))
  have hN54 : Summable (fun N : ℕ ↦ (2 : ℝ) ^ q' * (N + 1 : ℝ) ^ (-(5 / 4 : ℝ))) :=
    (summable_shift_nat_rpow_of_lt' (by norm_num : -(5 / 4 : ℝ) < -1)).mul_left _
  have hC_nn : 0 ≤ C :=
    tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_maj : Summable (fun n : Fin p → ℕ ↦
      C * ∏ j : Fin p, (n j + 1 : ℝ) ^ (-(1 + 1 / (4 * (p : ℝ))))) :=
    (summable_pi_fin (fun m ↦ Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ m + 1) _)
      (summable_shift_nat_rpow_of_lt' (by
        have := div_pos zero_lt_one (mul_pos (by norm_num : (0 : ℝ) < 4) hp_pos)
        linarith))).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ hybridMajFun_nonneg p q' _)
    (fun n ↦ ?_) hn_maj
  have hsig : Summable (fun z : Σ N : ℕ, BoundedAntitone q' N ↦ hybridMajFun p q' (n, z)) :=
    (summable_sigma_of_nonneg fun z ↦ hybridMajFun_nonneg p q' (n, z)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, summable_hybridMajFun_row p q' n⟩
  rw [hsig.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
  have hN_sum : (∑' N : ℕ, ∑' u : BoundedAntitone q' N, hybridMajFun p q' (n, ⟨N, u⟩)) ≤
      ∑' N : ℕ, (∏ j : Fin p, (n j + 1 : ℝ) ^ (-1 : ℝ)) *
        (((∑ j : Fin p, (n j + 1) : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) *
          (2 ^ q' * (N + 1 : ℝ) ^ (-(5 / 4 : ℝ)))) := by
    refine Summable.tsum_le_tsum (fun N ↦ ?_) (summable_hybridMajFun_row p q' n)
      ((hN54.mul_left _).mul_left _)
    rw [tsum_fintype]
    by_cases hSN : (∑ j : Fin p, (n j + 1)) ≤ N
    · dsimp only [hybridMajFun]; simp_rw [ite_eq_left hSN]
      refine (sum_boundedAntitone_maj_le p q' n N).trans
        (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity))
      have hN_pos : (0 : ℝ) < N + 1 := by positivity
      have hS_pos : (0 : ℝ) < ((∑ j : Fin p, (n j + 1) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr ((Nat.succ_pos _).trans_le (Finset.single_le_sum
          (f := fun i : Fin p ↦ n i + 1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, hp⟩)))
      have h14 := Real.rpow_le_rpow_of_nonpos hS_pos (by exact_mod_cast (by omega :
        (∑ j : Fin p, (n j + 1)) ≤ N + 1) : ((∑ j : Fin p, (n j + 1) : ℕ) : ℝ) ≤ (N + 1 : ℝ))
        (by norm_num : -(1 / 4 : ℝ) ≤ 0)
      rw [show (N + 1 : ℝ) ^ (-(3 / 2 : ℝ)) =
        (N + 1 : ℝ) ^ (-(1 / 4 : ℝ)) * (N + 1 : ℝ) ^ (-(5 / 4 : ℝ)) by
          rw [← Real.rpow_add hN_pos]; norm_num]
      exact (by ring : (2 : ℝ) ^ q' * ((N + 1 : ℝ) ^ (-(1 / 4 : ℝ)) *
        (N + 1 : ℝ) ^ (-(5 / 4 : ℝ))) =
        (N + 1 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 ^ q' * (N + 1 : ℝ) ^ (-(5 / 4 : ℝ)))).trans_le
        (mul_le_mul_of_nonneg_right h14 (by positivity))
    · dsimp only [hybridMajFun]; simp_rw [ite_eq_right hSN]; rw [Finset.sum_const_zero]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)))
  rw [tsum_mul_left, tsum_mul_left] at hN_sum
  have hS_prod : ((∑ j : Fin p, (n j + 1) : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      ∏ j : Fin p, (n j + 1 : ℝ) ^ (-(1 / (4 * (p : ℝ)))) := by
    rw [show ((∑ j : Fin p, (n j + 1) : ℕ) : ℝ) = ∑ j : Fin p, (n j + 1 : ℝ) by push_cast; rfl]
    simpa only [div_div] using sum_rpow_neg_le_prod hp n (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hprod_le : (∏ j : Fin p, (n j + 1 : ℝ) ^ (-1 : ℝ)) *
        (((∑ j : Fin p, (n j + 1) : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * C) ≤
      C * ((∏ j : Fin p, (n j + 1 : ℝ) ^ (-1 : ℝ)) *
        ∏ j : Fin p, (n j + 1 : ℝ) ^ (-(1 / (4 * (p : ℝ))))) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS_prod hC_nn)
      (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)).trans_eq (by ring)
  refine (hN_sum.trans hprod_le).trans_eq ?_
  rw [← Finset.prod_mul_distrib]; congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Real.rpow_add (by positivity : (0 : ℝ) < n j + 1)]; congr 1; ring

private lemma summable_hybridMTTerm_ne_nil {a : List ℕ} {b₀ : ℕ} {b : List ℕ}
    (ha_len : 1 ≤ a.length) (ha : ∀ x ∈ a, 1 ≤ x) (hb : ∀ x ∈ b, 1 ≤ x) (hb_ne : b ≠ [])
    (hb_last : 2 ≤ b.getLast hb_ne) : Summable (hybridMTTerm a b₀ b) := by
  obtain ⟨q', hq'⟩ : ∃ q' : ℕ, b.length = q' + 1 :=
    Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hb_ne).ne'
  let toTriple : HybridDomain a.length b.length →
      (Fin a.length → ℕ) × (Σ N : ℕ, BoundedAntitone q' N) := fun x ↦
    let m' : Fin (q' + 1) → ℕ := fun i ↦ x.1.2 (i.cast hq'.symm)
    (x.1.1, ⟨m' (Fin.last q'), ⟨fun i ↦ ⟨m' (Fin.rev i).castSucc,
        Nat.lt_succ_of_lt (x.2.1 (Fin.castSucc_lt_last i.rev))⟩,
      fun i j hij ↦ Fin.mk_le_mk.mpr
        (x.2.1.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.rev_le_rev.mpr hij)))⟩⟩)
  have h_inj : Function.Injective toTriple := by
    intro x y hxy
    have hx1 : x.1.1 = y.1.1 := by simpa [toTriple] using congrArg Prod.fst hxy
    have hrest : (toTriple x).2 = (toTriple y).2 := congrArg Prod.snd hxy
    have hN : (toTriple x).2.1 = (toTriple y).2.1 := congrArg Sigma.fst hrest
    have hu : ∀ i : Fin q', ((toTriple x).2.2.1 i : ℕ) = ((toTriple y).2.2.1 i : ℕ) := by
      generalize (toTriple x).2 = zx at hrest; generalize (toTriple y).2 = zy at hrest
      rcases zx with ⟨Nx, ux⟩; rcases zy with ⟨Ny, uy⟩; cases hrest; exact fun _ ↦ rfl
    apply Subtype.ext; apply Prod.ext hx1
    funext i; rw [show i = (i.cast hq').cast hq'.symm from Fin.ext rfl]
    refine Fin.lastCases hN (fun k ↦ ?_) (i.cast hq')
    have hk := hu k.rev; dsimp only [toTriple] at hk; rwa [Fin.rev_rev] at hk
  refine Summable.of_nonneg_of_le (hybridMTTerm_nonneg a b₀ b) (fun x ↦ ?_)
    ((summable_hybridMajFun ha_len q').comp_injective h_inj)
  dsimp only [Function.comp_apply, hybridMTTerm, hybridMajFun, toTriple]
  have hlt0 : ∑ j : Fin a.length, (x.1.1 j + 1) < x.1.2 ⟨0, by omega⟩ + 1 := x.2.2 (by omega)
  have hle_last : x.1.2 ⟨0, by omega⟩ ≤ x.1.2 ((Fin.last q').cast hq'.symm) :=
    x.2.1.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  rw [ite_eq_left (by omega : (∑ j : Fin a.length, (x.1.1 j + 1)) ≤
    x.1.2 ((Fin.last q').cast hq'.symm))]
  have ha_le : ∏ j : Fin a.length, 1 / ((x.1.1 j + 1 : ℝ) ^ a[j.1]) ≤
      ∏ j : Fin a.length, (x.1.1 j + 1 : ℝ) ^ (-1 : ℝ) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
    have hpow := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (x.1.1 j)] :
      (1 : ℝ) ≤ x.1.1 j + 1) (ha a[j.1] (List.getElem_mem _))
    rw [pow_one] at hpow; rw [one_div, Real.rpow_neg_one]; exact inv_anti₀ (by positivity) hpow
  let j0 : Fin a.length := ⟨0, ha_len⟩
  have hS1 : (1 : ℝ) ≤ ∑ j : Fin a.length, (x.1.1 j + 1 : ℝ) :=
    (by linarith [Nat.cast_nonneg (α := ℝ) (x.1.1 j0)] : (1 : ℝ) ≤ x.1.1 j0 + 1).trans
      (Finset.single_le_sum (f := fun i : Fin a.length ↦ (x.1.1 i + 1 : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ j0))
  have hb0_le : 1 / ((∑ j : Fin a.length, (x.1.1 j + 1 : ℝ)) ^ b₀) ≤ 1 := by
    rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hb_le : ∏ i : Fin b.length, 1 / ((x.1.2 i + 1 : ℝ) ^ b[i.1]) ≤
      (∏ i : Fin q', 1 / ((x.1.2 ((Fin.rev i).castSucc.cast hq'.symm) + 1 : ℝ))) *
        (1 / ((x.1.2 ((Fin.last q').cast hq'.symm) + 1 : ℝ) ^ 2)) := by
    rw [← (finCongr hq'.symm).prod_comp, Fin.prod_univ_castSucc]; simp only [finCongr_apply]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · rw [← Fintype.prod_equiv Fin.revPerm _ (fun i : Fin q' ↦
          1 / ((x.1.2 (i.castSucc.cast hq'.symm) + 1 : ℝ) ^
            b[(i.castSucc.cast hq'.symm).1])) (fun _ ↦ rfl)]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
      simp only [Fin.revPerm_apply, Fin.val_cast]
      have hpow := pow_le_pow_right₀ (by
        linarith [Nat.cast_nonneg (α := ℝ) (x.1.2 ((Fin.rev i).castSucc.cast hq'.symm))] :
        (1 : ℝ) ≤ x.1.2 ((Fin.rev i).castSucc.cast hq'.symm) + 1)
        (hb b[((Fin.rev i).castSucc.cast hq'.symm).1] (List.getElem_mem _))
      rw [pow_one] at hpow; exact one_div_le_one_div_of_le (by positivity) hpow
    · simp only [Fin.val_cast, Fin.val_last]
      have hlast_eq : b[q']'(by omega) = b.getLast hb_ne := by
        rw [List.getLast_eq_getElem]; exact list_getElem_congr (by omega) (by omega) (by omega)
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by
        linarith [Nat.cast_nonneg (α := ℝ) (x.1.2 ((Fin.last q').cast hq'.symm))] :
        (1 : ℝ) ≤ x.1.2 ((Fin.last q').cast hq'.symm) + 1) (hlast_eq ▸ hb_last))
  exact (mul_le_mul (mul_le_mul ha_le hb0_le (by positivity) (by positivity))
    hb_le (by positivity) (by positivity)).trans_eq (by ring)

private lemma summable_hybridMTTerm {a : List ℕ} {b₀ : ℕ} {b : List ℕ}
    (hadm : IsHybridAdmissible a b₀ b) : Summable (hybridMTTerm a b₀ b) := by
  rcases eq_or_ne b [] with rfl | hb_ne
  · exact summable_hybridMTTerm_nil hadm.1 hadm.2.1 (hadm.2.2.2.1 rfl)
  · exact summable_hybridMTTerm_ne_nil hadm.1 hadm.2.1 hadm.2.2.1 hb_ne (hadm.2.2.2.2 hb_ne)

private def hybridSingletonEquiv (q : ℕ) :
    HybridDomain 1 q ≃ {u : Fin (q + 1) → ℕ // StrictAnti u} where
  toFun x := ⟨@Fin.cons _ (fun _ ↦ ℕ) (x.1.1 0) x.1.2 ∘ Fin.rev, fun i j hij ↦ by
    have hmono : StrictMono (@Fin.cons _ (fun _ ↦ ℕ) (x.1.1 0) x.1.2) := by
      intro u v huv
      rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨u', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
      · exact absurd huv (lt_irrefl 0)
      · simp only [Fin.cons_zero, Fin.cons_succ]
        have h0 : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le v'.1) v'.2
        have hlt0 := x.2.2 h0; rw [Fin.sum_univ_one] at hlt0
        have hle0 : x.1.2 ⟨0, h0⟩ ≤ x.1.2 v' := x.2.1.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
        omega
      · exact absurd huv (Fin.succ_pos _).not_gt
      · simp only [Fin.cons_succ]; exact x.2.1 (Fin.succ_lt_succ_iff.mp huv)
    exact hmono (Fin.rev_lt_rev.mpr hij)⟩
  invFun u :=
    ⟨(fun _ ↦ u.1 (Fin.last q), fun i ↦ u.1 (Fin.rev i).castSucc),
     fun _ _ hij ↦ u.2 (Fin.castSucc_lt_castSucc_iff.mpr (Fin.rev_lt_rev.mpr hij)),
     fun h ↦ by
       rw [Fin.sum_univ_one]; dsimp only
       have := u.2 (Fin.castSucc_lt_last (Fin.rev ⟨0, h⟩)); omega⟩
  left_inv x := by
    apply Subtype.ext; apply Prod.ext
    · funext i; rw [Fin.eq_zero i]; simp
    · funext i; dsimp only [Function.comp_apply]
      rw [Fin.rev_castSucc, Fin.rev_rev, Fin.cons_succ]
  right_inv u := by
    apply Subtype.ext; funext k
    rcases Fin.eq_zero_or_eq_succ k.rev with h0 | ⟨i, hi⟩
    · have hk : k = Fin.last q := by have h := congrArg Fin.rev h0; simpa using h
      subst hk; simp
    · have hk : k = (Fin.rev i).castSucc := by
        have h := congrArg Fin.rev hi; simpa [Fin.rev_succ] using h
      subst hk; dsimp only [Function.comp_apply]; rw [Fin.rev_castSucc, Fin.rev_rev, Fin.cons_succ]

private lemma hybridMT_singleton (a₁ b₀ : ℕ) (b : List ℕ) :
    hybridMT [a₁] b₀ b = mzv ((a₁ + b₀) :: b) := by
  have hlen : ((a₁ + b₀) :: b).reverse.length = b.length + 1 := by simp
  let eRev : {u : Fin (b.length + 1) → ℕ // StrictAnti u} ≃
      {u : Fin ((a₁ + b₀) :: b).reverse.length → ℕ // StrictAnti u} :=
    { toFun := fun u ↦ ⟨fun k ↦ u.1 (k.cast hlen), fun _ _ hij ↦ u.2 hij⟩
      invFun := fun u ↦ ⟨fun k ↦ u.1 (k.cast hlen.symm), fun _ _ hij ↦ u.2 hij⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let e := ((hybridDomainCast (List.length_singleton : [a₁].length = 1) rfl).trans
    (hybridSingletonEquiv b.length)).trans eRev
  rw [hybridMT, mzv_def, multipleZeta_def, ← e.symm.tsum_eq]
  refine tsum_congr fun u ↦ ?_
  have he1 : (e.symm u).1.1 0 = u.1 ((Fin.last b.length).cast hlen.symm) := rfl
  have he2 (i : Fin b.length) :
      (e.symm u).1.2 i = u.1 (((Fin.rev i).castSucc).cast hlen.symm) := rfl
  dsimp only [hybridMTTerm]
  rw [show (∏ j : Fin [a₁].length, 1 / (((e.symm u).1.1 j + 1 : ℝ) ^ [a₁][j.1])) =
      1 / (((e.symm u).1.1 0 + 1 : ℝ) ^ a₁) from Fin.prod_univ_one _,
    show (∑ j : Fin [a₁].length, ((e.symm u).1.1 j + 1 : ℝ)) =
      ((e.symm u).1.1 0 + 1 : ℝ) from Fin.sum_univ_one _, he1]
  simp_rw [he2]
  have hrhs : (∏ i : Fin ((a₁ + b₀) :: b).reverse.length,
        1 / ((u.1 i + 1 : ℝ) ^ ((a₁ + b₀) :: b).reverse[i])) =
      ∏ k : Fin (b.length + 1), 1 / ((u.1 (k.cast hlen.symm) + 1 : ℝ) ^
        ((a₁ + b₀) :: b).reverse[(k.cast hlen.symm).1]) := by
    refine Fintype.prod_equiv (finCongr hlen) _ _ fun i ↦ ?_
    simp only [finCongr_apply, Fin.getElem_fin]; congr 3
  rw [hrhs, Fin.prod_univ_castSucc]
  have hlast_exp : ((a₁ + b₀) :: b).reverse[((Fin.last b.length).cast hlen.symm).1] = a₁ + b₀ := by
    simp only [Fin.val_cast, Fin.val_last, List.getElem_reverse, List.length_cons,
      Nat.add_sub_cancel, Nat.sub_self, List.getElem_cons_zero]
  have hrev_b : (∏ i : Fin b.length, 1 / ((u.1 (i.castSucc.cast hlen.symm) + 1 : ℝ) ^
        ((a₁ + b₀) :: b).reverse[(i.castSucc.cast hlen.symm).1])) =
      ∏ i : Fin b.length,
        1 / ((u.1 (((Fin.rev i).castSucc).cast hlen.symm) + 1 : ℝ) ^ b[i.1]) := by
    refine Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    have hi : ((a₁ + b₀) :: b).reverse[(i.castSucc.cast hlen.symm).1] = b[(Fin.rev i).1] := by
      simp only [Fin.val_cast, Fin.val_castSucc, List.getElem_reverse, List.length_cons,
        Nat.add_sub_cancel, Fin.val_rev]
      have hidx : b.length - i.1 = b.length - (i.1 + 1) + 1 := by omega
      have hb1 : b.length - (i.1 + 1) + 1 < ((a₁ + b₀) :: b).length := by simp; omega
      exact (list_getElem_congr (by simp) hb1 hidx).trans rfl
    rw [hi]
  rw [hlast_exp, hrev_b, one_div, one_div, one_div, ← mul_inv, ← pow_add]; ring

private lemma list_sum_set_sub_one (l : List ℕ) (j : Fin l.length) (hj : 1 ≤ l[j.1]) :
    (l.set j.1 (l[j.1] - 1)).sum + 1 = l.sum := by
  induction l with
  | nil => exact j.elim0
  | cons a as ih =>
    revert hj; refine Fin.cases (fun hj ↦ ?_) (fun j' hj ↦ ?_) j
    · simp only [Fin.val_zero, List.getElem_cons_zero, List.set_cons_zero, List.sum_cons] at hj ⊢
      omega
    · simp only [Fin.val_succ, List.getElem_cons_succ, List.set_cons_succ, List.sum_cons] at hj ⊢
      have := ih j' hj; omega

private lemma list_sum_eraseIdx (l : List ℕ) (j : Fin l.length) :
    (l.eraseIdx j.1).sum + l[j.1] = l.sum := by
  induction l with
  | nil => exact j.elim0
  | cons a as ih =>
    refine Fin.cases (by simp [add_comm]) (fun j' ↦ ?_) j
    simp only [Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ, List.sum_cons]
    have := ih j'; omega

private lemma list_getElem_eraseIdx_eq_succAbove {p' : ℕ} (l : List ℕ) (hl : l.length = p' + 1)
    (j : Fin (p' + 1)) (i : Fin p') :
    (l.eraseIdx j.1)[i.1]'(by rw [List.length_eraseIdx_of_lt (by omega)]; omega) =
      l[(j.succAbove i).1]'(by omega) := by
  by_cases hij : i.1 < j.1
  · have hval : (j.succAbove i).1 = i.1 := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hij)]; rfl
    rw [List.getElem_eraseIdx_of_lt _ hij]; exact list_getElem_congr (by omega) (by omega) hval.symm
  · push Not at hij
    have hval : (j.succAbove i).1 = i.1 + 1 := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using hij)]; rfl
    rw [List.getElem_eraseIdx_of_ge _ hij]; exact list_getElem_congr (by omega) (by omega) hval.symm

private lemma hybridMT_split_step {a : List ℕ} {b₀ : ℕ} {b : List ℕ}
    (ha_len : 2 ≤ a.length) (hadm : IsHybridAdmissible a b₀ b) :
    hybridMT a b₀ b = ∑ j : Fin a.length, ∑' x : HybridDomain a.length b.length,
      ((x.1.1 j + 1 : ℝ) / (∑ i : Fin a.length, (x.1.1 i + 1 : ℝ))) * hybridMTTerm a b₀ b x := by
  have hsum := summable_hybridMTTerm hadm
  let piece : Fin a.length → HybridDomain a.length b.length → ℝ := fun j x ↦
    ((x.1.1 j + 1 : ℝ) / (∑ i : Fin a.length, (x.1.1 i + 1 : ℝ))) * hybridMTTerm a b₀ b x
  let i0 : Fin a.length := ⟨0, by omega⟩
  have hS_pos (x : HybridDomain a.length b.length) : 0 < ∑ i : Fin a.length, (x.1.1 i + 1 : ℝ) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < x.1.1 i0 + 1)
      (Finset.single_le_sum (f := fun i : Fin a.length ↦ (x.1.1 i + 1 : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ i0))
  have hpiece_sum (j : Fin a.length) : Summable (piece j) :=
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (by positivity) (hybridMTTerm_nonneg _ _ _ x))
      (fun x ↦ by
        have hle : (x.1.1 j + 1 : ℝ) / (∑ i : Fin a.length, (x.1.1 i + 1 : ℝ)) ≤ 1 :=
          div_le_one_of_le₀ (Finset.single_le_sum (f := fun i : Fin a.length ↦ (x.1.1 i + 1 : ℝ))
            (fun _ _ ↦ by positivity) (Finset.mem_univ j)) (hS_pos x).le
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hle (hybridMTTerm_nonneg _ _ _ x)) hsum
  have hpoint (x : HybridDomain a.length b.length) :
      hybridMTTerm a b₀ b x = ∑ j : Fin a.length, piece j x := by
    dsimp only [piece]; rw [← Finset.sum_mul, ← Finset.sum_div, div_self (hS_pos x).ne', one_mul]
  rw [hybridMT, tsum_congr hpoint, Summable.tsum_finsetSum (fun j _ ↦ hpiece_sum j)]

private lemma hybridMT_piece_of_two_le {a : List ℕ} {b₀ : ℕ} {b : List ℕ}
    (j : Fin a.length) (hj : 2 ≤ a[j.1]) :
    (∑' x : HybridDomain a.length b.length,
      ((x.1.1 j + 1 : ℝ) / (∑ i : Fin a.length, (x.1.1 i + 1 : ℝ))) * hybridMTTerm a b₀ b x) =
      hybridMT (a.set j.1 (a[j.1] - 1)) (b₀ + 1) b := by
  let a' := a.set j.1 (a[j.1] - 1)
  have hlen : a'.length = a.length := List.length_set
  let e : HybridDomain a.length b.length ≃ HybridDomain a'.length b.length :=
    hybridDomainCast hlen.symm rfl
  rw [hybridMT, ← e.tsum_eq]; refine tsum_congr fun x ↦ ?_
  have he1 (i : Fin a'.length) : (e x).1.1 i = x.1.1 (i.cast hlen) := rfl
  have he2 (l : Fin b.length) : (e x).1.2 l = x.1.2 l := rfl
  dsimp only [hybridMTTerm]; simp_rw [he1, he2]
  have hsum_eq : (∑ i : Fin a'.length, (x.1.1 (i.cast hlen) + 1 : ℝ)) =
      ∑ i : Fin a.length, (x.1.1 i + 1 : ℝ) := by
    simpa only [finCongr_apply] using
      (finCongr hlen).sum_comp (fun i : Fin a.length ↦ (x.1.1 i + 1 : ℝ))
  have hprod_eq : (∏ i : Fin a'.length, 1 / ((x.1.1 (i.cast hlen) + 1 : ℝ) ^ a'[i.1])) =
      (x.1.1 j + 1 : ℝ) * ∏ i : Fin a.length, 1 / ((x.1.1 i + 1 : ℝ) ^ a[i.1]) := by
    obtain ⟨p', hp'⟩ : ∃ p' : ℕ, a.length = p' + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_of_ne_zero (fun h ↦ by have := j.2; omega)).ne'
    let j' : Fin (p' + 1) := j.cast hp'
    have hL : (∏ i : Fin a'.length, 1 / ((x.1.1 (i.cast hlen) + 1 : ℝ) ^ a'[i.1])) =
        (1 / ((x.1.1 j + 1 : ℝ) ^ (a[j.1] - 1))) *
          ∏ i : Fin p', 1 / ((x.1.1 ((j'.succAbove i).cast hp'.symm) + 1 : ℝ) ^
            a[(j'.succAbove i).1]'(by omega)) := by
      rw [← (finCongr (hlen.trans hp').symm).prod_comp, Fin.prod_univ_succAbove _ j']
      congr 1
      · have hget : a'[(j'.cast (hlen.trans hp').symm).1] = a[j.1] - 1 := by
          dsimp only [finCongr_apply, Fin.val_cast, a', j']; rw [List.getElem_set_self]
        simp only [finCongr_apply,
          show ((j'.cast (hlen.trans hp').symm).cast hlen) = j from Fin.ext rfl]; rw [hget]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hne : (j'.succAbove i).1 ≠ j.1 := Fin.val_ne_of_ne (j'.succAbove_ne i)
        have hget : a'[((j'.succAbove i).cast (hlen.trans hp').symm).1] =
            a[(j'.succAbove i).1]'(by omega) := by
          dsimp only [finCongr_apply, Fin.val_cast, a']; rw [List.getElem_set_ne hne.symm]
        simp only [finCongr_apply, show ((j'.succAbove i).cast (hlen.trans hp').symm).cast hlen =
          (j'.succAbove i).cast hp'.symm from Fin.ext rfl]; rw [hget]
    have hR : (∏ i : Fin a.length, 1 / ((x.1.1 i + 1 : ℝ) ^ a[i.1])) =
        (1 / ((x.1.1 j + 1 : ℝ) ^ a[j.1])) *
          ∏ i : Fin p', 1 / ((x.1.1 ((j'.succAbove i).cast hp'.symm) + 1 : ℝ) ^
            a[(j'.succAbove i).1]'(by omega)) := by
      rw [← (finCongr hp'.symm).prod_comp, Fin.prod_univ_succAbove _ j']; rfl
    rw [hL, hR]
    have hx_ne : (x.1.1 j + 1 : ℝ) ≠ 0 := by positivity
    conv_rhs => rw [show a[j.1] = (a[j.1] - 1) + 1 by omega, pow_succ]
    field_simp [hx_ne]
  have hS_ne : (∑ i : Fin a.length, (x.1.1 i + 1 : ℝ)) ≠ 0 :=
    (lt_of_lt_of_le (by positivity : (0 : ℝ) < x.1.1 j + 1)
      (Finset.single_le_sum (f := fun i : Fin a.length ↦ (x.1.1 i + 1 : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ j))).ne'
  rw [hsum_eq, hprod_eq, pow_succ]; field_simp [hS_ne]

private def hybridEraseEquiv {p' q : ℕ} (j : Fin (p' + 1)) :
    HybridDomain (p' + 1) q ≃ HybridDomain p' (q + 1) where
  toFun x :=
    ⟨(fun i ↦ x.1.1 (j.succAbove i),
      @Fin.cons _ (fun _ ↦ ℕ) ((∑ t : Fin (p' + 1), (x.1.1 t + 1)) - 1) x.1.2),
     fun u v huv ↦ by
       rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨u', rfl⟩ <;>
         rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
       · exact absurd huv (lt_irrefl 0)
       · simp only [Fin.cons_zero, Fin.cons_succ]
         have h0 : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le v'.1) v'.2
         have hlt0 := x.2.2 h0
         have hle0 : x.1.2 ⟨0, h0⟩ ≤ x.1.2 v' := x.2.1.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
         have hS_pos : 1 ≤ ∑ t : Fin (p' + 1), (x.1.1 t + 1) := (Nat.succ_pos _).trans_le
           (Finset.single_le_sum (f := fun t : Fin (p' + 1) ↦ x.1.1 t + 1)
             (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
         omega
       · exact absurd huv (Fin.succ_pos _).not_gt
       · simp only [Fin.cons_succ]; exact x.2.1 (Fin.succ_lt_succ_iff.mp huv),
     fun _ ↦ by
       have hsum_split := Fin.sum_univ_succAbove (fun t ↦ x.1.1 t + 1) j
       have hS_pos : 1 ≤ ∑ t : Fin (p' + 1), (x.1.1 t + 1) := (Nat.succ_pos _).trans_le
         (Finset.single_le_sum (f := fun t : Fin (p' + 1) ↦ x.1.1 t + 1)
           (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
       change ∑ i : Fin p', (x.1.1 (j.succAbove i) + 1) <
         @Fin.cons _ (fun _ ↦ ℕ) ((∑ t : Fin (p' + 1), (x.1.1 t + 1)) - 1) x.1.2 0 + 1
       rw [Fin.cons_zero]; omega⟩
  invFun y :=
    let S' : ℕ := ∑ i : Fin p', (y.1.1 i + 1)
    let nj : ℕ := (y.1.2 0 + 1 - S') - 1
    ⟨(@Fin.insertNth _ (fun _ ↦ ℕ) j nj y.1.1, fun l ↦ y.1.2 l.succ),
     fun _ _ hij ↦ y.2.1 (Fin.succ_lt_succ_iff.mpr hij),
     fun h ↦ by
       have hlt0 : S' < y.1.2 0 + 1 := y.2.2 (Nat.succ_pos q)
       have hS_eq : ∑ t : Fin (p' + 1),
           (@Fin.insertNth _ (fun _ ↦ ℕ) j nj y.1.1 t + 1) = y.1.2 0 + 1 := by
         rw [Fin.sum_univ_succAbove (fun t ↦ @Fin.insertNth _ (fun _ ↦ ℕ) j nj y.1.1 t + 1) j,
           Fin.insertNth_apply_same, show ∑ i : Fin p',
             (@Fin.insertNth _ (fun _ ↦ ℕ) j nj y.1.1 (j.succAbove i) + 1) = S' from
             Finset.sum_congr rfl fun i _ ↦ by simp]
         dsimp only [nj]; omega
       dsimp only; rw [hS_eq]; exact Nat.succ_lt_succ (y.2.1 (Fin.succ_pos (⟨0, h⟩ : Fin q)))⟩
  left_inv x := by
    apply Subtype.ext; apply Prod.ext
    · funext t; refine j.succAboveCases ?_ (fun i ↦ ?_) t
      · dsimp only; rw [Fin.insertNth_apply_same]
        have := Fin.sum_univ_succAbove (fun t ↦ x.1.1 t + 1) j; simp only [Fin.cons_zero]; omega
      · dsimp only; rw [Fin.insertNth_apply_succAbove]
    · funext l; rfl
  right_inv y := by
    apply Subtype.ext; apply Prod.ext
    · funext i; simp
    · funext l; refine Fin.cases ?_ (fun _ ↦ rfl) l
      have hlt0 : ∑ i : Fin p', (y.1.1 i + 1) < y.1.2 0 + 1 := y.2.2 (Nat.succ_pos q)
      have h0 : ∑ t : Fin (p' + 1),
          (@Fin.insertNth _ (fun _ ↦ ℕ) j ((y.1.2 0 + 1 - ∑ i : Fin p', (y.1.1 i + 1)) - 1)
            y.1.1 t + 1) = y.1.2 0 + 1 := by
        rw [Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same, show ∑ i : Fin p',
            (@Fin.insertNth _ (fun _ ↦ ℕ) j ((y.1.2 0 + 1 - ∑ i : Fin p', (y.1.1 i + 1)) - 1)
              y.1.1 (j.succAbove i) + 1) = ∑ i : Fin p', (y.1.1 i + 1) from
          Finset.sum_congr rfl fun i _ ↦ by simp]; omega
      simp [h0]

private lemma hybridMT_piece_of_eq_one {a : List ℕ} {b₀ : ℕ} {b : List ℕ}
    (ha_len : 2 ≤ a.length) (j : Fin a.length) (hj : a[j.1] = 1) :
    (∑' x : HybridDomain a.length b.length,
      ((x.1.1 j + 1 : ℝ) / (∑ i : Fin a.length, (x.1.1 i + 1 : ℝ))) * hybridMTTerm a b₀ b x) =
      hybridMT (a.eraseIdx j.1) 0 ((b₀ + 1) :: b) := by
  obtain ⟨p', hp'⟩ : ∃ p' : ℕ, a.length = p' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hlen_a' : (a.eraseIdx j.1).length = p' := by rw [List.length_eraseIdx_of_lt j.2]; omega
  have hlen_b' : ((b₀ + 1) :: b).length = b.length + 1 := List.length_cons
  let j' : Fin (p' + 1) := j.cast hp'
  let e := ((hybridDomainCast hp' rfl).trans (hybridEraseEquiv j')).trans
    (hybridDomainCast hlen_a'.symm hlen_b'.symm)
  rw [hybridMT, ← e.tsum_eq]; refine tsum_congr fun x ↦ ?_
  have he1 (i : Fin (a.eraseIdx j.1).length) :
      (e x).1.1 i = x.1.1 ((j'.succAbove (i.cast hlen_a')).cast hp'.symm) := by
    simp only [e, Equiv.trans_apply, hybridDomainCast, hybridEraseEquiv]; rfl
  have he2 (l : Fin ((b₀ + 1) :: b).length) :
      (e x).1.2 l = @Fin.cons _ (fun _ ↦ ℕ)
        ((∑ t : Fin (p' + 1), (x.1.1 (t.cast hp'.symm) + 1)) - 1) x.1.2 (l.cast hlen_b') := by
    simp only [e, Equiv.trans_apply, hybridDomainCast, hybridEraseEquiv]; rfl
  dsimp only [hybridMTTerm]; simp_rw [he1, he2]
  have hprod_a : (∏ i : Fin a.length, 1 / ((x.1.1 i + 1 : ℝ) ^ a[i.1])) =
      (1 / (x.1.1 j + 1 : ℝ)) * (∏ i : Fin (a.eraseIdx j.1).length,
        1 / ((x.1.1 ((j'.succAbove (i.cast hlen_a')).cast hp'.symm) + 1 : ℝ) ^
          (a.eraseIdx j.1)[i.1])) := by
    rw [← (finCongr hp'.symm).prod_comp, Fin.prod_univ_succAbove _ j']
    congr 1
    · simp [hj, show j'.cast hp'.symm = j from Fin.ext rfl]
    · rw [← (finCongr hlen_a'.symm).prod_comp]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [finCongr_apply, Fin.val_cast,
        show (i.cast hlen_a'.symm).cast hlen_a' = i from Fin.ext rfl]
      exact congrArg (fun k ↦ 1 / ((x.1.1 ((j'.succAbove i).cast hp'.symm) + 1 : ℝ) ^ k))
        (list_getElem_eraseIdx_eq_succAbove a hp' j' i).symm
  have hprod_b : (∏ l : Fin ((b₀ + 1) :: b).length, 1 / ((@Fin.cons _ (fun _ ↦ ℕ)
          ((∑ t : Fin (p' + 1), (x.1.1 (t.cast hp'.symm) + 1)) - 1) x.1.2
            (l.cast hlen_b') + 1 : ℝ) ^ ((b₀ + 1) :: b)[l.1])) =
      (1 / ((∑ t : Fin a.length, (x.1.1 t + 1 : ℝ)) ^ (b₀ + 1))) *
        (∏ l : Fin b.length, 1 / ((x.1.2 l + 1 : ℝ) ^ b[l.1])) := by
    rw [← (finCongr hlen_b'.symm).prod_comp, Fin.prod_univ_succ]; congr 1
    have hS_pos : 1 ≤ ∑ t : Fin (p' + 1), (x.1.1 (t.cast hp'.symm) + 1) :=
      (Nat.succ_pos _).trans_le
        (Finset.single_le_sum (f := fun t : Fin (p' + 1) ↦ x.1.1 (t.cast hp'.symm) + 1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j'))
    have hsum_cast : (∑ t : Fin (p' + 1), (x.1.1 (t.cast hp'.symm) + 1)) =
        ∑ t : Fin a.length, (x.1.1 t + 1) := by
      simpa only [finCongr_apply] using
        (finCongr hp'.symm).sum_comp (fun t : Fin a.length ↦ x.1.1 t + 1)
    have hcast : (((∑ t : Fin (p' + 1), (x.1.1 (t.cast hp'.symm) + 1)) - 1 : ℕ) : ℝ) + 1 =
        ∑ t : Fin a.length, (x.1.1 t + 1 : ℝ) := by
      exact_mod_cast (by rw [Nat.sub_add_cancel hS_pos, hsum_cast] :
        ((∑ t : Fin (p' + 1), (x.1.1 (t.cast hp'.symm) + 1)) - 1) + 1 =
          ∑ t : Fin a.length, (x.1.1 t + 1))
    simp [hcast]
  have hx_ne : (x.1.1 j + 1 : ℝ) ≠ 0 := by positivity
  have hS_ne : (∑ t : Fin a.length, (x.1.1 t + 1 : ℝ)) ≠ 0 :=
    (lt_of_lt_of_le (by positivity : (0 : ℝ) < x.1.1 j + 1)
      (Finset.single_le_sum (f := fun t : Fin a.length ↦ (x.1.1 t + 1 : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ j))).ne'
  rw [hprod_a, hprod_b, pow_zero, div_one, mul_one, pow_succ]; field_simp [hx_ne, hS_ne]

private lemma list_sum_map_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    ((l.flatMap f).sum) = (l.map fun x ↦ (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma hybridMT_eq_sum_mzv_ind :
    ∀ p : ℕ, ∀ s : ℕ, ∀ a : List ℕ, ∀ b₀ : ℕ, ∀ b : List ℕ,
      a.length = p → a.sum = s → IsHybridAdmissible a b₀ b →
      ∃ ls : List (List ℕ),
        (∀ l ∈ ls, (∀ c ∈ l, 1 ≤ c) ∧ (∀ hne : l ≠ [], 2 ≤ l.getLast hne) ∧
          l.sum = a.sum + b₀ + b.sum) ∧ hybridMT a b₀ b = (ls.map mzv).sum := by
  intro p; induction p using Nat.strong_induction_on with | ind p ihp =>
    intro s; induction s using Nat.strong_induction_on with | ind s ihs =>
      intro a b₀ b hp hs hadm
      by_cases hlen1 : a.length = 1
      · rcases a with _ | ⟨a₁, _ | _⟩ <;> simp at hlen1
        refine ⟨[(a₁ + b₀) :: b], fun l hl ↦ ?_, by simp [hybridMT_singleton]⟩
        simp only [List.mem_singleton] at hl; subst hl
        have ha₁ : 1 ≤ a₁ := hadm.2.1 a₁ (by simp)
        refine ⟨fun c hc ↦ ?_, fun _ ↦ ?_, by simp⟩
        · simp only [List.mem_cons] at hc
          rcases hc with rfl | hcb <;> [omega; exact hadm.2.2.1 c hcb]
        · rcases eq_or_ne b [] with rfl | hb_ne
          · have := hadm.2.2.2.1 rfl; simp; omega
          · rw [List.getLast_cons hb_ne]; exact hadm.2.2.2.2 hb_ne
      · have hlen2 : 2 ≤ a.length := by have := hadm.1; omega
        have hstep := hybridMT_split_step hlen2 hadm
        have hbranch (j : Fin a.length) : ∃ lsj : List (List ℕ),
            (∀ l ∈ lsj, (∀ c ∈ l, 1 ≤ c) ∧ (∀ hne : l ≠ [], 2 ≤ l.getLast hne) ∧
              l.sum = a.sum + b₀ + b.sum) ∧
            (∑' x : HybridDomain a.length b.length, ((x.1.1 j + 1 : ℝ) /
              (∑ i : Fin a.length, (x.1.1 i + 1 : ℝ))) * hybridMTTerm a b₀ b x) =
              (lsj.map mzv).sum := by
          have haj : 1 ≤ a[j.1] := hadm.2.1 a[j.1] (List.getElem_mem _)
          by_cases hj2 : 2 ≤ a[j.1]
          · let a' := a.set j.1 (a[j.1] - 1)
            have hadm' : IsHybridAdmissible a' (b₀ + 1) b := by
              refine ⟨by dsimp [a']; rw [List.length_set]; exact hadm.1, fun x hx ↦ ?_,
                hadm.2.2.1, fun _ ↦ by omega, hadm.2.2.2.2⟩
              rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
              by_cases hij : i = j.1
              · subst hij; rw [List.getElem_set_self]; omega
              · rw [List.getElem_set_ne (Ne.symm hij)]; exact hadm.2.1 _ (List.getElem_mem _)
            have hsum_a' : a'.sum + 1 = a.sum := list_sum_set_sub_one a j haj
            obtain ⟨lsj, hlsj_adm, hlsj_eq⟩ := ihs a'.sum (by omega) a' (b₀ + 1) b
              (by dsimp [a']; rw [List.length_set, hp]) rfl hadm'
            exact ⟨lsj, fun l hl ↦ let ⟨h1, h2, h3⟩ := hlsj_adm l hl; ⟨h1, h2, by omega⟩,
              (hybridMT_piece_of_two_le j hj2).trans hlsj_eq⟩
          · have hj1 : a[j.1] = 1 := by omega
            let a' := a.eraseIdx j.1
            have hadm' : IsHybridAdmissible a' 0 ((b₀ + 1) :: b) := by
              refine ⟨by dsimp [a']; rw [List.length_eraseIdx_of_lt j.2]; omega,
                fun x hx ↦ hadm.2.1 x (List.mem_of_mem_eraseIdx hx), fun x hx ↦ ?_,
                fun h ↦ absurd h (List.cons_ne_nil _ _), fun _ ↦ ?_⟩
              · simp only [List.mem_cons] at hx
                rcases hx with rfl | hxb <;> [omega; exact hadm.2.2.1 x hxb]
              · rcases eq_or_ne b [] with rfl | hb_ne
                · have := hadm.2.2.2.1 rfl; simp; omega
                · rw [List.getLast_cons hb_ne]; exact hadm.2.2.2.2 hb_ne
            have hsum_a' : (a.eraseIdx j.1).sum + 1 = a.sum := by
              have := list_sum_eraseIdx a j; omega
            have hlt_p : a'.length < p := by dsimp [a']; rw [List.length_eraseIdx_of_lt j.2]; omega
            obtain ⟨lsj, hlsj_adm, hlsj_eq⟩ :=
              ihp a'.length hlt_p a'.sum a' 0 ((b₀ + 1) :: b) rfl rfl hadm'
            refine ⟨lsj, fun l hl ↦ ?_, (hybridMT_piece_of_eq_one hlen2 j hj1).trans hlsj_eq⟩
            obtain ⟨hc1, hclast, hcsum⟩ := hlsj_adm l hl; simp only [List.sum_cons] at hcsum
            exact ⟨hc1, hclast, by dsimp [a'] at hcsum; omega⟩
        choose lsj hlsj using hbranch
        refine ⟨(List.finRange a.length).flatMap lsj, fun l hl ↦ ?_, ?_⟩
        · rw [List.mem_flatMap] at hl; rcases hl with ⟨j, _, hj_mem⟩; exact (hlsj j).1 l hj_mem
        · rw [hstep, List.map_flatMap, list_sum_map_flatMap,
            ← Fin.sum_univ_fun_getElem (List.finRange a.length) (fun j ↦ ((lsj j).map mzv).sum),
            ← (finCongr List.length_finRange.symm).sum_comp]
          exact Finset.sum_congr rfl fun j _ ↦ by simpa [finCongr_apply] using (hlsj j).2

private lemma hybridMTTermNil_dropLast_eq {k : List ℕ} (hlen : 2 ≤ k.length)
    (n : Fin (k.length - 1) → ℕ) :
    hybridMTTermNil k.dropLast k[k.length - 1] (fun j ↦ n (j.cast List.length_dropLast)) =
      (∏ j : Fin (k.length - 1), 1 / ((n j + 1 : ℝ) ^ k[j.1]'(by omega))) *
        (1 / ((∑ j : Fin (k.length - 1), (n j + 1 : ℝ)) ^ k[k.length - 1]'(by omega))) := by
  have hlen_drop : k.dropLast.length = k.length - 1 := List.length_dropLast
  dsimp only [hybridMTTermNil]
  have hprod : ∏ j : Fin k.dropLast.length,
        1 / ((n (j.cast hlen_drop) + 1 : ℝ) ^ k.dropLast[j.1]) =
      ∏ j : Fin (k.length - 1), 1 / ((n j + 1 : ℝ) ^ k[j.1]'(by omega)) := by
    rw [← (finCongr hlen_drop.symm).prod_comp]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [finCongr_apply, Fin.val_cast]
    rw [show (j.cast hlen_drop.symm).cast hlen_drop = j from Fin.ext rfl,
      list_getElem_dropLast k j.1 (by omega)]
  have hsum : ∑ j : Fin k.dropLast.length, (n (j.cast hlen_drop) + 1 : ℝ) =
      ∑ j : Fin (k.length - 1), (n j + 1 : ℝ) := by
    rw [← (finCongr hlen_drop.symm).sum_comp]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [finCongr_apply, show (j.cast hlen_drop.symm).cast hlen_drop = j from Fin.ext rfl]
  rw [hprod, hsum]

private lemma mordellTornheimMZV_eq_hybridMT {k : List ℕ} (hlen : 2 ≤ k.length)
    (hk : ∀ c ∈ k, 1 ≤ c) :
    mordellTornheimMZV k = hybridMT k.dropLast k[k.length - 1] [] ∧
      IsHybridAdmissible k.dropLast k[k.length - 1] [] := by
  refine ⟨?_, by rw [List.length_dropLast]; omega, fun x hx ↦ hk x (List.dropLast_subset k hx),
    fun _ h ↦ absurd h (List.not_mem_nil), fun _ ↦ hk k[k.length - 1] (List.getElem_mem _),
    fun h ↦ absurd rfl h⟩
  rw [mordellTornheimMZV_eq_tsum hlen hk, hybridMT]
  let e : HybridDomain k.dropLast.length ([] : List ℕ).length ≃ (Fin (k.length - 1) → ℕ) :=
    (hybridDomainCast List.length_dropLast rfl).trans (hybridNilEquiv (k.length - 1))
  rw [← e.symm.tsum_eq]; refine tsum_congr fun n ↦ ?_
  have he1 (j : Fin k.dropLast.length) : (e.symm n).1.1 j = n (j.cast List.length_dropLast) := rfl
  dsimp only [hybridMTTerm]; simp_rw [he1]
  rw [show (∏ i : Fin ([] : List ℕ).length,
      1 / (((e.symm n).1.2 i + 1 : ℝ) ^ ([] : List ℕ)[i.1])) = 1 from Fin.prod_univ_zero _,
    mul_one]
  exact (hybridMTTermNil_dropLast_eq hlen n).symm

/-- Absolute summability of the series defining `MultipleZeta.mordellTornheimMZV` for every list
of length $\ge 2$ with all entries $\ge 1$. -/
theorem summable_mordellTornheimMZV {k : List ℕ} (hlen : 2 ≤ k.length) (hk : ∀ c ∈ k, 1 ≤ c) :
    Summable (fun n : Fin (k.length - 1) → ℕ ↦
      (∏ j : Fin (k.length - 1), 1 / ((n j + 1 : ℝ) ^ k[j.1]'(by omega))) *
        (1 / ((∑ j : Fin (k.length - 1), (n j + 1 : ℝ)) ^ k[k.length - 1]'(by omega)))) := by
  have hsum := summable_hybridMTTermNil (a := k.dropLast) (b₀ := k[k.length - 1])
    (by rw [List.length_dropLast]; omega) (fun x hx ↦ hk x (List.dropLast_subset k hx))
    (hk k[k.length - 1] (List.getElem_mem _))
  let e : (Fin k.dropLast.length → ℕ) ≃ (Fin (k.length - 1) → ℕ) :=
    Equiv.piCongrLeft (fun _ ↦ ℕ) (finCongr List.length_dropLast)
  refine (e.symm.summable_iff.mpr hsum).congr fun n ↦ ?_
  have he_eq : e.symm n = fun j ↦ n (j.cast List.length_dropLast) := by
    funext j; rw [show j = (j.cast List.length_dropLast).cast List.length_dropLast.symm from
      Fin.ext rfl]; simp [e, Equiv.piCongrLeft_symm_apply]
  dsimp only [Function.comp_apply]; rw [he_eq]
  exact hybridMTTermNil_dropLast_eq hlen n

/-- Depth-$2$ evaluation of `MultipleZeta.mordellTornheimMZV`:
$\zeta_{\mathrm{MT}}(k_1; k_2) = \zeta(k_1 + k_2)$ for $k_1, k_2 \ge 1$. -/
theorem mordellTornheimMZV_pair {k₁ k₂ : ℕ} (h₁ : 1 ≤ k₁) (h₂ : 1 ≤ k₂) :
    mordellTornheimMZV [k₁, k₂] = mzv [k₁ + k₂] := by
  have hk : ∀ c ∈ [k₁, k₂], 1 ≤ c := fun c hc ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> assumption
  rw [mordellTornheimMZV_eq_tsum (by simp) hk, mzv_singleton]
  dsimp only [List.length_cons, List.length_nil, Nat.add_sub_cancel]
  let e : (Fin 1 → ℕ) ≃ ℕ :=
    { toFun := fun n ↦ n 0, invFun := fun m _ ↦ m,
      left_inv := fun n ↦ funext fun i ↦ by rw [Fin.eq_zero i], right_inv := fun _ ↦ rfl }
  rw [← e.symm.tsum_eq]; refine tsum_congr fun m ↦ ?_
  have he0 : e.symm m 0 = m := rfl
  rw [Fin.prod_univ_one, Fin.sum_univ_one, he0]
  simp only [Fin.isValue, Fin.val_zero, List.getElem_cons_zero, List.getElem_cons_succ,
    one_div, ← mul_inv, ← pow_add]

/-- Depth-$3$ bridge between `MultipleZeta.mordellTornheimMZV` and
`MultipleZeta.mordellTornheimSeries` for positive integers $k_1, k_2, k_3 \ge 1$. -/
theorem ofReal_mordellTornheimMZV_triple {k₁ k₂ k₃ : ℕ} (h₁ : 1 ≤ k₁) (h₂ : 1 ≤ k₂)
    (h₃ : 1 ≤ k₃) :
    (mordellTornheimMZV [k₁, k₂, k₃] : ℂ) = mordellTornheimSeries k₁ k₂ k₃ := by
  have hk : ∀ c ∈ [k₁, k₂, k₃], 1 ≤ c := fun c hc ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> assumption
  rw [mordellTornheimMZV_eq_tsum (by simp) hk, mordellTornheimSeries_def, Complex.ofReal_tsum]
  dsimp only [List.length_cons, List.length_nil, Nat.add_sub_cancel]
  let e : (Fin 2 → ℕ) ≃ ℕ × ℕ :=
    { toFun := fun n ↦ (n 0, n 1), invFun := fun mn ↦ ![mn.1, mn.2],
      left_inv := fun n ↦ funext fun i ↦ by fin_cases i <;> rfl, right_inv := fun _ ↦ rfl }
  rw [← e.symm.tsum_eq]; refine tsum_congr fun mn ↦ ?_
  have he0 : e.symm mn 0 = mn.1 := rfl; have he1 : e.symm mn 1 = mn.2 := rfl
  rw [mordellTornheimTerm_apply, Fin.prod_univ_two, Fin.sum_univ_two, he0, he1]
  simp only [Fin.isValue, Fin.val_zero, List.getElem_cons_zero, Fin.val_one, List.getElem_cons_succ]
  push_cast
  rw [Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_natCast,
    Complex.cpow_natCast, Complex.cpow_natCast,
    show ((mn.1 : ℂ) + 1) + ((mn.2 : ℂ) + 1) = (mn.1 : ℂ) + (mn.2 : ℂ) + 2 by ring]
  simp only [one_div, mul_assoc]

private noncomputable def tornheimExpand (k₁ k₂ k₃ : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 k₁,
    (Nat.choose (k₁ + k₂ - j - 1) (k₂ - 1) : ℝ) * mzv [j, k₁ + k₂ + k₃ - j]) +
  (∑ j ∈ Finset.Icc 1 k₂,
    (Nat.choose (k₁ + k₂ - j - 1) (k₁ - 1) : ℝ) * mzv [j, k₁ + k₂ + k₃ - j])

private lemma tornheimExpand_swap (k₁ k₂ k₃ : ℕ) :
    tornheimExpand k₁ k₂ k₃ = tornheimExpand k₂ k₁ k₃ := by
  dsimp only [tornheimExpand]; simp_rw [add_comm k₂ k₁]; ring

private lemma tornheimExpand_one_succ (b k₃ : ℕ) :
    tornheimExpand 1 (b + 2) k₃ = mzv [b + 2, k₃ + 1] + tornheimExpand 1 (b + 1) (k₃ + 1) := by
  dsimp only [tornheimExpand]
  have h1 : ∑ j ∈ Finset.Icc 1 1,
      (Nat.choose (1 + (b + 2) - j - 1) ((b + 2) - 1) : ℝ) * mzv [j, 1 + (b + 2) + k₃ - j] =
      mzv [1, b + k₃ + 2] := by
    simp only [Finset.Icc_self, Finset.sum_singleton]
    rw [show 1 + (b + 2) - 1 - 1 = b + 1 by omega, show b + 2 - 1 = b + 1 by omega,
      Nat.choose_self, show 1 + (b + 2) + k₃ - 1 = b + k₃ + 2 by omega]; simp
  have h2 : ∑ j ∈ Finset.Icc 1 1,
      (Nat.choose (1 + (b + 1) - j - 1) ((b + 1) - 1) : ℝ) *
        mzv [j, 1 + (b + 1) + (k₃ + 1) - j] = mzv [1, b + k₃ + 2] := by
    simp only [Finset.Icc_self, Finset.sum_singleton]
    rw [show 1 + (b + 1) - 1 - 1 = b by omega, show b + 1 - 1 = b by omega,
      Nat.choose_self, show 1 + (b + 1) + (k₃ + 1) - 1 = b + k₃ + 2 by omega]; simp
  rw [h1, h2, show Finset.Icc 1 (b + 2) = insert (b + 2) (Finset.Icc 1 (b + 1)) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp)]
  have htop : (Nat.choose (1 + (b + 2) - (b + 2) - 1) (1 - 1) : ℝ) *
      mzv [b + 2, 1 + (b + 2) + k₃ - (b + 2)] = mzv [b + 2, k₃ + 1] := by
    rw [Nat.sub_self, Nat.choose_zero_right, show 1 + (b + 2) + k₃ - (b + 2) = k₃ + 1 by omega]
    simp
  have hrem : ∑ j ∈ Finset.Icc 1 (b + 1),
        (Nat.choose (1 + (b + 2) - j - 1) (1 - 1) : ℝ) * mzv [j, 1 + (b + 2) + k₃ - j] =
      ∑ j ∈ Finset.Icc 1 (b + 1),
        (Nat.choose (1 + (b + 1) - j - 1) (1 - 1) : ℝ) * mzv [j, 1 + (b + 1) + (k₃ + 1) - j] :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      simp [show 1 + (b + 2) + k₃ - j = 1 + (b + 1) + (k₃ + 1) - j by omega]
  rw [htop, hrem]; ring

private lemma tornheimExpand_succ_succ_left (a b k₃ : ℕ) :
    (∑ j ∈ Finset.Icc 1 (a + 2),
      (Nat.choose ((a + 2) + (b + 2) - j - 1) ((b + 2) - 1) : ℝ) *
        mzv [j, (a + 2) + (b + 2) + k₃ - j]) =
    (∑ j ∈ Finset.Icc 1 (a + 1),
      (Nat.choose ((a + 1) + (b + 2) - j - 1) ((b + 2) - 1) : ℝ) *
        mzv [j, (a + 1) + (b + 2) + (k₃ + 1) - j]) +
    (∑ j ∈ Finset.Icc 1 (a + 2),
      (Nat.choose ((a + 2) + (b + 1) - j - 1) ((b + 1) - 1) : ℝ) *
        mzv [j, (a + 2) + (b + 1) + (k₃ + 1) - j]) := by
  have hsplit : Finset.Icc 1 (a + 2) = insert (a + 2) (Finset.Icc 1 (a + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have htop : (Nat.choose ((a + 2) + (b + 2) - (a + 2) - 1) ((b + 2) - 1) : ℝ) *
        mzv [a + 2, (a + 2) + (b + 2) + k₃ - (a + 2)] =
      (Nat.choose ((a + 2) + (b + 1) - (a + 2) - 1) ((b + 1) - 1) : ℝ) *
        mzv [a + 2, (a + 2) + (b + 1) + (k₃ + 1) - (a + 2)] := by
    rw [show (a + 2) + (b + 2) - (a + 2) - 1 = b + 1 by omega,
      show (a + 2) + (b + 1) - (a + 2) - 1 = b by omega,
      show (b + 2) - 1 = b + 1 by omega, show (b + 1) - 1 = b by omega,
      Nat.choose_self, Nat.choose_self,
      show (a + 2) + (b + 2) + k₃ - (a + 2) = b + k₃ + 2 by omega,
      show (a + 2) + (b + 1) + (k₃ + 1) - (a + 2) = b + k₃ + 2 by omega]
  have hrest : ∑ j ∈ Finset.Icc 1 (a + 1),
        (Nat.choose ((a + 2) + (b + 2) - j - 1) ((b + 2) - 1) : ℝ) *
          mzv [j, (a + 2) + (b + 2) + k₃ - j] =
      (∑ j ∈ Finset.Icc 1 (a + 1),
        (Nat.choose ((a + 1) + (b + 2) - j - 1) ((b + 2) - 1) : ℝ) *
          mzv [j, (a + 1) + (b + 2) + (k₃ + 1) - j]) +
      (∑ j ∈ Finset.Icc 1 (a + 1),
        (Nat.choose ((a + 2) + (b + 1) - j - 1) ((b + 1) - 1) : ℝ) *
          mzv [j, (a + 2) + (b + 1) + (k₃ + 1) - j]) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [show (a + 2) + (b + 2) + k₃ - j = (a + 1) + (b + 2) + (k₃ + 1) - j by omega,
      show (a + 2) + (b + 1) + (k₃ + 1) - j = (a + 1) + (b + 2) + (k₃ + 1) - j by omega, ← add_mul]
    congr 1
    rw [show (a + 2) + (b + 2) - j - 1 = (a + b + 2 - j) + 1 by omega,
      show (a + 1) + (b + 2) - j - 1 = a + b + 2 - j by omega,
      show (a + 2) + (b + 1) - j - 1 = a + b + 2 - j by omega,
      show (b + 2) - 1 = b + 1 by omega, show (b + 1) - 1 = b by omega,
      Nat.choose_succ_succ', Nat.cast_add, add_comm]
  rw [htop, hrest]; ring

private lemma tornheimExpand_succ_succ (a b k₃ : ℕ) :
    tornheimExpand (a + 2) (b + 2) k₃ =
      tornheimExpand (a + 1) (b + 2) (k₃ + 1) + tornheimExpand (a + 2) (b + 1) (k₃ + 1) := by
  have hL := tornheimExpand_succ_succ_left a b k₃
  have hR := tornheimExpand_succ_succ_left b a k₃
  simp_rw [add_comm (b + 2) (a + 2), add_comm (b + 1) (a + 2), add_comm (b + 2) (a + 1)] at hR
  dsimp only [tornheimExpand]; linarith

private lemma mordellTornheimSeries_nat_shift {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    mordellTornheimSeries (a : ℂ) (b : ℂ) (c : ℂ) =
      mordellTornheimSeries ((a : ℂ) - 1) (b : ℂ) ((c : ℂ) + 1) +
        mordellTornheimSeries (a : ℂ) ((b : ℂ) - 1) ((c : ℂ) + 1) := by
  refine mordellTornheimSeries_eq_add_shift ?_ ?_ <;>
  · rw [mem_mordellTornheimConvDomain_iff]
    simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.one_re]
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have : (1 : ℝ) ≤ c := by exact_mod_cast hc
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma mordellTornheimMZV_triple_one_succ (b' c : ℕ) (hc : 1 ≤ c) :
    mordellTornheimMZV [1, b' + 2, c] =
      mzv [b' + 2, c + 1] + mordellTornheimMZV [1, b' + 1, c + 1] := by
  have hrec := mordellTornheimSeries_nat_shift (a := 1) (b := b' + 2) (c := c) le_rfl (by omega) hc
  have hL : mordellTornheimSeries (((1 : ℕ) : ℂ) - 1) ((b' + 2 : ℕ) : ℂ) ((c : ℂ) + 1) =
      (mzv [b' + 2, c + 1] : ℂ) := by
    simpa only [Nat.cast_one, sub_self, show (c : ℂ) + 1 = ((c + 1 : ℕ) : ℂ) by push_cast; rfl]
      using mordellTornheimSeries_zero_nat (k₂ := b' + 2) (k₃ := c + 1) (by omega) (by omega)
  have hR : mordellTornheimSeries ((1 : ℕ) : ℂ) (((b' + 2 : ℕ) : ℂ) - 1) ((c : ℂ) + 1) =
      (mordellTornheimMZV [1, b' + 1, c + 1] : ℂ) := by
    rw [show (((b' + 2 : ℕ) : ℂ) - 1) = ((b' + 1 : ℕ) : ℂ) by push_cast; ring,
      show (c : ℂ) + 1 = ((c + 1 : ℕ) : ℂ) by push_cast; rfl,
      ← ofReal_mordellTornheimMZV_triple le_rfl (by omega) (by omega)]
  rw [← ofReal_mordellTornheimMZV_triple le_rfl (by omega) hc, hL, hR, ← Complex.ofReal_add] at hrec
  exact Complex.ofReal_injective hrec

/-- Tornheim's explicit double-zeta expansion of `MultipleZeta.mordellTornheimMZV` in depth $2$
for positive integers $k_1, k_2, k_3 \ge 1$. -/
theorem mordellTornheimMZV_triple_eq_sum_mzv {k₁ k₂ k₃ : ℕ} (h₁ : 1 ≤ k₁) (h₂ : 1 ≤ k₂)
    (h₃ : 1 ≤ k₃) :
    mordellTornheimMZV [k₁, k₂, k₃] =
      (∑ j ∈ Finset.Icc 1 k₁,
        (Nat.choose (k₁ + k₂ - j - 1) (k₂ - 1) : ℝ) * mzv [j, k₁ + k₂ + k₃ - j]) +
      (∑ j ∈ Finset.Icc 1 k₂,
        (Nat.choose (k₁ + k₂ - j - 1) (k₁ - 1) : ℝ) * mzv [j, k₁ + k₂ + k₃ - j]) := by
  change mordellTornheimMZV [k₁, k₂, k₃] = tornheimExpand k₁ k₂ k₃
  have h_ind : ∀ w : ℕ, ∀ a b c : ℕ, a + b = w → 1 ≤ a → 1 ≤ b → 1 ≤ c →
      mordellTornheimMZV [a, b, c] = tornheimExpand a b c := by
    intro w; induction w using Nat.strong_induction_on with | ind w ih =>
      intro a b c hw ha hb hc
      rcases (by omega : a = 1 ∨ 2 ≤ a) with rfl | ha2 <;>
        rcases (by omega : b = 1 ∨ 2 ≤ b) with rfl | hb2
      · have hrec := mordellTornheimSeries_nat_shift ha hb hc
        have hL : mordellTornheimSeries (((1 : ℕ) : ℂ) - 1) ((1 : ℕ) : ℂ) ((c : ℂ) + 1) =
            (mzv [1, c + 1] : ℂ) := by
          simpa only [Nat.cast_one, sub_self,
              show (c : ℂ) + 1 = ((c + 1 : ℕ) : ℂ) by push_cast; rfl] using
            mordellTornheimSeries_zero_nat (k₂ := 1) (k₃ := c + 1) le_rfl (by omega)
        have hR : mordellTornheimSeries ((1 : ℕ) : ℂ) (((1 : ℕ) : ℂ) - 1) ((c : ℂ) + 1) =
            (mzv [1, c + 1] : ℂ) := by
          simpa only [Nat.cast_one, sub_self,
              show (c : ℂ) + 1 = ((c + 1 : ℕ) : ℂ) by push_cast; rfl] using
            mordellTornheimSeries_nat_zero (k₁ := 1) (k₃ := c + 1) le_rfl (by omega)
        rw [← ofReal_mordellTornheimMZV_triple ha hb hc, hL, hR, ← Complex.ofReal_add] at hrec
        rw [Complex.ofReal_injective hrec]; simp [tornheimExpand, Finset.Icc_self, add_comm 1 c]
      · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
        rw [mordellTornheimMZV_triple_one_succ b' c hc,
          ih (1 + (b' + 1)) (by omega) 1 (b' + 1) (c + 1) rfl le_rfl (by omega) (by omega),
          tornheimExpand_one_succ]
      · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
        have hswap : mordellTornheimMZV [a' + 2, 1, c] = mordellTornheimMZV [1, a' + 2, c] :=
          Complex.ofReal_injective (by rw [ofReal_mordellTornheimMZV_triple ha hb hc,
            ofReal_mordellTornheimMZV_triple hb ha hc, mordellTornheimSeries_swap])
        rw [hswap, tornheimExpand_swap (a' + 2) 1 c, mordellTornheimMZV_triple_one_succ a' c hc,
          ih (1 + (a' + 1)) (by omega) 1 (a' + 1) (c + 1) rfl le_rfl (by omega) (by omega),
          tornheimExpand_one_succ]
      · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
        have hrec := mordellTornheimSeries_nat_shift ha hb hc
        have hL : mordellTornheimSeries (((a' + 2 : ℕ) : ℂ) - 1) ((b' + 2 : ℕ) : ℂ) ((c : ℂ) + 1) =
            (mordellTornheimMZV [a' + 1, b' + 2, c + 1] : ℂ) := by
          rw [show (((a' + 2 : ℕ) : ℂ) - 1) = ((a' + 1 : ℕ) : ℂ) by push_cast; ring,
            show (c : ℂ) + 1 = ((c + 1 : ℕ) : ℂ) by push_cast; rfl,
            ← ofReal_mordellTornheimMZV_triple (by omega) (by omega) (by omega)]
        have hR : mordellTornheimSeries ((a' + 2 : ℕ) : ℂ) (((b' + 2 : ℕ) : ℂ) - 1) ((c : ℂ) + 1) =
            (mordellTornheimMZV [a' + 2, b' + 1, c + 1] : ℂ) := by
          rw [show (((b' + 2 : ℕ) : ℂ) - 1) = ((b' + 1 : ℕ) : ℂ) by push_cast; ring,
            show (c : ℂ) + 1 = ((c + 1 : ℕ) : ℂ) by push_cast; rfl,
            ← ofReal_mordellTornheimMZV_triple (by omega) (by omega) (by omega)]
        rw [← ofReal_mordellTornheimMZV_triple ha hb hc, hL, hR, ← Complex.ofReal_add] at hrec
        rw [Complex.ofReal_injective hrec,
          ih ((a' + 1) + (b' + 2)) (by omega) (a' + 1) (b' + 2) (c + 1) rfl (by omega) (by omega)
            (by omega),
          ih ((a' + 2) + (b' + 1)) (by omega) (a' + 2) (b' + 1) (c + 1) rfl (by omega) (by omega)
            (by omega),
          tornheimExpand_succ_succ]
  exact h_ind (k₁ + k₂) k₁ k₂ k₃ rfl h₁ h₂ h₃

/-- Explicit $\mathbb{Z}_{\ge 0}$-linear combination decomposition of
`MultipleZeta.mordellTornheimMZV` into convergent ascending Euler--Zagier multiple zeta values of
weight `k.sum` for every admissible weight list `k`. -/
theorem mordellTornheimMZV_eq_sum_mzv_of_admissible {k : List ℕ} (hlen : 2 ≤ k.length)
    (hk : ∀ c ∈ k, 1 ≤ c) :
    ∃ ls : List (List ℕ),
      (∀ l ∈ ls, (∀ c ∈ l, 1 ≤ c) ∧ (∀ hne : l ≠ [], 2 ≤ l.getLast hne) ∧ l.sum = k.sum) ∧
      mordellTornheimMZV k = (ls.map mzv).sum := by
  obtain ⟨hmt, hadm⟩ := mordellTornheimMZV_eq_hybridMT hlen hk
  obtain ⟨ls, hls_adm, hls_eq⟩ :=
    hybridMT_eq_sum_mzv_ind k.dropLast.length k.dropLast.sum k.dropLast k[k.length - 1] []
      rfl rfl hadm
  refine ⟨ls, fun l hl ↦ ?_, hmt.trans hls_eq⟩
  obtain ⟨hc1, hclast, hcsum⟩ := hls_adm l hl
  have hne : k ≠ [] := by intro h0; subst h0; simp at hlen
  have hsum_k : k.dropLast.sum + k[k.length - 1] = k.sum := by
    simpa [List.getLast_eq_getElem hne] using congrArg List.sum (List.dropLast_append_getLast hne)
  simp only [List.sum_nil, add_zero] at hcsum
  exact ⟨hc1, hclast, by omega⟩

/-- **Bradley--Zhou theorem**: for every weight list `k`, `MultipleZeta.mordellTornheimMZV k`
belongs to the $\mathbb{Q}$-subalgebra `MultipleZeta.mzvSubalgebra` $\mathcal{Z} \subseteq
\mathbb{R}$ generated by convergent multiple zeta values. -/
theorem mordellTornheimMZV_mem_mzvSubalgebra (k : List ℕ) :
    mordellTornheimMZV k ∈ mzvSubalgebra := by
  by_cases hk : 2 ≤ k.length ∧ ∀ c ∈ k, 1 ≤ c
  · obtain ⟨ls, hls_adm, hls_eq⟩ := mordellTornheimMZV_eq_sum_mzv_of_admissible hk.1 hk.2
    rw [hls_eq]; refine Subalgebra.list_sum_mem mzvSubalgebra fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨l, hl, rfl⟩
    exact mzv_mem_mzvSubalgebra (hls_adm l hl).1 (hls_adm l hl).2.1
  · rw [mordellTornheimMZV_def, dite_eq_right hk]; exact mzvSubalgebra.zero_mem

end HigherDepthMZV

end MultipleZeta
