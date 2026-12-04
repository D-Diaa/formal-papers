module

public import PaperLib.Combinatorics.Digraph.RamseyCover
public import Mathlib.Analysis.Asymptotics.Theta

import Mathlib.Data.Nat.Log

/-!
# Asymptotic Clique-Cover Bounds from Ramsey Theory

Concrete applications of the Ramsey-to-clique-cover reduction
(`PaperLib.Combinatorics.Digraph.RamseyCover`), corresponding to Sections 1–2 and Appendix A
of Chawin–Haviv (`arXiv:2408.08382`):

1. **General digraph bound (`Theorem 1.4`) and Erdős–Moser tournament tightness**:
   via `Digraph.dRamsey`, every finite loopless digraph on `n ≥ 2` vertices admits a constructive
   directed clique cover of size `≤ 10 · (n / log n) · MAIS(D)`, and for every `n ≥ 1` there
   exists a tournament on `Fin n` with `cliqueNum = 1`, `cliqueCoverNumber = n`, and
   `MAIS(T) ≤ 2 · Nat.log 2 n + 2` (proved under standard Lean axioms by counting).
2. **Polynomially bounded Ramsey classes (`Theorem 2.3` and `Corollary 2.5`)**:
   if `vecRamsey 𝒢 s t ≤ c · (s · t)^a` (or `graphRamsey 𝒳 s t ≤ c · s^a · t^b`), then
   `CC(D) ≤ h(n) · MAIS(D)` with `h(n) = Θ(log n)` when `a = 1` and `h(n) = Θ(n^(1 - 1/a))` when
   `a > 1`, proved via elementary dyadic summation without `MeasureTheory`.
3. **General simple graphs (`Theorem 1.1`, Erdős 1967 / Boppana–Halldórsson)**:
   from `SimpleGraph.uRamsey` and Erdős's lower bound `(log n)^2 / 16 < f_Q(n)`, every finite
   simple graph on `n ≥ 2` vertices admits a constructive clique cover of size
   `≤ 320 · (n / (log n)^2) · α(G)`.

## Main declarations

- `Digraph.dRamseyBound_succ_le_pow`,
  `Digraph.natLog_div_three_add_one_le_ramseyThresholdFun_dRamseyBound`,
  `Digraph.sum_inv_ramseyThresholdFun_dRamseyBound_le`,
  `Digraph.cliqueCoverNumber_toNat_le_div_log_mul_mais`,
  `Digraph.dRamsey_cliqueCover_length_le`,
  `Digraph.exists_isTournament_cliqueCoverNumber_eq_and_mais_le`
- `Digraph.exists_theta_log_cliqueCoverNumber_le_of_ramsey_linear`,
  `Digraph.exists_theta_rpow_cliqueCoverNumber_le_of_ramsey_poly`,
  `SimpleGraph.exists_theta_cliqueCoverNumber_le_of_ramsey_poly_two`
- `SimpleGraph.erdos_1967_log_sq_lt`,
  `SimpleGraph.log_sq_div_sixteen_lt_ramseyThresholdFun_uRamseyBound`,
  `SimpleGraph.sum_inv_ramseyThresholdFun_uRamseyBound_le`,
  `SimpleGraph.cliqueCoverNumber_toNat_le_div_log_sq_mul_indepNum`,
  `SimpleGraph.uRamsey_cliqueCover_length_le`

-
  (`\label{sec:digraph_asymptotic_cover}`):
  - `\label{thm:general_digraph_clique_cover}` (`thm:IntroDirectedGen` in `arXiv:2408.08382`):
    `Digraph.cliqueCoverNumber_toNat_le_div_log_mul_mais`,
    `Digraph.dRamsey_cliqueCover_length_le`,
    `Digraph.exists_isTournament_cliqueCoverNumber_eq_and_mais_le`.
  - `\label{thm:poly_ramsey_clique_cover}` (`thm:CC_Ramsey`, `cor:CC_Ramsey_U` in
    `arXiv:2408.08382`): `Digraph.exists_theta_log_cliqueCoverNumber_le_of_ramsey_linear`,
    `Digraph.exists_theta_rpow_cliqueCoverNumber_le_of_ramsey_poly`,
    `SimpleGraph.exists_theta_cliqueCoverNumber_le_of_ramsey_poly_two`.
  - `\label{thm:boppana_halldorsson_clique_cover}` (`thm:BH92` in `arXiv:2408.08382`):
    `SimpleGraph.erdos_1967_log_sq_lt`,
    `SimpleGraph.cliqueCoverNumber_toNat_le_div_log_sq_mul_indepNum`,
    `SimpleGraph.uRamsey_cliqueCover_length_le`.
-/

@[expose] public section

open Finset Function Filter Asymptotics

namespace Digraph

/-! ### 1. General Digraph Bound and Erdős–Moser Tightness Witness -/

section GeneralDigraphBound

private lemma real_log_lt_natLog_add_one {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) < (Nat.log 2 n : ℝ) + 1 := by
  have hlt : (n : ℝ) < ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide) n
  have h1 : Real.log (n : ℝ) < Real.log ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) :=
    Real.log_lt_log (by positivity) hlt
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left hlog2 (by positivity)
  push_cast at h1 h2; linarith

private lemma split_Icc_half_log (n : ℕ) (hn : 2 ≤ n) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 n, g i =
      ∑ i ∈ Finset.Icc 1 (2 ^ (Nat.log 2 n / 2)), g i +
        ∑ i ∈ Finset.Ioc (2 ^ (Nat.log 2 n / 2)) n, g i := by
  have hk_half : 2 ^ (Nat.log 2 n / 2) ≤ n :=
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ 2)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hm1 : 1 ≤ 2 ^ (Nat.log 2 n / 2) := Nat.one_le_pow _ 2 (by decide)
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 (2 ^ (Nat.log 2 n / 2)) ∪
      Finset.Ioc (2 ^ (Nat.log 2 n / 2)) n := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ ↦ (le_or_gt i _).imp (fun hi ↦ ⟨h1, hi⟩) (fun hi ↦ ⟨hi, h2⟩),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hk_half⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨hm1.trans h1.le, h2⟩)⟩
  have hdisj : Disjoint (Finset.Icc 1 (2 ^ (Nat.log 2 n / 2)))
      (Finset.Ioc (2 ^ (Nat.log 2 n / 2)) n) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]

/-- Exponential upper bound `dRamseyBound (s + 1) (t + 1) ≤ 2 ^ (s + 2 * t)`. -/
theorem dRamseyBound_succ_le_pow (s t : ℕ) : dRamseyBound (s + 1) (t + 1) ≤ 2 ^ (s + 2 * t) := by
  rw [dRamseyBound_def, show s + 1 + (t + 1) - 2 = s + t by omega, Nat.add_sub_cancel,
    Nat.add_sub_cancel]
  have hch : (s + t).choose s ≤ 2 ^ (s + t) :=
    (Finset.single_le_sum (f := fun k ↦ (s + t).choose k) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right s t)))).trans_eq
      (Nat.sum_range_choose (s + t))
  calc
    (s + t).choose s * 2 ^ t ≤ 2 ^ (s + t) * 2 ^ t := Nat.mul_le_mul_right _ hch
    _ = 2 ^ (s + 2 * t) := by rw [← pow_add]; congr 1; omega

/-- Quantitative threshold lower bound for general digraphs:
`Nat.log 2 n / 3 + 1 ≤ ramseyThresholdFun dRamseyBound n` for all `n ≥ 1`. -/
theorem natLog_div_three_add_one_le_ramseyThresholdFun_dRamseyBound {n : ℕ} (hn : 1 ≤ n) :
    Nat.log 2 n / 3 + 1 ≤ ramseyThresholdFun dRamseyBound n := by
  have hex : ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ n < dRamseyBound (s + 1) (t + 1) := by
    refine ⟨n + 1, 1, by omega, le_rfl, ?_⟩
    rw [dRamseyBound_def, show n + 1 + 1 + (1 + 1) - 2 = n + 2 by omega,
      show n + 1 + 1 - 1 = n + 1 by omega, show 1 + 1 - 1 = 1 by omega,
      ← Nat.choose_symm (by omega : n + 1 ≤ n + 2), show n + 2 - (n + 1) = 1 by omega,
      Nat.choose_one_right]
    omega
  refine le_ramseyThresholdFun_of_forall hex fun s t hs ht hQ ↦ ?_
  have hlt : n < 2 ^ (s + 2 * t) := hQ.trans_le (dRamseyBound_succ_le_pow s t)
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hexp : Nat.log 2 n < s + 2 * t := by
    by_contra! hle
    have := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle).trans hpow
    omega
  have hor : Nat.log 2 n / 3 + 1 ≤ s ∨ Nat.log 2 n / 3 + 1 ≤ t := by omega
  rcases hor with h | h
  · exact h.trans (Nat.le_mul_of_pos_right s ht)
  · exact h.trans (Nat.le_mul_of_pos_left t hs)

private lemma pow_half_mul_add_one_le (k : ℕ) : 2 ^ (k / 2) * (k + 1) ≤ 4 * 2 ^ k := by
  have haux : ∀ m : ℕ, 2 * m + 1 ≤ 4 * 2 ^ m := fun m ↦ by
    induction m with
    | zero => decide
    | succ m ih => have := Nat.one_le_pow m 2 (by decide); omega
  have h1 : k + 1 ≤ 4 * 2 ^ (k - k / 2) :=
    (by omega : k + 1 ≤ 2 * (k - k / 2) + 1).trans (haux (k - k / 2))
  calc
    2 ^ (k / 2) * (k + 1) ≤ 2 ^ (k / 2) * (4 * 2 ^ (k - k / 2)) := Nat.mul_le_mul_left _ h1
    _ = 4 * (2 ^ (k / 2) * 2 ^ (k - k / 2)) := by ring
    _ = 4 * 2 ^ k := by rw [← pow_add, show k / 2 + (k - k / 2) = k by omega]

/-- Elementary dyadic sum bound for `dRamseyBound`: `10 * n / Real.log n`. -/
theorem sum_inv_ramseyThresholdFun_dRamseyBound_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (ramseyThresholdFun dRamseyBound i : ℝ)⁻¹ ≤
      10 * (n : ℝ) / Real.log (n : ℝ) := by
  set k := Nat.log 2 n
  have h2k_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  rw [split_Icc_half_log n hn]
  have hpart1 : ∑ i ∈ Finset.Icc 1 (2 ^ (k / 2)),
      (ramseyThresholdFun dRamseyBound i : ℝ)⁻¹ ≤ 4 * (n : ℝ) / ((k : ℝ) + 1) := by
    have hsum1 : ∑ i ∈ Finset.Icc 1 (2 ^ (k / 2)),
        (ramseyThresholdFun dRamseyBound i : ℝ)⁻¹ ≤ (2 ^ (k / 2) : ℝ) := by
      calc
        ∑ i ∈ Finset.Icc 1 (2 ^ (k / 2)), (ramseyThresholdFun dRamseyBound i : ℝ)⁻¹
            ≤ ∑ _ ∈ Finset.Icc 1 (2 ^ (k / 2)), (1 : ℝ) := Finset.sum_le_sum fun i hi ↦ by
              have h1 : 1 ≤ ramseyThresholdFun dRamseyBound i :=
                (Nat.le_add_left 1 _).trans
                  (natLog_div_three_add_one_le_ramseyThresholdFun_dRamseyBound
                    (Finset.mem_Icc.mp hi).1)
              exact inv_le_one_of_one_le₀ (by exact_mod_cast h1)
        _ = (2 ^ (k / 2) : ℝ) := by rw [Finset.sum_const, Nat.card_Icc]; simp
    have hbound : (2 ^ (k / 2) : ℝ) * ((k : ℝ) + 1) ≤ 4 * (n : ℝ) := by
      exact_mod_cast (pow_half_mul_add_one_le k).trans (Nat.mul_le_mul_left 4 h2k_le)
    exact hsum1.trans ((le_div_iff₀ (by positivity)).mpr hbound)
  have hpart2 : ∑ i ∈ Finset.Ioc (2 ^ (k / 2)) n,
      (ramseyThresholdFun dRamseyBound i : ℝ)⁻¹ ≤ 6 * (n : ℝ) / ((k : ℝ) + 1) := by
    have hle2 : ∀ i ∈ Finset.Ioc (2 ^ (k / 2)) n,
        (ramseyThresholdFun dRamseyBound i : ℝ)⁻¹ ≤ 6 / ((k : ℝ) + 1) := fun i hi ↦ by
      simp only [Finset.mem_Ioc] at hi
      have hi1 : 1 ≤ i := (Nat.one_le_pow _ 2 (by decide)).trans hi.1.le
      have hlog_ge : k / 2 ≤ Nat.log 2 i := Nat.le_log_of_pow_le (by decide) hi.1.le
      have hthr : (k : ℝ) + 1 ≤ 6 * (ramseyThresholdFun dRamseyBound i : ℝ) := by
        exact_mod_cast (by omega : k + 1 ≤ 6 * (Nat.log 2 i / 3 + 1)).trans
          (Nat.mul_le_mul_left 6 (natLog_div_three_add_one_le_ramseyThresholdFun_dRamseyBound hi1))
      have hpos : (0 : ℝ) < (ramseyThresholdFun dRamseyBound i : ℝ) := by
        exact_mod_cast (Nat.le_add_left 1 _).trans
          (natLog_div_three_add_one_le_ramseyThresholdFun_dRamseyBound hi1)
      rw [inv_le_iff_one_le_mul₀ hpos]; calc
        (1 : ℝ) = ((k : ℝ) + 1)⁻¹ * ((k : ℝ) + 1) := (inv_mul_cancel₀ (by positivity)).symm
        _ ≤ ((k : ℝ) + 1)⁻¹ * (6 * (ramseyThresholdFun dRamseyBound i : ℝ)) :=
          mul_le_mul_of_nonneg_left hthr (by positivity)
        _ = 6 / ((k : ℝ) + 1) * (ramseyThresholdFun dRamseyBound i : ℝ) := by ring
    have hcard : (Finset.Ioc (2 ^ (k / 2)) n).card ≤ n := by
      rw [Nat.card_Ioc]; exact Nat.sub_le _ _
    calc
      ∑ i ∈ Finset.Ioc (2 ^ (k / 2)) n, (ramseyThresholdFun dRamseyBound i : ℝ)⁻¹
          ≤ ∑ _ ∈ Finset.Ioc (2 ^ (k / 2)) n, (6 / ((k : ℝ) + 1)) := Finset.sum_le_sum hle2
      _ ≤ (n : ℝ) * (6 / ((k : ℝ) + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
      _ = 6 * (n : ℝ) / ((k : ℝ) + 1) := by ring
  have hcomb : 4 * (n : ℝ) / ((k : ℝ) + 1) + 6 * (n : ℝ) / ((k : ℝ) + 1) ≤
      10 * (n : ℝ) / Real.log (n : ℝ) := by
    rw [show 4 * (n : ℝ) / ((k : ℝ) + 1) + 6 * (n : ℝ) / ((k : ℝ) + 1) =
      10 * (n : ℝ) / ((k : ℝ) + 1) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by exact_mod_cast hn))
      (real_log_lt_natLog_add_one (by omega)).le
  exact (add_le_add hpart1 hpart2).trans hcomb

/-- Constructive general digraph clique-cover bound `10 * (|V| / log |V|) * MAIS(D)`. -/
theorem dRamsey_cliqueCover_length_le {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (hloop : D.IsLoopless) (hn : 2 ≤ Fintype.card V) :
    let pick : ∀ S : Finset V, S.Nonempty → Finset V := fun S _ ↦ (dRamsey D S).1
    let hpick : ∀ (S : Finset V) (hS : S.Nonempty), (pick S hS).Nonempty ∧ pick S hS ⊆ S :=
      fun S hS ↦ ⟨((dRamsey_spec D S fun v _ ↦ hloop v).2.2.2.2 hS).1,
        (dRamsey_spec D S fun v _ ↦ hloop v).1⟩
    let L := iterativeCliqueCover pick hpick
    D.IsCliqueCoverable L.length ∧
      (L.length : ℝ) ≤
        (10 * (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)) * (D.mais : ℝ) := by
  have hspec : ∀ (S : Finset V) (hS : S.Nonempty),
      let p := dRamsey D S
      p.1 ⊆ S ∧ p.2 ⊆ S ∧ p.1.Nonempty ∧ p.2.Nonempty ∧
      D.IsClique (p.1 : Set V) ∧ (D.induce (p.2 : Set V)).IsAcyclic ∧
      (∀ s t : ℕ, 1 ≤ s → 1 ≤ t → dRamseyBound s t ≤ S.card → s ≤ p.1.card ∨ t ≤ p.2.card) :=
    fun S hS ↦ let hs := dRamsey_spec D S fun v _ ↦ hloop v; let hne := hs.2.2.2.2 hS
    ⟨hs.1, hs.2.1, hne.1, hne.2, hs.2.2.1, hs.2.2.2.1,
      fun _ _ h1 h2 hc ↦ dRamsey_ramsey_bound D S h1 h2 hc⟩
  have hres := iterativeCliqueCover_ramsey_length_le D dRamseyBound (fun S _ ↦ dRamsey D S) hspec
  exact ⟨hres.1, hres.2.trans (mul_le_mul_of_nonneg_right
    (sum_inv_ramseyThresholdFun_dRamseyBound_le hn) (Nat.cast_nonneg _))⟩

/-- Existential general digraph clique-cover bound `10 * (|V| / log |V|) * MAIS(D)` over
arbitrary finite vertex types `V : Type*`. -/
theorem cliqueCoverNumber_toNat_le_div_log_mul_mais {V : Type*} [Finite V] (D : Digraph V)
    (hloop : D.IsLoopless) (hn : 2 ≤ Nat.card V) :
    (D.cliqueCoverNumber.toNat : ℝ) ≤
      (10 * (Nat.card V : ℝ) / Real.log (Nat.card V : ℝ)) * (D.mais : ℝ) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hcov, hlen⟩ := dRamsey_cliqueCover_length_le D hloop (by rwa [← Nat.card_eq_fintype_card])
  have hcc := cliqueCoverNumber_le_iff_isCliqueCoverable.mpr hcov
  rw [← ENat.natCast_toNat D.cliqueCoverNumber_ne_top_of_finite, Nat.cast_le] at hcc
  rw [Nat.card_eq_fintype_card]
  exact (Nat.cast_le.mpr hcc).trans hlen

/-! #### Erdős–Moser (1964) Tournament Tightness Witness -/

private abbrev UpperPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private lemma card_upperPair (n : ℕ) : Fintype.card (UpperPair n) = n.choose 2 := by
  classical
  let sLt := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)
  let sGt := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.2 < p.1)
  have hcard : Fintype.card (UpperPair n) = sLt.card := by
    rw [← Finset.card_univ]
    exact Finset.card_bij (fun p _ ↦ p.1) (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.mp hq).2⟩,
        Finset.mem_univ _, rfl⟩)
  have hswap : sLt.card = sGt.card := Finset.card_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun q hq ↦ ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hq).2⟩, Prod.ext rfl rfl⟩)
  have hun : sLt ∪ sGt = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨a, b⟩; simp only [sLt, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_offDiag, ne_eq]
    exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, fun h ↦ lt_or_gt_of_ne h⟩
  have hdisj : Disjoint sLt sGt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have h2 : 2 * sLt.card = n * n - n := by
    have hoff : (Finset.univ : Finset (Fin n)).offDiag.card = n * n - n := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    rw [← hoff, ← hun, Finset.card_union_of_disjoint hdisj, hswap]; ring
  rw [hcard, Nat.choose_two_right, Nat.mul_sub_left_distrib, mul_one, ← h2]
  omega

private def tournamentOfOrient {n : ℕ} (b : UpperPair n → Bool) : Digraph (Fin n) where
  Adj i j := if h : i < j then b ⟨(i, j), h⟩ = true
    else if h' : j < i then b ⟨(j, i), h'⟩ = false else False

private instance instDecidableRelTournamentOfOrient {n : ℕ} (b : UpperPair n → Bool) :
    DecidableRel (tournamentOfOrient b).Adj := fun i j ↦ by
  dsimp [tournamentOfOrient]; infer_instance

private lemma isTournament_tournamentOfOrient {n : ℕ} (b : UpperPair n → Bool) :
    (tournamentOfOrient b).IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨fun v hv ↦ by simp [tournamentOfOrient] at hv, fun u v hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with huv | hvu
  · simp only [tournamentOfOrient, huv, ↓reduceDIte, lt_asymm huv]; cases b ⟨(u, v), huv⟩ <;> simp
  · simp only [tournamentOfOrient, hvu, lt_asymm hvu, ↓reduceDIte]; cases b ⟨(v, u), hvu⟩ <;> simp

private lemma card_badOrient_le {n k : ℕ} (f : Fin k ↪ Fin n) :
    (Finset.univ.filter (fun b : UpperPair n → Bool ↦
      ∀ i j : Fin k, i < j → (tournamentOfOrient b).Adj (f i) (f j))).card ≤
      2 ^ (n.choose 2 - k.choose 2) := by
  classical
  let mapPair : UpperPair k → UpperPair n := fun p ↦
    if h : f p.1.1 < f p.1.2 then ⟨(f p.1.1, f p.1.2), h⟩
    else ⟨(f p.1.2, f p.1.1),
      lt_of_le_of_ne (le_of_not_gt h) (f.injective.ne (Fin.ne_of_lt p.2)).symm⟩
  have hinj_pair : Function.Injective mapPair := by
    intro p₁ p₂ heq
    have hset : ({f p₁.1.1, f p₁.1.2} : Finset (Fin n)) = {f p₂.1.1, f p₂.1.2} := by
      dsimp only [mapPair] at heq
      split_ifs at heq with h1 h2 <;>
        simpa [Finset.pair_comm] using
          congrArg (fun q : UpperPair n ↦ ({q.1.1, q.1.2} : Finset _)) heq
    have hm1 : f p₁.1.1 ∈ ({f p₂.1.1, f p₂.1.2} : Finset _) := hset ▸ Finset.mem_insert_self _ _
    have hm2 : f p₁.1.2 ∈ ({f p₂.1.1, f p₂.1.2} : Finset _) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
    · exact False.elim ((Fin.ne_of_lt p₁.2) (f.injective (h11.trans h21.symm)))
    · exact Subtype.ext (Prod.ext (f.injective h11) (f.injective h22))
    · exact False.elim ((Fin.lt_asymm p₁.2) ((f.injective h12) ▸ (f.injective h21) ▸ p₂.2))
    · exact False.elim ((Fin.ne_of_lt p₁.2) (f.injective (h12.trans h22.symm)))
  let P : Finset (UpperPair n) := Finset.univ.image mapPair
  have hP_card : P.card = k.choose 2 := by
    rw [Finset.card_image_of_injective _ hinj_pair, Finset.card_univ, card_upperPair]
  have hRest_card : Fintype.card {q : UpperPair n // q ∉ P} = n.choose 2 - k.choose 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, card_upperPair, hP_card]
  rw [← hRest_card, ← Fintype.card_bool, ← Fintype.card_fun]
  have hdet : ∀ b ∈ Finset.univ.filter (fun b : UpperPair n → Bool ↦
      ∀ i j : Fin k, i < j → (tournamentOfOrient b).Adj (f i) (f j)),
      ∀ q ∈ P, b q = decide (∃ p : UpperPair k, mapPair p = q ∧ f p.1.1 < f p.1.2) := by
    intro b hb q hq
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq
    have hadj := (Finset.mem_filter.mp hb).2 p.1.1 p.1.2 p.2
    by_cases hlt : f p.1.1 < f p.1.2
    · have hmap : mapPair p = ⟨(f p.1.1, f p.1.2), hlt⟩ := by
        simp only [mapPair, hlt, ↓reduceDIte]
      rw [decide_eq_true ⟨p, rfl, hlt⟩, hmap]
      simp only [tournamentOfOrient, hlt, ↓reduceDIte] at hadj
      exact hadj
    · have hlt' := lt_of_le_of_ne (le_of_not_gt hlt) (f.injective.ne (Fin.ne_of_lt p.2)).symm
      have hmap : mapPair p = ⟨(f p.1.2, f p.1.1), hlt'⟩ := by
        simp only [mapPair, hlt, ↓reduceDIte]
      rw [decide_eq_false (fun ⟨p', hp', hlt''⟩ ↦ hlt (hinj_pair hp' ▸ hlt'')), hmap]
      simp only [tournamentOfOrient, hlt, ↓reduceDIte, hlt'] at hadj
      exact hadj
  refine Finset.card_le_card_of_injOn (fun b q ↦ b q.1) (fun _ _ ↦ Finset.mem_univ _) ?_
  intro b₁ hb₁ b₂ hb₂ heq; funext q
  by_cases hq : q ∈ P
  · rw [hdet b₁ hb₁ q hq, hdet b₂ hb₂ q hq]
  · exact congrFun heq ⟨q, hq⟩

/-- **Erdős–Moser (1964) Tournament Tightness Witness**: for every `n ≥ 1`, there exists a
tournament `T` on `Fin n` with `T.cliqueNum = 1`, `T.cliqueCoverNumber = n`, and
`T.mais ≤ 2 * Nat.log 2 n + 2`. -/
theorem exists_isTournament_cliqueCoverNumber_eq_and_mais_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ T : Digraph (Fin n), T.IsTournament ∧ T.cliqueNum = 1 ∧ T.cliqueCoverNumber = n ∧
      T.mais ≤ 2 * Nat.log 2 n + 2 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set k := 2 * Nat.log 2 n + 3
  by_cases hkn : n < k
  · let T := ofLinearOrder (inferInstance : LinearOrder (Fin n))
    exact ⟨T, isTournament_ofLinearOrder _,
      (isTournament_ofLinearOrder _).isOriented.cliqueNum_eq_one,
      by rw [(isTournament_ofLinearOrder _).isOriented.cliqueCoverNumber_eq_natCard, Nat.card_fin],
      (T.mais_le_natCard.trans_eq (Nat.card_fin n)).trans (by omega)⟩
  have hkn' : k ≤ n := Nat.le_of_not_lt hkn
  have hk_choose : k.choose 2 = k * (Nat.log 2 n + 1) := by
    rw [Nat.choose_two_right,
      show k * (k - 1) = 2 * (k * (Nat.log 2 n + 1)) by
        dsimp only [k]; rw [show 2 * Nat.log 2 n + 3 - 1 = 2 * (Nat.log 2 n + 1) by omega]; ring,
      Nat.mul_div_cancel_left _ (by decide)]
  have hpow_lt : n ^ k < 2 ^ (k.choose 2) := by
    calc n ^ k < (2 ^ (Nat.log 2 n + 1)) ^ k :=
          Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) n) (by omega)
      _ = 2 ^ (k.choose 2) := by rw [← pow_mul, mul_comm, hk_choose]
  have hcard_emb : Fintype.card (Fin k ↪ Fin n) ≤ n ^ k := by
    calc Fintype.card (Fin k ↪ Fin n)
        ≤ Fintype.card (Fin k → Fin n) :=
          Fintype.card_le_of_injective (fun f ↦ (f : Fin k → Fin n)) DFunLike.coe_injective
      _ = n ^ k := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  let badSet : Finset (UpperPair n → Bool) :=
    (Finset.univ : Finset (Fin k ↪ Fin n)).biUnion fun f ↦ Finset.univ.filter (fun b ↦
      ∀ i j : Fin k, i < j → (tournamentOfOrient b).Adj (f i) (f j))
  have hbad_lt : badSet.card < (Finset.univ : Finset (UpperPair n → Bool)).card := by
    calc badSet.card ≤ ∑ f : Fin k ↪ Fin n, _ := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin k ↪ Fin n, 2 ^ (n.choose 2 - k.choose 2) :=
          Finset.sum_le_sum fun f _ ↦ card_badOrient_le f
      _ = Fintype.card (Fin k ↪ Fin n) * 2 ^ (n.choose 2 - k.choose 2) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ n ^ k * 2 ^ (n.choose 2 - k.choose 2) := Nat.mul_le_mul_right _ hcard_emb
      _ < 2 ^ (k.choose 2) * 2 ^ (n.choose 2 - k.choose 2) :=
          Nat.mul_lt_mul_of_pos_right hpow_lt (pow_pos (by decide) _)
      _ = (Finset.univ : Finset (UpperPair n → Bool)).card := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.choose_le_choose 2 hkn'), Finset.card_univ,
            Fintype.card_fun, Fintype.card_bool, card_upperPair]
  obtain ⟨b, -, hb_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  have hT := isTournament_tournamentOfOrient b
  refine ⟨tournamentOfOrient b, hT, hT.isOriented.cliqueNum_eq_one,
    by rw [hT.isOriented.cliqueCoverNumber_eq_natCard, Nat.card_fin], ?_⟩
  by_contra! hgt
  obtain ⟨S, hS_ac, hS_card⟩ := (tournamentOfOrient b).exists_finset_isAcyclic_induce_card_eq_mais
  obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq (by omega : k ≤ S.card)
  have hS'_ac : ((tournamentOfOrient b).induce (S' : Set (Fin n))).IsAcyclic :=
    let φ : ((tournamentOfOrient b).induce (S' : Set (Fin n))).Hom
        ((tournamentOfOrient b).induce (S : Set (Fin n))) :=
      ⟨fun x ↦ ⟨x.1, hS'_sub x.2⟩, by intro a c h; simp only [induce_adj] at h ⊢; exact h⟩
    φ.isAcyclic_of_codomain hS_ac
  have hT'_tour := hT.induce (S' : Set (Fin n))
  have hT'_trans := hT'_tour.isTrans_iff_irrefl_transGen.mpr hS'_ac
  let lin := hT'_tour.toLinearOrder hT'_trans
  let embS' := @Finset.orderEmbOfFin (S' : Set (Fin n)) lin Finset.univ k
    (by rw [Finset.card_univ]; exact (Fintype.card_coe S').trans hS'_card)
  let f : Fin k ↪ Fin n := embS'.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  exact hb_not (Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun i j hij ↦ induce_adj.mp ((hT'_tour.toLinearOrder_lt hT'_trans
      (embS' i) (embS' j)).mp
      (@OrderEmbedding.strictMono _ _ _ lin.toPreorder embS' i j hij))⟩⟩)

end GeneralDigraphBound

/-! ### 2. Polynomially Bounded Ramsey Classes -/

section PolyRamseyBounds

private lemma sum_Icc_le_sum_dyadic_blocks (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, g i ≤
      ∑ j ∈ Finset.range (Nat.log 2 n + 1), ∑ i ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), g i := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Order.lt_one_iff, Finset.Icc_eq_empty_of_lt, Finset.sum_empty, Nat.log_zero_right,
      zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one, Nat.Ico_succ_singleton]
    exact hg 1
  have hsub : Finset.Icc 1 n ⊆ (Finset.range (Nat.log 2 n + 1)).biUnion
      (fun j ↦ Finset.Ico (2 ^ j) (2 ^ (j + 1))) := fun i hi ↦ by
    simp only [Finset.mem_Icc] at hi
    exact Finset.mem_biUnion.mpr ⟨Nat.log 2 i,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hi.2)),
      Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) i⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (Nat.log 2 n + 1) : Set ℕ)
      (fun j ↦ Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]; intro x ha hb
    simp only [Finset.mem_Ico] at ha hb
    rcases lt_or_gt_of_ne hab with h | h
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_le_of_lt h); omega
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_le_of_lt h); omega
  calc ∑ i ∈ Finset.Icc 1 n, g i
      ≤ ∑ i ∈ (Finset.range (Nat.log 2 n + 1)).biUnion
          (fun j ↦ Finset.Ico (2 ^ j) (2 ^ (j + 1))), g i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hg _
    _ = _ := Finset.sum_biUnion hdisj

private lemma sum_Icc_inv_le_natLog_add_one (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (i : ℝ)⁻¹ ≤ (Nat.log 2 n : ℝ) + 1 := by
  refine (sum_Icc_le_sum_dyadic_blocks (fun i ↦ (i : ℝ)⁻¹) (fun _ ↦ by positivity) n).trans ?_
  calc ∑ j ∈ Finset.range (Nat.log 2 n + 1),
          ∑ i ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (i : ℝ)⁻¹
      ≤ ∑ _ ∈ Finset.range (Nat.log 2 n + 1), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        have hle : ∀ i ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)),
            (i : ℝ)⁻¹ ≤ ((2 ^ j : ℕ) : ℝ)⁻¹ := fun i hi ↦ by
          have hi_ge : 2 ^ j ≤ i := (Finset.mem_Ico.mp hi).1
          have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
          have hi1 : 1 ≤ i := h2j.trans hi_ge
          exact (inv_le_inv₀ (by exact_mod_cast hi1) (by exact_mod_cast h2j)).mpr
            (by exact_mod_cast hi_ge)
        calc ∑ i ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (i : ℝ)⁻¹
            ≤ ∑ _ ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), ((2 ^ j : ℕ) : ℝ)⁻¹ :=
              Finset.sum_le_sum hle
          _ = ((2 ^ j : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ)⁻¹ := by
                rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, pow_succ,
                  show 2 ^ j * 2 - 2 ^ j = 2 ^ j by omega]
          _ = 1 := mul_inv_cancel₀ (by exact_mod_cast pow_ne_zero j (by decide : (2 : ℕ) ≠ 0))
    _ = (Nat.log 2 n : ℝ) + 1 := by simp

private lemma sum_Icc_rpow_neg_inv_le_of_one_lt {a : ℝ} (ha : 1 < a) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ (-1 / a) ≤
      ((2 : ℝ) ^ (1 - 1 / a) / ((2 : ℝ) ^ (1 - 1 / a) - 1)) * (n : ℝ) ^ (1 - 1 / a) := by
  set r : ℝ := 1 - 1 / a
  have hr_pos : 0 < r := sub_pos.mpr ((div_lt_one (zero_lt_one.trans ha)).mpr ha)
  set q : ℝ := (2 : ℝ) ^ r
  have hq_gt : 1 < q := Real.one_lt_rpow (by norm_num) hr_pos
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Order.lt_one_iff, Finset.Icc_eq_empty_of_lt, Finset.sum_empty, CharP.cast_eq_zero]
    positivity
  refine (sum_Icc_le_sum_dyadic_blocks (fun i ↦ (i : ℝ) ^ (-1 / a))
    (fun _ ↦ by positivity) n).trans ?_
  have hblock : ∀ j : ℕ,
      ∑ i ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (i : ℝ) ^ (-1 / a) ≤ q ^ j := by
    intro j
    calc ∑ i ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (i : ℝ) ^ (-1 / a)
        ≤ ∑ _ ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), ((2 ^ j : ℕ) : ℝ) ^ (-1 / a) :=
          Finset.sum_le_sum fun i hi ↦ Real.rpow_le_rpow_of_nonpos (by positivity)
            (by exact_mod_cast (Finset.mem_Ico.mp hi).1)
            (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      _ = ((2 : ℝ) ^ (j : ℝ)) ^ (1 : ℝ) * ((2 : ℝ) ^ (j : ℝ)) ^ (-1 / a) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, pow_succ,
            show 2 ^ j * 2 - 2 ^ j = 2 ^ j by omega, Nat.cast_pow, Nat.cast_ofNat,
            Real.rpow_one, Real.rpow_natCast]
      _ = ((2 : ℝ) ^ r) ^ (j : ℝ) := by
          rw [← Real.rpow_add (by positivity), show (1 : ℝ) + (-1 / a) = r by ring,
            ← Real.rpow_mul (by positivity), mul_comm, Real.rpow_mul (by positivity)]
      _ = q ^ j := Real.rpow_natCast q j
  have hqk_le : q ^ Nat.log 2 n ≤ (n : ℝ) ^ r := by
    calc q ^ Nat.log 2 n = ((2 ^ Nat.log 2 n : ℕ) : ℝ) ^ r := by
          rw [← Real.rpow_natCast q, ← Real.rpow_mul (by positivity), mul_comm,
            Real.rpow_mul (by positivity), Real.rpow_natCast (2 : ℝ) (Nat.log 2 n)]
          norm_cast
      _ ≤ (n : ℝ) ^ r := Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast Nat.pow_log_le_self 2 hn0) hr_pos.le
  calc ∑ j ∈ Finset.range (Nat.log 2 n + 1),
          ∑ i ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (i : ℝ) ^ (-1 / a)
      ≤ ∑ j ∈ Finset.range (Nat.log 2 n + 1), q ^ j := Finset.sum_le_sum fun j _ ↦ hblock j
    _ = (q ^ (Nat.log 2 n + 1) - 1) / (q - 1) := geom_sum_eq hq_gt.ne' _
    _ ≤ (q / (q - 1)) * q ^ Nat.log 2 n := by
        rw [pow_succ']
        exact (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one)
          (sub_pos.mpr hq_gt).le).trans_eq (by ring)
    _ ≤ (q / (q - 1)) * (n : ℝ) ^ r := mul_le_mul_of_nonneg_left hqk_le (by positivity)

private lemma sum_inv_poly_threshold_le {Q : ℕ → ℕ → ℕ} {c a : ℝ} (hc : 0 < c) (ha : 1 ≤ a)
    (hQ : ∀ s t : ℕ, 1 ≤ s → 1 ≤ t → (Q s t : ℝ) ≤ c * ((s * t : ℕ) : ℝ) ^ a) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (ramseyThresholdFun Q i : ℝ)⁻¹ ≤
      4 * c ^ (1 / a) * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ (-1 / a) := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  by_cases hex : ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ i < Q (s + 1) (t + 1)
  · obtain ⟨s, t, hs, ht, hQi, heq⟩ := exists_eq_ramseyThresholdFun hex
    have hprod_le : (((s + 1) * (t + 1) : ℕ) : ℝ) ≤ 4 * ((s * t : ℕ) : ℝ) := by
      push_cast; nlinarith [show (1 : ℝ) ≤ s by exact_mod_cast hs,
        show (1 : ℝ) ≤ t by exact_mod_cast ht]
    have hQb : (i : ℝ) < c * (4 * ((s * t : ℕ) : ℝ)) ^ a :=
      (by exact_mod_cast hQi : (i : ℝ) < Q (s + 1) (t + 1)).trans_le
        ((hQ (s + 1) (t + 1) (by omega) (by omega)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hprod_le ha_pos.le) hc.le))
    have hrpow : ((i : ℝ) / c) ^ (1 / a) ≤ 4 * ((s * t : ℕ) : ℝ) := by
      calc ((i : ℝ) / c) ^ (1 / a) ≤ ((4 * ((s * t : ℕ) : ℝ)) ^ a) ^ (1 / a) :=
            Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hc).mpr
              (hQb.le.trans_eq (mul_comm _ _))) (by positivity)
        _ = 4 * ((s * t : ℕ) : ℝ) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel ha_pos.ne', Real.rpow_one]
    rw [Real.div_rpow (by positivity) hc.le] at hrpow
    have hrpow' : (i : ℝ) ^ (1 / a) ≤ 4 * ((s * t : ℕ) : ℝ) * c ^ (1 / a) :=
      (div_le_iff₀ (by positivity)).mp hrpow
    have h1 : (i : ℝ) ^ (1 / a) / (4 * c ^ (1 / a)) ≤ (ramseyThresholdFun Q i : ℝ) := by
      rw [← heq]; exact (div_le_iff₀ (by positivity)).mpr (hrpow'.trans_eq (by ring))
    have hthr_pos : (0 : ℝ) < (ramseyThresholdFun Q i : ℝ) := by
      exact_mod_cast one_le_ramseyThresholdFun_of_exists hex
    calc (ramseyThresholdFun Q i : ℝ)⁻¹ ≤ ((i : ℝ) ^ (1 / a) / (4 * c ^ (1 / a)))⁻¹ :=
          (inv_le_inv₀ hthr_pos (by positivity)).mpr h1
      _ = 4 * c ^ (1 / a) * (i : ℝ) ^ (-1 / a) := by
          rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_div]
  · have hempty : {k : ℕ | ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ i < Q (s + 1) (t + 1) ∧ s * t = k} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨s, t, hs, ht, h, _⟩ ↦ hex ⟨s, t, hs, ht, h⟩
    rw [ramseyThresholdFun_def, hempty, Nat.sInf_empty, Nat.cast_zero, inv_zero]; positivity

private lemma isTheta_max_natCeil {g : ℕ → ℝ} {S : ℕ → ℝ} (C : ℝ) (hC : 0 < C)
    (hg_ev : ∀ᶠ n in atTop, 1 ≤ g n) (hS_le : ∀ n ≥ 2, S n ≤ C * g n) :
    (fun n : ℕ ↦ ((max (Nat.ceil (S n)) (Nat.ceil (g n)) : ℕ) : ℝ)) =Θ[atTop] g := by
  refine ⟨isBigO_iff.mpr ⟨C + 2, ?_⟩, isBigO_iff.mpr ⟨1, ?_⟩⟩
  · filter_upwards [hg_ev, eventually_ge_atTop 2] with n hgn hn2
    have h1 : (Nat.ceil (S n) : ℝ) ≤ C * g n + 1 := by
      by_cases hSn : S n ≤ 0
      · rw [Nat.ceil_eq_zero.mpr hSn, Nat.cast_zero]; nlinarith
      · exact (Nat.ceil_lt_add_one (not_le.mp hSn).le).le.trans (by linarith [hS_le n hn2])
    have h2 : (Nat.ceil (g n) : ℝ) ≤ g n + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith), Nat.cast_max]
    refine max_le ?_ ?_ <;> nlinarith
  · filter_upwards [hg_ev] with n hgn
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact (Nat.le_ceil (g n)).trans
      (by exact_mod_cast le_max_right (Nat.ceil (S n)) (Nat.ceil (g n)))

/-- Linear Ramsey clique-cover bound (`a = 1`): `CC(D) ≤ h(n) · MAIS(D)` with
`h =Θ[atTop] log`. -/
theorem exists_theta_log_cliqueCoverNumber_le_of_ramsey_linear {𝒢 : DigraphClass}
    (h𝒢 : IsHereditaryDigraphClass 𝒢) {c : ℝ} (hc : 0 < c)
    (hQ : ∀ s t : ℕ, 1 ≤ s → 1 ≤ t → (vecRamsey 𝒢 s t : ℝ) ≤ c * ((s * t : ℕ) : ℝ)) :
    ∃ h : ℕ → ℕ,
      (∀ ⦃V : Type⦄ [Finite V] (D : Digraph V), 𝒢 D → D.IsLoopless →
        D.cliqueCoverNumber.toNat ≤ h (Nat.card V) * D.mais) ∧
      (fun n : ℕ ↦ (h n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  let S : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.Icc 1 n, (ramseyThresholdFun (vecRamsey 𝒢) i : ℝ)⁻¹
  let h : ℕ → ℕ := fun n ↦ max (Nat.ceil (S n)) (Nat.ceil (Real.log (n : ℝ)))
  refine ⟨h, fun V _ D hD hloop ↦ ?_, ?_⟩
  · have hcc := cliqueCoverNumber_toNat_le_sum_inv_ramseyThresholdFun_mul_mais h𝒢 (vecRamsey 𝒢)
      (fun _ _ _ _ ↦ le_rfl) hD hloop
    have hS_le : S (Nat.card V) ≤ (h (Nat.card V) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ (Nat.ceil (Real.log (Nat.card V : ℝ))))
    exact_mod_cast hcc.trans (mul_le_mul_of_nonneg_right hS_le (Nat.cast_nonneg _))
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hS_bound : ∀ n ≥ 2, S n ≤ (8 * c / Real.log 2) * Real.log (n : ℝ) := fun n hn ↦ by
      have hpoly := sum_inv_poly_threshold_le hc le_rfl (fun s t hs ht ↦ by
        simpa only [Real.rpow_one] using hQ s t hs ht) n
      simp only [div_one, Real.rpow_one, Real.rpow_neg_one] at hpoly
      have hlog_ge : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
        have h2 := Real.log_le_log (by positivity)
          (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n)
        rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
      have hk1 : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast Nat.log_pos (by decide) hn
      have hnat_log : (Nat.log 2 n : ℝ) + 1 ≤ (2 / Real.log 2) * Real.log (n : ℝ) := calc
        (Nat.log 2 n : ℝ) + 1 ≤ 2 * (Nat.log 2 n : ℝ) := by linarith
        _ = (2 / Real.log 2) * ((Nat.log 2 n : ℝ) * Real.log 2) := by field_simp [hlog2_pos.ne']
        _ ≤ (2 / Real.log 2) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      exact hpoly.trans ((mul_le_mul_of_nonneg_left ((sum_Icc_inv_le_natLog_add_one n).trans
        hnat_log) (by positivity)).trans_eq (by ring))
    have hlog_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hexp : Real.exp 1 ≤ 3 :=
        (Real.exp_bound' zero_le_one le_rfl (n := 3) (by decide)).trans
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
      have hle : Real.exp 1 ≤ (n : ℝ) := hexp.trans (by exact_mod_cast hn)
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hle
    exact isTheta_max_natCeil (8 * c / Real.log 2) (by positivity) hlog_ev hS_bound

/-- Polynomial Ramsey clique-cover bound (`a > 1`): `CC(D) ≤ h(n) · MAIS(D)` with
`h =Θ[atTop] n ^ (1 - 1 / a)`. -/
theorem exists_theta_rpow_cliqueCoverNumber_le_of_ramsey_poly {𝒢 : DigraphClass}
    (h𝒢 : IsHereditaryDigraphClass 𝒢) {c a : ℝ} (hc : 0 < c) (ha : 1 < a)
    (hQ : ∀ s t : ℕ, 1 ≤ s → 1 ≤ t → (vecRamsey 𝒢 s t : ℝ) ≤ c * ((s * t : ℕ) : ℝ) ^ a) :
    ∃ h : ℕ → ℕ,
      (∀ ⦃V : Type⦄ [Finite V] (D : Digraph V), 𝒢 D → D.IsLoopless →
        D.cliqueCoverNumber.toNat ≤ h (Nat.card V) * D.mais) ∧
      (fun n : ℕ ↦ (h n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - 1 / a)) := by
  let S : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.Icc 1 n, (ramseyThresholdFun (vecRamsey 𝒢) i : ℝ)⁻¹
  let h : ℕ → ℕ := fun n ↦ max (Nat.ceil (S n)) (Nat.ceil ((n : ℝ) ^ (1 - 1 / a)))
  refine ⟨h, fun V _ D hD hloop ↦ ?_, ?_⟩
  · have hcc := cliqueCoverNumber_toNat_le_sum_inv_ramseyThresholdFun_mul_mais h𝒢 (vecRamsey 𝒢)
      (fun _ _ _ _ ↦ le_rfl) hD hloop
    have hS_le : S (Nat.card V) ≤ (h (Nat.card V) : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast le_max_left _ (Nat.ceil ((Nat.card V : ℝ) ^ (1 - 1 / a))))
    exact_mod_cast hcc.trans (mul_le_mul_of_nonneg_right hS_le (Nat.cast_nonneg _))
  · have hr_pos : 0 < 1 - 1 / a := sub_pos.mpr ((div_lt_one (zero_lt_one.trans ha)).mpr ha)
    set q : ℝ := (2 : ℝ) ^ (1 - 1 / a)
    have hq_gt : 1 < q := Real.one_lt_rpow (by norm_num) hr_pos
    set C : ℝ := 4 * c ^ (1 / a) * (q / (q - 1))
    have hS_bound : ∀ n ≥ 2, S n ≤ C * (n : ℝ) ^ (1 - 1 / a) := fun n _ ↦
      ((sum_inv_poly_threshold_le hc ha.le hQ n).trans (mul_le_mul_of_nonneg_left
        (sum_Icc_rpow_neg_inv_le_of_one_lt ha n) (by positivity))).trans_eq (by ring)
    have hrpow_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) ^ (1 - 1 / a) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact Real.one_le_rpow (by exact_mod_cast hn) hr_pos.le
    exact isTheta_max_natCeil C (by positivity) hrpow_ev hS_bound

end PolyRamseyBounds

end Digraph

namespace SimpleGraph

section UndirectedPolyRamseyBounds

/-- Asymmetric polynomial undirected Ramsey clique-cover bound: `θ(G) ≤ h(n) · α(G)` with
`h =Θ[atTop] log` when `max a b = 1` and `h =Θ[atTop] n ^ (1 - 1 / max a b)` otherwise. -/
theorem exists_theta_cliqueCoverNumber_le_of_ramsey_poly_two {𝒳 : GraphClass}
    (h𝒳 : IsHereditaryGraphClass 𝒳) {c a b : ℝ} (hc : 0 < c) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hQ : ∀ s t : ℕ, 1 ≤ s → 1 ≤ t →
      (graphRamsey 𝒳 s t : ℝ) ≤ c * (s : ℝ) ^ a * (t : ℝ) ^ b) :
    ∃ h : ℕ → ℕ,
      (∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒳 G →
        (PaperLib.SimpleGraph.cliqueCoverNumber G).toNat ≤ h (Nat.card V) * G.indepNum) ∧
      (if max a b = 1 then (fun n : ℕ ↦ (h n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ Real.log (n : ℝ))
        else (fun n : ℕ ↦ (h n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - 1 / max a b))) := by
  have hQ' : ∀ s t : ℕ, 1 ≤ s → 1 ≤ t →
      (Digraph.vecRamsey 𝒳.toDigraphClass s t : ℝ) ≤ c * ((s * t : ℕ) : ℝ) ^ max a b := by
    intro s t hs ht
    rw [← graphRamsey_eq_vecRamsey_toDigraphClass 𝒳 hs ht]
    have hmul : c * (s : ℝ) ^ a * (t : ℝ) ^ b ≤ c * ((s : ℝ) * (t : ℝ)) ^ max a b := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      have hsa := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs : (1 : ℝ) ≤ s)
        (le_max_left a b)
      have htb := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht : (1 : ℝ) ≤ t)
        (le_max_right a b)
      nlinarith [mul_le_mul hsa htb (by positivity) (by positivity)]
    push_cast; exact (hQ s t hs ht).trans hmul
  by_cases hm : max a b = 1
  · obtain ⟨h, hh, hth⟩ := Digraph.exists_theta_log_cliqueCoverNumber_le_of_ramsey_linear
      h𝒳.toDigraphClass hc fun s t hs ht ↦ by simpa [hm] using hQ' s t hs ht
    refine ⟨h, fun V _ G hG ↦ ?_, by rw [ite_eq_left hm]; exact hth⟩
    simpa only [Digraph.cliqueCoverNumber_toDigraph, Digraph.mais_toDigraph] using
      hh G.toDigraph ((GraphClass.toDigraphClass_toDigraph_iff 𝒳 G).mpr hG) G.isLoopless_toDigraph
  · have hgt1 : 1 < max a b := by
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab] at hm ⊢
        exact lt_of_le_of_ne hb (Ne.symm hm)
      · rw [max_eq_left hba] at hm ⊢
        exact lt_of_le_of_ne ha (Ne.symm hm)
    obtain ⟨h, hh, hth⟩ := Digraph.exists_theta_rpow_cliqueCoverNumber_le_of_ramsey_poly
      h𝒳.toDigraphClass hc hgt1 hQ'
    refine ⟨h, fun V _ G hG ↦ ?_, by rw [ite_eq_right hm]; exact hth⟩
    simpa only [Digraph.cliqueCoverNumber_toDigraph, Digraph.mais_toDigraph] using
      hh G.toDigraph ((GraphClass.toDigraphClass_toDigraph_iff 𝒳 G).mpr hG) G.isLoopless_toDigraph

end UndirectedPolyRamseyBounds

/-! ### 3. General Simple Graphs (Erdős 1967 / Boppana–Halldórsson) -/

section BoppanaHalldorsson

private lemma choose_le_rpow_exp_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((a + b).choose a : ℝ) ≤ (2 * Real.exp 1 * (b : ℝ) / (a : ℝ)) ^ a := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hdesc : ((a + b).choose a : ℝ) * (a.factorial : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ a := by
    exact_mod_cast (by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose (a + b) a]
      exact Nat.descFactorial_le_pow (a + b) a : (a + b).choose a * a.factorial ≤ (a + b) ^ a)
  have hpow_fac : ((a : ℝ) ^ a / (a.factorial : ℝ)) ≤ (Real.exp 1) ^ a := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (a : ℝ)) (Nat.cast_nonneg a) (a + 1)
    have hmem : a ∈ Finset.range (a + 1) := Finset.mem_range.mpr (Nat.lt_succ_self a)
    calc (a : ℝ) ^ a / (a.factorial : ℝ)
        ≤ Real.exp (a : ℝ) := (Finset.single_le_sum (f := fun i ↦ (a : ℝ) ^ i / (i.factorial : ℝ))
            (fun _ _ ↦ by positivity) hmem).trans hsum
      _ = (Real.exp 1) ^ a := by rw [← Real.exp_nat_mul 1 a, mul_one]
  have h4 : (((a + b : ℕ) : ℝ) / (a : ℝ)) ≤ 2 * (b : ℝ) / (a : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega : a + b ≤ 2 * b)) ha_pos.le
  calc ((a + b).choose a : ℝ)
      ≤ ((a + b : ℕ) : ℝ) ^ a / (a.factorial : ℝ) := (le_div_iff₀ (by positivity)).mpr hdesc
    _ = (((a + b : ℕ) : ℝ) / (a : ℝ)) ^ a * ((a : ℝ) ^ a / (a.factorial : ℝ)) := by
        rw [div_pow]; field_simp [ha_pos.ne']
    _ ≤ (2 * (b : ℝ) / (a : ℝ)) ^ a * (Real.exp 1) ^ a :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h4 a) hpow_fac (by positivity) (by positivity)
    _ = (2 * Real.exp 1 * (b : ℝ) / (a : ℝ)) ^ a := by rw [← mul_pow]; congr 1; ring

/-- **Erdős (1967) Lemma**: for `s, t, n ≥ 1` with `n < \binom{s + t}{s}`,
`(Real.log n)^2 / 16 < s * t`. -/
theorem erdos_1967_log_sq_lt {n s t : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hch : n < (s + t).choose s) : (Real.log (n : ℝ)) ^ 2 / 16 < ((s * t : ℕ) : ℝ) := by
  have hsym : ∀ a b : ℕ, 1 ≤ a → a ≤ b → n < (a + b).choose a →
      (Real.log (n : ℝ)) ^ 2 / 16 < ((a * b : ℕ) : ℝ) := fun a b ha hab hnab ↦ by
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hlog_n : Real.log (n : ℝ) < (a : ℝ) * Real.log (2 * Real.exp 1 * (b : ℝ) / (a : ℝ)) := by
      have h := Real.log_lt_log (by exact_mod_cast hn)
        ((by exact_mod_cast hnab : (n : ℝ) < _).trans_le (choose_le_rpow_exp_of_le ha hab))
      rwa [Real.log_pow] at h
    set u : ℝ := Real.sqrt ((b : ℝ) / (a : ℝ))
    have hu_ge : 1 ≤ u := by
      rw [Real.le_sqrt' zero_lt_one, one_pow, one_le_div ha_pos]; exact_mod_cast hab
    have hlog_split : Real.log (2 * Real.exp 1 * (b : ℝ) / (a : ℝ)) =
        Real.log (2 * Real.exp 1) + 2 * Real.log u := by
      have harg : 2 * Real.exp 1 * (b : ℝ) / (a : ℝ) = (2 * Real.exp 1) * u ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; ring
      rw [harg, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; rfl
    have hlog2e : Real.log (2 * Real.exp 1) ≤ 2 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogu : Real.log u ≤ u :=
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hu_ge)).trans (by linarith)
    have hrt_prod : (a : ℝ) * u = Real.sqrt ((a : ℝ) * (b : ℝ)) := by
      conv_lhs => rw [← Real.sqrt_sq ha_pos.le, ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [ha_pos.ne']
    have hlt_sqrt : Real.log (n : ℝ) < 4 * Real.sqrt ((a : ℝ) * (b : ℝ)) := calc
      Real.log (n : ℝ) < (a : ℝ) * Real.log (2 * Real.exp 1 * (b : ℝ) / (a : ℝ)) := hlog_n
      _ ≤ (a : ℝ) * (4 * u) := mul_le_mul_of_nonneg_left (by linarith) ha_pos.le
      _ = 4 * Real.sqrt ((a : ℝ) * (b : ℝ)) := by rw [← hrt_prod]; ring
    have hsq := pow_lt_pow_left₀ hlt_sqrt (Real.log_nonneg (by exact_mod_cast hn)) (n := 2)
      (by decide)
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq; push_cast; linarith
  rcases le_total s t with hst | hts
  · exact hsym s t hs hst hch
  · rw [mul_comm s t]; exact hsym t s ht hts (by rwa [Nat.choose_symm_add, add_comm t s])

private lemma uRamseyBound_threshold_exists {n : ℕ} (hn : 1 ≤ n) :
    ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ n < uRamseyBound (s + 1) (t + 1) := by
  refine ⟨n, 1, hn, le_rfl, ?_⟩
  rw [uRamseyBound_def, show n + 1 + (1 + 1) - 2 = n + 1 by omega, show n + 1 - 1 = n by omega,
    ← Nat.choose_symm (by omega : n ≤ n + 1), show n + 1 - n = 1 by omega, Nat.choose_one_right]
  omega

/-- Lower bound `(Real.log n)^2 / 16 < ramseyThresholdFun uRamseyBound n` for `n ≥ 1`. -/
theorem log_sq_div_sixteen_lt_ramseyThresholdFun_uRamseyBound {n : ℕ} (hn : 1 ≤ n) :
    (Real.log (n : ℝ)) ^ 2 / 16 < (Digraph.ramseyThresholdFun uRamseyBound n : ℝ) := by
  obtain ⟨s, t, hs, ht, hQn, heq⟩ :=
    Digraph.exists_eq_ramseyThresholdFun (uRamseyBound_threshold_exists hn)
  rw [← heq]
  rw [uRamseyBound_def, show s + 1 + (t + 1) - 2 = s + t by omega, Nat.add_sub_cancel] at hQn
  exact erdos_1967_log_sq_lt hn hs ht hQn

private lemma pow_half_mul_add_one_sq_le (k : ℕ) : 2 ^ (k / 2) * (k + 1) ^ 2 ≤ 64 * 2 ^ k := by
  have haux : ∀ m : ℕ, (2 * m + 1) ^ 2 ≤ 64 * 2 ^ m := fun m ↦ by
    induction m with
    | zero => decide
    | succ m ih =>
      rcases lt_or_ge m 2 with hm | hm
      · interval_cases m <;> decide
      · have h8 : 8 * m + 8 ≤ (2 * m + 1) ^ 2 := by nlinarith
        calc (2 * (m + 1) + 1) ^ 2 = (2 * m + 1) ^ 2 + (8 * m + 8) := by ring
          _ ≤ 64 * 2 ^ m + 64 * 2 ^ m := add_le_add ih (h8.trans ih)
          _ = 64 * 2 ^ (m + 1) := by rw [pow_succ]; ring
  have h1 : (k + 1) ^ 2 ≤ 64 * 2 ^ (k - k / 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (haux (k - k / 2))
  calc 2 ^ (k / 2) * (k + 1) ^ 2 ≤ 2 ^ (k / 2) * (64 * 2 ^ (k - k / 2)) :=
        Nat.mul_le_mul_left _ h1
    _ = 64 * 2 ^ k := by rw [← mul_assoc, mul_comm (2 ^ (k / 2)) 64, mul_assoc, ← pow_add,
        show k / 2 + (k - k / 2) = k by omega]

/-- Elementary dyadic harmonic sum bound `(∑ i ∈ Icc 1 n, 1 / f_Q(i)) ≤ 320 * n / (Real.log n)^2`
for `uRamseyBound`. -/
theorem sum_inv_ramseyThresholdFun_uRamseyBound_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (Digraph.ramseyThresholdFun uRamseyBound i : ℝ)⁻¹ ≤
      320 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
  have h1_le : ∀ i : ℕ, 1 ≤ i → (1 : ℝ) ≤ (Digraph.ramseyThresholdFun uRamseyBound i : ℝ) :=
    fun i hi ↦ by
      exact_mod_cast Digraph.one_le_ramseyThresholdFun_of_exists (uRamseyBound_threshold_exists hi)
  set k := Nat.log 2 n
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  by_cases hk1 : k = 1
  · have hn_le : n ≤ 3 := by
      have := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
      have hk_eq : Nat.log 2 n = 1 := hk1
      rw [hk_eq] at this; omega
    have hsum3 : ∑ i ∈ Finset.Icc 1 n, (Digraph.ramseyThresholdFun uRamseyBound i : ℝ)⁻¹ ≤ 3 := by
      calc ∑ i ∈ Finset.Icc 1 n, (Digraph.ramseyThresholdFun uRamseyBound i : ℝ)⁻¹
          ≤ ∑ _ ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun i hi ↦
            inv_le_one_of_one_le₀ (h1_le i (Finset.mem_Icc.mp hi).1)
        _ ≤ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
          exact_mod_cast (by omega : n + 1 - 1 ≤ 3)
    have hsq4 : (Real.log (n : ℝ)) ^ 2 ≤ 4 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hn3 : (n : ℝ) ≤ 3 := by exact_mod_cast hn_le
      have h2 : Real.log (n : ℝ) ≤ 2 :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      nlinarith
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact hsum3.trans ((le_div_iff₀ (sq_pos_of_pos hlog_pos)).mpr (by linarith))
  have hk2 : 2 ≤ k := by have := Nat.log_pos (by decide : 1 < 2) hn; omega
  have h2k_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlog_lt_mul : Real.log (n : ℝ) < ((k : ℝ) + 1) * Real.log 2 := by
    have h1 := Real.log_lt_log (by positivity)
      (by exact_mod_cast Nat.lt_pow_succ_log_self (by decide) n : (n : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ))
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1; push_cast at h1; exact h1
  rw [Digraph.split_Icc_half_log n hn]
  have hpart1 : ∑ i ∈ Finset.Icc 1 (2 ^ (k / 2)),
      (Digraph.ramseyThresholdFun uRamseyBound i : ℝ)⁻¹ ≤
        64 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    have hsum1 : ∑ i ∈ Finset.Icc 1 (2 ^ (k / 2)),
        (Digraph.ramseyThresholdFun uRamseyBound i : ℝ)⁻¹ ≤ (2 ^ (k / 2) : ℝ) := by
      calc ∑ i ∈ Finset.Icc 1 (2 ^ (k / 2)),
            (Digraph.ramseyThresholdFun uRamseyBound i : ℝ)⁻¹
          ≤ ∑ _ ∈ Finset.Icc 1 (2 ^ (k / 2)), (1 : ℝ) := Finset.sum_le_sum fun i hi ↦
            inv_le_one_of_one_le₀ (h1_le i (Finset.mem_Icc.mp hi).1)
        _ = (2 ^ (k / 2) : ℝ) := by rw [Finset.sum_const, Nat.card_Icc]; simp
    have hsq := pow_le_pow_left₀ hlog_pos.le (Digraph.real_log_lt_natLog_add_one (by omega)).le 2
    have hnat : (2 ^ (k / 2) : ℝ) * ((k : ℝ) + 1) ^ 2 ≤ 64 * (n : ℝ) := by
      exact_mod_cast (pow_half_mul_add_one_sq_le k).trans (Nat.mul_le_mul_left 64 h2k_le)
    exact hsum1.trans ((le_div_iff₀ (sq_pos_of_pos hlog_pos)).mpr
      ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans hnat))
  have hpart2 : ∑ i ∈ Finset.Ioc (2 ^ (k / 2)) n,
      (Digraph.ramseyThresholdFun uRamseyBound i : ℝ)⁻¹ ≤
        256 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    have hle2 : ∀ i ∈ Finset.Ioc (2 ^ (k / 2)) n,
        (Digraph.ramseyThresholdFun uRamseyBound i : ℝ)⁻¹ ≤
          256 / (Real.log (n : ℝ)) ^ 2 := fun i hi ↦ by
      simp only [Finset.mem_Ioc] at hi
      have hi1 : 1 ≤ i := (Nat.one_le_pow _ 2 (by decide)).trans hi.1.le
      have hlog_ge : k / 2 ≤ Nat.log 2 i := Nat.le_log_of_pow_le (by decide) hi.1.le
      have hlog_i_ge : Real.log (n : ℝ) / 4 ≤ Real.log (i : ℝ) := by
        have h2 := Real.log_le_log (by positivity)
          (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : ((2 ^ Nat.log 2 i : ℕ) : ℝ) ≤ i)
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
        have h3 : (k : ℝ) + 1 ≤ 4 * (Nat.log 2 i : ℝ) := by
          exact_mod_cast (by omega : k + 1 ≤ 4 * (k / 2)).trans (Nat.mul_le_mul_left 4 hlog_ge)
        have h4 : Real.log (n : ℝ) ≤ 4 * ((Nat.log 2 i : ℝ) * Real.log 2) :=
          hlog_lt_mul.le.trans ((mul_le_mul_of_nonneg_right h3
            (Real.log_pos (by norm_num)).le).trans_eq (by ring))
        linarith
      have hthr_ge : (Real.log (n : ℝ)) ^ 2 / 256 <
          (Digraph.ramseyThresholdFun uRamseyBound i : ℝ) := by
        have hsq : (Real.log (n : ℝ)) ^ 2 / 16 ≤ (Real.log (i : ℝ)) ^ 2 := by
          nlinarith [pow_le_pow_left₀ (by positivity) hlog_i_ge 2]
        linarith [log_sq_div_sixteen_lt_ramseyThresholdFun_uRamseyBound hi1]
      exact ((inv_le_inv₀ (by linarith [h1_le i hi1]) (by positivity)).mpr hthr_ge.le).trans_eq
        (inv_div _ _)
    have hcard : (Finset.Ioc (2 ^ (k / 2)) n).card ≤ n := by
      rw [Nat.card_Ioc]; exact Nat.sub_le _ _
    calc ∑ i ∈ Finset.Ioc (2 ^ (k / 2)) n, (Digraph.ramseyThresholdFun uRamseyBound i : ℝ)⁻¹
        ≤ ∑ _ ∈ Finset.Ioc (2 ^ (k / 2)) n, (256 / (Real.log (n : ℝ)) ^ 2) := Finset.sum_le_sum hle2
      _ ≤ (n : ℝ) * (256 / (Real.log (n : ℝ)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
      _ = 256 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by ring
  exact (add_le_add hpart1 hpart2).trans_eq (by ring)

/-- Constructive Boppana–Halldórsson clique-cover bound `320 * (|V| / (log |V|)^2) * α(G)`. -/
theorem uRamsey_cliqueCover_length_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    let pick : ∀ S : Finset V, S.Nonempty → Finset V := fun S _ ↦ (uRamsey G S).1
    let hpick : ∀ (S : Finset V) (hS : S.Nonempty), (pick S hS).Nonempty ∧ pick S hS ⊆ S :=
      fun S hS ↦ ⟨((uRamsey_spec G S).2.2.2.2 hS).1, (uRamsey_spec G S).1⟩
    let L := Digraph.iterativeCliqueCover pick hpick
    PaperLib.SimpleGraph.IsCliqueCoverable G L.length ∧
      (L.length : ℝ) ≤
        (320 * (Fintype.card V : ℝ) / (Real.log (Fintype.card V : ℝ)) ^ 2) *
          (G.indepNum : ℝ) := by
  have hspec : ∀ (S : Finset V) (hS : S.Nonempty),
      let p := uRamsey G S
      p.1 ⊆ S ∧ p.2 ⊆ S ∧ p.1.Nonempty ∧ p.2.Nonempty ∧
      G.IsClique (p.1 : Set V) ∧ G.IsIndepSet (p.2 : Set V) ∧
      (∀ s t : ℕ, 1 ≤ s → 1 ≤ t → uRamseyBound s t ≤ S.card → s ≤ p.1.card ∨ t ≤ p.2.card) :=
    fun S hS ↦ let hs := uRamsey_spec G S; let hne := hs.2.2.2.2 hS
    ⟨hs.1, hs.2.1, hne.1, hne.2, hs.2.2.1, hs.2.2.2.1,
      fun _ _ h1 h2 hc ↦ uRamsey_ramsey_bound G S h1 h2 hc⟩
  have hres := iterativeCliqueCover_ramsey_length_le G uRamseyBound (fun S _ ↦ uRamsey G S) hspec
  exact ⟨hres.1, hres.2.trans (mul_le_mul_of_nonneg_right
    (sum_inv_ramseyThresholdFun_uRamseyBound_le hn) (Nat.cast_nonneg _))⟩

/-- Existential Boppana–Halldórsson clique-cover bound `320 * (|V| / (log |V|)^2) * α(G)` over
arbitrary finite vertex types `V : Type*`. -/
theorem cliqueCoverNumber_toNat_le_div_log_sq_mul_indepNum {V : Type*} [Finite V]
    (G : SimpleGraph V) (hn : 2 ≤ Nat.card V) :
    ((PaperLib.SimpleGraph.cliqueCoverNumber G).toNat : ℝ) ≤
      (320 * (Nat.card V : ℝ) / (Real.log (Nat.card V : ℝ)) ^ 2) * (G.indepNum : ℝ) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hcov, hlen⟩ := uRamsey_cliqueCover_length_le G (by rwa [← Nat.card_eq_fintype_card])
  have hcc := PaperLib.SimpleGraph.cliqueCoverNumber_le_iff_isCliqueCoverable.mpr hcov
  rw [← ENat.natCast_toNat (PaperLib.SimpleGraph.cliqueCoverNumber_ne_top_of_finite G),
    Nat.cast_le] at hcc
  rw [Nat.card_eq_fintype_card]
  exact (Nat.cast_le.mpr hcc).trans hlen

end BoppanaHalldorsson

end SimpleGraph
