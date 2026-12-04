module

public import PaperLib.Combinatorics.Digraph.GirthSize
public import PaperLib.Combinatorics.Digraph.Subdigraph
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Extremal Conjectures for $k$-Geodetic Digraphs

This module records the open extremal conjectures of Tuite, Erskine, and Salia (2023) for strongly
connected $k$-geodetic digraphs and directed $(k + 1)$-cycle counts in $k$-geodetic digraphs,
together with their arithmetic normal forms, unconditional verification at the boundary order
$n = k + 1$, and error-term monotonicity:

1. **Strongly connected $k$-geodetic size conjecture** (`Digraph.StrongGeodeticSizeConjectureAt`,
   `Digraph.StrongGeodeticSizeConjecture`): for $k \ge 2$, $n \ge k + 1$, and
   $n \le (k + 1)\lfloor n / k \rfloor$, the maximum arc count of a strongly connected $k$-geodetic
   digraph on `Fin n` equals $\lfloor n / k \rfloor^2 - (k + 2)\lfloor n / k \rfloor + 2n$.
2. **Boundary verification**: arithmetic rewrite `strongGeodeticTarget_eq_nat` into the
   subtraction-free form $r^2 + (k - 2)r + 2s$, and unconditional proof of
   `strongGeodeticSizeConjectureAt_succ` at $n = k + 1$ for every $k \ge 2$.
3. **Directed $(k + 1)$-cycle count conjectures** (`Digraph.GeodeticCycleCountConjecture`,
   `Digraph.GeodeticCycleLinearErrorConjecture`), implication
   `GeodeticCycleCountConjecture.linearError`, and empty-order vanishing
   `subdigraphCount_directedCycle_fin_zero`.

## Main declarations

- `Digraph.StrongGeodeticSizeConjectureAt`, `Digraph.strongGeodeticSizeConjectureAt_def`,
  `Digraph.strongGeodeticSizeConjectureAt_iff`
- `Digraph.StrongGeodeticSizeConjecture`, `Digraph.strongGeodeticSizeConjecture_def`,
  `Digraph.strongGeodeticSizeConjecture_iff`
- `Digraph.strongGeodeticTarget_eq_nat`, `Digraph.strongGeodeticSizeConjectureAt_succ`
- `Digraph.GeodeticCycleCountConjecture`, `Digraph.geodeticCycleCountConjecture_def`,
  `Digraph.geodeticCycleCountConjecture_iff`
- `Digraph.GeodeticCycleLinearErrorConjecture`, `Digraph.geodeticCycleLinearErrorConjecture_def`,
  `Digraph.geodeticCycleLinearErrorConjecture_iff`
- `Digraph.GeodeticCycleCountConjecture.linearError`,
  `Digraph.subdigraphCount_directedCycle_fin_zero`

## References

- J. Tuite, G. Erskine, and N. Salia, *Turán problems for $k$-geodetic digraphs*, Graphs and
  Combinatorics **39** (2023), Article 41.
-/

public section

namespace Digraph

open Asymptotics Filter

section StrongSizeConjecture

/-- The **Tuite–Erskine–Salia strongly connected $k$-geodetic size conjecture** at order `n` and
geodecity parameter `k`: for `2 ≤ k`, `k + 1 ≤ n`, and `n ≤ (k + 1) * (n / k)`, the maximum arc
count among strongly connected `k`-geodetic digraphs on `Fin n` is
`(n / k : ℤ) ^ 2 - (k + 2 : ℤ) * (n / k : ℤ) + 2 * (n : ℤ)`. -/
def StrongGeodeticSizeConjectureAt (n k : ℕ) : Prop :=
  2 ≤ k → k + 1 ≤ n → n ≤ (k + 1) * (n / k) →
    (∀ D : Digraph (Fin n), D.IsStronglyConnected → D.IsGeodetic k →
      (D.arcCount : ℤ) ≤ ((n / k : ℕ) : ℤ) ^ 2 - (k + 2 : ℤ) * ((n / k : ℕ) : ℤ) + 2 * (n : ℤ)) ∧
    ∃ D : Digraph (Fin n), D.IsStronglyConnected ∧ D.IsGeodetic k ∧
      (D.arcCount : ℤ) = ((n / k : ℕ) : ℤ) ^ 2 - (k + 2 : ℤ) * ((n / k : ℕ) : ℤ) + 2 * (n : ℤ)

/-- Definitional unfolding of `Digraph.StrongGeodeticSizeConjectureAt`. -/
lemma strongGeodeticSizeConjectureAt_def (n k : ℕ) :
    StrongGeodeticSizeConjectureAt n k =
      (2 ≤ k → k + 1 ≤ n → n ≤ (k + 1) * (n / k) →
        (∀ D : Digraph (Fin n), D.IsStronglyConnected → D.IsGeodetic k →
          (D.arcCount : ℤ) ≤
            ((n / k : ℕ) : ℤ) ^ 2 - (k + 2 : ℤ) * ((n / k : ℕ) : ℤ) + 2 * (n : ℤ)) ∧
        ∃ D : Digraph (Fin n), D.IsStronglyConnected ∧ D.IsGeodetic k ∧
          (D.arcCount : ℤ) =
            ((n / k : ℕ) : ℤ) ^ 2 - (k + 2 : ℤ) * ((n / k : ℕ) : ℤ) + 2 * (n : ℤ)) := by rfl

/-- Characterization of `Digraph.StrongGeodeticSizeConjectureAt`. -/
@[simp, grind =] theorem strongGeodeticSizeConjectureAt_iff {n k : ℕ} :
    StrongGeodeticSizeConjectureAt n k ↔
      (2 ≤ k → k + 1 ≤ n → n ≤ (k + 1) * (n / k) →
        (∀ D : Digraph (Fin n), D.IsStronglyConnected → D.IsGeodetic k →
          (D.arcCount : ℤ) ≤
            ((n / k : ℕ) : ℤ) ^ 2 - (k + 2 : ℤ) * ((n / k : ℕ) : ℤ) + 2 * (n : ℤ)) ∧
        ∃ D : Digraph (Fin n), D.IsStronglyConnected ∧ D.IsGeodetic k ∧
          (D.arcCount : ℤ) =
            ((n / k : ℕ) : ℤ) ^ 2 - (k + 2 : ℤ) * ((n / k : ℕ) : ℤ) + 2 * (n : ℤ)) := by rfl

/-- The **Tuite–Erskine–Salia strongly connected $k$-geodetic size conjecture** at parameter `k`:
`StrongGeodeticSizeConjectureAt n k` holds for every `n : ℕ`. -/
def StrongGeodeticSizeConjecture (k : ℕ) : Prop :=
  ∀ n : ℕ, StrongGeodeticSizeConjectureAt n k

/-- Definitional unfolding of `Digraph.StrongGeodeticSizeConjecture`. -/
lemma strongGeodeticSizeConjecture_def (k : ℕ) :
    StrongGeodeticSizeConjecture k = ∀ n : ℕ, StrongGeodeticSizeConjectureAt n k := by rfl

/-- Characterization of `Digraph.StrongGeodeticSizeConjecture`. -/
@[simp, grind =] theorem strongGeodeticSizeConjecture_iff {k : ℕ} :
    StrongGeodeticSizeConjecture k ↔ ∀ n : ℕ, StrongGeodeticSizeConjectureAt n k := by rfl

/-- For `2 ≤ k`, the conjectured extremal expression `(n / k)^2 - (k + 2)(n / k) + 2n` in `ℤ`
coincides with the nonnegative natural number `(n / k)^2 + (k - 2)(n / k) + 2(n % k)`. -/
theorem strongGeodeticTarget_eq_nat {n k : ℕ} (hk : 2 ≤ k) :
    ((n / k : ℕ) : ℤ) ^ 2 - (k + 2 : ℤ) * ((n / k : ℕ) : ℤ) + 2 * (n : ℤ) =
      (((n / k) ^ 2 + (k - 2) * (n / k) + 2 * (n % k) : ℕ) : ℤ) := by
  have hdiv : k * (n / k) + n % k = n := Nat.div_add_mod n k
  have hcast : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
  push_cast
  rw [hcast]
  have hdiv_z : (k : ℤ) * ((n / k : ℕ) : ℤ) + ((n % k : ℕ) : ℤ) = (n : ℤ) := by
    exact_mod_cast hdiv
  nlinarith

private lemma walk_endpoint_directedCycle {m : ℕ} {u : Fin m} :
    ∀ {v : Fin m} (p : TauCeti.ArrowWalk (directedCycle m).AdjHom u v),
      v.val = (u.val + p.length) % m
  | _, @Quiver.Path.nil _ .(_) _ => (Nat.mod_eq_of_lt u.isLt).symm
  | _, @Quiver.Path.cons _ .(_) _ x y q e => by
    change y.val = (u.val + (TauCeti.ArrowWalk.length q + 1)) % m
    have hxy : (x.val + 1) % m = y.val := (directedCycle_adj x y).mp e.down
    rw [← hxy, walk_endpoint_directedCycle q, Nat.mod_add_mod, add_assoc]

private lemma walk_eq_of_length_eq_directedCycle {m : ℕ} :
    ∀ (l : ℕ) {u v : Fin m} (p q : TauCeti.ArrowWalk (directedCycle m).AdjHom u v),
      p.length = l → q.length = l → p = q
  | 0, _, _, p, q, hp, hq => by
    cases p with
    | nil => cases q with | nil => rfl | cons _ _ => simp at hq
    | cons _ _ => simp at hp
  | l + 1, _, v, p, q, hp, hq => by
    cases p with
    | nil => simp at hp
    | @cons z₁ _ p' e₁ =>
      cases q with
      | nil => simp at hq
      | @cons z₂ _ q' e₂ =>
        have h1 : (z₁.val + 1) % m = v.val := (directedCycle_adj z₁ v).mp e₁.down
        have h2 : (z₂.val + 1) % m = v.val := (directedCycle_adj z₂ v).mp e₂.down
        have hz : z₁ = z₂ := Fin.ext (by
          have := z₁.isLt; have := z₂.isLt
          by_cases hlt₁ : z₁.val + 1 < m <;> by_cases hlt₂ : z₂.val + 1 < m
          · rw [Nat.mod_eq_of_lt hlt₁] at h1; rw [Nat.mod_eq_of_lt hlt₂] at h2; omega
          · rw [Nat.mod_eq_of_lt hlt₁] at h1
            rw [show z₂.val + 1 = m by omega, Nat.mod_self] at h2; omega
          · rw [show z₁.val + 1 = m by omega, Nat.mod_self] at h1
            rw [Nat.mod_eq_of_lt hlt₂] at h2; omega
          · omega)
        subst hz
        have hsub := walk_eq_of_length_eq_directedCycle l p' q'
          (by change TauCeti.ArrowWalk.length p' + 1 = l + 1 at hp; omega)
          (by change TauCeti.ArrowWalk.length q' + 1 = l + 1 at hq; omega)
        subst hsub; cases e₁; cases e₂; rfl

private lemma isGeodetic_directedCycle_succ (k : ℕ) : (directedCycle (k + 1)).IsGeodetic k := by
  intro u v p q hp hq
  have hmod : (u.val + p.length) % (k + 1) = (u.val + q.length) % (k + 1) :=
    (walk_endpoint_directedCycle p).symm.trans (walk_endpoint_directedCycle q)
  have hmod_eq : ∀ t ≤ k, (u.val + t) % (k + 1) =
      if u.val + t < k + 1 then u.val + t else u.val + t - (k + 1) := by
    intro t ht
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hsub : u.val + t - (k + 1) < k + 1 := by have := u.isLt; omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
  have hlen : p.length = q.length := by
    rw [hmod_eq p.length hp, hmod_eq q.length hq] at hmod
    split_ifs at hmod <;> omega
  exact walk_eq_of_length_eq_directedCycle p.length p q rfl hlen.symm

private lemma isStronglyConnected_directedCycle_aux {m : ℕ} (hm : 1 ≤ m) :
    (directedCycle m).IsStronglyConnected := by
  have step : ∀ (t : ℕ) (u : Fin m),
      Relation.ReflTransGen (directedCycle m).Adj u ⟨(u.val + t) % m, Nat.mod_lt _ hm⟩ := by
    intro t u
    induction t with
    | zero =>
      have : (⟨(u.val + 0) % m, Nat.mod_lt _ hm⟩ : Fin m) = u :=
        Fin.ext (by simp [Nat.mod_eq_of_lt u.isLt])
      rw [this]
    | succ t ih =>
      refine ih.tail ?_
      rw [directedCycle_adj]
      dsimp
      rw [Nat.mod_add_mod, add_assoc]
  intro u v
  have hreach := step (v.val + m - u.val) u
  have heq : (⟨(u.val + (v.val + m - u.val)) % m, Nat.mod_lt _ hm⟩ : Fin m) = v := by
    apply Fin.ext; dsimp
    have := u.isLt; have := v.isLt
    rw [show u.val + (v.val + m - u.val) = v.val + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt v.isLt]
  rwa [heq] at hreach

private lemma arcCount_directedCycle_aux {m : ℕ} (hm : 1 ≤ m) :
    (directedCycle m).arcCount = m := by
  classical
  rw [← sum_outDegree_eq_arcCount]
  have hout : ∀ u : Fin m, (directedCycle m).outDegree u = 1 := fun u ↦ by
    rw [outDegree_eq_card_filter, Finset.card_eq_one]
    refine ⟨⟨(u.val + 1) % m, Nat.mod_lt _ hm⟩, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      directedCycle_adj, Fin.ext_iff]
    exact eq_comm
  simp [hout]

/-- For every `k : ℕ`, `StrongGeodeticSizeConjectureAt (k + 1) k` holds unconditionally, with
extremal size `k + 1` attained by `directedCycle (k + 1)` when `2 ≤ k`. -/
theorem strongGeodeticSizeConjectureAt_succ (k : ℕ) :
    StrongGeodeticSizeConjectureAt (k + 1) k := by
  intro hk _ _
  have hdiv : (k + 1) / k = 1 := by
    rw [show k + 1 = 1 + k by omega, Nat.add_div_right 1 (by omega),
      Nat.div_eq_of_lt (by omega : 1 < k), zero_add]
  have hrhs : (((k + 1) / k : ℕ) : ℤ) ^ 2 - (k + 2 : ℤ) * (((k + 1) / k : ℕ) : ℤ) +
      2 * ((k + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) := by
    rw [hdiv]; push_cast; ring
  rw [hrhs]
  refine ⟨fun D hsc hgeo ↦ ?_, ⟨directedCycle (k + 1), ?_, isGeodetic_directedCycle_succ k, ?_⟩⟩
  · have heg : (k : ℕ∞) < D.egirth :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hgeo.le_egirth
    have hbghs := hsc.two_mul_arcCount_le_of_lt_egirth hk heg
    rw [Fintype.card_fin] at hbghs
    push_cast at hbghs ⊢
    linarith
  · exact isStronglyConnected_directedCycle_aux (by omega)
  · rw [arcCount_directedCycle_aux (by omega)]

end StrongSizeConjecture

section CycleCountConjecture

/-- The **Tuite–Erskine–Salia directed $(k + 1)$-cycle count conjecture** (with sublinear
$O(n^{1/k})$ error term) at parameter `k`: for `2 ≤ k`, the maximum number of unlabelled
subdigraph copies of `directedCycle (k + 1)` in an `n`-vertex `k`-geodetic digraph equals
`(1 / (k + 1)) * n ^ ((k + 1) / k) + O(n ^ (1 / k))` as `n → ∞`. -/
def GeodeticCycleCountConjecture (k : ℕ) : Prop :=
  2 ≤ k →
    (fun n : ℕ ↦
      ((sSup {m : ℕ | ∃ D : Digraph (Fin n),
          D.IsGeodetic k ∧ (directedCycle (k + 1)).subdigraphCount D = m} : ℕ) : ℝ) -
        (1 / ((k : ℝ) + 1)) * (n : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ)))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)))

/-- Definitional unfolding of `Digraph.GeodeticCycleCountConjecture`. -/
lemma geodeticCycleCountConjecture_def (k : ℕ) :
    GeodeticCycleCountConjecture k =
      (2 ≤ k →
        (fun n : ℕ ↦
          ((sSup {m : ℕ | ∃ D : Digraph (Fin n),
              D.IsGeodetic k ∧ (directedCycle (k + 1)).subdigraphCount D = m} : ℕ) : ℝ) -
            (1 / ((k : ℝ) + 1)) * (n : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ)))
          =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)))) := by rfl

/-- Characterization of `Digraph.GeodeticCycleCountConjecture`. -/
@[simp, grind =] theorem geodeticCycleCountConjecture_iff {k : ℕ} :
    GeodeticCycleCountConjecture k ↔
      (2 ≤ k →
        (fun n : ℕ ↦
          ((sSup {m : ℕ | ∃ D : Digraph (Fin n),
              D.IsGeodetic k ∧ (directedCycle (k + 1)).subdigraphCount D = m} : ℕ) : ℝ) -
            (1 / ((k : ℝ) + 1)) * (n : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ)))
          =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)))) := by rfl

/-- The **linear-error directed $(k + 1)$-cycle count conjecture** at parameter `k`: for `2 ≤ k`,
the maximum number of unlabelled subdigraph copies of `directedCycle (k + 1)` in an `n`-vertex
`k`-geodetic digraph equals `(1 / (k + 1)) * n ^ ((k + 1) / k) + O(n)` as `n → ∞`. -/
def GeodeticCycleLinearErrorConjecture (k : ℕ) : Prop :=
  2 ≤ k →
    (fun n : ℕ ↦
      ((sSup {m : ℕ | ∃ D : Digraph (Fin n),
          D.IsGeodetic k ∧ (directedCycle (k + 1)).subdigraphCount D = m} : ℕ) : ℝ) -
        (1 / ((k : ℝ) + 1)) * (n : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ)))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))

/-- Definitional unfolding of `Digraph.GeodeticCycleLinearErrorConjecture`. -/
lemma geodeticCycleLinearErrorConjecture_def (k : ℕ) :
    GeodeticCycleLinearErrorConjecture k =
      (2 ≤ k →
        (fun n : ℕ ↦
          ((sSup {m : ℕ | ∃ D : Digraph (Fin n),
              D.IsGeodetic k ∧ (directedCycle (k + 1)).subdigraphCount D = m} : ℕ) : ℝ) -
            (1 / ((k : ℝ) + 1)) * (n : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ)))
          =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) := by rfl

/-- Characterization of `Digraph.GeodeticCycleLinearErrorConjecture`. -/
@[simp, grind =] theorem geodeticCycleLinearErrorConjecture_iff {k : ℕ} :
    GeodeticCycleLinearErrorConjecture k ↔
      (2 ≤ k →
        (fun n : ℕ ↦
          ((sSup {m : ℕ | ∃ D : Digraph (Fin n),
              D.IsGeodetic k ∧ (directedCycle (k + 1)).subdigraphCount D = m} : ℕ) : ℝ) -
            (1 / ((k : ℝ) + 1)) * (n : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ)))
          =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) := by rfl

/-- `GeodeticCycleCountConjecture k` implies `GeodeticCycleLinearErrorConjecture k` for every `k`.
-/
theorem GeodeticCycleCountConjecture.linearError {k : ℕ} (h : GeodeticCycleCountConjecture k) :
    GeodeticCycleLinearErrorConjecture k := by
  intro hk
  refine (h hk).trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : (1 : ℝ) / (k : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (by omega : 1 ≤ k)
  have hrpow : (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (n : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hexp
  have hrpow_nonneg : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
  simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg hrpow_nonneg, abs_of_nonneg hn_nonneg]
  exact hrpow

/-- Every digraph on `Fin 0` contains `0` unlabelled subdigraph copies of
`directedCycle (k + 1)`. -/
@[simp] theorem subdigraphCount_directedCycle_fin_zero (D : Digraph (Fin 0)) (k : ℕ) :
    (directedCycle (k + 1)).subdigraphCount D = 0 := by
  rw [subdigraphCount_eq_zero_iff_isFree, isFree_iff]
  rintro ⟨f⟩
  exact Fin.elim0 (f ⟨0, Nat.succ_pos k⟩)

end CycleCountConjecture

end Digraph
