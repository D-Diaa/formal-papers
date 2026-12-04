module

public import PaperLib.RepresentationTheory.QuantumVertex.VertexOperatorAlgebras

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Charged Free Fermions ($bc$-Ghost Fock Space) and Ghost Virasoro Algebra

Formalization of the charged free-fermion ($bc$-ghost) Fock space `GhostFock d K` over a
commutative ring `K` and its canonical integer ghost-number grading, Jordan--Wigner mode
operators, canonical anticommutation relations (CAR), ghost Virasoro / current fields, and
homogeneous ghost-number projections under standard Lean axioms:

1. **Ghost Fock space & $\mathbb{Z}$-grading**: `GhostFock d K`, `ghostVacuum`, integer
   ghost-number degree `ghostDeg`, internal direct-sum grading `ghostNumber`
   (`isInternal_ghostNumber`), and the ghost-number operator `ghostNumberOp`.
2. **Jordan--Wigner operators & CAR**: `ghostKey`, Jordan--Wigner sign `ghostSign`, fermionic
   creation/annihilation operators `ghostCreateOp`/`ghostAnnihilOp`, ghost modes `bGhostMode` and
   `cGhostMode` satisfying the full $bc$-CAR algebra, mode-vanishing bound `ghostBound`, and
   ghost-number shifts.
3. **Ghost fields, Virasoro algebra & projections**: super-local fields `bGhostField` and
   `cGhostField`, normal-ordered bilinear modes `ghostBilinMode`, ghost conformal vector
   `ghostConformalVec`, Virasoro modes `ghostVirasoroMode`, ghost current `ghostCurrentMode`,
   vacuum and central-charge $c_{\mathrm{gh}} = -2d$ relations (`ghostVirasoroMode_centralCharge`),
   and homogeneous ghost projections `ghostProj`.
-/

public section

noncomputable section

open Finset VertexOperator
open scoped DirectSum VertexOperator

namespace WAlgebra

open PaperLib.Algebra.Vertex

section GhostFock
variable (d : ℕ) (K : Type*)

/-- Charged $bc$-ghost Fock space $\mathcal{F}_{\mathrm{gh}}(d)$ (`false`: $b$, `true`: $c$). -/
abbrev GhostFock [Zero K] : Type _ := Finset (Bool × Fin d × ℕ) →₀ K

/-- The $bc$-ghost vacuum vector $\lvert 0 \rangle = \delta_\emptyset$. -/
def ghostVacuum [Semiring K] : GhostFock d K := Finsupp.single ∅ 1

/-- Definitional equation for `ghostVacuum`. -/
lemma ghostVacuum_def [Semiring K] : ghostVacuum d K = Finsupp.single ∅ 1 := by rw [ghostVacuum]

/-- The ghost vacuum vector is nonzero over any nontrivial semiring. -/
theorem ghostVacuum_ne_zero [Semiring K] [Nontrivial K] : ghostVacuum d K ≠ 0 := by
  rw [ghostVacuum_def]; exact Finsupp.single_ne_zero.mpr one_ne_zero

variable {d} in
/-- Integer ghost-number degree $|S_c| - |S_b|$ of an occupation set $S$. -/
def ghostDeg (S : Finset (Bool × Fin d × ℕ)) : ℤ :=
  ((S.filter (·.1)).card : ℤ) - ((S.filter (!·.1)).card : ℤ)

/-- Definitional equation for `ghostDeg`. -/
lemma ghostDeg_def (S : Finset (Bool × Fin d × ℕ)) :
    ghostDeg S = ((S.filter (·.1)).card : ℤ) - ((S.filter (!·.1)).card : ℤ) := by rw [ghostDeg]

/-- The empty occupation set has ghost degree $0$. -/
@[simp, grind =] theorem ghostDeg_empty : ghostDeg (d := d) ∅ = 0 := by rw [ghostDeg_def]; simp

private lemma ghostDeg_insert {d : ℕ} {p : Bool × Fin d × ℕ} {S : Finset (Bool × Fin d × ℕ)}
    (hp : p ∉ S) : ghostDeg (insert p S) = ghostDeg S + if p.1 then 1 else -1 := by
  rw [ghostDeg_def, ghostDeg_def, filter_insert, filter_insert]
  cases hp1 : p.1 <;> simp [hp, card_insert_of_notMem] <;> omega

private lemma ghostDeg_erase {d : ℕ} {p : Bool × Fin d × ℕ} {S : Finset (Bool × Fin d × ℕ)}
    (hp : p ∈ S) : ghostDeg (S.erase p) = ghostDeg S + if p.1 then -1 else 1 := by
  have h := ghostDeg_insert (p := p) (S := S.erase p) (notMem_erase p S)
  rw [insert_erase hp] at h; split_ifs at h ⊢ <;> omega

/-- The integer ghost-number submodule $\mathcal{F}_{\mathrm{gh}}(d)^p$. -/
def ghostNumber [Semiring K] (p : ℤ) : Submodule K (GhostFock d K) where
  carrier := {v : GhostFock d K | ∀ S, v S ≠ 0 → ghostDeg S = p}
  add_mem' {u v} hu hv S hS := by
    by_cases huS : u S = 0
    · exact hv S (by rwa [Finsupp.add_apply, huS, zero_add] at hS)
    · exact hu S huS
  zero_mem' _ hS := absurd rfl hS
  smul_mem' _ {_} hv S hS := hv S fun h0 ↦ hS (by simp [h0])

/-- Characterization of membership in `ghostNumber d K p`. -/
@[simp, grind =] theorem mem_ghostNumber_iff [Semiring K] {p : ℤ} {v : GhostFock d K} :
    v ∈ ghostNumber d K p ↔ ∀ S, v S ≠ 0 → ghostDeg S = p := by rw [ghostNumber]; rfl

/-- A single basis state `Finsupp.single S c` lies in ghost number `ghostDeg S`. -/
theorem single_mem_ghostNumber [Semiring K] (S : Finset (Bool × Fin d × ℕ)) (c : K) :
    Finsupp.single S c ∈ ghostNumber d K (ghostDeg S) := by
  rw [mem_ghostNumber_iff]; intro T hT
  by_cases hST : S = T
  · subst hST; rfl
  · exact absurd (Finsupp.single_eq_of_ne (Ne.symm hST)) hT

/-- The ghost vacuum vector has ghost degree $0$. -/
theorem ghostVacuum_mem_ghostNumber_zero [Semiring K] :
    ghostVacuum d K ∈ ghostNumber d K 0 := by
  rw [ghostVacuum_def, ← ghostDeg_empty (d := d)]; exact single_mem_ghostNumber d K ∅ 1

/-- Internal $\mathbb{Z}$-grading of `GhostFock d K` by ghost number. -/
theorem isInternal_ghostNumber [Ring K] : DirectSum.IsInternal (ghostNumber d K) := by
  classical
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
  · refine iSupIndep_def.mpr fun p ↦ Submodule.disjoint_def.mpr fun v hvp hvq ↦ ?_; ext S
    by_cases hS : ghostDeg S = p
    · exact (iSup₂_le fun q hqp w hw ↦ by_contra fun hne ↦
        hqp ((mem_ghostNumber_iff d K).mp hw S hne ▸ hS) :
        (⨆ (q : ℤ) (_ : q ≠ p), ghostNumber d K q) ≤ LinearMap.ker (Finsupp.lapply S)) hvq
    · exact by_contra fun hne ↦ hS ((mem_ghostNumber_iff d K).mp hvp S hne)
  · rw [eq_top_iff]; intro v _; rw [← Finsupp.sum_single v, Finsupp.sum]
    exact Submodule.sum_mem _ fun S _ ↦
      Submodule.mem_iSup_of_mem (ghostDeg S) (single_mem_ghostNumber d K S (v S))

/-- Ghost-number operator $N_{\mathrm{gh}}$ acting on `GhostFock d K` by `ghostDeg S`. -/
def ghostNumberOp [CommRing K] : Module.End K (GhostFock d K) :=
  Finsupp.lsum K fun S ↦ (ghostDeg S : K) • Finsupp.lsingle S

/-- Definitional equation for `ghostNumberOp`. -/
lemma ghostNumberOp_def [CommRing K] : ghostNumberOp d K =
    Finsupp.lsum K fun S ↦ (ghostDeg S : K) • Finsupp.lsingle S := by rw [ghostNumberOp]

/-- Action of `ghostNumberOp` on a basis vector. -/
@[simp, grind =] theorem ghostNumberOp_single [CommRing K] (S : Finset (Bool × Fin d × ℕ))
    (c : K) :
    ghostNumberOp d K (Finsupp.single S c) = Finsupp.single S ((ghostDeg S : K) * c) := by
  rw [ghostNumberOp_def, Finsupp.lsum_single]; simp

/-- On `ghostNumber d K p`, $N_{\mathrm{gh}}$ acts by scalar multiplication by $p$. -/
theorem ghostNumberOp_apply_of_mem [CommRing K] {p : ℤ} {v : GhostFock d K}
    (hv : v ∈ ghostNumber d K p) : ghostNumberOp d K v = (p : K) • v := by
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, smul_sum]; exact sum_congr rfl fun S hS ↦ by
    rw [ghostNumberOp_single, Finsupp.smul_single, smul_eq_mul,
      (mem_ghostNumber_iff d K).mp hv S (Finsupp.mem_support_iff.mp hS)]

/-- Linear ordering key on `Bool × Fin d × ℕ` for Jordan--Wigner signs. -/
def ghostKey {d : ℕ} (p : Bool × Fin d × ℕ) : ℕ :=
  2 * (d * p.2.2 + p.2.1.1) + if p.1 then 1 else 0

/-- Definitional equation for `ghostKey`. -/
lemma ghostKey_def {d : ℕ} (p : Bool × Fin d × ℕ) :
    ghostKey p = 2 * (d * p.2.2 + p.2.1.1) + if p.1 then 1 else 0 := by rw [ghostKey]

private lemma ghostKey_injective {d : ℕ} : Function.Injective (ghostKey (d := d)) := by
  rintro ⟨bp, αp, kp⟩ ⟨bq, αq, kq⟩ h; rw [ghostKey_def, ghostKey_def] at h
  have hm := congrArg (· % 2) h; simp only [Nat.mul_add_mod] at hm
  have hb : bp = bq := by
    cases bp <;> cases bq <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm <;>
      first | rfl | omega
  subst hb
  have h1 : d * kp + αp.1 = d * kq + αq.1 := by dsimp only at h; split_ifs at h <;> omega
  have h2 := congrArg (· / d) h1; rw [Nat.mul_add_div (Fin.pos αp), Nat.mul_add_div (Fin.pos αp),
    Nat.div_eq_of_lt αp.2, Nat.div_eq_of_lt αq.2, add_zero, add_zero] at h2
  subst h2; exact Prod.ext rfl (Prod.ext (Fin.ext (Nat.add_left_cancel h1)) rfl)

/-- Jordan--Wigner sign $\sigma(p, S) \in \{\pm 1\} \subset K$ for mode $p$ and set $S$. -/
def ghostSign {d : ℕ} [Ring K] (p : Bool × Fin d × ℕ) (S : Finset (Bool × Fin d × ℕ)) : K :=
  ((-1 : ℤ) ^ (S.filter fun q ↦ ghostKey q < ghostKey p).card : ℤ) • (1 : K)

/-- Definitional equation for `ghostSign`. -/
lemma ghostSign_def {d : ℕ} [Ring K] (p : Bool × Fin d × ℕ) (S : Finset (Bool × Fin d × ℕ)) :
    ghostSign (K := K) p S =
      ((-1 : ℤ) ^ (S.filter fun q ↦ ghostKey q < ghostKey p).card : ℤ) • (1 : K) := by
  rw [ghostSign]

/-- Every Jordan--Wigner sign squares to $1$. -/
theorem ghostSign_sq {d : ℕ} {K : Type*} [Ring K] (p : Bool × Fin d × ℕ)
    (S : Finset (Bool × Fin d × ℕ)) :
    ghostSign (K := K) p S * ghostSign (K := K) p S = 1 := by
  simp only [ghostSign_def, zsmul_eq_mul, mul_one, ← Int.cast_mul, ← mul_pow]; simp

private lemma ghostSign_insert_ne [CommRing K] {d : ℕ} {p q : Bool × Fin d × ℕ}
    {S : Finset (Bool × Fin d × ℕ)} (hqS : q ∉ S) : ghostSign (K := K) p (insert q S) =
      (if ghostKey q < ghostKey p then (-1 : K) else 1) * ghostSign (K := K) p S := by
  simp only [ghostSign_def, filter_insert]; split_ifs with hlt
  · rw [card_insert_of_notMem (by simp [hqS]), pow_succ]; simp [mul_comm]
  · simp

private lemma ghostSign_erase_ne [CommRing K] {d : ℕ} {p q : Bool × Fin d × ℕ}
    {S : Finset (Bool × Fin d × ℕ)} (hqS : q ∈ S) : ghostSign (K := K) p (S.erase q) =
      (if ghostKey q < ghostKey p then (-1 : K) else 1) * ghostSign (K := K) p S := by
  have h1 := ghostSign_insert_ne (K := K) (p := p) (notMem_erase q S)
  rw [insert_erase hqS] at h1; rw [h1, ← mul_assoc]; split_ifs <;> simp

private lemma ghostSign_pair_cancel [CommRing K] {d : ℕ} {p q : Bool × Fin d × ℕ}
    (hpq : p ≠ q) (a b : K) : (if ghostKey q < ghostKey p then (-1 : K) else 1) * a * b +
      (if ghostKey p < ghostKey q then (-1 : K) else 1) * b * a = 0 := by
  rcases lt_or_gt_of_ne (ghostKey_injective.ne hpq) with h | h <;>
    simp [h, not_lt.mpr (le_of_lt h)] <;> ring

/-- Signed fermionic creation operator for mode key $p$ on `GhostFock d K`. -/
def ghostCreateOp [CommRing K] (p : Bool × Fin d × ℕ) : Module.End K (GhostFock d K) :=
  Finsupp.lsum K fun S ↦
    if p ∈ S then 0 else ghostSign (K := K) p S • Finsupp.lsingle (insert p S)

/-- Definitional equation for `ghostCreateOp`. -/
lemma ghostCreateOp_def [CommRing K] (p : Bool × Fin d × ℕ) : ghostCreateOp d K p =
    Finsupp.lsum K fun S ↦ if p ∈ S then 0 else
      ghostSign (K := K) p S • Finsupp.lsingle (insert p S) := by rw [ghostCreateOp]

/-- Signed fermionic annihilation operator for mode key $p$ on `GhostFock d K`. -/
def ghostAnnihilOp [CommRing K] (p : Bool × Fin d × ℕ) : Module.End K (GhostFock d K) :=
  Finsupp.lsum K fun S ↦ if p ∈ S then ghostSign (K := K) p S • Finsupp.lsingle (S.erase p) else 0

/-- Definitional equation for `ghostAnnihilOp`. -/
lemma ghostAnnihilOp_def [CommRing K] (p : Bool × Fin d × ℕ) : ghostAnnihilOp d K p =
    Finsupp.lsum K fun S ↦ if p ∈ S then
      ghostSign (K := K) p S • Finsupp.lsingle (S.erase p) else 0 := by rw [ghostAnnihilOp]

/-- Action of `ghostCreateOp` on a basis vector. -/
@[simp, grind =] theorem ghostCreateOp_single [CommRing K] (p : Bool × Fin d × ℕ)
    (S : Finset (Bool × Fin d × ℕ)) (c : K) : ghostCreateOp d K p (Finsupp.single S c) =
      if p ∈ S then 0 else Finsupp.single (insert p S) (ghostSign (K := K) p S * c) := by
  rw [ghostCreateOp_def, Finsupp.lsum_single]; split_ifs <;> simp

/-- Action of `ghostAnnihilOp` on a basis vector. -/
@[simp, grind =] theorem ghostAnnihilOp_single [CommRing K] (p : Bool × Fin d × ℕ)
    (S : Finset (Bool × Fin d × ℕ)) (c : K) : ghostAnnihilOp d K p (Finsupp.single S c) =
      if p ∈ S then Finsupp.single (S.erase p) (ghostSign (K := K) p S * c) else 0 := by
  rw [ghostAnnihilOp_def, Finsupp.lsum_single]; split_ifs <;> simp

private lemma ghostOp_anticomm [CommRing K] (p q : Bool × Fin d × ℕ) :
    (ghostCreateOp d K p * ghostCreateOp d K q + ghostCreateOp d K q * ghostCreateOp d K p = 0)
    ∧ (ghostAnnihilOp d K p * ghostAnnihilOp d K q +
        ghostAnnihilOp d K q * ghostAnnihilOp d K p = 0)
    ∧ (ghostCreateOp d K p * ghostAnnihilOp d K q +
        ghostAnnihilOp d K q * ghostCreateOp d K p = if p = q then 1 else 0) := by
  have hext {A B C : Module.End K (GhostFock d K)} (h : ∀ S, A (B (Finsupp.single S 1)) +
      B (A (Finsupp.single S 1)) = C (Finsupp.single S 1)) : A * B + B * A = C :=
    Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring <| by simpa [mul_apply_eq_comp] using h S
  refine ⟨hext fun S ↦ ?_, hext fun S ↦ ?_, hext fun S ↦ ?_⟩ <;> by_cases hpq : p = q <;>
    simp only [hpq, ↓reduceIte, LinearMap.zero_apply, one_apply_eq_self, ghostCreateOp_single,
      ghostAnnihilOp_single]
  · cases hpq; split_ifs <;> simp
  · if hp : p ∈ S then split_ifs <;> simp [hp] else if hq : q ∈ S then simp [hp, hq] else
      simp only [hp, hq, ↓reduceIte, ghostCreateOp_single, mem_insert, hpq, Ne.symm hpq,
        or_false, mul_one]; rw [insert_comm, ghostSign_insert_ne (K := K) hq,
        ghostSign_insert_ne (K := K) hp, ← Finsupp.single_add,
        ghostSign_pair_cancel (K := K) hpq, Finsupp.single_zero]
  · cases hpq; split_ifs <;> simp
  · if hp : p ∈ S then if hq : q ∈ S then
      simp only [hp, hq, ↓reduceIte, ghostAnnihilOp_single, mem_erase, hpq, Ne.symm hpq, ne_eq,
        not_false_eq_true, and_self, mul_one]; rw [erase_right_comm,
        ghostSign_erase_ne (K := K) hq, ghostSign_erase_ne (K := K) hp, ← Finsupp.single_add,
        ghostSign_pair_cancel (K := K) hpq, Finsupp.single_zero]
    else simp [hp, hq] else split_ifs <;> simp [hp]
  · subst hpq; by_cases hp : p ∈ S
    · have hes : ghostSign (K := K) p (S.erase p) = ghostSign (K := K) p S := by
        simp only [ghostSign_def]; congr 3; ext r; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨⟨_, hr⟩, h⟩ ↦ ⟨hr, h⟩, fun ⟨hr, h⟩ ↦ ⟨⟨by rintro rfl; omega, hr⟩, h⟩⟩
      simp [hp, insert_erase hp, hes, ghostSign_sq (K := K) p S]
    · simp [hp, erase_insert hp, ghostSign_def, filter_insert, ← mul_pow]
  · if hp : p ∈ S then split_ifs <;> simp [hp, hpq] else if hq : q ∈ S then
      simp only [hp, hq, ↓reduceIte, ghostCreateOp_single, ghostAnnihilOp_single, mem_erase,
        mem_insert, Ne.symm hpq, and_false, or_true, mul_one]
      rw [show insert p (S.erase q) = (insert p S).erase q by ext x; aesop,
        ghostSign_erase_ne (K := K) hq, ghostSign_insert_ne (K := K) hp, ← Finsupp.single_add,
        ghostSign_pair_cancel (K := K) hpq, Finsupp.single_zero]
    else simp [hp, hq, Ne.symm hpq]

/-- The $n$-th mode $b^\alpha_{(n)}$ of the $b$-antighost field on `GhostFock d K`. -/
def bGhostMode [CommRing K] (α : Fin d) (n : ℤ) : Module.End K (GhostFock d K) :=
  if 0 ≤ n then ghostAnnihilOp d K (true, α, n.toNat)
  else ghostCreateOp d K (false, α, (-n - 1).toNat)

/-- The $n$-th mode $c^\alpha_{(n)}$ of the $c$-ghost field on `GhostFock d K`. -/
def cGhostMode [CommRing K] (α : Fin d) (n : ℤ) : Module.End K (GhostFock d K) :=
  if 0 ≤ n then ghostAnnihilOp d K (false, α, n.toNat)
  else ghostCreateOp d K (true, α, (-n - 1).toNat)

/-- Definitional equation for `bGhostMode`. -/
lemma bGhostMode_def [CommRing K] (α : Fin d) (n : ℤ) : bGhostMode d K α n =
    if 0 ≤ n then ghostAnnihilOp d K (true, α, n.toNat)
    else ghostCreateOp d K (false, α, (-n - 1).toNat) := by rw [bGhostMode]

/-- Definitional equation for `cGhostMode`. -/
lemma cGhostMode_def [CommRing K] (α : Fin d) (n : ℤ) : cGhostMode d K α n =
    if 0 ≤ n then ghostAnnihilOp d K (false, α, n.toNat)
    else ghostCreateOp d K (true, α, (-n - 1).toNat) := by rw [cGhostMode]

private lemma ghostCreate_annihil_ne [CommRing K] {p q : Bool × Fin d × ℕ} (hpq : p.1 ≠ q.1) :
    ghostCreateOp d K p * ghostAnnihilOp d K q +
      ghostAnnihilOp d K q * ghostCreateOp d K p = 0 := by
  rw [(ghostOp_anticomm d K p q).2.2, ite_eq_right_iff]
  exact fun h ↦ absurd (congrArg (·.1) h) hpq

/-- **CAR ($b$--$b$)**: $\{b^\alpha_{(m)}, b^\beta_{(n)}\} = 0$. -/
theorem bGhostMode_anticomm [CommRing K] (α β : Fin d) (m n : ℤ) :
    bGhostMode d K α m * bGhostMode d K β n + bGhostMode d K β n * bGhostMode d K α m = 0 := by
  simp only [bGhostMode_def]; by_cases hm : 0 ≤ m <;> by_cases hn : 0 ≤ n <;>
    simp only [hm, hn, ↓reduceIte]
  · exact (ghostOp_anticomm d K _ _).2.1
  · exact (add_comm _ _).trans (ghostCreate_annihil_ne d K (by simp))
  · exact ghostCreate_annihil_ne d K (by simp)
  · exact (ghostOp_anticomm d K _ _).1

/-- **CAR ($c$--$c$)**: $\{c^\alpha_{(m)}, c^\beta_{(n)}\} = 0$. -/
theorem cGhostMode_anticomm [CommRing K] (α β : Fin d) (m n : ℤ) :
    cGhostMode d K α m * cGhostMode d K β n + cGhostMode d K β n * cGhostMode d K α m = 0 := by
  simp only [cGhostMode_def]; by_cases hm : 0 ≤ m <;> by_cases hn : 0 ≤ n <;>
    simp only [hm, hn, ↓reduceIte]
  · exact (ghostOp_anticomm d K _ _).2.1
  · exact (add_comm _ _).trans (ghostCreate_annihil_ne d K (by simp))
  · exact ghostCreate_annihil_ne d K (by simp)
  · exact (ghostOp_anticomm d K _ _).1

/-- **CAR ($b$--$c$)**:
$\{b^\alpha_{(m)}, c^\beta_{(n)}\} = \delta_{\alpha\beta}\delta_{m+n,-1}$. -/
theorem bGhostMode_cGhostMode_anticomm [CommRing K] (α β : Fin d) (m n : ℤ) :
    bGhostMode d K α m * cGhostMode d K β n + cGhostMode d K β n * bGhostMode d K α m =
      if α = β ∧ m + n = -1 then 1 else 0 := by
  simp only [bGhostMode_def, cGhostMode_def]
  by_cases hm : 0 ≤ m <;> by_cases hn : 0 ≤ n <;> simp only [hm, hn, ↓reduceIte]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; exact (ghostOp_anticomm d K _ _).2.1
  · rw [add_comm, (ghostOp_anticomm d K _ _).2.2]; congr 1; exact propext ⟨fun h ↦ by
      obtain ⟨_, h2⟩ := Prod.mk.inj h; obtain ⟨h1, _⟩ := Prod.mk.inj h2
      exact ⟨h1.symm, by omega⟩, fun ⟨h1, _⟩ ↦ h1 ▸ congrArg (fun k ↦ (true, α, k)) (by omega)⟩
  · rw [(ghostOp_anticomm d K _ _).2.2]; congr 1; exact propext ⟨fun h ↦ by
      obtain ⟨_, h2⟩ := Prod.mk.inj h; obtain ⟨h1, _⟩ := Prod.mk.inj h2; exact ⟨h1, by omega⟩,
      fun ⟨h1, _⟩ ↦ h1 ▸ congrArg (fun k ↦ (false, α, k)) (by omega)⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; exact (ghostOp_anticomm d K _ _).1

/-- Symmetric $bc$-CAR:
$\{c^\alpha_{(m)}, b^\beta_{(n)}\} = \delta_{\alpha\beta}\delta_{m+n,-1}$. -/
theorem cGhostMode_bGhostMode_anticomm [CommRing K] (α β : Fin d) (m n : ℤ) :
    cGhostMode d K α m * bGhostMode d K β n + bGhostMode d K β n * cGhostMode d K α m =
      if α = β ∧ m + n = -1 then 1 else 0 := by
  rw [add_comm, bGhostMode_cGhostMode_anticomm]; congr 1
  exact propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, by omega⟩⟩

/-- Skew-commutation $c^\alpha_{(m)} c^\beta_{(n)} = -c^\beta_{(n)} c^\alpha_{(m)}$. -/
theorem cGhostMode_mul_neg {d : ℕ} {K : Type*} [CommRing K] (α β : Fin d) (m n : ℤ) :
    cGhostMode d K α m * cGhostMode d K β n = -(cGhostMode d K β n * cGhostMode d K α m) :=
  LinearMap.ext fun v ↦ eq_neg_of_add_eq_zero_left <|
    LinearMap.congr_fun (cGhostMode_anticomm d K α β m n) v

/-- Skew-commutation $b^\alpha_{(m)} b^\beta_{(n)} = -b^\beta_{(n)} b^\alpha_{(m)}$. -/
theorem bGhostMode_mul_neg {d : ℕ} {K : Type*} [CommRing K] (α β : Fin d) (m n : ℤ) :
    bGhostMode d K α m * bGhostMode d K β n = -(bGhostMode d K β n * bGhostMode d K α m) :=
  LinearMap.ext fun v ↦ eq_neg_of_add_eq_zero_left <|
    LinearMap.congr_fun (bGhostMode_anticomm d K α β m n) v

/-- Anticommutator rewrite $c^\alpha_{(m)} b^\beta_{(n)} = \delta_{\alpha\beta}\delta_{m+n,-1} -
b^\beta_{(n)} c^\alpha_{(m)}$. -/
theorem c_mul_b_eq {d : ℕ} {K : Type*} [CommRing K] (α β : Fin d) (m n : ℤ) :
    cGhostMode d K α m * bGhostMode d K β n =
      (if α = β ∧ m + n = -1 then 1 else 0) - bGhostMode d K β n * cGhostMode d K α m :=
  LinearMap.ext fun v ↦ eq_sub_of_add_eq <|
    LinearMap.congr_fun (cGhostMode_bGhostMode_anticomm d K α β m n) v

/-- Canonical mode-vanishing bound on `GhostFock d K`. -/
def ghostBound {d : ℕ} {K : Type*} [Zero K] (v : GhostFock d K) : ℕ :=
  v.support.sup (fun S ↦ S.sup (·.2.2)) + 1

/-- Definitional equation for `ghostBound`. -/
lemma ghostBound_def {d : ℕ} {K : Type*} [Zero K] (v : GhostFock d K) :
    ghostBound v = v.support.sup (fun S ↦ S.sup (·.2.2)) + 1 := by rw [ghostBound]

private lemma ghostMode_single_zero [CommRing K] (α : Fin d) (S : Finset (Bool × Fin d × ℕ))
    (c : K) {r : ℤ} (hr : (S.sup (·.2.2) + 1 : ℤ) ≤ r) : bGhostMode d K α r (Finsupp.single S c)
      = 0 ∧ cGhostMode d K α r (Finsupp.single S c) = 0 := by
  simp only [bGhostMode_def, cGhostMode_def, show 0 ≤ r by omega, ↓reduceIte,
    ghostAnnihilOp_single]
  refine ⟨ite_eq_right_iff.mpr fun hm ↦ ?_, ite_eq_right_iff.mpr fun hm ↦ ?_⟩ <;>
    · have hle := le_sup (f := fun p : Bool × Fin d × ℕ ↦ p.2.2) hm; dsimp at hle; omega

/-- Every state in `GhostFock d K` is annihilated by modes $r \ge \mathrm{ghostBound}(v)$. -/
theorem ghostMode_zero_of_bound [CommRing K] (α : Fin d) (v : GhostFock d K) {r : ℤ}
    (hr : (ghostBound v : ℤ) ≤ r) : bGhostMode d K α r v = 0 ∧ cGhostMode d K α r v = 0 := by
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, map_sum]
  refine ⟨sum_eq_zero fun S hS ↦ ?_, sum_eq_zero fun S hS ↦ ?_⟩ <;>
    have := le_sup (f := fun T : Finset (Bool × Fin d × ℕ) ↦ T.sup (·.2.2)) hS
  · exact (ghostMode_single_zero d K α S (v S) (by rw [ghostBound_def] at hr; omega)).1
  · exact (ghostMode_single_zero d K α S (v S) (by rw [ghostBound_def] at hr; omega)).2

/-- Nonnegative $b$- and $c$-modes annihilate the ghost vacuum $\lvert 0 \rangle$. -/
theorem ghostMode_vac_zero [CommRing K] (α : Fin d) {r : ℤ} (hr : 0 ≤ r) :
    bGhostMode d K α r (ghostVacuum d K) = 0 ∧ cGhostMode d K α r (ghostVacuum d K) = 0 := by
  rw [ghostVacuum_def, bGhostMode_def, cGhostMode_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd hr h), ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]; simp

private lemma ghostBound_le_of_support {d : ℕ} {K : Type*} [Zero K] {v : GhostFock d K} {B : ℕ}
    (hB : 1 ≤ B) (h : ∀ S ∈ v.support, S.sup (·.2.2) + 1 ≤ B) : ghostBound v ≤ B := by
  rw [ghostBound_def]; by_cases hne : v.support = ∅
  · rw [hne, Finset.sup_empty]; omega
  · have := Finset.sup_le (s := v.support)
      (f := fun S : Finset (Bool × Fin d × ℕ) ↦ S.sup (·.2.2))
      fun S hS ↦ Nat.le_sub_of_add_le (h S hS)
    omega

private lemma support_op_mem {d : ℕ} {K : Type*} [CommRing K] (F : Module.End K (GhostFock d K))
    (v : GhostFock d K) {T : Finset (Bool × Fin d × ℕ)} (hT : T ∈ (F v).support) :
    ∃ S ∈ v.support, F (Finsupp.single S (v S)) T ≠ 0 := by
  rw [Finsupp.mem_support_iff] at hT
  have hsum : (∑ S ∈ v.support, F (Finsupp.single S (v S)) T) ≠ 0 := by
    have hs : F v T = ∑ S ∈ v.support, F (Finsupp.single S (v S)) T := by
      conv_lhs => rw [← Finsupp.sum_single v, map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
    rwa [← hs]
  exact Finset.exists_ne_zero_of_sum_ne_zero hsum

/-- Annihilation operators do not increase `ghostBound`. -/
theorem ghostBound_annihil_le {d : ℕ} {K : Type*} [CommRing K] (p : Bool × Fin d × ℕ)
    (v : GhostFock d K) : ghostBound (ghostAnnihilOp d K p v) ≤ ghostBound v := by
  refine ghostBound_le_of_support (by rw [ghostBound_def]; omega) fun T hT ↦ ?_
  obtain ⟨S, hS, hTS⟩ := support_op_mem (ghostAnnihilOp d K p) v hT
  rw [ghostAnnihilOp_single] at hTS; split_ifs at hTS with hm
  · have hEq : S.erase p = T := by_contra fun hc ↦ hTS (Finsupp.single_eq_of_ne (Ne.symm hc))
    subst hEq; have hle := le_sup (f := fun U : Finset (Bool × Fin d × ℕ) ↦ U.sup (·.2.2)) hS
    rw [ghostBound_def]
    exact Nat.add_le_add_right ((Finset.sup_mono (erase_subset _ _)).trans hle) 1
  · exact absurd rfl hTS

/-- Applying a $b$- or $c$-mode of index $n$ increases `ghostBound` by at most $|n| + 1$. -/
theorem ghostBound_mode_le {d : ℕ} {K : Type*} [CommRing K] (isC : Bool) (α : Fin d)
    (n : ℤ) (v : GhostFock d K) :
    ghostBound ((if isC then cGhostMode d K α n else bGhostMode d K α n) v) ≤
      ghostBound v + n.natAbs + 1 := by
  refine ghostBound_le_of_support (by rw [ghostBound_def]; omega) fun T hT ↦ ?_
  obtain ⟨S, hS, hTS⟩ := support_op_mem _ v hT
  have hSle : S.sup (·.2.2) + 1 ≤ ghostBound v := by
    rw [ghostBound_def]
    exact Nat.add_le_add_right (le_sup (f := fun U : Finset (Bool × Fin d × ℕ) ↦ U.sup (·.2.2))
      hS) 1
  have han {p : Bool × Fin d × ℕ} (h : ghostAnnihilOp d K p (Finsupp.single S (v S)) T ≠ 0) :
      T.sup (·.2.2) ≤ S.sup (·.2.2) := by
    rw [ghostAnnihilOp_single] at h; split_ifs at h
    · have hEq : S.erase p = T := by_contra fun hc ↦ h (Finsupp.single_eq_of_ne (Ne.symm hc))
      subst hEq; exact Finset.sup_mono (erase_subset _ _)
    · exact absurd rfl h
  have hcr {b : Bool} (h : ghostCreateOp d K (b, α, (-n - 1).toNat)
      (Finsupp.single S (v S)) T ≠ 0) : T.sup (·.2.2) ≤ S.sup (·.2.2) + n.natAbs + 1 := by
    rw [ghostCreateOp_single] at h; split_ifs at h
    · exact absurd rfl h
    · have hEq : insert (b, α, (-n - 1).toNat) S = T :=
        by_contra fun hc ↦ h (Finsupp.single_eq_of_ne (Ne.symm hc))
      subst hEq; rw [sup_insert]; exact max_le (by dsimp only; omega) (by omega)
  cases isC <;>
    simp only [Bool.false_eq_true, ↓reduceIte, bGhostMode_def, cGhostMode_def] at hTS <;>
    split_ifs at hTS
  · have := han hTS; omega
  · have := hcr hTS; omega
  · have := han hTS; omega
  · have := hcr hTS; omega

/-- Product of two $c$-modes vanishes when the outer index meets or exceeds `ghostBound w`. -/
theorem cGhostMode_cGhostMode_eq_zero_of_bound {d : ℕ} {K : Type*} [CommRing K]
    (α β : Fin d) {r s : ℤ} {w : GhostFock d K} (hr : (ghostBound w : ℤ) ≤ r) :
    cGhostMode d K α r (cGhostMode d K β s w) = 0 := by
  have hcc := LinearMap.congr_fun (cGhostMode_anticomm d K α β r s) w
  rw [LinearMap.zero_apply, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    (ghostMode_zero_of_bound d K α w hr).2, map_zero, add_zero] at hcc
  exact hcc

private lemma ghostMode_mem_ghostNumber [CommRing K] (isC : Bool) (α : Fin d) (n : ℤ) {p : ℤ}
    {v : GhostFock d K} (hv : v ∈ ghostNumber d K p) : (if isC then cGhostMode d K α n
      else bGhostMode d K α n) v ∈ ghostNumber d K (p + if isC then 1 else -1) := by
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]; refine Submodule.sum_mem _ fun S hS ↦ ?_
  have hpS := (mem_ghostNumber_iff d K).mp hv S (Finsupp.mem_support_iff.mp hS)
  cases isC <;> simp only [bGhostMode_def, cGhostMode_def, ↓reduceIte, Bool.false_eq_true] <;>
    by_cases hn : 0 ≤ n <;> simp only [hn, ↓reduceIte, ghostAnnihilOp_single,
      ghostCreateOp_single] <;> split_ifs with hm <;> try exact Submodule.zero_mem _
  all_goals
    rw [mem_ghostNumber_iff]; intro T hT
    have h1 := (mem_ghostNumber_iff d K).mp (single_mem_ghostNumber d K _ _) T hT
    first | rw [ghostDeg_erase hm] at h1 | rw [ghostDeg_insert hm] at h1
    simpa [hpS] using h1

/-- $b$-modes shift ghost number by $-1$. -/
theorem bGhostMode_mem_ghostNumber [CommRing K] (α : Fin d) (n : ℤ) {p : ℤ} {v : GhostFock d K}
    (hv : v ∈ ghostNumber d K p) : bGhostMode d K α n v ∈ ghostNumber d K (p - 1) := by
  simpa [sub_eq_add_neg] using ghostMode_mem_ghostNumber d K false α n hv

/-- $c$-modes shift ghost number by $+1$. -/
theorem cGhostMode_mem_ghostNumber [CommRing K] (α : Fin d) (n : ℤ) {p : ℤ} {v : GhostFock d K}
    (hv : v ∈ ghostNumber d K p) : cGhostMode d K α n v ∈ ghostNumber d K (p + 1) := by
  simpa using ghostMode_mem_ghostNumber d K true α n hv

private lemma lie_ghostNumberOp_of_shift [CommRing K] (f : Module.End K (GhostFock d K)) (δ : ℤ)
    (hf : ∀ {p : ℤ} {v : GhostFock d K}, v ∈ ghostNumber d K p → f v ∈ ghostNumber d K (p + δ)) :
    ⁅ghostNumberOp d K, f⁆ = (δ : K) • f := by
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  change ghostNumberOp d K (f (Finsupp.single S 1)) -
    f (ghostNumberOp d K (Finsupp.single S 1)) = (δ : K) • f (Finsupp.single S 1)
  have hs : Finsupp.single S (ghostDeg S : K) = (ghostDeg S : K) • Finsupp.single S 1 := by simp
  rw [ghostNumberOp_apply_of_mem d K (hf (single_mem_ghostNumber d K S 1)), ghostNumberOp_single,
    mul_one, hs, map_smul, ← sub_smul]; push_cast; ring_nf

/-- Commutator $[N_{\mathrm{gh}}, b^\alpha_{(n)}] = -b^\alpha_{(n)}$. -/
theorem lie_ghostNumberOp_bGhostMode [CommRing K] (α : Fin d) (n : ℤ) :
    ⁅ghostNumberOp d K, bGhostMode d K α n⁆ = -bGhostMode d K α n := by
  simpa using lie_ghostNumberOp_of_shift d K (bGhostMode d K α n) (-1)
    fun hv ↦ bGhostMode_mem_ghostNumber d K α n hv

/-- Commutator $[N_{\mathrm{gh}}, c^\alpha_{(n)}] = c^\alpha_{(n)}$. -/
theorem lie_ghostNumberOp_cGhostMode [CommRing K] (α : Fin d) (n : ℤ) :
    ⁅ghostNumberOp d K, cGhostMode d K α n⁆ = cGhostMode d K α n := by
  simpa using lie_ghostNumberOp_of_shift d K (cGhostMode d K α n) 1
    fun hv ↦ cGhostMode_mem_ghostNumber d K α n hv

/-- The antighost field $b^\alpha(z) = \sum_{n \in \mathbb{Z}} b^\alpha_{(n)} z^{-n-1}$. -/
def bGhostField [CommRing K] (α : Fin d) : VertexOperator K (GhostFock d K) :=
  PaperLib.Algebra.Vertex.VertexOperator.ofNcoeff (bGhostMode d K α) fun v ↦
    ⟨ghostBound v, fun _ hn ↦ (ghostMode_zero_of_bound d K α v hn).1⟩

/-- Definitional equation for `bGhostField`. -/
lemma bGhostField_def [CommRing K] (α : Fin d) :
    bGhostField d K α = PaperLib.Algebra.Vertex.VertexOperator.ofNcoeff (bGhostMode d K α)
      fun v ↦ ⟨ghostBound v, fun _ hn ↦ (ghostMode_zero_of_bound d K α v hn).1⟩ := by
  rw [bGhostField]

/-- The ghost field $c^\alpha(z) = \sum_{n \in \mathbb{Z}} c^\alpha_{(n)} z^{-n-1}$. -/
def cGhostField [CommRing K] (α : Fin d) : VertexOperator K (GhostFock d K) :=
  PaperLib.Algebra.Vertex.VertexOperator.ofNcoeff (cGhostMode d K α) fun v ↦
    ⟨ghostBound v, fun _ hn ↦ (ghostMode_zero_of_bound d K α v hn).2⟩

/-- Definitional equation for `cGhostField`. -/
lemma cGhostField_def [CommRing K] (α : Fin d) :
    cGhostField d K α = PaperLib.Algebra.Vertex.VertexOperator.ofNcoeff (cGhostMode d K α)
      fun v ↦ ⟨ghostBound v, fun _ hn ↦ (ghostMode_zero_of_bound d K α v hn).2⟩ := by
  rw [cGhostField]

/-- Mode extraction for `bGhostField`. -/
@[simp, grind =] theorem ncoeff_bGhostField [CommRing K] (α : Fin d) (n : ℤ) :
    (bGhostField d K α)[[n]] = bGhostMode d K α n := by
  rw [bGhostField_def, PaperLib.Algebra.Vertex.VertexOperator.ncoeff_ofNcoeff]

/-- Mode extraction for `cGhostField`. -/
@[simp, grind =] theorem ncoeff_cGhostField [CommRing K] (α : Fin d) (n : ℤ) :
    (cGhostField d K α)[[n]] = cGhostMode d K α n := by
  rw [cGhostField_def, PaperLib.Algebra.Vertex.VertexOperator.ncoeff_ofNcoeff]

/-- **Order-$1$ super-locality (odd parities $(1, 1)$)** of $b^\alpha(z)$ with $c^\beta(w)$. -/
theorem isSuperLocalOfOrder_bGhostField_cGhostField [CommRing K] (α β : Fin d) :
    VertexOperator.IsSuperLocalOfOrder 1 1 (bGhostField d K α) (cGhostField d K β) 1 := by
  rw [VertexOperator.isSuperLocalOfOrder_one_one_iff]; intro m n
  rw [show HasAntidiagonal.antidiagonal 1 = {(1, 0), (0, 1)} by decide, sum_pair (by decide)]
  simp only [Nat.choose_self, Nat.choose_zero_right, one_smul, pow_zero, pow_one, Nat.cast_one,
    Nat.cast_zero, add_zero, ncoeff_bGhostField, ncoeff_cGhostField, neg_one_zsmul]
  rw [bGhostMode_cGhostMode_anticomm, bGhostMode_cGhostMode_anticomm,
    show m + (n + 1) = m + 1 + n by omega]
  exact add_neg_cancel (_ : Module.End K (GhostFock d K))

/-- Normal-ordered bilinear ghost mode. -/
def ghostBilinMode [CommRing K] (wc wb : ℕ → K) (α : Fin d) (m : ℤ) :
    Module.End K (GhostFock d K) :=
  Finsupp.lsum K fun S ↦ (∑ r ∈ range (S.sup (·.2.2) + m.natAbs + 3),
    (wc r • (cGhostMode d K α (-(r : ℤ) - 1) * bGhostMode d K α (m + r)) +
     wb r • (bGhostMode d K α (m - r - 1) * cGhostMode d K α r))) ∘ₗ Finsupp.lsingle S

/-- Definitional equation for `ghostBilinMode`. -/
lemma ghostBilinMode_def [CommRing K] (wc wb : ℕ → K) (α : Fin d) (m : ℤ) :
    ghostBilinMode d K wc wb α m = Finsupp.lsum K fun S ↦
      (∑ r ∈ range (S.sup (·.2.2) + m.natAbs + 3),
        (wc r • (cGhostMode d K α (-(r : ℤ) - 1) * bGhostMode d K α (m + r)) +
         wb r • (bGhostMode d K α (m - r - 1) * cGhostMode d K α r))) ∘ₗ
        Finsupp.lsingle S := by rw [ghostBilinMode]

private def ghostBilinTerm [CommRing K] (wc wb : ℕ → K) (α : Fin d) (m : ℤ) (M : ℕ) :
    Module.End K (GhostFock d K) :=
  ∑ r ∈ range M, (wc r • (cGhostMode d K α (-(r : ℤ) - 1) * bGhostMode d K α (m + r)) +
    wb r • (bGhostMode d K α (m - r - 1) * cGhostMode d K α r))

private lemma ghostBilinMode_apply_of_bound [CommRing K] (wc wb : ℕ → K) (α : Fin d) (m : ℤ)
    (v : GhostFock d K) {M : ℕ}
    (hM : ∀ r : ℕ, M ≤ r → bGhostMode d K α (m + r) v = 0 ∧ cGhostMode d K α r v = 0) :
    ghostBilinMode d K wc wb α m v = ghostBilinTerm d K wc wb α m M v := by
  have hmono {w : GhostFock d K} {A B : ℕ} (hAB : A ≤ B)
      (hA : ∀ r : ℕ, A ≤ r → bGhostMode d K α (m + r) w = 0 ∧ cGhostMode d K α r w = 0) :
      ghostBilinTerm d K wc wb α m B w = ghostBilinTerm d K wc wb α m A w := by
    dsimp [ghostBilinTerm]; simp only [LinearMap.sum_apply, LinearMap.add_apply,
      LinearMap.smul_apply, mul_apply_eq_comp]; symm
    refine sum_subset (range_mono hAB) fun r _ hr ↦ ?_
    obtain ⟨hb, hc⟩ := hA r (not_lt.mp (mem_range.not.mp hr))
    rw [hb, hc, map_zero, map_zero, smul_zero, smul_zero, add_zero]
  let N := max M (v.support.sup (fun S ↦ S.sup (·.2.2)) + m.natAbs + 3)
  have h1 : ghostBilinMode d K wc wb α m v = ghostBilinTerm d K wc wb α m N v := by
    rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, map_sum]; refine sum_congr rfl fun S hS ↦ ?_
    have hle := le_sup (f := fun T : Finset (Bool × Fin d × ℕ) ↦ T.sup (·.2.2)) hS
    simp only [ghostBilinMode_def, Finsupp.lsum_single, LinearMap.comp_apply,
      Finsupp.lsingle_apply]
    exact (hmono ((Nat.add_le_add_right (Nat.add_le_add_right hle _) _).trans (le_max_right _ _))
      fun r hr ↦ ⟨(ghostMode_single_zero d K α S (v S) (by omega)).1,
        (ghostMode_single_zero d K α S (v S) (by omega)).2⟩).symm
  exact h1.trans (hmono (le_max_left _ _) hM)

private lemma ghostBilinMode_eq_term [CommRing K] (wc wb : ℕ → K) (α : Fin d) (m : ℤ)
    (v : GhostFock d K) {M : ℕ} (hM1 : (ghostBound v : ℤ) ≤ m + M) (hM2 : ghostBound v ≤ M) :
    ghostBilinMode d K wc wb α m v = ghostBilinTerm d K wc wb α m M v :=
  ghostBilinMode_apply_of_bound d K wc wb α m v fun _ hr ↦
    ⟨(ghostMode_zero_of_bound d K α v (by omega)).1,
      (ghostMode_zero_of_bound d K α v (by omega)).2⟩

private lemma sum_range_hit {V : Type*} [AddCommMonoid V] (M : ℕ) (P Q : Prop) [Decidable P]
    [Decidable Q] (p : ℕ → Prop) [DecidablePred p] (k : ℕ) (f : ℕ → V) (hk : Q → k < M)
    (hp : ∀ r, p r ↔ Q ∧ r = k) :
    (∑ r ∈ range M, if P ∧ p r then f r else 0) = if P ∧ Q then f k else 0 := by
  by_cases hPQ : P ∧ Q
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hPQ hc, sum_eq_single k (fun r _ hr ↦
        ite_eq_right_iff.mpr fun h ↦ absurd ((hp r).mp h.2).2 hr)
      (fun hm ↦ absurd (mem_range.mpr (hk hPQ.2)) hm),
      ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hPQ.1, (hp k).mpr ⟨hPQ.2, rfl⟩⟩ hc]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hPQ]; exact sum_eq_zero fun r _ ↦
      ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd ⟨h1, ((hp r).mp h2).1⟩ hPQ

private lemma lie_ghostBilinMode_mode [CommRing K] (wc wb : ℕ → K) (α β : Fin d)
    (m n : ℤ) (isC : Bool) : ⁅ghostBilinMode d K wc wb α m,
        if isC then cGhostMode d K β n else bGhostMode d K β n⁆ =
      if α = β then if isC then (if 0 ≤ m + n then -wb (m + n).toNat
          else wc (-m - n - 1).toNat) • cGhostMode d K α (m + n)
        else (if 0 ≤ n then -wc n.toNat else wb (-n - 1).toNat) • bGhostMode d K α (m + n)
      else 0 := by
  classical
  let b := bGhostMode d K; let c := cGhostMode d K; let op := if isC then c β n else b β n
  change ⁅ghostBilinMode d K wc wb α m, op⁆ = _; refine LinearMap.ext fun v ↦ ?_
  let M := ghostBound v + ghostBound (op v) + m.natAbs + n.natAbs + 5
  have hm : -(m.natAbs : ℤ) ≤ m := by rcases Int.natAbs_eq m with h | h <;> omega
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    ghostBilinMode_eq_term d K wc wb α m (op v) (M := M) (by omega) (by omega),
    ghostBilinMode_eq_term d K wc wb α m v (M := M) (by omega) (by omega)]
  have hterm : (ghostBilinTerm d K wc wb α m M) (op v) - op ((ghostBilinTerm d K wc wb α m M) v) =
      (∑ r ∈ range M, (wc r • (c α (-(r : ℤ) - 1) * (b α (m + r) * op + op * b α (m + r)) -
          (c α (-(r : ℤ) - 1) * op + op * c α (-(r : ℤ) - 1)) * b α (m + r)) +
       wb r • (b α (m - r - 1) * (c α r * op + op * c α r) -
          (b α (m - r - 1) * op + op * b α (m - r - 1)) * c α r))) v := by
    dsimp [ghostBilinTerm]; simp only [LinearMap.sum_apply, map_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun r _ ↦ ?_; simp only [LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, map_add, map_smul, mul_add, add_mul, smul_add, smul_sub,
      mul_apply_eq_comp, mul_assoc]; abel
  rw [hterm]; refine congrArg (fun F : Module.End K (GhostFock d K) ↦ F v) ?_
  have hstep1 (r : ℕ) :
      wc r • (c α (-(r : ℤ) - 1) * (b α (m + r) * op + op * b α (m + r)) -
          (c α (-(r : ℤ) - 1) * op + op * c α (-(r : ℤ) - 1)) * b α (m + r)) +
       wb r • (b α (m - r - 1) * (c α r * op + op * c α r) -
          (b α (m - r - 1) * op + op * b α (m - r - 1)) * c α r) =
      if isC then (if α = β ∧ m + r + n = -1 then wc r • c α (-(r : ℤ) - 1) else 0) +
          (if α = β ∧ m - r - 1 + n = -1 then (-wb r) • c α r else 0)
      else (if α = β ∧ -(r : ℤ) - 1 + n = -1 then (-wc r) • b α (m + r) else 0) +
          (if α = β ∧ (r : ℤ) + n = -1 then wb r • b α (m - r - 1) else 0) := by
    cases isC <;> dsimp only [b, c, op] <;> simp only [Bool.false_eq_true, ↓reduceIte,
      bGhostMode_anticomm, cGhostMode_anticomm, cGhostMode_bGhostMode_anticomm,
      bGhostMode_cGhostMode_anticomm, mul_zero, zero_mul, ite_mul, mul_ite, one_mul, mul_one] <;>
      split_ifs <;> exact LinearMap.ext fun w ↦ by simp [neg_smul]
  simp_rw [hstep1]; cases isC <;> simp only [Bool.false_eq_true, ↓reduceIte, sum_add_distrib]
  · rw [sum_range_hit M (α = β) (0 ≤ n) _ n.toNat _ (by intro; omega)
        (fun r ↦ ⟨by intro h; omega, by intro ⟨h1, h2⟩; omega⟩),
      sum_range_hit M (α = β) (n < 0) _ (-n - 1).toNat _ (by intro; omega)
        (fun r ↦ ⟨by intro h; omega, by intro ⟨h1, h2⟩; omega⟩)]
    by_cases hαβ : α = β <;> by_cases hn : 0 ≤ n <;> simp [hαβ, hn, not_lt.mpr, not_le.mp]
    · rfl
    · dsimp only [b]; congr 2; omega
  · rw [sum_range_hit M (α = β) (m + n < 0) _ (-m - n - 1).toNat _ (by intro; omega)
        (fun r ↦ ⟨by intro h; omega, by intro ⟨h1, h2⟩; omega⟩),
      sum_range_hit M (α = β) (0 ≤ m + n) _ (m + n).toNat _ (by intro; omega)
        (fun r ↦ ⟨by intro h; omega, by intro ⟨h1, h2⟩; omega⟩)]
    by_cases hαβ : α = β <;> by_cases hmn : 0 ≤ m + n <;> simp [hαβ, hmn, not_lt.mpr, not_le.mp]
    · rfl
    · dsimp only [c]; congr 2; omega

/-- Ghost conformal vector
$\omega_{\mathrm{gh}} = \sum_\alpha c^\alpha_{(-2)} b^\alpha_{(-1)} \lvert 0 \rangle$. -/
def ghostConformalVec [CommRing K] : GhostFock d K :=
  ∑ α : Fin d, cGhostMode d K α (-2) (bGhostMode d K α (-1) (ghostVacuum d K))

/-- Definitional equation for `ghostConformalVec`. -/
lemma ghostConformalVec_def [CommRing K] : ghostConformalVec d K =
    ∑ α : Fin d, cGhostMode d K α (-2) (bGhostMode d K α (-1) (ghostVacuum d K)) := by
  rw [ghostConformalVec]

/-- Normal-ordered bilinear ghost Virasoro mode $L^{\mathrm{gh}}_m$ on `GhostFock d K`. -/
def ghostVirasoroMode [CommRing K] (m : ℤ) : Module.End K (GhostFock d K) :=
  ∑ α : Fin d, ghostBilinMode d K (fun r ↦ (r : K)) (fun r ↦ ((r + 1 : ℕ) : K)) α m

/-- Definitional equation for `ghostVirasoroMode`. -/
lemma ghostVirasoroMode_def [CommRing K] (m : ℤ) : ghostVirasoroMode d K m =
    ∑ α : Fin d, ghostBilinMode d K (fun r ↦ (r : K)) (fun r ↦ ((r + 1 : ℕ) : K)) α m := by
  rw [ghostVirasoroMode]

/-- Ghost translation operator $T_{\mathrm{gh}} = L^{\mathrm{gh}}_{-1}$. -/
def ghostTranslation [CommRing K] : Module.End K (GhostFock d K) := ghostVirasoroMode d K (-1)

/-- Definitional equation for `ghostTranslation`. -/
lemma ghostTranslation_def [CommRing K] : ghostTranslation d K = ghostVirasoroMode d K (-1) := by
  rw [ghostTranslation]

/-- Ghost current mode $J^{\mathrm{gh},\alpha}_m = -(:b^\alpha c^\alpha:)_{(m)}$. -/
def ghostCurrentMode [CommRing K] (α : Fin d) (m : ℤ) : Module.End K (GhostFock d K) :=
  ghostBilinMode d K (fun _ ↦ 1) (fun _ ↦ -1) α m

/-- Definitional equation for `ghostCurrentMode`. -/
lemma ghostCurrentMode_def [CommRing K] (α : Fin d) (m : ℤ) :
    ghostCurrentMode d K α m = ghostBilinMode d K (fun _ ↦ 1) (fun _ ↦ -1) α m := by
  rw [ghostCurrentMode]

private lemma lie_sum_end_left {ι R V : Type*} [Fintype ι] [CommRing R] [AddCommGroup V]
    [Module R V] (f : ι → Module.End R V) (g : Module.End R V) :
    ⁅∑ i : ι, f i, g⁆ = ∑ i : ι, ⁅f i, g⁆ := by
  ext v; simp [Ring.lie_def, LinearMap.sum_apply, sum_mul, mul_sum]

/-- Ghost Virasoro--antighost commutator
$[L^{\mathrm{gh}}_m, b^\beta_{(n)}] = -n\, b^\beta_{(m+n)}$. -/
theorem lie_ghostVirasoroMode_bGhostMode [CommRing K] (m n : ℤ) (β : Fin d) :
    ⁅ghostVirasoroMode d K m, bGhostMode d K β n⁆ = -((n : K) • bGhostMode d K β (m + n)) := by
  rw [ghostVirasoroMode_def, lie_sum_end_left]
  simp_rw [show ∀ α, ⁅ghostBilinMode d K (fun r ↦ (r : K)) (fun r ↦ ((r + 1 : ℕ) : K)) α m,
      bGhostMode d K β n⁆ = if α = β then (if 0 ≤ n then -(n.toNat : K)
        else (((-n - 1).toNat + 1 : ℕ) : K)) • bGhostMode d K α (m + n) else 0
    from fun α ↦ lie_ghostBilinMode_mode d K _ _ α β m n false, Finset.sum_ite_eq']
  simp only [mem_univ, ↓reduceIte]; by_cases hn : 0 ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h), ← Int.cast_natCast,
      Int.toNat_of_nonneg hn, neg_smul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), Nat.cast_add, Nat.cast_one,
      ← Int.cast_natCast, Int.toNat_of_nonneg (by omega),
      show (((-n - 1 : ℤ) : K) + 1) = -(n : K) by push_cast; ring, neg_smul]

/-- Ghost Virasoro--ghost commutator
$[L^{\mathrm{gh}}_m, c^\beta_{(n)}] = -(m+n+1) c^\beta_{(m+n)}$. -/
theorem lie_ghostVirasoroMode_cGhostMode [CommRing K] (m n : ℤ) (β : Fin d) :
    ⁅ghostVirasoroMode d K m, cGhostMode d K β n⁆ =
      -(((m + n + 1 : ℤ) : K) • cGhostMode d K β (m + n)) := by
  rw [ghostVirasoroMode_def, lie_sum_end_left]
  simp_rw [show ∀ α, ⁅ghostBilinMode d K (fun r ↦ (r : K)) (fun r ↦ ((r + 1 : ℕ) : K)) α m,
      cGhostMode d K β n⁆ = if α = β then (if 0 ≤ m + n then -(((m + n).toNat + 1 : ℕ) : K)
        else ((-m - n - 1).toNat : K)) • cGhostMode d K α (m + n) else 0
    from fun α ↦ lie_ghostBilinMode_mode d K _ _ α β m n true, Finset.sum_ite_eq']
  simp only [mem_univ, ↓reduceIte]; by_cases hmn : 0 ≤ m + n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmn h), Nat.cast_add, Nat.cast_one,
      ← Int.cast_natCast, Int.toNat_of_nonneg hmn,
      show -(((m + n : ℤ) : K) + 1) = -(((m + n + 1 : ℤ) : K)) by push_cast; ring, neg_smul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn), ← Int.cast_natCast,
      Int.toNat_of_nonneg (by omega),
      show ((-m - n - 1 : ℤ) : K) = -(((m + n + 1 : ℤ) : K)) by push_cast; ring, neg_smul]

/-- Ghost current--antighost commutator
$[J^{\mathrm{gh},\alpha}_m, b^\beta_{(n)}] = -\delta_{\alpha\beta} b^\alpha_{(m+n)}$. -/
theorem lie_ghostCurrentMode_bGhostMode [CommRing K] (α β : Fin d) (m n : ℤ) :
    ⁅ghostCurrentMode d K α m, bGhostMode d K β n⁆ =
      if α = β then -bGhostMode d K α (m + n) else 0 := by
  rw [ghostCurrentMode_def]
  have h := lie_ghostBilinMode_mode d K (fun _ ↦ 1) (fun _ ↦ -1) α β m n false
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [h]; by_cases hαβ : α = β <;> by_cases hn : 0 ≤ n <;> simp [hαβ, hn]

/-- Ghost current--ghost commutator
$[J^{\mathrm{gh},\alpha}_m, c^\beta_{(n)}] = \delta_{\alpha\beta} c^\alpha_{(m+n)}$. -/
theorem lie_ghostCurrentMode_cGhostMode [CommRing K] (α β : Fin d) (m n : ℤ) :
    ⁅ghostCurrentMode d K α m, cGhostMode d K β n⁆ =
      if α = β then cGhostMode d K α (m + n) else 0 := by
  rw [ghostCurrentMode_def]
  have h := lie_ghostBilinMode_mode d K (fun _ ↦ 1) (fun _ ↦ -1) α β m n true
  simp only [↓reduceIte] at h
  rw [h]; by_cases hαβ : α = β <;> by_cases hn : 0 ≤ m + n <;> simp [hαβ, hn]

/-- **Ghost Virasoro vacuum and central charge $c_{\mathrm{gh}} = -2d$**. -/
theorem ghostVirasoroMode_centralCharge [CommRing K] :
    (∀ m : ℤ, -1 ≤ m → ghostVirasoroMode d K m (ghostVacuum d K) = 0) ∧
    ghostVirasoroMode d K (-2) (ghostVacuum d K) = ghostConformalVec d K ∧
    ghostVirasoroMode d K 0 (ghostConformalVec d K) = (2 : K) • ghostConformalVec d K ∧
    ghostVirasoroMode d K 1 (ghostConformalVec d K) = 0 ∧
    ghostVirasoroMode d K 2 (ghostConformalVec d K) = (-(d : K)) • ghostVacuum d K := by
  have hvac_apply (m : ℤ) : ghostVirasoroMode d K m (ghostVacuum d K) =
      ∑ α : Fin d, ∑ r ∈ Ico 1 (-m).toNat, (r : K) •
        cGhostMode d K α (-(r : ℤ) - 1) (bGhostMode d K α (m + r) (ghostVacuum d K)) := by
    rw [ghostVirasoroMode_def, LinearMap.sum_apply]; refine sum_congr rfl fun α _ ↦ ?_
    rw [ghostBilinMode_apply_of_bound d K _ _ α m (ghostVacuum d K) (M := (-m).toNat + 1)
      fun r hr ↦ ⟨(ghostMode_vac_zero d K α (by omega)).1,
        (ghostMode_vac_zero d K α (by omega)).2⟩]
    dsimp [ghostBilinTerm]; simp only [LinearMap.sum_apply, LinearMap.add_apply,
      LinearMap.smul_apply, mul_apply_eq_comp]
    rw [sum_congr rfl fun r _ ↦ (by
      rw [(ghostMode_vac_zero d K α (Int.natCast_nonneg r)).2, map_zero, smul_zero, add_zero])]
    symm; refine sum_subset (fun r hr ↦ mem_range.mpr (by rw [mem_Ico] at hr; omega)) ?_
    intro r _ hni; rw [mem_Ico, not_and_or] at hni; rcases hni with h0 | hle
    · have hr0 : r = 0 := by omega
      subst hr0; simp
    · rw [(ghostMode_vac_zero d K α (by omega)).1, map_zero, smul_zero]
  have hvac (m : ℤ) (hm : -1 ≤ m) : ghostVirasoroMode d K m (ghostVacuum d K) = 0 := by
    rw [hvac_apply]
    exact sum_eq_zero fun _ _ ↦ sum_eq_zero fun r hr ↦ by rw [mem_Ico] at hr; omega
  have hstep (m : ℤ) (hm : -1 ≤ m) (α : Fin d) :
      ghostVirasoroMode d K m (cGhostMode d K α (-2) (bGhostMode d K α (-1) (ghostVacuum d K))) =
        (1 - (m : K)) • cGhostMode d K α (m - 2) (bGhostMode d K α (-1) (ghostVacuum d K)) +
        cGhostMode d K α (-2) (bGhostMode d K α (m - 1) (ghostVacuum d K)) := by
    have hc := LinearMap.congr_fun (lie_ghostVirasoroMode_cGhostMode d K m (-2) α)
      (bGhostMode d K α (-1) (ghostVacuum d K))
    have hb := LinearMap.congr_fun (lie_ghostVirasoroMode_bGhostMode d K m (-1) α)
      (ghostVacuum d K)
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      hvac m hm, map_zero, sub_zero] at hb
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hb] at hc
    rw [eq_add_of_sub_eq hc, show m + -2 = m - 2 by omega, show m + -1 = m - 1 by omega]
    simp only [LinearMap.neg_apply, LinearMap.smul_apply, Int.cast_neg, Int.cast_one, neg_smul,
      one_smul, neg_neg, Int.cast_add, Int.cast_sub, Int.cast_ofNat]
    rw [← neg_smul, show -((m : K) - 2 + 1) = 1 - m by ring]
  refine ⟨hvac, ?_, ?_, ?_, ?_⟩
  · rw [hvac_apply, show (-(-2 : ℤ)).toNat = 2 by omega, ghostConformalVec_def]
    refine sum_congr rfl fun α _ ↦ ?_; rw [show Ico 1 2 = {1} by decide, sum_singleton]; simp
  · rw [ghostConformalVec_def, map_sum, smul_sum]; refine sum_congr rfl fun α _ ↦ ?_
    rw [hstep 0 (by omega) α]; simp [two_smul]
  · rw [ghostConformalVec_def, map_sum]; refine sum_eq_zero fun α _ ↦ ?_
    rw [hstep 1 (by omega) α, show (1 : ℤ) - 1 = 0 by omega,
      (ghostMode_vac_zero d K α (le_refl 0)).1, map_zero, add_zero]; simp
  · rw [ghostConformalVec_def, map_sum]
    have hterm (α : Fin d) : ghostVirasoroMode d K 2 (cGhostMode d K α (-2)
        (bGhostMode d K α (-1) (ghostVacuum d K))) = -(ghostVacuum d K) := by
      rw [hstep 2 (by omega) α, (ghostMode_vac_zero d K α (by omega : (0 : ℤ) ≤ 2 - 1)).1,
        map_zero, add_zero]
      have hbc := LinearMap.congr_fun (cGhostMode_bGhostMode_anticomm d K α α 0 (-1))
        (ghostVacuum d K)
      rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        (ghostMode_vac_zero d K α (le_refl 0)).2, map_zero, add_zero,
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, by omega⟩ h), one_apply_eq_self] at hbc
      rw [show (2 : ℤ) - 2 = 0 by omega, hbc, show (1 : K) - (2 : ℤ) = -1 by push_cast; ring,
        neg_smul, one_smul]
    simp_rw [hterm, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K,
      smul_neg, ← neg_smul]

end GhostFock

section GhostProj
variable (d : ℕ) (K : Type*) [CommRing K]

/-- Projection of `GhostFock d K` onto the ghost-number-$p$ subspace. -/
def ghostProj (p : ℤ) : Module.End K (GhostFock d K) :=
  Finsupp.lsum K fun S ↦ if ghostDeg S = p then Finsupp.lsingle S else 0

/-- Definitional equation for `ghostProj`. -/
lemma ghostProj_def (p : ℤ) : ghostProj d K p =
    Finsupp.lsum K fun S ↦ if ghostDeg S = p then Finsupp.lsingle S else 0 := by
  rw [ghostProj]

/-- Evaluation of `ghostProj d K p` on a basis vector. -/
@[simp, grind =] theorem ghostProj_single (p : ℤ) (S : Finset (Bool × Fin d × ℕ)) (c : K) :
    ghostProj d K p (Finsupp.single S c) =
      if ghostDeg S = p then Finsupp.single S c else 0 := by
  rw [ghostProj_def, Finsupp.lsum_single]; split_ifs <;> simp

/-- Every image vector of `ghostProj d K p` lies in `ghostNumber d K p`. -/
theorem ghostProj_mem (p : ℤ) (v : GhostFock d K) :
    ghostProj d K p v ∈ ghostNumber d K p := by
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]; refine Submodule.sum_mem _ fun S _ ↦ ?_
  rw [ghostProj_single]; split_ifs with h
  · simpa [h] using single_mem_ghostNumber d K S (v S)
  · exact Submodule.zero_mem _

/-- `ghostProj d K p` fixes elements of `ghostNumber d K p`. -/
theorem ghostProj_apply_of_mem {p : ℤ} {v : GhostFock d K} (hv : v ∈ ghostNumber d K p) :
    ghostProj d K p v = v := by
  conv_lhs => rw [← Finsupp.sum_single v, Finsupp.sum]
  rw [map_sum]; conv_rhs => rw [← Finsupp.sum_single v, Finsupp.sum]
  exact sum_congr rfl fun S hS ↦ by
    rw [ghostProj_single, ite_eq_left_iff.mpr fun h ↦ absurd
      ((mem_ghostNumber_iff d K).mp hv S (Finsupp.mem_support_iff.mp hS)) h]

/-- Orthogonality and idempotence of the ghost-number projections `ghostProj`. -/
theorem ghostProj_comp_ghostProj (p q : ℤ) :
    ghostProj d K p ∘ₗ ghostProj d K q = if p = q then ghostProj d K p else 0 := by
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_; simp only [LinearMap.comp_apply]
  by_cases hq : ghostDeg S = q <;> by_cases hpq : p = q <;> simp [hq, hpq, Ne.symm]

/-- The image of `ghostProj d K p` is `ghostNumber d K p`. -/
theorem range_ghostProj (p : ℤ) : LinearMap.range (ghostProj d K p) = ghostNumber d K p :=
  le_antisymm (by rintro _ ⟨v, rfl⟩; exact ghostProj_mem d K p v)
    fun v hv ↦ ⟨v, ghostProj_apply_of_mem d K hv⟩

/-- $N_{\mathrm{gh}} \circ \Pi_p = p\,\Pi_p$. -/
theorem ghostNumberOp_comp_ghostProj (p : ℤ) :
    ghostNumberOp d K ∘ₗ ghostProj d K p = (p : K) • ghostProj d K p :=
  LinearMap.ext fun v ↦ ghostNumberOp_apply_of_mem d K (ghostProj_mem d K p v)

end GhostProj

/-- Degree-shifting endomorphisms absorb the target projection on the left. -/
theorem ghostProj_comp_of_mem {d : ℕ} {K : Type*} [CommRing K]
    (F : Module.End K (GhostFock d K)) {p q : ℤ}
    (hF : ∀ v ∈ ghostNumber d K p, F v ∈ ghostNumber d K q) :
    ghostProj d K q ∘ₗ F ∘ₗ ghostProj d K p = F ∘ₗ ghostProj d K p :=
  LinearMap.ext fun v ↦ ghostProj_apply_of_mem d K (hF _ (ghostProj_mem d K p v))

end WAlgebra

end

end
