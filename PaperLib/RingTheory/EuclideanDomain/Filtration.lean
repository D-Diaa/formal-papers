module

public import PaperLib.RingTheory.EuclideanDomain.MinimalEuclideanFunction
public import PaperLib.RingTheory.EuclideanDomain.MotzkinSet

/-!
# Motzkin's Exhaustion Criterion and Sublevel Filtration Formula

This module connects $\mathbb{N}$-valued Euclidean functions and Motzkin's minimal Euclidean
function $\phi_R$ (`EuclideanDomain.minimalEuclideanFunction`) on a commutative ring $R$ to
Motzkin's derived filtration $(R_n)_{n \in \mathbb{N}}$ (`EuclideanDomain.motzkinSet`):

- **Stage containment**: for any Euclidean function $f : R \to \mathbb{N}$ on $R$, every element
  $x \in R$ lies in the shifted filtration stage $R_{f(x) + 1}$
  (`EuclideanDomain.IsEuclideanFunction.mem_motzkinSet`).
- **Motzkin's exhaustion criterion**: whenever $(R_n)_{n \in \mathbb{N}}$ exhausts $R$, the
  first-entry map $x \mapsto \inf \{n \in \mathbb{N} \mid x \in R_{n + 1}\}$ is a Euclidean
  function on $R$ (`EuclideanDomain.isEuclideanFunction_sInf_motzkinSet`), so $R$ admits an
  $\mathbb{N}$-valued Euclidean function if and only if $\bigcup_{n \in \mathbb{N}} R_n = R$
  (`EuclideanDomain.exists_isEuclideanFunction_iff_forall_exists_mem_motzkinSet`,
  `EuclideanDomain.exists_isEuclideanFunction_iff_iUnion_motzkinSet_eq_univ`).
- **Sublevel correspondence and filtration formula**: when $R$ admits a Euclidean function, the
  sublevel sets $\{x \in R \mid \phi_R(x) \le n\}$ coincide stage-by-stage with $R_{n + 1}$
  (`EuclideanDomain.minimalEuclideanFunction_le_iff_mem_motzkinSet`), yielding the explicit
  filtration formula $\phi_R(x) = \inf \{n \in \mathbb{N} \mid x \in R_{n + 1}\}$
  (`EuclideanDomain.minimalEuclideanFunction_eq_sInf_motzkinSet`).

## Main declarations

- `EuclideanDomain.IsEuclideanFunction.mem_motzkinSet`: every Euclidean function $f : R \to
  \mathbb{N}$ satisfies $x \in R_{f(x) + 1}$ for all $x \in R$.
- `EuclideanDomain.isEuclideanFunction_sInf_motzkinSet`: if $(R_n)_{n \in \mathbb{N}}$ exhausts
  $R$, then $x \mapsto \inf \{n \in \mathbb{N} \mid x \in R_{n + 1}\}$ is a Euclidean function on
  $R$.
- `EuclideanDomain.exists_isEuclideanFunction_iff_forall_exists_mem_motzkinSet`,
  `EuclideanDomain.exists_isEuclideanFunction_iff_iUnion_motzkinSet_eq_univ`: Motzkin's exhaustion
  criterion characterizing when $R$ admits a Euclidean function.
- `EuclideanDomain.minimalEuclideanFunction_le_iff_mem_motzkinSet`: correspondence
  $\phi_R(x) \le n \iff x \in R_{n + 1}$ when $R$ admits a Euclidean function.
- `EuclideanDomain.minimalEuclideanFunction_eq_sInf_motzkinSet`: explicit formula
  $\phi_R(x) = \inf \{n \in \mathbb{N} \mid x \in R_{n + 1}\}$ when $R$ admits a Euclidean
  function.
-/

@[expose] public section

namespace EuclideanDomain

section Filtration

variable {R : Type*} [CommRing R]

/-- For every Euclidean function $f : R \to \mathbb{N}$ on a commutative ring $R$ and every
$x \in R$, we have $x \in \mathrm{motzkinSet}\, R\, (f(x) + 1)$. -/
theorem IsEuclideanFunction.mem_motzkinSet {f : R → ℕ} (hf : IsEuclideanFunction f) (x : R) :
    x ∈ motzkinSet R (f x + 1) := by
  suffices ∀ n : ℕ, ∀ y : R, f y ≤ n → y ∈ motzkinSet R (n + 1) from this (f x) x le_rfl
  intro n
  induction n with
  | zero =>
    intro y hfy
    rcases eq_or_ne y 0 with rfl | hy
    · exact zero_mem_motzkinSet 1
    · rw [mem_motzkinSet_succ_iff]
      refine Or.inr fun a ↦ ?_
      obtain ⟨q, r, hqr, rfl | hr⟩ := hf.exists_div_mod a hy
      · exact ⟨q, 0, zero_mem_motzkinSet 0, hqr⟩
      · exact absurd (hr.trans_le hfy) (Nat.not_lt_zero _)
  | succ n ih =>
    intro y hfy
    rcases eq_or_ne y 0 with rfl | hy
    · exact zero_mem_motzkinSet (n + 2)
    · rw [mem_motzkinSet_succ_iff]
      refine Or.inr fun a ↦ ?_
      obtain ⟨q, r, hqr, rfl | hr⟩ := hf.exists_div_mod a hy
      · exact ⟨q, 0, zero_mem_motzkinSet (n + 1), hqr⟩
      · exact ⟨q, r, ih r (Nat.lt_succ_iff.mp (hr.trans_le hfy)), hqr⟩

/-- If every element of a commutative ring $R$ belongs to some stage of Motzkin's filtration, then
$x \mapsto \inf \{n \in \mathbb{N} \mid x \in \mathrm{motzkinSet}\, R\, (n + 1)\}$ is a Euclidean
function on $R$. -/
theorem isEuclideanFunction_sInf_motzkinSet (h : ∀ x : R, ∃ n : ℕ, x ∈ motzkinSet R n) :
    IsEuclideanFunction (fun x : R ↦ sInf {n : ℕ | x ∈ motzkinSet R (n + 1)}) := by
  have hmem : ∀ y : R, y ∈ motzkinSet R (sInf {n : ℕ | y ∈ motzkinSet R (n + 1)} + 1) := by
    intro y
    obtain ⟨m, hm⟩ := h y
    exact Nat.sInf_mem (s := {n : ℕ | y ∈ motzkinSet R (n + 1)})
      ⟨m, mem_motzkinSet_of_le hm (Nat.le_succ m)⟩
  rw [isEuclideanFunction_iff_forall]
  intro a b hb
  obtain ⟨q, r, hr, hqr⟩ := ((mem_motzkinSet_succ_iff.mp (hmem b)).resolve_left hb) a
  refine ⟨q, r, hqr, ?_⟩
  cases hk : sInf {n : ℕ | b ∈ motzkinSet R (n + 1)} with
  | zero =>
    rw [hk, mem_motzkinSet_zero_iff] at hr
    exact Or.inl hr
  | succ k =>
    rw [hk] at hr
    exact Or.inr (Nat.lt_succ_of_le (Nat.sInf_le hr))

/-- **Motzkin's Exhaustion Criterion** (pointwise form): a commutative ring $R$ admits an
$\mathbb{N}$-valued Euclidean function if and only if every element of $R$ belongs to some stage of
Motzkin's filtration. -/
theorem exists_isEuclideanFunction_iff_forall_exists_mem_motzkinSet :
    (∃ f : R → ℕ, IsEuclideanFunction f) ↔ ∀ x : R, ∃ n : ℕ, x ∈ motzkinSet R n :=
  ⟨fun ⟨f, hf⟩ x ↦ ⟨f x + 1, hf.mem_motzkinSet x⟩,
    fun h ↦ ⟨_, isEuclideanFunction_sInf_motzkinSet h⟩⟩

/-- **Motzkin's Exhaustion Criterion** (union form): a commutative ring $R$ admits an
$\mathbb{N}$-valued Euclidean function if and only if $\bigcup_{n \in \mathbb{N}}
\mathrm{motzkinSet}\, R\, n = R$. -/
theorem exists_isEuclideanFunction_iff_iUnion_motzkinSet_eq_univ :
    (∃ f : R → ℕ, IsEuclideanFunction f) ↔ (⋃ n : ℕ, motzkinSet R n) = Set.univ := by
  rw [exists_isEuclideanFunction_iff_forall_exists_mem_motzkinSet, Set.eq_univ_iff_forall]
  simp only [Set.mem_iUnion]

/-- On a commutative ring $R$ admitting a Euclidean function, the sublevel set
$\{x \in R \mid \phi_R(x) \le n\}$ of Motzkin's minimal Euclidean function coincides with the
shifted filtration stage $\mathrm{motzkinSet}\, R\, (n + 1)$ for every $n \in \mathbb{N}$. -/
theorem minimalEuclideanFunction_le_iff_mem_motzkinSet
    (h : ∃ f : R → ℕ, IsEuclideanFunction f) (x : R) (n : ℕ) :
    minimalEuclideanFunction R x ≤ n ↔ x ∈ motzkinSet R (n + 1) := by
  constructor
  · intro hle
    exact mem_motzkinSet_of_le ((isEuclideanFunction_minimalEuclideanFunction h).mem_motzkinSet x)
      (Nat.add_le_add_right hle 1)
  · intro hx
    have hall := exists_isEuclideanFunction_iff_forall_exists_mem_motzkinSet.mp h
    exact (minimalEuclideanFunction_le (isEuclideanFunction_sInf_motzkinSet hall) x).trans
      (Nat.sInf_le hx)

/-- **Motzkin's Filtration Formula**: on a commutative ring $R$ admitting a Euclidean function,
Motzkin's minimal Euclidean function is given by
$\phi_R(x) = \inf \{n \in \mathbb{N} \mid x \in \mathrm{motzkinSet}\, R\, (n + 1)\}$ for every
$x \in R$. -/
theorem minimalEuclideanFunction_eq_sInf_motzkinSet
    (h : ∃ f : R → ℕ, IsEuclideanFunction f) (x : R) :
    minimalEuclideanFunction R x = sInf {n : ℕ | x ∈ motzkinSet R (n + 1)} := by
  have hmem : x ∈ motzkinSet R (minimalEuclideanFunction R x + 1) :=
    (minimalEuclideanFunction_le_iff_mem_motzkinSet h x _).mp le_rfl
  refine le_antisymm ?_ (Nat.sInf_le hmem)
  exact (minimalEuclideanFunction_le_iff_mem_motzkinSet h x _).mpr
    (Nat.sInf_mem (s := {n : ℕ | x ∈ motzkinSet R (n + 1)}) ⟨_, hmem⟩)

end Filtration

end EuclideanDomain
