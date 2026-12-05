module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.StdBasis

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Crystalline Hodge–Tate Weights and the Harish-Chandra Weight Recipe
This module develops embedding-indexed filtered $\varphi$-modules, Fontaine–Laffaille filtration
windows, Hodge–Tate jump sets and Hodge endpoints, the Harish-Chandra $\rho$-shifted weight recipe
of Harris–Taylor (2001, Ch. VII), and conjugate self-dual weight symmetry across CM involutions.
Following Fontaine–Laffaille (1982), Faltings (1989), and Harris–Taylor (2001), we prove:
1. Fiber-rank constancy along Frobenius orbits, telescoping of graded jump multiplicities over any
   stabilization window $[a, b)$, equivalence of Hodge–Tate regularity with
   `#(hodgeTateJumpSet τ) = finrank K (D_τ)`, and invariance of Fontaine–Laffaille windows of width
   $b - a \le p - 1$ under Tate shifts and orthogonal-annihilator contragredients.
2. Equivalence `StrictAnti (htRecipe n v) ↔ Antitone v` for $h_i = v_i + (n - 1 - i)$, two-sided
   bijections with $n$-element subsets of $\mathbb{Z}$, and the crystalline realization functor on
   `Fin n → K` (and `Fin n → ℚ`) with
   $t_H(\tau) = \sum_i a_{\tau, i} + \lfloor n(n - 1) / 2 \rfloor$.
3. Equivalence of reflected jump-set symmetry $\mathrm{HT}_{c(\tau)} = \{(n - 1) - h \mid h \in
   \mathrm{HT}_\tau\}$ for dominant $a$ with $h_{c(\tau), i} + h_{\tau, \mathrm{rev}(i)} = n - 1$
   and pure weight-$0$ duality $a_{c(\tau), i} + a_{\tau, \mathrm{rev}(i)} = 0$, CM endpoint sums
   $t_H(c(\tau)) + t_H(\tau) = n(n - 1)$ and $\sum_{\tau \in I} t_H(\tau) = (|I| / 2)\,n(n - 1)$,
   rational ground realizations, and sharpness counterexamples under standard Lean axioms.

## Main declarations
* Filtered $\varphi$-modules: `EmbeddingFilteredPhiModule`, `EmbeddingFilteredPhiModule.grDim`,
  `EmbeddingFilteredPhiModule.sum_Ico_grDim_eq_finrank`, `EmbeddingFilteredPhiModule.tateShift`,
  `EmbeddingFilteredPhiModule.hodgeTateJumpSet`, `EmbeddingFilteredPhiModule.dual`,
  `EmbeddingFilteredPhiModule.card_hodgeTateJumpSet_eq_finrank_iff`,
  `EmbeddingFilteredPhiModule.hodgeEndpoint`, `EmbeddingFilteredPhiModule.dualShift`,
  `EmbeddingFilteredPhiModule.IsFontaineLaffailleOfLength`.
* Harish-Chandra recipe and realization: `htRecipe`, `invHtRecipe`,
  `strictAnti_htRecipe_iff_antitone`, `dominantToRegularEquiv`, `regularWeightsSetEquiv`,
  `dominantToJumpSetEquiv`, `sum_htRecipe_eq`, `realizeWeightFamily`, `realizeHarishChandraRecipe`,
  `realizeHarishChandraRat`, `isFontaineLaffaille_realizeHarishChandraRecipe`.
* Conjugate self-duality, realizations, and sharpness: `CMInvolution`, `IsPureConjugateSelfDual`,
  `htImage_eq_reflected_iff_htRecipe_rev_sum`, `trivialRankTwoRatModule`,
  `hodgeTateJumpSet_conj_eq_dualShift_iff_pureWeightZero`, `polarizedRankThreeRatModule`,
  `IsPureConjugateSelfDual.hodgeEndpoint_conj_add`, `collidingRankTwoRatModule`,
  `IsPureConjugateSelfDual.sum_univ_hodgeEndpoint`, `no_fixed_point_selfDual_of_odd_shift`,
  `fixed_point_rank_two_selfDual_obstruction`.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.CrystallineWeightRecipe

universe u v w

/-! ### 1. Embedding-Indexed Filtered $\varphi$-Modules and Fontaine–Laffaille Windows -/

/-- Embedding-indexed filtered $\varphi$-module over $(K, I)$ with finite-dimensional fibers
$D_\tau$, Frobenius $\varphi_\tau : D_\tau \simeq_K D_{\sigma(\tau)}$, and finitely stabilized
decreasing $\mathbb{Z}$-filtrations $\mathrm{fil}_\tau$. -/
structure EmbeddingFilteredPhiModule (K : Type u) [Field K] (I : Type v) :
    Type (max u v (w + 1)) where
  /-- Underlying $K$-vector space fiber $D_\tau$ at embedding $\tau \in I$. -/
  space : I → Type w
  /-- Additive commutative group structure on each fiber $D_\tau$. -/
  [addCommGroupSpace : ∀ τ : I, AddCommGroup (space τ)]
  /-- $K$-vector space structure on each fiber $D_\tau$. -/
  [moduleSpace : ∀ τ : I, Module K (space τ)]
  /-- Finite-dimensionality of each fiber $D_\tau$ over $K$. -/
  [finiteDimensionalSpace : ∀ τ : I, FiniteDimensional K (space τ)]
  /-- Frobenius permutation $\sigma \in \mathrm{Perm}(I)$ shifting embedding indices. -/
  sigma : Equiv.Perm I
  /-- $K$-linear Frobenius isomorphism $\varphi_\tau : D_\tau \simeq_K D_{\sigma(\tau)}$. -/
  phi : ∀ τ : I, space τ ≃ₗ[K] space (sigma τ)
  /-- Decreasing Hodge $\mathbb{Z}$-filtration on each fiber $D_\tau$. -/
  fil : ∀ τ : I, ℤ → Submodule K (space τ)
  /-- Each filtration $\mathrm{fil}_\tau$ is decreasing (`Antitone`). -/
  fil_antitone : ∀ τ : I, Antitone (fil τ)
  /-- Exhaustiveness in finite degree: $\mathrm{fil}_\tau(a) = \top$ for some $a \in \mathbb{Z}$. -/
  exists_fil_top : ∀ τ : I, ∃ a : ℤ, fil τ a = ⊤
  /-- Separation in finite degree: $\mathrm{fil}_\tau(b) = \bot$ for some $b \in \mathbb{Z}$. -/
  exists_fil_bot : ∀ τ : I, ∃ b : ℤ, fil τ b = ⊥

namespace EmbeddingFilteredPhiModule

section FiberInstances
variable {K : Type u} [Field K] {I : Type v}
/-- Additive commutative group instance on the $\tau$-fiber of an `EmbeddingFilteredPhiModule`. -/
scoped instance instAddCommGroupSpace (M : EmbeddingFilteredPhiModule.{u, v, w} K I) (τ : I) :
    AddCommGroup (M.space τ) := M.addCommGroupSpace τ

/-- $K$-module instance on the $\tau$-fiber of an `EmbeddingFilteredPhiModule`. -/
scoped instance instModuleSpace (M : EmbeddingFilteredPhiModule.{u, v, w} K I) (τ : I) :
    Module K (M.space τ) := M.moduleSpace τ

/-- `FiniteDimensional` instance on the $\tau$-fiber of an `EmbeddingFilteredPhiModule`. -/
scoped instance instFiniteDimensionalSpace (M : EmbeddingFilteredPhiModule.{u, v, w} K I) (τ : I) :
    FiniteDimensional K (M.space τ) := M.finiteDimensionalSpace τ
end FiberInstances

section ExplicitFiber
variable {K : Type u} [Field K] {I : Type v} (M : EmbeddingFilteredPhiModule.{u, v, w} K I)
/-- Frobenius equivariance forces $\dim_K D_{\sigma(\tau)} = \dim_K D_\tau$. -/
@[scoped simp]
theorem finrank_sigma (τ : I) :
    Module.finrank K (M.space (M.sigma τ)) = Module.finrank K (M.space τ) :=
  (M.phi τ).symm.finrank_eq

/-- Fiber $K$-dimension is constant along forward $\mathbb{N}$-powers of Frobenius $\sigma$. -/
theorem finrank_sigma_pow (k : ℕ) (τ : I) :
    Module.finrank K (M.space ((M.sigma ^ k) τ)) = Module.finrank K (M.space τ) := by
  induction k generalizing τ with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, M.finrank_sigma, ih]

/-- Fiber $K$-dimension is constant along full $\mathbb{Z}$-orbits of Frobenius $\sigma$. -/
theorem finrank_sigma_zpow (m : ℤ) (τ : I) :
    Module.finrank K (M.space ((M.sigma ^ m) τ)) = Module.finrank K (M.space τ) := by
  cases m with
  | ofNat k => exact M.finrank_sigma_pow k τ
  | negSucc k =>
    change Module.finrank K (M.space (((M.sigma ^ (k + 1))⁻¹) τ)) = Module.finrank K (M.space τ)
    have hpow := M.finrank_sigma_pow (k + 1) (((M.sigma ^ (k + 1))⁻¹) τ)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at hpow
    exact hpow.symm

/-- Associated graded piece $\mathrm{fil}_\tau(n) / \mathrm{fil}_\tau(n + 1)$ at $\tau \in I$. -/
abbrev gradedPiece (τ : I) (n : ℤ) : Type w :=
  (M.fil τ n) ⧸ ((M.fil τ (n + 1)).comap (M.fil τ n).subtype)

/-- Graded jump multiplicity $\mathrm{grDim}_\tau(n)$ of the filtration at $\tau \in I$. -/
noncomputable def grDim (τ : I) (n : ℤ) : ℕ := Module.finrank K (M.gradedPiece τ n)

/-- Stepwise rank identity $\dim_K \mathrm{fil}_\tau(n + 1) + \mathrm{grDim}_\tau(n) =
\dim_K \mathrm{fil}_\tau(n)$. -/
theorem finrank_fil_succ_add_grDim (τ : I) (n : ℤ) :
    Module.finrank K (M.fil τ (n + 1)) + M.grDim τ n = Module.finrank K (M.fil τ n) := by
  unfold grDim
  rw [add_comm]
  have hquot := Submodule.finrank_quotient_add_finrank ((M.fil τ (n + 1)).comap (M.fil τ n).subtype)
  have hmap := Submodule.finrank_map_subtype_eq (M.fil τ n)
    ((M.fil τ (n + 1)).comap (M.fil τ n).subtype)
  rw [Submodule.map_comap_subtype, inf_eq_right.mpr (M.fil_antitone τ (by omega))] at hmap
  rwa [← hmap] at hquot

/-- Difference formula $\mathrm{grDim}_\tau(n) = \dim_K \mathrm{fil}_\tau(n) -
\dim_K \mathrm{fil}_\tau(n + 1)$. -/
theorem grDim_eq_sub (τ : I) (n : ℤ) :
    M.grDim τ n = Module.finrank K (M.fil τ n) - Module.finrank K (M.fil τ (n + 1)) :=
  eq_tsub_of_add_eq (by rw [add_comm, M.finrank_fil_succ_add_grDim τ n])

/-- Graded jump multiplicity vanishes strictly below any exhausting step $a$. -/
theorem grDim_eq_zero_of_lt_top {τ : I} {a n : ℤ} (ha : M.fil τ a = ⊤) (hn : n < a) :
    M.grDim τ n = 0 := by
  have h1 : M.fil τ n = ⊤ := top_unique (ha ▸ M.fil_antitone τ (le_of_lt hn))
  have h2 : M.fil τ (n + 1) = ⊤ := top_unique (ha ▸ M.fil_antitone τ (by omega))
  rw [M.grDim_eq_sub τ n, h1, h2, tsub_self]

/-- Graded jump multiplicity vanishes at and above any separating step $b$. -/
theorem grDim_eq_zero_of_ge_bot {τ : I} {b n : ℤ} (hb : M.fil τ b = ⊥) (hn : b ≤ n) :
    M.grDim τ n = 0 := by
  have h1 : M.fil τ n = ⊥ := bot_unique (hb ▸ M.fil_antitone τ hn)
  have h2 : M.fil τ (n + 1) = ⊥ := bot_unique (hb ▸ M.fil_antitone τ (by omega))
  rw [M.grDim_eq_sub τ n, h1, h2, tsub_self]

/-- Telescoping dimension identity over any finite interval $[a, b) \subseteq \mathbb{Z}$
($a \le b$). -/
theorem sum_Ico_grDim_add_finrank (τ : I) {a b : ℤ} (hab : a ≤ b) :
    (∑ n ∈ Finset.Ico a b, M.grDim τ n) + Module.finrank K (M.fil τ b) =
      Module.finrank K (M.fil τ a) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + (k : ℤ) := ⟨(b - a).toNat, by omega⟩
  induction k with
  | zero =>
    rw [show a + ((0 : ℕ) : ℤ) = a by omega, Finset.Ico_self, Finset.sum_empty, zero_add]
  | succ k ih =>
    have hins : Finset.Ico a (a + ((k + 1 : ℕ) : ℤ)) =
        insert (a + (k : ℤ)) (Finset.Ico a (a + (k : ℤ))) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnm : a + (k : ℤ) ∉ Finset.Ico a (a + (k : ℤ)) := by
      rw [Finset.mem_Ico]
      omega
    rw [hins, Finset.sum_insert hnm, show a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1 by omega,
      add_comm (M.grDim τ (a + (k : ℤ))) (∑ x ∈ Finset.Ico a (a + (k : ℤ)), M.grDim τ x),
      add_assoc, add_comm (M.grDim τ (a + (k : ℤ))),
      M.finrank_fil_succ_add_grDim τ (a + (k : ℤ)), ih (by omega)]

/-- **Telescoping Dimension Identity**: whenever $\mathrm{fil}_\tau(a) = \top$ and
$\mathrm{fil}_\tau(b) = \bot$, $\sum_{n \in \mathrm{Ico}\,a\,b} \mathrm{grDim}_\tau(n) =
\dim_K D_\tau$. -/
theorem sum_Ico_grDim_eq_finrank (τ : I) {a b : ℤ} (ha : M.fil τ a = ⊤) (hb : M.fil τ b = ⊥) :
    ∑ n ∈ Finset.Ico a b, M.grDim τ n = Module.finrank K (M.space τ) := by
  rcases le_or_gt a b with hab | hba
  · have htele := M.sum_Ico_grDim_add_finrank τ hab
    rwa [ha, hb, finrank_bot, add_zero, finrank_top] at htele
  · rw [Finset.Ico_eq_empty (not_lt.mpr (le_of_lt hba)), Finset.sum_empty]
    have hbot : (⊤ : Submodule K (M.space τ)) = ⊥ :=
      le_bot_iff.mp (ha ▸ hb ▸ M.fil_antitone τ (le_of_lt hba))
    rw [← finrank_top (R := K) (M := M.space τ), hbot, finrank_bot]

/-- Finite support `Finset ℤ` of Hodge–Tate jump weights at $\tau$ ($\mathrm{grDim}_\tau > 0$). -/
noncomputable def hodgeTateJumpSet (τ : I) : Finset ℤ :=
  (Finset.Ico (Classical.choose (M.exists_fil_top τ))
    (Classical.choose (M.exists_fil_bot τ))).filter (fun n ↦ 0 < M.grDim τ n)

/-- Membership in `hodgeTateJumpSet τ` holds if and only if $\mathrm{grDim}_\tau(n) > 0$. -/
@[scoped simp]
theorem mem_hodgeTateJumpSet (τ : I) (n : ℤ) : n ∈ M.hodgeTateJumpSet τ ↔ 0 < M.grDim τ n := by
  rw [hodgeTateJumpSet, Finset.mem_filter, Finset.mem_Ico]
  refine ⟨fun h ↦ h.2, fun hpos ↦ ⟨⟨by_contra fun hlt ↦ ?_, by_contra fun hge ↦ ?_⟩, hpos⟩⟩
  · have hz := M.grDim_eq_zero_of_lt_top
      (Classical.choose_spec (M.exists_fil_top τ)) (not_le.mp hlt)
    omega
  · have hz := M.grDim_eq_zero_of_ge_bot
      (Classical.choose_spec (M.exists_fil_bot τ)) (not_lt.mp hge)
    omega

/-- Any stabilization pair $\mathrm{fil}_\tau(a) = \top$, $\mathrm{fil}_\tau(b) = \bot$ encloses
`hodgeTateJumpSet τ` inside $\mathrm{Ico}\,a\,b$. -/
theorem hodgeTateJumpSet_subset_Ico (τ : I) {a b : ℤ} (ha : M.fil τ a = ⊤) (hb : M.fil τ b = ⊥) :
    M.hodgeTateJumpSet τ ⊆ Finset.Ico a b := fun n hn ↦ by
  have hpos := (M.mem_hodgeTateJumpSet τ n).mp hn
  rw [Finset.mem_Ico]
  refine ⟨by_contra fun hlt ↦ ?_, by_contra fun hge ↦ ?_⟩
  · have hz := M.grDim_eq_zero_of_lt_top ha (not_le.mp hlt)
    omega
  · have hz := M.grDim_eq_zero_of_ge_bot hb (not_lt.mp hge)
    omega

/-- Summing $\mathrm{grDim}_\tau(n)$ over `hodgeTateJumpSet τ` recovers $\dim_K D_\tau$. -/
theorem sum_hodgeTateJumpSet_grDim (τ : I) :
    ∑ n ∈ M.hodgeTateJumpSet τ, M.grDim τ n = Module.finrank K (M.space τ) := by
  obtain ⟨a, ha⟩ := M.exists_fil_top τ
  obtain ⟨b, hb⟩ := M.exists_fil_bot τ
  rw [← M.sum_Ico_grDim_eq_finrank τ ha hb]
  refine Finset.sum_subset (M.hodgeTateJumpSet_subset_Ico τ ha hb) fun n _ hn ↦ ?_
  rwa [mem_hodgeTateJumpSet, not_lt, Nat.le_zero] at hn

/-- Hodge–Tate regularity at $\tau \in I$: every graded piece has dimension at most $1$. -/
def IsRegularAt (τ : I) : Prop := ∀ n : ℤ, M.grDim τ n ≤ 1

/-- Global Hodge–Tate regularity across all embeddings $\tau \in I$. -/
def IsHodgeTateRegular : Prop := ∀ τ : I, M.IsRegularAt τ

/-- The number of distinct Hodge–Tate jump weights at $\tau$ never exceeds $\dim_K D_\tau$. -/
theorem card_hodgeTateJumpSet_le_finrank (τ : I) :
    (M.hodgeTateJumpSet τ).card ≤ Module.finrank K (M.space τ) := by
  rw [← M.sum_hodgeTateJumpSet_grDim τ, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun n hn ↦ (M.mem_hodgeTateJumpSet τ n).mp hn

/-- The **Hodge polygon endpoint** $t_H(\tau) = \sum_{n \in \mathrm{HT}_\tau} n \cdot
\mathrm{grDim}_\tau(n) \in \mathbb{Z}$. -/
noncomputable def hodgeEndpoint (τ : I) : ℤ :=
  ∑ n ∈ M.hodgeTateJumpSet τ, n * (M.grDim τ n : ℤ)

/-- Evaluation of $t_H(\tau)$ over any stabilization interval $\mathrm{Ico}\,a\,b$. -/
theorem hodgeEndpoint_eq_sum_Ico (τ : I) {a b : ℤ} (ha : M.fil τ a = ⊤) (hb : M.fil τ b = ⊥) :
    M.hodgeEndpoint τ = ∑ n ∈ Finset.Ico a b, n * (M.grDim τ n : ℤ) := by
  unfold hodgeEndpoint
  refine Finset.sum_subset (M.hodgeTateJumpSet_subset_Ico τ ha hb) fun n _ hn ↦ ?_
  rw [mem_hodgeTateJumpSet, not_lt, Nat.le_zero] at hn
  rw [hn, Nat.cast_zero, mul_zero]

/-- `[a, b)` is a valid filtration stabilization window at $\tau$. -/
def HasFiltrationWindow (τ : I) (a b : ℤ) : Prop := a ≤ b ∧ M.fil τ a = ⊤ ∧ M.fil τ b = ⊥

/-- Fontaine–Laffaille length condition for parameter $p \in \mathbb{N}$: every $\tau \in I$ admits
a stabilization window $[a, b)$ of width $b - a \le p - 1$. -/
def IsFontaineLaffailleOfLength (p : ℕ) : Prop :=
  ∀ τ : I, ∃ a b : ℤ, M.HasFiltrationWindow τ a b ∧ b - a ≤ (p : ℤ) - 1

/-- **Tate-shifted** filtered $\varphi$-module $M[m]$ with $\mathrm{fil}_{M[m], \tau}(n) =
\mathrm{fil}_{M, \tau}(n + m)$. -/
def tateShift (m : ℤ) : EmbeddingFilteredPhiModule.{u, v, w} K I where
  space := M.space
  sigma := M.sigma
  phi := M.phi
  fil τ n := M.fil τ (n + m)
  fil_antitone τ _ _ hxy := M.fil_antitone τ (by omega)
  exists_fil_top τ := let ⟨a, ha⟩ := M.exists_fil_top τ
    ⟨a - m, by simpa [sub_add_cancel] using ha⟩
  exists_fil_bot τ := let ⟨b, hb⟩ := M.exists_fil_bot τ
    ⟨b - m, by simpa [sub_add_cancel] using hb⟩

/-- Graded jump multiplicity of `M.tateShift m` equals $\mathrm{grDim}_\tau(n + m)$. -/
@[scoped simp]
theorem grDim_tateShift (m : ℤ) (τ : I) (n : ℤ) :
    (M.tateShift m).grDim τ n = M.grDim τ (n + m) := by
  rw [(M.tateShift m).grDim_eq_sub τ n, M.grDim_eq_sub τ (n + m)]
  change Module.finrank K (M.fil τ (n + m)) - Module.finrank K (M.fil τ (n + 1 + m)) =
    Module.finrank K (M.fil τ (n + m)) - Module.finrank K (M.fil τ (n + m + 1))
  rw [show n + 1 + m = n + m + 1 by omega]

/-- Membership in the jump set of `M.tateShift m`. -/
@[scoped simp]
theorem mem_hodgeTateJumpSet_tateShift (m : ℤ) (τ : I) (n : ℤ) :
    n ∈ (M.tateShift m).hodgeTateJumpSet τ ↔ n + m ∈ M.hodgeTateJumpSet τ := by
  rw [mem_hodgeTateJumpSet, grDim_tateShift, mem_hodgeTateJumpSet]

/-- Tate shift by $m$ translates every Hodge–Tate jump weight by $-m$. -/
theorem hodgeTateJumpSet_tateShift (m : ℤ) (τ : I) :
    (M.tateShift m).hodgeTateJumpSet τ = (M.hodgeTateJumpSet τ).image (fun w ↦ w - m) := by
  ext n
  rw [mem_hodgeTateJumpSet_tateShift, Finset.mem_image]
  exact ⟨fun h ↦ ⟨n + m, h, by omega⟩, fun ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ by simpa using hw⟩

/-- Tate shifting preserves and reflects Hodge–Tate regularity at $\tau$. -/
@[scoped simp]
theorem isRegularAt_tateShift_iff (m : ℤ) (τ : I) :
    (M.tateShift m).IsRegularAt τ ↔ M.IsRegularAt τ :=
  ⟨fun h n ↦ by simpa [grDim_tateShift] using h (n - m), fun h n ↦ by simpa using h (n + m)⟩

/-- Hodge endpoint under Tate shift: $t_H(M[m], \tau) = t_H(M, \tau) - m \cdot \dim_K D_\tau$. -/
theorem hodgeEndpoint_tateShift (m : ℤ) (τ : I) :
    (M.tateShift m).hodgeEndpoint τ =
      M.hodgeEndpoint τ - m * (Module.finrank K (M.space τ) : ℤ) := by
  unfold hodgeEndpoint
  rw [hodgeTateJumpSet_tateShift]
  have hinj : Function.Injective (fun w : ℤ ↦ w - m) := fun x y hxy ↦ by
    dsimp only at hxy
    omega
  rw [Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy)]
  have hterm : ∀ w ∈ M.hodgeTateJumpSet τ,
      (w - m) * ((M.tateShift m).grDim τ (w - m) : ℤ) =
        w * (M.grDim τ w : ℤ) - m * (M.grDim τ w : ℤ) := fun w _ ↦ by
    rw [grDim_tateShift, sub_add_cancel]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Nat.cast_sum, M.sum_hodgeTateJumpSet_grDim τ]

/-- **Contragredient dual** filtered $\varphi$-module $M^\vee$ on `Module.Dual K (M.space τ)` with
orthogonal-annihilator filtration $\mathrm{fil}^\vee_\tau(n) = (\mathrm{fil}_\tau(1 - n))^\perp$. -/
noncomputable def dual : EmbeddingFilteredPhiModule.{u, v, max u w} K I where
  space τ := Module.Dual K (M.space τ)
  sigma := M.sigma
  phi τ := (M.phi τ).symm.dualMap
  fil τ n := (M.fil τ (1 - n)).dualAnnihilator
  fil_antitone τ _ _ hxy f hf := by
    rw [Submodule.mem_dualAnnihilator] at hf ⊢
    exact fun v hv ↦ hf v (M.fil_antitone τ (by omega) hv)
  exists_fil_top τ := let ⟨b, hb⟩ := M.exists_fil_bot τ
    ⟨1 - b, by simp [hb]⟩
  exists_fil_bot τ := let ⟨a, ha⟩ := M.exists_fil_top τ
    ⟨1 - a, by simp [ha]⟩

/-- Dual fiber dimension agrees with primal fiber dimension at every embedding $\tau$. -/
@[scoped simp]
theorem finrank_dual_space (τ : I) :
    Module.finrank K (M.dual.space τ) = Module.finrank K (M.space τ) :=
  Subspace.dual_finrank_eq

/-- Graded jump multiplicity of the contragredient dual reflects weights:
$\mathrm{grDim}_{M^\vee, \tau}(n) = \mathrm{grDim}_{M, \tau}(-n)$. -/
@[scoped simp]
theorem grDim_dual (τ : I) (n : ℤ) : M.dual.grDim τ n = M.grDim τ (-n) := by
  rw [M.dual.grDim_eq_sub τ n, M.grDim_eq_sub τ (-n)]
  change Module.finrank K (M.fil τ (1 - n)).dualAnnihilator -
      Module.finrank K (M.fil τ (1 - (n + 1))).dualAnnihilator =
    Module.finrank K (M.fil τ (-n)) - Module.finrank K (M.fil τ (-n + 1))
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (M.fil τ (1 - n))
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (M.fil τ (-n))
  rw [show 1 - (n + 1) = -n by omega, show -n + 1 = 1 - n by omega]
  have hle := Submodule.finrank_mono (M.fil_antitone τ (show -n ≤ 1 - n by omega))
  omega

/-- Membership in `M.dual.hodgeTateJumpSet τ` negates weights. -/
@[scoped simp]
theorem mem_hodgeTateJumpSet_dual (τ : I) (n : ℤ) :
    n ∈ M.dual.hodgeTateJumpSet τ ↔ -n ∈ M.hodgeTateJumpSet τ := by
  rw [mem_hodgeTateJumpSet, grDim_dual, mem_hodgeTateJumpSet]

/-- Jump set of `M.dual` is the negation image of `M.hodgeTateJumpSet τ`. -/
theorem hodgeTateJumpSet_dual (τ : I) :
    M.dual.hodgeTateJumpSet τ = (M.hodgeTateJumpSet τ).image (fun w ↦ -w) := by
  ext n
  rw [mem_hodgeTateJumpSet_dual, Finset.mem_image]
  exact ⟨fun h ↦ ⟨-n, h, by omega⟩, fun ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ by simpa using hw⟩

/-- Contragredient duality preserves and reflects Hodge–Tate regularity at $\tau$. -/
@[scoped simp]
theorem isRegularAt_dual_iff (τ : I) : M.dual.IsRegularAt τ ↔ M.IsRegularAt τ :=
  ⟨fun h n ↦ by simpa [grDim_dual] using h (-n), fun h n ↦ by simpa using h (-n)⟩

/-- Contragredient duality negates the Hodge endpoint: $t_H(M^\vee, \tau) = -t_H(M, \tau)$. -/
theorem hodgeEndpoint_dual (τ : I) : M.dual.hodgeEndpoint τ = -M.hodgeEndpoint τ := by
  unfold hodgeEndpoint
  rw [hodgeTateJumpSet_dual, Finset.sum_image (fun x _ y _ hxy ↦ neg_injective hxy)]
  have hterm : ∀ w ∈ M.hodgeTateJumpSet τ,
      (-w) * (M.dual.grDim τ (-w) : ℤ) = -(w * (M.grDim τ w : ℤ)) := fun w _ ↦ by
    rw [grDim_dual, neg_neg]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]

/-- **$(1 - n)$-shifted contragredient** $(M^\vee)[1 - n]$, modeling $\rho^\vee \otimes
\varepsilon_\ell^{1 - n}$. -/
noncomputable def dualShift (n : ℕ) : EmbeddingFilteredPhiModule.{u, v, max u w} K I :=
  M.dual.tateShift (1 - (n : ℤ))

/-- Graded jump multiplicity of `M.dualShift n` reflects weights via $k \mapsto (n - 1) - k$. -/
@[scoped simp]
theorem grDim_dualShift (n : ℕ) (τ : I) (k : ℤ) :
    (M.dualShift n).grDim τ k = M.grDim τ ((n : ℤ) - 1 - k) := by
  rw [dualShift, grDim_tateShift, grDim_dual, show -(k + (1 - (n : ℤ))) = (n : ℤ) - 1 - k by omega]

/-- Jump-set membership for `M.dualShift n`: $k \in \mathrm{HT}_{(M^\vee)[1-n], \tau}$ iff
$(n - 1) - k \in \mathrm{HT}_{M, \tau}$. -/
@[scoped simp]
theorem mem_hodgeTateJumpSet_dualShift (n : ℕ) (τ : I) (k : ℤ) :
    k ∈ (M.dualShift n).hodgeTateJumpSet τ ↔ (n : ℤ) - 1 - k ∈ M.hodgeTateJumpSet τ := by
  rw [mem_hodgeTateJumpSet, grDim_dualShift, mem_hodgeTateJumpSet]

/-- Dualizing and shifting by $1 - n$ reflects `hodgeTateJumpSet τ` via $h \mapsto (n - 1) - h$. -/
theorem hodgeTateJumpSet_dualShift (n : ℕ) (τ : I) :
    (M.dualShift n).hodgeTateJumpSet τ =
      (M.hodgeTateJumpSet τ).image (fun h ↦ (n : ℤ) - 1 - h) := by
  ext k
  rw [mem_hodgeTateJumpSet_dualShift, Finset.mem_image]
  refine ⟨fun hk ↦ ⟨(n : ℤ) - 1 - k, hk, by omega⟩, fun ⟨h, hh, hh_eq⟩ ↦ ?_⟩
  rwa [← hh_eq, show (n : ℤ) - 1 - ((n : ℤ) - 1 - h) = h by omega]

/-- `M.dualShift n` is Hodge–Tate regular at $\tau$ if and only if $M$ is. -/
@[scoped simp]
theorem isRegularAt_dualShift_iff (n : ℕ) (τ : I) :
    (M.dualShift n).IsRegularAt τ ↔ M.IsRegularAt τ := by
  rw [dualShift, isRegularAt_tateShift_iff, isRegularAt_dual_iff]

/-- Hodge endpoint of `M.dualShift n`: $t_H((M^\vee)[1 - n], \tau) = (n - 1) \dim_K D_\tau -
t_H(M, \tau)$. -/
theorem hodgeEndpoint_dualShift (n : ℕ) (τ : I) :
    (M.dualShift n).hodgeEndpoint τ =
      ((n : ℤ) - 1) * (Module.finrank K (M.space τ) : ℤ) - M.hodgeEndpoint τ := by
  rw [dualShift, hodgeEndpoint_tateShift, hodgeEndpoint_dual, finrank_dual_space]
  ring

end ExplicitFiber

section ImplicitFiber
variable {K : Type u} [Field K] {I : Type v} {M : EmbeddingFilteredPhiModule.{u, v, w} K I}
/-- At a regular embedding $\tau$, every weight in `hodgeTateJumpSet τ` has multiplicity $1$. -/
theorem grDim_eq_one_of_mem_of_isRegularAt {τ : I} (hreg : M.IsRegularAt τ) {n : ℤ}
    (hn : n ∈ M.hodgeTateJumpSet τ) : M.grDim τ n = 1 := by
  have hpos := (M.mem_hodgeTateJumpSet τ n).mp hn
  have hle := hreg n
  omega

/-- **Regularity–Cardinality Equivalence**: `#(hodgeTateJumpSet τ) = finrank K (D_τ)` iff
`M.IsRegularAt τ`. -/
theorem card_hodgeTateJumpSet_eq_finrank_iff (M : EmbeddingFilteredPhiModule.{u, v, w} K I)
    (τ : I) : (M.hodgeTateJumpSet τ).card = Module.finrank K (M.space τ) ↔ M.IsRegularAt τ := by
  rw [← M.sum_hodgeTateJumpSet_grDim τ, Finset.card_eq_sum_ones]
  have hge : ∀ n ∈ M.hodgeTateJumpSet τ, 1 ≤ M.grDim τ n := fun n hn ↦
    (M.mem_hodgeTateJumpSet τ n).mp hn
  rw [Finset.sum_eq_sum_iff_of_le hge]
  refine ⟨fun heq n ↦ ?_, fun hreg n hn ↦ (M.grDim_eq_one_of_mem_of_isRegularAt hreg hn).symm⟩
  rcases Nat.eq_zero_or_pos (M.grDim τ n) with hz | hpos
  · omega
  · have h1 := heq n ((M.mem_hodgeTateJumpSet τ n).mpr hpos)
    omega

/-- When $M$ is regular at $\tau$, $t_H(\tau)$ is the unweighted sum of `hodgeTateJumpSet τ`. -/
theorem hodgeEndpoint_of_isRegularAt {τ : I} (hreg : M.IsRegularAt τ) :
    M.hodgeEndpoint τ = ∑ n ∈ M.hodgeTateJumpSet τ, n := by
  unfold hodgeEndpoint
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [M.grDim_eq_one_of_mem_of_isRegularAt hreg hn, Nat.cast_one, mul_one]

/-- Any two jumps $w_1, w_2 \in \mathrm{HT}_\tau$ force $w_2 - w_1 + 1 \le b - a$ on every
stabilization window $[a, b)$. -/
theorem window_length_lower_bound {τ : I} {w₁ w₂ a b : ℤ} (hw₁ : w₁ ∈ M.hodgeTateJumpSet τ)
    (hw₂ : w₂ ∈ M.hodgeTateJumpSet τ) (hwin : M.HasFiltrationWindow τ a b) :
    w₂ - w₁ + 1 ≤ b - a := by
  have h₁ := Finset.mem_Ico.mp (M.hodgeTateJumpSet_subset_Ico τ hwin.2.1 hwin.2.2 hw₁)
  have h₂ := Finset.mem_Ico.mp (M.hodgeTateJumpSet_subset_Ico τ hwin.2.1 hwin.2.2 hw₂)
  omega

/-- A stabilization window $[a, b)$ shifts to $[a - m, b - m)$ under `M.tateShift m`. -/
theorem hasFiltrationWindow_tateShift {τ : I} {a b : ℤ} (hwin : M.HasFiltrationWindow τ a b)
    (m : ℤ) : (M.tateShift m).HasFiltrationWindow τ (a - m) (b - m) := by
  have hab : a ≤ b := hwin.1
  refine ⟨by omega, ?_, ?_⟩
  · change M.fil τ (a - m + m) = ⊤
    simpa [sub_add_cancel] using hwin.2.1
  · change M.fil τ (b - m + m) = ⊥
    simpa [sub_add_cancel] using hwin.2.2

/-- Global Hodge–Tate regularity is preserved under arbitrary Tate shifts $M[m]$. -/
theorem IsHodgeTateRegular.tateShift (hreg : M.IsHodgeTateRegular) (m : ℤ) :
    (M.tateShift m).IsHodgeTateRegular := fun τ ↦ (M.isRegularAt_tateShift_iff m τ).mpr (hreg τ)

/-- **Fontaine–Laffaille Tate-Shift Invariance**: `IsFontaineLaffailleOfLength p` is preserved
under arbitrary Tate shifts $M[m]$. -/
theorem IsFontaineLaffailleOfLength.tateShift {p : ℕ} (hfl : M.IsFontaineLaffailleOfLength p)
    (m : ℤ) : (M.tateShift m).IsFontaineLaffailleOfLength p := fun τ ↦
  let ⟨a, b, hwin, hlen⟩ := hfl τ
  ⟨a - m, b - m, M.hasFiltrationWindow_tateShift hwin m, by omega⟩

/-- A stabilization window $[a, b)$ dualizes to $[1 - b, 1 - a)$ of identical width $b - a$. -/
theorem hasFiltrationWindow_dual {τ : I} {a b : ℤ} (hwin : M.HasFiltrationWindow τ a b) :
    M.dual.HasFiltrationWindow τ (1 - b) (1 - a) := by
  have hab : a ≤ b := hwin.1
  refine ⟨by omega, ?_, ?_⟩
  · change (M.fil τ (1 - (1 - b))).dualAnnihilator = ⊤
    rw [show 1 - (1 - b) = b by omega, hwin.2.2, Submodule.dualAnnihilator_bot]
  · change (M.fil τ (1 - (1 - a))).dualAnnihilator = ⊥
    rw [show 1 - (1 - a) = a by omega, hwin.2.1, Submodule.dualAnnihilator_top]

/-- Global Hodge–Tate regularity is preserved under orthogonal-annihilator duality $M^\vee$. -/
theorem IsHodgeTateRegular.dual (hreg : M.IsHodgeTateRegular) :
    M.dual.IsHodgeTateRegular := fun τ ↦ (M.isRegularAt_dual_iff τ).mpr (hreg τ)

/-- **Fontaine–Laffaille Contragredient Dual Invariance**: `IsFontaineLaffailleOfLength p` is
preserved under orthogonal-annihilator duality $M^\vee$. -/
theorem IsFontaineLaffailleOfLength.dual {p : ℕ} (hfl : M.IsFontaineLaffailleOfLength p) :
    M.dual.IsFontaineLaffailleOfLength p := fun τ ↦
  let ⟨a, b, hwin, hlen⟩ := hfl τ
  ⟨1 - b, 1 - a, M.hasFiltrationWindow_dual hwin, by omega⟩

end ImplicitFiber

end EmbeddingFilteredPhiModule

open scoped EmbeddingFilteredPhiModule

/-! ### 2. Harish-Chandra $\rho$-Shifted Infinitesimal Character & Harris–Taylor Weight Recipe -/

/-- **Harris–Taylor $\rho$-shifted Hodge–Tate weight recipe** $h_i = v_i + (n - 1 - i)$. -/
def htRecipe (n : ℕ) (v : Fin n → ℤ) (i : Fin n) : ℤ := v i + (n : ℤ) - 1 - (i : ℤ)

/-- Agreement of `htRecipe` with natural-number shift `((n - 1 - i : ℕ) : ℤ)`. -/
theorem htRecipe_eq_add_nat_sub (n : ℕ) (v : Fin n → ℤ) (i : Fin n) :
    htRecipe n v i = v i + ((n - 1 - (i : ℕ) : ℕ) : ℤ) := by
  have hi : (i : ℕ) < n := i.isLt
  unfold htRecipe
  omega

/-- Inverse weight recipe recovering $v_i = h_i - (n - 1 - i)$ on `Fin n → ℤ`. -/
def invHtRecipe (n : ℕ) (h : Fin n → ℤ) (i : Fin n) : ℤ := h i - (n : ℤ) + 1 + (i : ℤ)

/-- Left inverse identity `invHtRecipe n (htRecipe n v) = v`. -/
@[scoped simp]
theorem invHtRecipe_htRecipe (n : ℕ) (v : Fin n → ℤ) : invHtRecipe n (htRecipe n v) = v := by
  ext i
  unfold invHtRecipe htRecipe
  ring

/-- Right inverse identity `htRecipe n (invHtRecipe n h) = h`. -/
@[scoped simp]
theorem htRecipe_invHtRecipe (n : ℕ) (h : Fin n → ℤ) : htRecipe n (invHtRecipe n h) = h := by
  ext i
  unfold htRecipe invHtRecipe
  ring

/-- Pairwise difference of Hodge–Tate recipe weights: $h_i - h_j = (v_i - v_j) + (j - i)$. -/
theorem htRecipe_sub_htRecipe (n : ℕ) (v : Fin n → ℤ) (i j : Fin n) :
    htRecipe n v i - htRecipe n v j = (v i - v j) + ((j : ℤ) - (i : ℤ)) := by
  unfold htRecipe
  ring

/-- Consecutive Hodge–Tate gap identity $h_k - h_{k + 1} = (v_k - v_{k + 1}) + 1$ ($k + 1 < n$). -/
theorem htRecipe_consec_gap {n : ℕ} (v : Fin n → ℤ) {k : ℕ} (hk : k + 1 < n) :
    htRecipe n v ⟨k, Nat.lt_of_succ_lt hk⟩ - htRecipe n v ⟨k + 1, hk⟩ =
      (v ⟨k, Nat.lt_of_succ_lt hk⟩ - v ⟨k + 1, hk⟩) + 1 := by
  rw [htRecipe_sub_htRecipe]
  push_cast
  ring

/-- Every dominant (`Antitone`) vector $v$ has consecutive Hodge–Tate gaps at least $1$. -/
theorem one_le_htRecipe_consec_gap {n : ℕ} {v : Fin n → ℤ} (hv : Antitone v) {k : ℕ}
    (hk : k + 1 < n) :
    1 ≤ htRecipe n v ⟨k, Nat.lt_of_succ_lt hk⟩ - htRecipe n v ⟨k + 1, hk⟩ := by
  rw [htRecipe_consec_gap v hk]
  have hle : v ⟨k + 1, hk⟩ ≤ v ⟨k, Nat.lt_of_succ_lt hk⟩ := hv (Fin.mk_le_mk.mpr (Nat.le_succ k))
  omega

/-- **Fundamental Dominance–Regularity Equivalence**: `StrictAnti (htRecipe n v) ↔ Antitone v`. -/
theorem strictAnti_htRecipe_iff_antitone (n : ℕ) (v : Fin n → ℤ) :
    StrictAnti (htRecipe n v) ↔ Antitone v := by
  refine ⟨fun hstrict i j hij ↦ ?_, fun hanti i j hij ↦ ?_⟩
  · have hstep : ∀ d : ℕ, ∀ a : ℕ, (ha : a + d < n) → v ⟨a + d, ha⟩ ≤ v ⟨a, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro _ _
        simp
      | succ d ih =>
        intro a ha
        have hgap := hstrict (show (⟨a + d, by omega⟩ : Fin n) < ⟨a + d + 1, ha⟩ from
          Fin.mk_lt_mk.mpr (Nat.lt_succ_self (a + d)))
        simp only [htRecipe] at hgap
        have hconsec : v ⟨a + d + 1, ha⟩ ≤ v ⟨a + d, by omega⟩ := by omega
        exact hconsec.trans (ih a (by omega))
    have hij_nat : (i : ℕ) ≤ (j : ℕ) := hij
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (j : ℕ) = (i : ℕ) + d := ⟨(j : ℕ) - (i : ℕ), by omega⟩
    have hj_eq : j = ⟨(i : ℕ) + d, hd ▸ j.isLt⟩ := Fin.ext hd
    rw [hj_eq]
    exact hstep d (i : ℕ) (hd ▸ j.isLt)
  · have hle : v j ≤ v i := hanti (le_of_lt hij)
    have hlt_nat : (i : ℕ) < (j : ℕ) := hij
    unfold htRecipe
    omega

/-- Dual dominance–regularity equivalence for `invHtRecipe`. -/
theorem antitone_invHtRecipe_iff_strictAnti (n : ℕ) (h : Fin n → ℤ) :
    Antitone (invHtRecipe n h) ↔ StrictAnti h := by
  rw [← strictAnti_htRecipe_iff_antitone n (invHtRecipe n h), htRecipe_invHtRecipe]

/-- Bijection between weakly decreasing highest-weight vectors and strictly decreasing Hodge–Tate
vectors in rank $n$. -/
def dominantToRegularEquiv (n : ℕ) :
    { v : Fin n → ℤ // Antitone v } ≃ { h : Fin n → ℤ // StrictAnti h } where
  toFun v := ⟨htRecipe n v.1, (strictAnti_htRecipe_iff_antitone n v.1).mpr v.2⟩
  invFun h := ⟨invHtRecipe n h.1, (antitone_invHtRecipe_iff_strictAnti n h.1).mpr h.2⟩
  left_inv v := Subtype.ext (invHtRecipe_htRecipe n v.1)
  right_inv h := Subtype.ext (htRecipe_invHtRecipe n h.1)

/-- Strictly decreasing enumeration of an $n$-element integer set $S \subseteq \mathbb{Z}$. -/
def sortedDescOfCardEq {n : ℕ} (S : Finset ℤ) (hS : S.card = n) (i : Fin n) : ℤ :=
  S.orderEmbOfFin hS (Fin.rev i)

/-- `sortedDescOfCardEq S hS` is strictly decreasing (`StrictAnti`). -/
theorem strictAnti_sortedDescOfCardEq {n : ℕ} (S : Finset ℤ) (hS : S.card = n) :
    StrictAnti (sortedDescOfCardEq S hS) :=
  fun _ _ hij ↦ (S.orderEmbOfFin hS).strictMono (Fin.rev_lt_rev.mpr hij)

/-- The image of `sortedDescOfCardEq S hS` over `Fin n` recovers $S$. -/
theorem image_sortedDescOfCardEq {n : ℕ} (S : Finset ℤ) (hS : S.card = n) :
    Finset.image (sortedDescOfCardEq S hS) Finset.univ = S := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, sortedDescOfCardEq]
  have hmem_iff : (∃ j : Fin n, S.orderEmbOfFin hS j = x) ↔ x ∈ S := by
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S hS, Set.mem_range]
  rw [← hmem_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.rev i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨Fin.rev j, by simpa using hj⟩⟩

/-- Any two strictly decreasing vectors $f, g : \mathrm{Fin}\,n \to \mathbb{Z}$ with equal `Finset`
image coincide. -/
theorem eq_of_strictAnti_of_image_eq {n : ℕ} {f g : Fin n → ℤ} (hf : StrictAnti f)
    (hg : StrictAnti g)
    (him : Finset.image f Finset.univ = Finset.image g Finset.univ) : f = g := by
  let S := Finset.image f Finset.univ
  have hcard : S.card = n := by rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  have hf_mono : StrictMono (fun j : Fin n ↦ f (Fin.rev j)) :=
    fun _ _ hab ↦ hf (Fin.rev_lt_rev.mpr hab)
  have hg_mono : StrictMono (fun j : Fin n ↦ g (Fin.rev j)) :=
    fun _ _ hab ↦ hg (Fin.rev_lt_rev.mpr hab)
  have hf_mem : ∀ j : Fin n, f (Fin.rev j) ∈ S :=
    fun j ↦ Finset.mem_image_of_mem f (Finset.mem_univ (Fin.rev j))
  have hg_mem : ∀ j : Fin n, g (Fin.rev j) ∈ S := fun j ↦ by
    change g (Fin.rev j) ∈ Finset.image f Finset.univ
    rw [him]
    exact Finset.mem_image_of_mem g (Finset.mem_univ (Fin.rev j))
  have hrev_eq := (Finset.orderEmbOfFin_unique hcard hf_mem hf_mono).trans
    (Finset.orderEmbOfFin_unique hcard hg_mem hg_mono).symm
  ext i
  simpa only [Fin.rev_rev] using congrFun hrev_eq (Fin.rev i)

/-- Sorting the image of a strictly decreasing vector $h : \mathrm{Fin}\,n \to \mathbb{Z}$ recovers
$h$. -/
theorem sortedDescOfCardEq_image {n : ℕ} {h : Fin n → ℤ} (hh : StrictAnti h)
    (hcard : (Finset.image h Finset.univ).card = n) :
    sortedDescOfCardEq (Finset.image h Finset.univ) hcard = h :=
  eq_of_strictAnti_of_image_eq
    (strictAnti_sortedDescOfCardEq (Finset.image h Finset.univ) hcard) hh
    (image_sortedDescOfCardEq (Finset.image h Finset.univ) hcard)

/-- Bijection between strictly decreasing Hodge–Tate vectors and $n$-element subsets of
$\mathbb{Z}$. -/
def regularWeightsSetEquiv (n : ℕ) :
    { h : Fin n → ℤ // StrictAnti h } ≃ { S : Finset ℤ // S.card = n } where
  toFun h := ⟨Finset.image h.1 Finset.univ, by
    rw [Finset.card_image_of_injective _ h.2.injective, Finset.card_fin]⟩
  invFun S := ⟨sortedDescOfCardEq S.1 S.2, strictAnti_sortedDescOfCardEq S.1 S.2⟩
  left_inv h := Subtype.ext (sortedDescOfCardEq_image h.2 _)
  right_inv S := Subtype.ext (image_sortedDescOfCardEq S.1 S.2)

/-- Composite equivalence between dominant highest-weight vectors of rank $n$ and $n$-element
subsets of $\mathbb{Z}$. -/
def dominantToJumpSetEquiv (n : ℕ) :
    { v : Fin n → ℤ // Antitone v } ≃ { S : Finset ℤ // S.card = n } :=
  (dominantToRegularEquiv n).trans (regularWeightsSetEquiv n)

/-- Sum of the $\rho$-shift terms over `Fin n`: $\sum_i (n - 1 - i) = n(n - 1) / 2$. -/
theorem sum_rho_shift_eq (n : ℕ) :
    ∑ i : Fin n, ((n : ℤ) - 1 - (i : ℤ)) = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  have hrev :
      ∑ i : Fin n, ((n : ℤ) - 1 - ((Fin.rev i : ℕ) : ℤ)) =
        ∑ i : Fin n, ((n : ℤ) - 1 - (i : ℤ)) :=
    Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦ (n : ℤ) - 1 - (i : ℤ))
  have hpair : ∀ i : Fin n,
      ((n : ℤ) - 1 - (i : ℤ)) + ((n : ℤ) - 1 - ((Fin.rev i : ℕ) : ℤ)) = (n : ℤ) - 1 := fun i ↦ by
    have hi : (i : ℕ) < n := i.isLt
    rw [Fin.val_rev]
    omega
  have h2 : 2 * (∑ i : Fin n, ((n : ℤ) - 1 - (i : ℤ))) = (n : ℤ) * ((n : ℤ) - 1) := by
    calc
      2 * (∑ i : Fin n, ((n : ℤ) - 1 - (i : ℤ)))
        = (∑ i : Fin n, ((n : ℤ) - 1 - (i : ℤ))) +
            (∑ i : Fin n, ((n : ℤ) - 1 - ((Fin.rev i : ℕ) : ℤ))) := by rw [hrev, two_mul]
      _ = ∑ i : Fin n, (((n : ℤ) - 1 - (i : ℤ)) + ((n : ℤ) - 1 - ((Fin.rev i : ℕ) : ℤ))) :=
            Finset.sum_add_distrib.symm
      _ = ∑ _i : Fin n, ((n : ℤ) - 1) := Finset.sum_congr rfl fun i _ ↦ hpair i
      _ = (n : ℤ) * ((n : ℤ) - 1) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self n
  have hdiv : n * (n - 1) / 2 = k := by omega
  have hprod : (n : ℤ) * ((n : ℤ) - 1) = 2 * (k : ℤ) := by
    cases n with
    | zero =>
      have hk0 : k = 0 := by omega
      simp [hk0]
    | succ m =>
      have hm : (m + 1) * m = k + k := by simpa using hk
      have hm_z : ((m + 1 : ℕ) : ℤ) * (m : ℤ) = (k : ℤ) + (k : ℤ) := by exact_mod_cast hm
      push_cast at hm_z ⊢
      linarith
  rw [hdiv]
  linarith

/-- Total weight sum of `htRecipe n v` equals $\sum_i v_i + n(n - 1) / 2$. -/
theorem sum_htRecipe_eq (n : ℕ) (v : Fin n → ℤ) :
    ∑ i : Fin n, htRecipe n v i = (∑ i : Fin n, v i) + ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  have hsplit : ∀ i : Fin n, htRecipe n v i = v i + ((n : ℤ) - 1 - (i : ℤ)) := fun i ↦ by
    unfold htRecipe
    ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, sum_rho_shift_eq]

/-! ### 3. The Fontaine–Laffaille / Crystalline Realization Functor -/

section RealizationFunctor

/-- Standard-basis filtration on $\mathrm{Fin}\,n \to K$ spanned by $\{e_j \mid k \le h_j\}$. -/
noncomputable def basisWeightFiltration (K : Type u) [Field K] (n : ℕ) (h : Fin n → ℤ) (k : ℤ) :
    Submodule K (Fin n → K) :=
  Submodule.span K ((Pi.basisFun K (Fin n)) '' {j : Fin n | k ≤ h j})

/-- Coordinate characterization: $x \in \mathrm{Fil}^k$ iff $x_j = 0$ whenever $h_j < k$. -/
theorem mem_basisWeightFiltration_iff {K : Type u} [Field K] {n : ℕ} {h : Fin n → ℤ} {k : ℤ}
    {x : Fin n → K} :
    x ∈ basisWeightFiltration K n h k ↔ ∀ j : Fin n, h j < k → x j = 0 := by
  rw [basisWeightFiltration, (Pi.basisFun K (Fin n)).mem_span_image]
  simp only [Finsupp.support_subset_iff, Pi.basisFun_repr, Set.mem_ofPred_eq, not_le]

/-- `basisWeightFiltration K n h` is decreasing (`Antitone`). -/
theorem basisWeightFiltration_antitone (K : Type u) [Field K] (n : ℕ) (h : Fin n → ℤ) :
    Antitone (basisWeightFiltration K n h) := fun _ _ hab _ hx ↦
  mem_basisWeightFiltration_iff.mpr fun j hj ↦
    mem_basisWeightFiltration_iff.mp hx j (lt_of_lt_of_le hj hab)

/-- Canonical $K$-linear equivalence identifying `basisWeightFiltration K n h k` with functions on
`{j : Fin n // k ≤ h j}`. -/
noncomputable def basisWeightFiltrationEquiv (K : Type u) [Field K] (n : ℕ) (h : Fin n → ℤ)
    (k : ℤ) : ({j : Fin n // k ≤ h j} → K) ≃ₗ[K] basisWeightFiltration K n h k where
  toFun c := ⟨fun j ↦ if hj : k ≤ h j then c ⟨j, hj⟩ else 0, mem_basisWeightFiltration_iff.mpr
    fun j hj ↦ by
      split_ifs with hle
      · exact absurd hle (not_le.mpr hj)
      · rfl⟩
  map_add' c₁ c₂ := by
    ext j
    change (if hj : k ≤ h j then (c₁ + c₂) ⟨j, hj⟩ else 0) =
      (if hj : k ≤ h j then c₁ ⟨j, hj⟩ else 0) + (if hj : k ≤ h j then c₂ ⟨j, hj⟩ else 0)
    split_ifs
    · rfl
    · simp
  map_smul' r c := by
    ext j
    change (if hj : k ≤ h j then (r • c) ⟨j, hj⟩ else 0) =
      r • (if hj : k ≤ h j then c ⟨j, hj⟩ else 0)
    split_ifs
    · rfl
    · simp
  invFun x s := x.1 s.1
  left_inv c := by
    ext ⟨j, hj⟩
    change (if hj' : k ≤ h j then c ⟨j, hj'⟩ else 0) = c ⟨j, hj⟩
    split_ifs
    rfl
  right_inv x := by
    ext j
    change (if hj : k ≤ h j then x.1 j else 0) = x.1 j
    split_ifs with hj
    · rfl
    · exact ((mem_basisWeightFiltration_iff.mp x.2) j (not_le.mp hj)).symm

/-- Exact $K$-dimension of `basisWeightFiltration K n h k`. -/
theorem finrank_basisWeightFiltration (K : Type u) [Field K] (n : ℕ) (h : Fin n → ℤ) (k : ℤ) :
    Module.finrank K (basisWeightFiltration K n h k) =
      (Finset.univ.filter (fun j : Fin n ↦ k ≤ h j)).card := by
  rw [← (basisWeightFiltrationEquiv K n h k).finrank_eq,
    Module.finrank_eq_card_basis (Pi.basisFun K {j : Fin n // k ≤ h j}), Fintype.card_subtype]

/-- Concrete filtered $\varphi$-module on $\mathrm{Fin}\,n \to K$ realizing a weight family $h$. -/
noncomputable def realizeWeightFamily (K : Type u) [Field K] (n : ℕ) (I : Type v)
    (sigma : Equiv.Perm I) (h : I → Fin n → ℤ) : EmbeddingFilteredPhiModule.{u, v, u} K I where
  space _ := Fin n → K
  sigma := sigma
  phi _ := LinearEquiv.refl K (Fin n → K)
  fil τ := basisWeightFiltration K n (h τ)
  fil_antitone τ := basisWeightFiltration_antitone K n (h τ)
  exists_fil_top τ := by
    cases n with
    | zero =>
      exact ⟨0, eq_top_iff.mpr fun _ _ ↦ mem_basisWeightFiltration_iff.mpr fun j ↦ Fin.elim0 j⟩
    | succ m =>
      have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty := Finset.univ_nonempty
      exact ⟨Finset.univ.inf' hne (h τ), eq_top_iff.mpr fun _ _ ↦ mem_basisWeightFiltration_iff.mpr
        fun j hj ↦ absurd (Finset.inf'_le (h τ) (Finset.mem_univ j)) (not_le.mpr hj)⟩
  exists_fil_bot τ := by
    cases n with
    | zero =>
      refine ⟨0, eq_bot_iff.mpr fun x _ ↦ ?_⟩
      rw [Submodule.mem_bot]
      ext j
      exact Fin.elim0 j
    | succ m =>
      have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty := Finset.univ_nonempty
      refine ⟨Finset.univ.sup' hne (h τ) + 1, eq_bot_iff.mpr fun x hx ↦ ?_⟩
      rw [mem_basisWeightFiltration_iff] at hx
      rw [Submodule.mem_bot]
      ext j
      have hle := Finset.le_sup' (h τ) (Finset.mem_univ j)
      exact hx j (by omega)

/-- `grDim τ k` of `realizeWeightFamily` counts indices $j$ with $h_{\tau, j} = k$. -/
@[scoped simp]
theorem grDim_realizeWeightFamily (K : Type u) [Field K] (n : ℕ) (I : Type v)
    (sigma : Equiv.Perm I) (h : I → Fin n → ℤ) (τ : I) (k : ℤ) :
    (realizeWeightFamily K n I sigma h).grDim τ k =
      (Finset.univ.filter (fun j : Fin n ↦ h τ j = k)).card := by
  rw [(realizeWeightFamily K n I sigma h).grDim_eq_sub τ k]
  change Module.finrank K (basisWeightFiltration K n (h τ) k) -
      Module.finrank K (basisWeightFiltration K n (h τ) (k + 1)) = _
  rw [finrank_basisWeightFiltration, finrank_basisWeightFiltration]
  have hsub : Finset.univ.filter (fun j : Fin n ↦ k + 1 ≤ h τ j) ⊆
      Finset.univ.filter (fun j : Fin n ↦ k ≤ h τ j) := fun j hj ↦ by
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, by omega⟩
  rw [← Finset.card_sdiff_of_subset hsub]
  congr 1
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- The Hodge–Tate jump set of `realizeWeightFamily` at $\tau$ is $\{h_{\tau, j} \mid j\}$. -/
@[scoped simp]
theorem hodgeTateJumpSet_realizeWeightFamily (K : Type u) [Field K] (n : ℕ) (I : Type v)
    (sigma : Equiv.Perm I) (h : I → Fin n → ℤ) (τ : I) :
    (realizeWeightFamily K n I sigma h).hodgeTateJumpSet τ = Finset.image (h τ) Finset.univ := by
  ext k
  rw [EmbeddingFilteredPhiModule.mem_hodgeTateJumpSet, grDim_realizeWeightFamily,
    Finset.card_pos, Finset.filter_nonempty_iff, Finset.mem_image]

/-- `realizeWeightFamily` is Hodge–Tate regular at $\tau$ if and only if $h_\tau$ is injective. -/
theorem isRegularAt_realizeWeightFamily_iff (K : Type u) [Field K] (n : ℕ) (I : Type v)
    (sigma : Equiv.Perm I) (h : I → Fin n → ℤ) (τ : I) :
    (realizeWeightFamily K n I sigma h).IsRegularAt τ ↔ Function.Injective (h τ) := by
  unfold EmbeddingFilteredPhiModule.IsRegularAt
  simp only [grDim_realizeWeightFamily, Finset.card_le_one_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨fun hle i j hij ↦ hle (h τ j) hij rfl, fun hinj _ _ _ hi hj ↦ hinj (hi.trans hj.symm)⟩

/-- Hodge endpoint of `realizeWeightFamily` at $\tau$ equals $\sum_j h_{\tau, j}$. -/
theorem hodgeEndpoint_realizeWeightFamily (K : Type u) [Field K] (n : ℕ) (I : Type v)
    (sigma : Equiv.Perm I) (h : I → Fin n → ℤ) (τ : I) :
    (realizeWeightFamily K n I sigma h).hodgeEndpoint τ = ∑ j : Fin n, h τ j := by
  unfold EmbeddingFilteredPhiModule.hodgeEndpoint
  rw [hodgeTateJumpSet_realizeWeightFamily, ← Finset.sum_fiberwise_of_maps_to
    (fun j hj ↦ Finset.mem_image_of_mem (h τ) hj)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [grDim_realizeWeightFamily, Finset.sum_congr rfl
    (fun j (hj : j ∈ Finset.univ.filter (fun j : Fin n ↦ h τ j = k)) ↦
      (Finset.mem_filter.mp hj).2),
    Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Fontaine–Laffaille / Crystalline Realization Functor** over $K$ for highest weights $a$. -/
noncomputable def realizeHarishChandraRecipe (K : Type u) [Field K] (n : ℕ) (I : Type v)
    (sigma : Equiv.Perm I) (a : I → Fin n → ℤ) : EmbeddingFilteredPhiModule.{u, v, u} K I :=
  realizeWeightFamily K n I sigma (fun τ ↦ htRecipe n (a τ))

/-- Rational **Fontaine–Laffaille / Crystalline Realization Functor** on `Fin n → ℚ`. -/
noncomputable abbrev realizeHarishChandraRat (n : ℕ) (I : Type v) (sigma : Equiv.Perm I)
    (a : I → Fin n → ℤ) : EmbeddingFilteredPhiModule.{0, v, 0} ℚ I :=
  realizeHarishChandraRecipe ℚ n I sigma a

/-- Jump set of `realizeHarishChandraRecipe` equals `Finset.image (htRecipe n (a τ))` on `univ`. -/
@[scoped simp]
theorem hodgeTateJumpSet_realizeHarishChandraRecipe (K : Type u) [Field K] (n : ℕ) (I : Type v)
    (sigma : Equiv.Perm I) (a : I → Fin n → ℤ) (τ : I) :
    (realizeHarishChandraRecipe K n I sigma a).hodgeTateJumpSet τ =
      Finset.image (htRecipe n (a τ)) Finset.univ :=
  hodgeTateJumpSet_realizeWeightFamily K n I sigma (fun τ' ↦ htRecipe n (a τ')) τ

/-- Dominance `Antitone (a τ)` implies Hodge–Tate regularity at $\tau$. -/
theorem isRegularAt_realizeHarishChandraRecipe (K : Type u) [Field K] (n : ℕ) (I : Type v)
    (sigma : Equiv.Perm I) {a : I → Fin n → ℤ} {τ : I} (ha : Antitone (a τ)) :
    (realizeHarishChandraRecipe K n I sigma a).IsRegularAt τ :=
  (isRegularAt_realizeWeightFamily_iff K n I sigma (fun τ' ↦ htRecipe n (a τ')) τ).mpr
    ((strictAnti_htRecipe_iff_antitone n (a τ)).mpr ha).injective

/-- Global dominance `∀ τ, Antitone (a τ)` yields global Hodge–Tate regularity. -/
theorem isHodgeTateRegular_realizeHarishChandraRecipe (K : Type u) [Field K] (n : ℕ) (I : Type v)
    (sigma : Equiv.Perm I) {a : I → Fin n → ℤ} (ha : ∀ τ : I, Antitone (a τ)) :
    (realizeHarishChandraRecipe K n I sigma a).IsHodgeTateRegular :=
  fun τ ↦ isRegularAt_realizeHarishChandraRecipe K n I sigma (ha τ)

/-- Hodge endpoint formula $t_H(\tau) = \sum_i a_{\tau, i} + n(n - 1) / 2$. -/
theorem hodgeEndpoint_realizeHarishChandraRecipe (K : Type u) [Field K] (n : ℕ) (I : Type v)
    (sigma : Equiv.Perm I) (a : I → Fin n → ℤ) (τ : I) :
    (realizeHarishChandraRecipe K n I sigma a).hodgeEndpoint τ =
      (∑ i : Fin n, a τ i) + ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  rw [realizeHarishChandraRecipe, hodgeEndpoint_realizeWeightFamily, sum_htRecipe_eq]

/-- **Fontaine–Laffaille Admissibility Criterion** in positive rank $n + 1$: if
$a_{\tau, 0} - a_{\tau, n} + (n + 1) \le p - 1$ for all $\tau \in I$, then
`realizeHarishChandraRecipe` satisfies `IsFontaineLaffailleOfLength p`. -/
theorem isFontaineLaffaille_realizeHarishChandraRecipe (K : Type u) [Field K] (n : ℕ) (I : Type v)
    (sigma : Equiv.Perm I) {a : I → Fin (n + 1) → ℤ} {p : ℕ} (ha : ∀ τ : I, Antitone (a τ))
    (hp : ∀ τ : I, a τ 0 - a τ (Fin.last n) + ((n + 1 : ℕ) : ℤ) ≤ (p : ℤ) - 1) :
    (realizeHarishChandraRecipe K (n + 1) I sigma a).IsFontaineLaffailleOfLength p := by
  intro τ
  have hstrict := (strictAnti_htRecipe_iff_antitone (n + 1) (a τ)).mpr (ha τ)
  let a_win : ℤ := htRecipe (n + 1) (a τ) (Fin.last n)
  let b_win : ℤ := htRecipe (n + 1) (a τ) 0 + 1
  have hmin : ∀ j : Fin (n + 1), a_win ≤ htRecipe (n + 1) (a τ) j :=
    fun j ↦ hstrict.antitone (Fin.le_last j)
  have hmax : ∀ j : Fin (n + 1), htRecipe (n + 1) (a τ) j < b_win := fun j ↦ by
    have hle := hstrict.antitone (Fin.zero_le j)
    omega
  have haw_le_bw : a_win ≤ b_win := by
    have h0 := hmin 0
    omega
  refine ⟨a_win, b_win, ⟨haw_le_bw, ?_, ?_⟩, ?_⟩
  · change basisWeightFiltration K (n + 1) (htRecipe (n + 1) (a τ)) a_win = ⊤
    exact eq_top_iff.mpr fun _ _ ↦ mem_basisWeightFiltration_iff.mpr fun j hj ↦
      absurd (hmin j) (not_le.mpr hj)
  · change basisWeightFiltration K (n + 1) (htRecipe (n + 1) (a τ)) b_win = ⊥
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    have hx' := mem_basisWeightFiltration_iff.mp hx
    rw [Submodule.mem_bot]
    ext j
    exact hx' j (hmax j)
  · have hbound := hp τ
    dsimp only [a_win, b_win, htRecipe]
    simp only [Fin.val_zero, Fin.val_last]
    omega

end RealizationFunctor

/-! ### 4. Conjugate Self-Dual Weight Symmetry and CM Purity -/

/-- Fixed-point-free **CM complex conjugation involution** $c \in \mathrm{Perm}(I)$ commuting with
$\sigma \in \mathrm{Perm}(I)$. -/
structure CMInvolution (I : Type v) (sigma : Equiv.Perm I) : Type v where
  /-- Complex conjugation permutation $c : I \simeq I$. -/
  conj : Equiv.Perm I
  /-- Involutivity $c(c(\tau)) = \tau$ for all $\tau \in I$. -/
  conj_involutive : Function.Involutive conj
  /-- Fixed-point-freeness $c(\tau) \ne \tau$ on $I$. -/
  conj_ne_self : ∀ τ : I, conj τ ≠ τ
  /-- Compatibility $c \circ \sigma = \sigma \circ c$ with Frobenius. -/
  commute_sigma : Commute conj sigma

namespace CMInvolution

section Properties
variable {I : Type v} {sigma : Equiv.Perm I}
/-- Applying `C.conj` twice acts as the identity on $I$. -/
@[scoped simp]
theorem conj_conj (C : CMInvolution I sigma) (τ : I) : C.conj (C.conj τ) = τ :=
  C.conj_involutive τ

/-- Any finite index set admitting a fixed-point-free CM involution has even cardinality. -/
theorem even_card [Fintype I] (C : CMInvolution I sigma) : Even (Fintype.card I) := by
  classical
  suffices ∀ k : ℕ, ∀ s : Finset I, s.card = k → (∀ x ∈ s, C.conj x ∈ s) → Even k by
    exact this (Fintype.card I) Finset.univ Finset.card_univ (fun _ _ ↦ Finset.mem_univ _)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hcard hclosed
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [Finset.card_empty] at hcard
      subst hcard
      exact Even.zero
    · have hy_s₁ : C.conj x ∈ s.erase x :=
        Finset.mem_erase.mpr ⟨C.conj_ne_self x, hclosed x hx⟩
      have hcard₁ : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
      have hcard₂ : ((s.erase x).erase (C.conj x)).card + 1 = (s.erase x).card :=
        Finset.card_erase_add_one hy_s₁
      have hclosed₂ :
          ∀ z ∈ (s.erase x).erase (C.conj x), C.conj z ∈ (s.erase x).erase (C.conj x) := by
        intro z hz
        have hz₁ := Finset.mem_erase.mp hz
        have hz₀ := Finset.mem_erase.mp hz₁.2
        refine Finset.mem_erase.mpr ⟨fun hcz_y ↦ hz₀.1 (C.conj.injective hcz_y),
          Finset.mem_erase.mpr ⟨fun hcz_x ↦ hz₁.1 ?_, hclosed z hz₀.2⟩⟩
        rw [← C.conj_conj z, hcz_x]
      obtain ⟨m, hm⟩ := ih ((s.erase x).erase (C.conj x)).card (by omega) _ rfl hclosed₂
      exact ⟨m + 1, by omega⟩

/-- Exact CM pair-summation formula: if $f(c(\tau)) + f(\tau) = K_0$ on $I$, then
$\sum_{\tau \in I} f(\tau) = (|I| / 2) \cdot K_0$. -/
theorem sum_eq_half_card_mul [Fintype I] (C : CMInvolution I sigma) {f : I → ℤ} {K₀ : ℤ}
    (hpair : ∀ τ : I, f (C.conj τ) + f τ = K₀) :
    ∑ τ : I, f τ = ((Fintype.card I / 2 : ℕ) : ℤ) * K₀ := by
  have hcomp : ∑ τ : I, f (C.conj τ) = ∑ τ : I, f τ := Equiv.sum_comp C.conj f
  have h2 : 2 * (∑ τ : I, f τ) = (Fintype.card I : ℤ) * K₀ := by
    calc
      2 * (∑ τ : I, f τ) = (∑ τ : I, f (C.conj τ)) + (∑ τ : I, f τ) := by rw [hcomp, two_mul]
      _ = ∑ τ : I, (f (C.conj τ) + f τ) := Finset.sum_add_distrib.symm
      _ = ∑ _τ : I, K₀ := Finset.sum_congr rfl fun τ _ ↦ hpair τ
      _ = (Fintype.card I : ℤ) * K₀ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨m, hm⟩ := C.even_card
  have hdiv : Fintype.card I / 2 = m := by omega
  have hcard_z : (Fintype.card I : ℤ) = 2 * (m : ℤ) := by omega
  rw [hdiv]
  rw [hcard_z] at h2
  linarith

end Properties

end CMInvolution

open scoped CMInvolution

/-- Reversal-sum identity for `htRecipe`: pairing $i$ with `Fin.rev i` adds $n - 1$. -/
theorem htRecipe_add_htRecipe_rev (n : ℕ) (u v : Fin n → ℤ) (i : Fin n) :
    htRecipe n u i + htRecipe n v (Fin.rev i) = u i + v (Fin.rev i) + ((n : ℤ) - 1) := by
  have hi : (i : ℕ) < n := i.isLt
  unfold htRecipe
  rw [Fin.val_rev]
  omega

/-- Equivalence between $h'_i + h_{\mathrm{rev}(i)} = n - 1$ and $u_i + v_{\mathrm{rev}(i)} = 0$. -/
theorem htRecipe_rev_sum_iff_weight_duality (n : ℕ) (u v : Fin n → ℤ) (i : Fin n) :
    htRecipe n u i + htRecipe n v (Fin.rev i) = (n : ℤ) - 1 ↔ u i + v (Fin.rev i) = 0 := by
  rw [htRecipe_add_htRecipe_rev]
  omega

/-- **Harris–Taylor Reflected Jump-Set Criterion**: for dominant $u, v$, $\mathrm{HT}(u) =
\{(n - 1) - h \mid h \in \mathrm{HT}(v)\}$ iff $h'_i + h_{\mathrm{rev}(i)} = n - 1$ for all $i$. -/
theorem htImage_eq_reflected_iff_htRecipe_rev_sum (n : ℕ) {u v : Fin n → ℤ} (hu : Antitone u)
    (hv : Antitone v) :
    Finset.image (htRecipe n u) Finset.univ =
      (Finset.image (htRecipe n v) Finset.univ).image (fun h ↦ (n : ℤ) - 1 - h) ↔
      ∀ i : Fin n, htRecipe n u i + htRecipe n v (Fin.rev i) = (n : ℤ) - 1 := by
  let g : Fin n → ℤ := fun i ↦ (n : ℤ) - 1 - htRecipe n v (Fin.rev i)
  have hg_img : Finset.image g Finset.univ =
      (Finset.image (htRecipe n v) Finset.univ).image (fun h ↦ (n : ℤ) - 1 - h) := by
    ext x
    simp only [g, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨htRecipe n v (Fin.rev i), ⟨Fin.rev i, rfl⟩, hi⟩, ?_⟩
    rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨Fin.rev j, by simp [Fin.rev_rev]⟩
  rw [← hg_img]
  refine ⟨fun him i ↦ ?_, fun hsum ↦ ?_⟩
  · have hu_strict := (strictAnti_htRecipe_iff_antitone n u).mpr hu
    have hv_strict := (strictAnti_htRecipe_iff_antitone n v).mpr hv
    have hg_strict : StrictAnti g := fun i₁ i₂ hi₁₂ ↦ by
      have hrev := hv_strict (Fin.rev_lt_rev.mpr hi₁₂)
      dsimp only [g]
      omega
    have hfg := congrFun (eq_of_strictAnti_of_image_eq hu_strict hg_strict him) i
    dsimp only [g] at hfg
    omega
  · have hfg : htRecipe n u = g := funext fun i ↦ by
      have hi := hsum i
      dsimp only [g]
      omega
    rw [hfg]

/-- **Harris–Taylor Conjugate Self-Dual Weight Theorem**: for dominant $a : I \to \mathrm{Fin}\,n
\to \mathbb{Z}$, $\mathrm{HT}_{c(\tau)} = \mathrm{HT}_{(M^\vee)[1-n], \tau}$ iff
$a_{c(\tau), i} + a_{\tau, \mathrm{rev}(i)} = 0$ for all $i \in \mathrm{Fin}\,n$. -/
theorem hodgeTateJumpSet_conj_eq_dualShift_iff_pureWeightZero {K : Type u} [Field K] {I : Type v}
    (n : ℕ) (sigma : Equiv.Perm I) (C : CMInvolution I sigma) {a : I → Fin n → ℤ}
    (ha : ∀ τ : I, Antitone (a τ)) (τ : I) :
    (realizeHarishChandraRecipe K n I sigma a).hodgeTateJumpSet (C.conj τ) =
      ((realizeHarishChandraRecipe K n I sigma a).dualShift n).hodgeTateJumpSet τ ↔
      ∀ i : Fin n, a (C.conj τ) i + a τ (Fin.rev i) = 0 := by
  rw [EmbeddingFilteredPhiModule.hodgeTateJumpSet_dualShift,
    hodgeTateJumpSet_realizeHarishChandraRecipe, hodgeTateJumpSet_realizeHarishChandraRecipe,
    htImage_eq_reflected_iff_htRecipe_rev_sum n (ha (C.conj τ)) (ha τ)]
  exact forall_congr' fun i ↦ htRecipe_rev_sum_iff_weight_duality n (a (C.conj τ)) (a τ) i

/-- Pure weight-$0$ **conjugate self-dual** dominant highest-weight family across $C$. -/
def IsPureConjugateSelfDual {I : Type v} {sigma : Equiv.Perm I} (n : ℕ)
    (C : CMInvolution I sigma) (a : I → Fin n → ℤ) : Prop :=
  (∀ τ : I, Antitone (a τ)) ∧ ∀ τ : I, ∀ i : Fin n, a (C.conj τ) i + a τ (Fin.rev i) = 0

/-- Canonical extension of $v : \mathrm{Fin}\,n \to \mathbb{Z}$ on `Fin 2` via
$a_1(i) = -v(\mathrm{Fin.rev}\,i)$. -/
def extendPolarizedWeights (n : ℕ) (v : Fin n → ℤ) : Fin 2 → Fin n → ℤ
  | 0 => v
  | 1 => fun i ↦ -v (Fin.rev i)

/-- For any dominant $v$, `extendPolarizedWeights n v` satisfies `IsPureConjugateSelfDual n C`. -/
theorem isPureConjugateSelfDual_extendPolarizedWeights (n : ℕ) {sigma : Equiv.Perm (Fin 2)}
    (C : CMInvolution (Fin 2) sigma) {v : Fin n → ℤ} (hv : Antitone v) :
    IsPureConjugateSelfDual n C (extendPolarizedWeights n v) := by
  have hswap : ∀ τ : Fin 2, C.conj τ = Fin.rev τ := fun τ ↦ by
    have hne : (C.conj τ : ℕ) ≠ (τ : ℕ) := fun h ↦ C.conj_ne_self τ (Fin.ext h)
    have hlt1 : (C.conj τ : ℕ) < 2 := (C.conj τ).isLt
    have hlt2 : (τ : ℕ) < 2 := τ.isLt
    ext
    rw [Fin.val_rev]
    omega
  refine ⟨fun τ ↦ ?_, fun τ i ↦ ?_⟩
  · fin_cases τ
    · exact hv
    · exact fun _ _ hij ↦ neg_le_neg (hv (Fin.rev_le_rev.mpr hij))
  · rw [hswap τ]
    fin_cases τ
    · change -v (Fin.rev i) + v (Fin.rev i) = 0
      ring
    · change v i + -v (Fin.rev (Fin.rev i)) = 0
      rw [Fin.rev_rev]
      ring

namespace IsPureConjugateSelfDual

section EndpointIdentities
variable {K : Type u} [Field K] {I : Type v} {sigma : Equiv.Perm I} {n : ℕ}
  {C : CMInvolution I sigma} {a : I → Fin n → ℤ}
/-- Every fiber weight vector of a `IsPureConjugateSelfDual` family is weakly decreasing. -/
theorem antitone (hcsd : IsPureConjugateSelfDual n C a) (τ : I) : Antitone (a τ) := hcsd.1 τ

/-- Weight-zero conjugate self-duality $a_{c(\tau), i} + a_{\tau, \mathrm{rev}(i)} = 0$. -/
theorem conj_add_rev_eq_zero (hcsd : IsPureConjugateSelfDual n C a) (τ : I) (i : Fin n) :
    a (C.conj τ) i + a τ (Fin.rev i) = 0 := hcsd.2 τ i

/-- Sum of highest weights cancels across every CM-conjugate embedding pair $(\tau, c(\tau))$. -/
theorem sum_conj_add_sum_eq_zero (hcsd : IsPureConjugateSelfDual n C a) (τ : I) :
    (∑ i : Fin n, a (C.conj τ) i) + (∑ i : Fin n, a τ i) = 0 := by
  rw [← Equiv.sum_comp Fin.revPerm (a τ), ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ ↦ hcsd.2 τ i

/-- **CM Pair Hodge-Endpoint Identity**: $t_H(c(\tau)) + t_H(\tau) = n(n - 1)$. -/
theorem hodgeEndpoint_conj_add (hcsd : IsPureConjugateSelfDual n C a) (τ : I) :
    (realizeHarishChandraRecipe K n I sigma a).hodgeEndpoint (C.conj τ) +
      (realizeHarishChandraRecipe K n I sigma a).hodgeEndpoint τ =
      (n : ℤ) * ((n : ℤ) - 1) := by
  rw [hodgeEndpoint_realizeHarishChandraRecipe, hodgeEndpoint_realizeHarishChandraRecipe]
  have hcancel := hcsd.sum_conj_add_sum_eq_zero τ
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self n
  have hdiv : n * (n - 1) / 2 = k := by omega
  have hrho : 2 * (k : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    cases n with
    | zero =>
      have hk0 : k = 0 := by omega
      simp [hk0]
    | succ m =>
      have hm : (m + 1) * m = k + k := by simpa using hk
      have hm_z : ((m + 1 : ℕ) : ℤ) * (m : ℤ) = (k : ℤ) + (k : ℤ) := by exact_mod_cast hm
      push_cast at hm_z ⊢
      linarith
  rw [hdiv]
  linarith

/-- **Global CM Hodge-Endpoint Identity**: $\sum_\tau t_H(\tau) = (|I| / 2) \cdot n(n - 1)$. -/
theorem sum_univ_hodgeEndpoint [Fintype I] (hcsd : IsPureConjugateSelfDual n C a) :
    ∑ τ : I, (realizeHarishChandraRecipe K n I sigma a).hodgeEndpoint τ =
      ((Fintype.card I / 2 : ℕ) : ℤ) * ((n : ℤ) * ((n : ℤ) - 1)) :=
  C.sum_eq_half_card_mul (fun τ ↦ hcsd.hodgeEndpoint_conj_add (K := K) τ)

end EndpointIdentities

end IsPureConjugateSelfDual

/-! ### 5. Concrete `0`-Axiom Ground Producers and Sharpness Counterexamples -/

/-- Ground CM involution producer 1: complex conjugation `Equiv.swap 0 1` on `Fin 2`. -/
def quadraticCMInvolution : CMInvolution (Fin 2) (Equiv.swap 0 1) where
  conj := Equiv.swap 0 1
  conj_involutive τ := by
    fin_cases τ
    all_goals decide
  conj_ne_self := by decide
  commute_sigma := Commute.refl (Equiv.swap 0 1)

/-- Ground CM involution producer 2: Klein $4$-group action on `Fin 4`. -/
def quarticCMInvolution : CMInvolution (Fin 4) (Equiv.swap 0 2 * Equiv.swap 1 3) where
  conj := Equiv.swap 0 1 * Equiv.swap 2 3
  conj_involutive τ := by
    fin_cases τ
    all_goals decide
  conj_ne_self := by decide
  commute_sigma := by
    ext τ
    fin_cases τ
    all_goals decide

/-- Trivial cohomological highest-weight family $a_{\tau, i} = 0$ in rank $n$. -/
def trivialCohomologicalWeights (n : ℕ) (I : Type v) : I → Fin n → ℤ := fun _ _ ↦ 0

/-- `trivialCohomologicalWeights n I` is pure conjugate self-dual for every CM involution $C$. -/
theorem isPureConjugateSelfDual_trivialCohomologicalWeights {I : Type v} {sigma : Equiv.Perm I}
    (n : ℕ) (C : CMInvolution I sigma) :
    IsPureConjugateSelfDual n C (trivialCohomologicalWeights n I) :=
  ⟨fun _ _ _ _ ↦ le_rfl, fun _ _ ↦ by simp [trivialCohomologicalWeights]⟩

/-- Ground filtered $\varphi$-module producer 1: rank-$2$ rational module for $a = 0$. -/
noncomputable def trivialRankTwoRatModule : EmbeddingFilteredPhiModule ℚ (Fin 2) :=
  realizeHarishChandraRat 2 (Fin 2) (Equiv.swap 0 1) (trivialCohomologicalWeights 2 (Fin 2))

/-- `trivialRankTwoRatModule` is Hodge–Tate regular at each embedding $\tau \in \mathrm{Fin}\,2$. -/
theorem isRegularAt_trivialRankTwoRatModule (τ : Fin 2) :
    trivialRankTwoRatModule.IsRegularAt τ :=
  isRegularAt_realizeHarishChandraRecipe ℚ 2 (Fin 2) (Equiv.swap 0 1) (fun _ _ _ ↦ le_rfl)

/-- `trivialRankTwoRatModule` is Hodge–Tate regular at both embeddings. -/
theorem isHodgeTateRegular_trivialRankTwoRatModule :
    trivialRankTwoRatModule.IsHodgeTateRegular :=
  isRegularAt_trivialRankTwoRatModule

/-- `trivialRankTwoRatModule` has canonical stabilization window $[0, 2)$ at every $\tau$. -/
theorem hasFiltrationWindow_trivialRankTwoRatModule (τ : Fin 2) :
    trivialRankTwoRatModule.HasFiltrationWindow τ 0 2 := by
  refine ⟨by omega, ?_, ?_⟩
  · change basisWeightFiltration ℚ 2 (htRecipe 2 fun _ ↦ 0) 0 = ⊤
    refine eq_top_iff.mpr fun _ _ ↦ mem_basisWeightFiltration_iff.mpr fun j hj ↦ ?_
    fin_cases j
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
  · change basisWeightFiltration ℚ 2 (htRecipe 2 fun _ ↦ 0) 2 = ⊥
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    have hx' := mem_basisWeightFiltration_iff.mp hx
    rw [Submodule.mem_bot]
    ext j
    fin_cases j
    · exact hx' 0 (by decide)
    · exact hx' 1 (by decide)

/-- Every embedding of `trivialRankTwoRatModule` has Hodge–Tate jump set $\{0, 1\}$. -/
theorem hodgeTateJumpSet_trivialRankTwoRatModule (τ : Fin 2) :
    trivialRankTwoRatModule.hodgeTateJumpSet τ = ({0, 1} : Finset ℤ) := by
  rw [trivialRankTwoRatModule, realizeHarishChandraRat,
    hodgeTateJumpSet_realizeHarishChandraRecipe]
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
    trivialCohomologicalWeights, htRecipe, Fin.val_zero, Fin.val_one, Finset.mem_insert,
    Finset.mem_singleton]
  omega

/-- Each embedding of `trivialRankTwoRatModule` has endpoint $1$, and the global sum is $2$. -/
theorem hodgeEndpoint_trivialRankTwoRatModule :
    (∀ τ : Fin 2, trivialRankTwoRatModule.hodgeEndpoint τ = 1) ∧
      ∑ τ : Fin 2, trivialRankTwoRatModule.hodgeEndpoint τ = 2 := by
  refine ⟨fun τ ↦ ?_, ?_⟩
  · rw [trivialRankTwoRatModule, realizeHarishChandraRat, hodgeEndpoint_realizeHarishChandraRecipe]
    simp [trivialCohomologicalWeights]
  · have hcsd := isPureConjugateSelfDual_trivialCohomologicalWeights 2 quadraticCMInvolution
    simpa [trivialRankTwoRatModule, realizeHarishChandraRat] using
      hcsd.sum_univ_hodgeEndpoint (K := ℚ)

/-- `trivialRankTwoRatModule` satisfies `IsFontaineLaffailleOfLength p` for every $p \ge 3$. -/
theorem isFontaineLaffaille_trivialRankTwoRatModule {p : ℕ} (hp : 3 ≤ p) :
    trivialRankTwoRatModule.IsFontaineLaffailleOfLength p :=
  isFontaineLaffaille_realizeHarishChandraRecipe ℚ 1 (Fin 2) (Equiv.swap 0 1)
    (fun _ _ _ _ ↦ le_rfl) fun _ ↦ by
      simp only [trivialCohomologicalWeights]
      omega

/-- Asymmetric polarized highest weights $a_0 = (2, 0, -1)$, $a_1 = (1, 0, -2)$ in rank $3$. -/
def polarizedRankThreeWeights : Fin 2 → Fin 3 → ℤ := extendPolarizedWeights 3 ![2, 0, -1]

/-- `polarizedRankThreeWeights` is dominant and pure conjugate self-dual across
`quadraticCMInvolution`. -/
theorem isPureConjugateSelfDual_polarizedRankThreeWeights :
    IsPureConjugateSelfDual 3 quadraticCMInvolution polarizedRankThreeWeights :=
  isPureConjugateSelfDual_extendPolarizedWeights 3 quadraticCMInvolution (by decide)

/-- Ground filtered $\varphi$-module producer 2: rank-$3$ rational module for $a_0 = (2, 0, -1)$
and $a_1 = (1, 0, -2)$. -/
noncomputable def polarizedRankThreeRatModule : EmbeddingFilteredPhiModule ℚ (Fin 2) :=
  realizeHarishChandraRat 3 (Fin 2) (Equiv.swap 0 1) polarizedRankThreeWeights

/-- `polarizedRankThreeRatModule` is regular at each embedding $\tau \in \mathrm{Fin}\,2$. -/
theorem isRegularAt_polarizedRankThreeRatModule (τ : Fin 2) :
    polarizedRankThreeRatModule.IsRegularAt τ :=
  isRegularAt_realizeHarishChandraRecipe ℚ 3 (Fin 2) (Equiv.swap 0 1)
    (isPureConjugateSelfDual_polarizedRankThreeWeights.1 τ)

/-- `polarizedRankThreeRatModule` is Hodge–Tate regular across `Fin 2`. -/
theorem isHodgeTateRegular_polarizedRankThreeRatModule :
    polarizedRankThreeRatModule.IsHodgeTateRegular :=
  isRegularAt_polarizedRankThreeRatModule

/-- `polarizedRankThreeRatModule` has stabilization window $[-1, 5)$ at embedding $0$. -/
theorem hasFiltrationWindow_polarizedRankThreeRatModule_zero :
    polarizedRankThreeRatModule.HasFiltrationWindow 0 (-1) 5 := by
  refine ⟨by omega, ?_, ?_⟩
  · change basisWeightFiltration ℚ 3 (htRecipe 3 (polarizedRankThreeWeights 0)) (-1) = ⊤
    refine eq_top_iff.mpr fun _ _ ↦ mem_basisWeightFiltration_iff.mpr fun j hj ↦ ?_
    fin_cases j
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
  · change basisWeightFiltration ℚ 3 (htRecipe 3 (polarizedRankThreeWeights 0)) 5 = ⊥
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    have hx' := mem_basisWeightFiltration_iff.mp hx
    rw [Submodule.mem_bot]
    ext j
    fin_cases j
    · exact hx' 0 (by decide)
    · exact hx' 1 (by decide)
    · exact hx' 2 (by decide)

/-- At embedding $0$, `polarizedRankThreeRatModule` has regular jump set $\{4, 1, -1\}$. -/
theorem hodgeTateJumpSet_polarizedRankThreeRatModule_zero :
    polarizedRankThreeRatModule.hodgeTateJumpSet 0 = ({4, 1, -1} : Finset ℤ) := by
  rw [polarizedRankThreeRatModule, realizeHarishChandraRat,
    hodgeTateJumpSet_realizeHarishChandraRecipe]
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.exists_fin_zero,
    or_false, Finset.mem_insert, Finset.mem_singleton]
  change (4 : ℤ) = w ∨ (1 : ℤ) = w ∨ (-1 : ℤ) = w ↔ w = 4 ∨ w = 1 ∨ w = -1
  omega

/-- At conjugate embedding $1$, `polarizedRankThreeRatModule` has jump set $\{3, 1, -2\}$. -/
theorem hodgeTateJumpSet_polarizedRankThreeRatModule_one :
    polarizedRankThreeRatModule.hodgeTateJumpSet 1 = ({3, 1, -2} : Finset ℤ) := by
  rw [polarizedRankThreeRatModule, realizeHarishChandraRat,
    hodgeTateJumpSet_realizeHarishChandraRecipe]
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.exists_fin_zero,
    or_false, Finset.mem_insert, Finset.mem_singleton]
  change (3 : ℤ) = w ∨ (1 : ℤ) = w ∨ (-2 : ℤ) = w ↔ w = 3 ∨ w = 1 ∨ w = -2
  omega

/-- Asymmetric CM Hodge endpoints $t_H(0) = 4$, $t_H(1) = 2$, and pair sum $4 + 2 = 6$. -/
theorem hodgeEndpoint_polarizedRankThreeRatModule_pair :
    polarizedRankThreeRatModule.hodgeEndpoint 0 = 4 ∧
      polarizedRankThreeRatModule.hodgeEndpoint 1 = 2 ∧
      polarizedRankThreeRatModule.hodgeEndpoint 0 +
        polarizedRankThreeRatModule.hodgeEndpoint 1 = 6 := by
  have h0 : polarizedRankThreeRatModule.hodgeEndpoint 0 = 4 := by
    rw [polarizedRankThreeRatModule, realizeHarishChandraRat,
      hodgeEndpoint_realizeHarishChandraRecipe, Fin.sum_univ_three]
    rfl
  have h1 : polarizedRankThreeRatModule.hodgeEndpoint 1 = 2 := by
    rw [polarizedRankThreeRatModule, realizeHarishChandraRat,
      hodgeEndpoint_realizeHarishChandraRecipe, Fin.sum_univ_three]
    rfl
  exact ⟨h0, h1, by omega⟩

/-- `polarizedRankThreeRatModule` satisfies `IsFontaineLaffailleOfLength p` for every $p \ge 7$. -/
theorem isFontaineLaffaille_polarizedRankThreeRatModule {p : ℕ} (hp : 7 ≤ p) :
    polarizedRankThreeRatModule.IsFontaineLaffailleOfLength p := by
  refine isFontaineLaffaille_realizeHarishChandraRecipe ℚ 2 (Fin 2) (Equiv.swap 0 1)
    isPureConjugateSelfDual_polarizedRankThreeWeights.1 fun τ ↦ ?_
  fin_cases τ
  · change (6 : ℤ) ≤ (p : ℤ) - 1
    omega
  · change (6 : ℤ) ≤ (p : ℤ) - 1
    omega

/-! ### 5b. Sharpness Counterexamples -/

/-- Non-dominant rank-$2$ weight vector $a_\tau = (0, 1)$, violating `Antitone`. -/
def nonDominantRankTwoWeights : Fin 2 → Fin 2 → ℤ := fun _ ↦ ![0, 1]

/-- `nonDominantRankTwoWeights` fails weak dominance at embedding $0$. -/
theorem not_antitone_nonDominantRankTwoWeights : ¬ Antitone (nonDominantRankTwoWeights 0) := by
  decide

/-- Concrete rational filtered $\varphi$-module attached to $a = (0, 1)$ colliding at $w = 1$. -/
noncomputable def collidingRankTwoRatModule : EmbeddingFilteredPhiModule ℚ (Fin 2) :=
  realizeHarishChandraRat 2 (Fin 2) 1 nonDominantRankTwoWeights

/-- Sharpness counterexample A1: dropping dominance causes $\mathrm{grDim}_0(1) = 2$. -/
theorem grDim_collidingRankTwoRatModule_one : collidingRankTwoRatModule.grDim 0 1 = 2 := by
  rw [collidingRankTwoRatModule, realizeHarishChandraRat, realizeHarishChandraRecipe,
    grDim_realizeWeightFamily]
  decide

/-- Sharpness counterexample A2: `collidingRankTwoRatModule` collapses `hodgeTateJumpSet 0` to
$\{1\}$ of cardinality $1 < 2 = \dim_{\mathbb{Q}}(\mathrm{Fin}\,2 \to \mathbb{Q})$. -/
theorem hodgeTateJumpSet_collidingRankTwoRatModule :
    collidingRankTwoRatModule.hodgeTateJumpSet 0 = ({1} : Finset ℤ) ∧
      (collidingRankTwoRatModule.hodgeTateJumpSet 0).card = 1 ∧
      (collidingRankTwoRatModule.hodgeTateJumpSet 0).card <
        Module.finrank ℚ (collidingRankTwoRatModule.space 0) := by
  have hset : collidingRankTwoRatModule.hodgeTateJumpSet 0 = ({1} : Finset ℤ) := by
    rw [collidingRankTwoRatModule, realizeHarishChandraRat,
      hodgeTateJumpSet_realizeHarishChandraRecipe]
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
      Finset.mem_singleton]
    change (1 : ℤ) = w ∨ (1 : ℤ) = w ↔ w = 1
    omega
  refine ⟨hset, by rw [hset, Finset.card_singleton], ?_⟩
  rw [hset, Finset.card_singleton]
  change 1 < Module.finrank ℚ (Fin 2 → ℚ)
  rw [Module.finrank_eq_card_basis (Pi.basisFun ℚ (Fin 2)), Fintype.card_fin]
  omega

/-- Sharpness counterexample A3: `collidingRankTwoRatModule` fails regularity at $0$ and
globally. -/
theorem not_isRegularAt_collidingRankTwoRatModule :
    ¬ collidingRankTwoRatModule.IsRegularAt 0 ∧ ¬ collidingRankTwoRatModule.IsHodgeTateRegular := by
  have hnot0 : ¬ collidingRankTwoRatModule.IsRegularAt 0 := fun hreg ↦ by
    have hle := hreg 1
    rw [grDim_collidingRankTwoRatModule_one] at hle
    omega
  exact ⟨hnot0, fun hreg ↦ hnot0 (hreg 0)⟩

/-- Sharpness counterexample B1: in odd rank $2m + 1$, no $h : \mathrm{Fin}\,(2m + 1) \to
\mathbb{Z}$ satisfies $h_i + h_{\mathrm{rev}(i)} = s$ for an odd shift $s \in \mathbb{Z}$. -/
theorem no_fixed_point_selfDual_of_odd_shift (m : ℕ) {s : ℤ} (hs : Odd s) :
    ¬ ∃ h : Fin (2 * m + 1) → ℤ, ∀ i : Fin (2 * m + 1), h i + h (Fin.rev i) = s := by
  rintro ⟨h, hh⟩
  let mid : Fin (2 * m + 1) := ⟨m, by omega⟩
  have hrev_mid : Fin.rev mid = mid := Fin.ext (by
    simp only [Fin.val_rev, mid]
    omega)
  have hmid := hh mid
  rw [hrev_mid] at hmid
  obtain ⟨k, rfl⟩ := hs
  omega

/-- Sharpness counterexample B2: in rank $n = 2$ ($n - 1 = 1$ odd), under $c = 1$ the dominant
weight $v = (1, 0)$ violates reflected self-duality, while extending across `(0 1)`. -/
theorem fixed_point_rank_two_selfDual_obstruction :
    Antitone (![(1 : ℤ), 0] : Fin 2 → ℤ) ∧
      Finset.image (htRecipe 2 ![(1 : ℤ), 0]) Finset.univ ≠
        (Finset.image (htRecipe 2 ![(1 : ℤ), 0]) Finset.univ).image (fun h ↦ (2 : ℤ) - 1 - h) ∧
      IsPureConjugateSelfDual 2 quadraticCMInvolution (extendPolarizedWeights 2 ![(1 : ℤ), 0]) := by
  have hant : Antitone (![(1 : ℤ), 0] : Fin 2 → ℤ) := by decide
  refine ⟨hant, fun heq ↦ ?_,
    isPureConjugateSelfDual_extendPolarizedWeights 2 quadraticCMInvolution hant⟩
  have hsum := (htImage_eq_reflected_iff_htRecipe_rev_sum 2 hant hant).mp heq 0
  revert hsum
  decide

/-- Sharpness counterexample C1: `trivialRankTwoRatModule` fails `IsFontaineLaffailleOfLength 2`. -/
theorem not_isFontaineLaffaille_trivialRankTwoRatModule_two :
    ¬ trivialRankTwoRatModule.IsFontaineLaffailleOfLength 2 := fun hfl ↦ by
  obtain ⟨a, b, hwin, hlen⟩ := hfl 0
  have h0 : (0 : ℤ) ∈ trivialRankTwoRatModule.hodgeTateJumpSet 0 :=
    (hodgeTateJumpSet_trivialRankTwoRatModule 0).symm ▸ (by decide)
  have h1 : (1 : ℤ) ∈ trivialRankTwoRatModule.hodgeTateJumpSet 0 :=
    (hodgeTateJumpSet_trivialRankTwoRatModule 0).symm ▸ (by decide)
  have hlow := trivialRankTwoRatModule.window_length_lower_bound h0 h1 hwin
  omega

/-- Sharpness counterexample C2: `polarizedRankThreeRatModule` fails
`IsFontaineLaffailleOfLength 6`. -/
theorem not_isFontaineLaffaille_polarizedRankThreeRatModule_six :
    ¬ polarizedRankThreeRatModule.IsFontaineLaffailleOfLength 6 := fun hfl ↦ by
  obtain ⟨a, b, hwin, hlen⟩ := hfl 0
  have hm1 : (-1 : ℤ) ∈ polarizedRankThreeRatModule.hodgeTateJumpSet 0 :=
    hodgeTateJumpSet_polarizedRankThreeRatModule_zero.symm ▸ (by decide)
  have h4 : (4 : ℤ) ∈ polarizedRankThreeRatModule.hodgeTateJumpSet 0 :=
    hodgeTateJumpSet_polarizedRankThreeRatModule_zero.symm ▸ (by decide)
  have hlow := polarizedRankThreeRatModule.window_length_lower_bound hm1 h4 hwin
  omega

end NumberTheory.GaloisRepresentations.CrystallineWeightRecipe
