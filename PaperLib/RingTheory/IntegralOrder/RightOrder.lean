module

public import PaperLib.RingTheory.IntegralOrder.Matrix
public import TauCeti.RingTheory.IntegralOrder.Ideles.ChangeOrder
public import TauCeti.RingTheory.IntegralOrder.Ideles.FractionalIdeal
public import TauCeti.RingTheory.IntegralOrder.LeftOrder


/-!
# Right Orders, Residual Colons, Brandt Invertibility, and Adelic Lattices

For a commutative semiring `R` and a (not necessarily commutative) `R`-algebra `E`, an
`R`-submodule `M ⊆ E` carries two multiplicative stabilizer orders and three noncommutative
residual operations:

- The **right order** `Submodule.rightOrder M` (`\mathcal{O}_r(M) = \{x \in E \mid M x \subseteq
  M\}`), complementing `Submodule.leftOrder M` from `TauCeti.RingTheory.IntegralOrder.LeftOrder`.
- The **left and right residual colons** `Submodule.leftColon M N` (`(M :_\ell N)`) and
  `Submodule.rightColon M N` (`(M :_r N)`), satisfying the Galois adjunctions
  `P ≤ M.leftColon N ↔ P * N ≤ M` and `P ≤ M.rightColon N ↔ N * P ≤ M`, together with the
  **two-sided quasi-inverse** `Submodule.quasiInverse M` (`M^\vee = \{x \in E \mid M x M \subseteq
  M\}`), which simultaneously equals `(O_l(M) :_r M)` and `(O_r(M) :_l M)`.
- **Opposite duality, central rescaling, unit translation, and the lattice right-order theorem**
  (`Submodule.rightOrder_isOrder`), showing that over a Noetherian domain `R` with fraction field
  `F`, the right order of any full `R`-lattice in an `F`-algebra `E` is an `R`-order in `E`.
- **Brandt sided invertibility** `Submodule.IsSidedInvertible M`
  (`M * M.quasiInverse = O_l(M) ∧ M.quasiInverse * M = O_r(M)`), compatible-witness uniqueness,
  involutive duality on `M.quasiInverse`, Brandt's compatible product law when
  `M.rightOrder = N.leftOrder`, and sided invertibility of unit translates `u • Λ`.
- **Adelic multiplicator orders** (`TauCeti.OrderIdeles.rightOrder_lattice` and
  `TauCeti.OrderIdeles.leftOrder_leftLattice`), proving that over a Dedekind domain `A` that is not
  a field, every glued finite-idele lattice `I(α)` of a spanning `A`-subalgebra `Λ ⊆ B` has exact
  right order `Λ` (and every left lattice `I_l(α)` has exact left order `Λ`).
- **Concrete `[Nontrivial]` lattice separation witnesses** over `ℤ` and `ℚ`: the explicit unit
  translate `diag(1, 2) • M_2(ℤ)` in `M_2(ℚ)`, which is a sided-invertible `ℤ`-lattice with
  `leftOrder ≠ rightOrder`, and the index-`2` full `ℤ`-lattice `Submodule.evenSumLattice` in
  `Fin 3 → ℚ` that fails to be sided-invertible.

## Main declarations

- `Submodule.rightOrder`, `Submodule.mem_rightOrder_iff`, `Submodule.le_rightOrder_iff`,
  `Subalgebra.rightOrder_toSubmodule`, `Submodule.rightOrder_isOrder`: right order of an
  `R`-submodule, universal right-multiplier adjunction, and the lattice right-order theorem.
- `Submodule.leftColon`, `Submodule.rightColon`, `Submodule.quasiInverse`,
  `Submodule.quasiInverse_eq_rightColon_leftOrder`,
  `Submodule.quasiInverse_eq_leftColon_rightOrder`: one-sided residual colons and symmetric
  two-sided quasi-inverse.
- `Submodule.op_rightOrder`, `Submodule.op_leftOrder`, `Submodule.rightOrder_smul`,
  `Submodule.rightOrder_pointwise_smul_unit`, `Submodule.mem_leftOrder_pointwise_smul_unit_iff`,
  `Submodule.leftOrder_pointwise_smul_unit`: opposite-algebra duality, central right-regular
  rescaling, and left unit translation laws.
- `Submodule.IsSidedInvertible`, `Submodule.eq_quasiInverse_of_compatible`,
  `Submodule.isSidedInvertible_iff_exists`, `Submodule.IsSidedInvertible.quasiInverse`,
  `Submodule.IsSidedInvertible.mul`, `Submodule.leftOrder_pointwise_smul_unit_toSubmodule`,
  `Submodule.rightOrder_pointwise_smul_unit_toSubmodule`,
  `Submodule.isSidedInvertible_pointwise_smul_unit_toSubmodule`: Brandt sided invertibility,
  involutive duality, compatible multiplication, and unit translates.
- `TauCeti.OrderIdeles.rightOrder_lattice`, `TauCeti.OrderIdeles.leftOrder_leftLattice`: exact
  right and left multiplicator orders of adelically glued finite-idele lattices.
- `Submodule.isSidedInvertible_and_leftOrder_ne_rightOrder_diagTwo_matrixOrder`,
  `Submodule.exists_isLattice_isSidedInvertible_leftOrder_ne_rightOrder`,
  `Submodule.evenSumLattice`, `Submodule.isLattice_evenSumLattice`,
  `Submodule.not_isSidedInvertible_evenSumLattice`,
  `Submodule.exists_isLattice_not_isSidedInvertible`: nontrivial positive and negative lattice
  witnesses separating left/right orders and full lattices from sided-invertible lattices.
-/

public section

open scoped Pointwise TensorProduct

namespace Submodule

section Basic

variable {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E]

/-- The **right order** $\mathcal{O}_r(M) = \{x \in E \mid \forall m \in M,\, m x \in M\}$ of an
$R$-submodule $M$ of a (not necessarily commutative) $R$-algebra $E$: the largest $R$-subalgebra of
$E$ acting on $M$ by right multiplication. -/
def rightOrder (M : Submodule R E) : Subalgebra R E where
  carrier := {x | ∀ m ∈ M, m * x ∈ M}
  mul_mem' hx hy m hm := by rw [← mul_assoc]; exact hy _ (hx m hm)
  add_mem' hx hy m hm := by rw [mul_add]; exact add_mem (hx m hm) (hy m hm)
  algebraMap_mem' r m hm := by rw [← Algebra.commutes, ← Algebra.smul_def]; exact M.smul_mem r hm

/-- Underlying set characterization of `Submodule.rightOrder`. -/
theorem rightOrder_def (M : Submodule R E) :
    (M.rightOrder : Set E) = {x | ∀ m ∈ M, m * x ∈ M} := by rfl

/-- An element $x \in E$ belongs to `M.rightOrder` if and only if $m x \in M$ for every
$m \in M$. -/
@[simp, grind =]
theorem mem_rightOrder_iff {M : Submodule R E} {x : E} :
    x ∈ M.rightOrder ↔ ∀ m ∈ M, m * x ∈ M := Iff.rfl

/-- Universal Galois adjunction for the right order: an $R$-subalgebra $\Lambda \subseteq E$ lies
in `M.rightOrder` if and only if $M \cdot \Lambda \le M$. -/
theorem le_rightOrder_iff {Λ : Subalgebra R E} {M : Submodule R E} :
    Λ ≤ M.rightOrder ↔ M * Subalgebra.toSubmodule Λ ≤ M := by
  rw [mul_le]
  exact ⟨fun h m hm x hx ↦ mem_rightOrder_iff.1 (h hx) m hm,
    fun h x hx ↦ mem_rightOrder_iff.2 fun m hm ↦ h m hm x hx⟩

/-- Right multiplication of an $R$-submodule $M$ by its right order stays inside $M$. -/
theorem mul_rightOrder_le (M : Submodule R E) :
    M * Subalgebra.toSubmodule M.rightOrder ≤ M := le_rightOrder_iff.1 le_rfl

/-- Right multiplication of an $R$-submodule $M$ by its right order equals $M$. -/
theorem mul_rightOrder_eq (M : Submodule R E) :
    M * Subalgebra.toSubmodule M.rightOrder = M :=
  le_antisymm M.mul_rightOrder_le fun m hm ↦ by
    simpa only [mul_one] using
      mul_mem_mul hm ((Subalgebra.mem_toSubmodule _).2 M.rightOrder.one_mem)

/-- Left multiplication of an $R$-submodule $M$ by its left order equals $M$. -/
theorem leftOrder_mul_eq (M : Submodule R E) :
    Subalgebra.toSubmodule M.leftOrder * M = M :=
  le_antisymm (le_leftOrder_iff.1 le_rfl) fun m hm ↦ by
    simpa only [one_mul] using mul_mem_mul ((Subalgebra.mem_toSubmodule _).2 M.leftOrder.one_mem) hm

/-- The **left residual colon** $(M :_\ell N) = \{x \in E \mid \forall n \in N,\, x n \in M\}$ of
two $R$-submodules $M, N \subseteq E$. -/
def leftColon (M N : Submodule R E) : Submodule R E where
  carrier := {x | ∀ n ∈ N, x * n ∈ M}
  add_mem' hx hy n hn := by rw [add_mul]; exact add_mem (hx n hn) (hy n hn)
  zero_mem' := by simp
  smul_mem' r _ hx n hn := by rw [smul_mul_assoc]; exact M.smul_mem r (hx n hn)

/-- Underlying set characterization of `Submodule.leftColon`. -/
theorem leftColon_def (M N : Submodule R E) :
    (M.leftColon N : Set E) = {x | ∀ n ∈ N, x * n ∈ M} := by rfl

/-- Membership characterization for `Submodule.leftColon`. -/
@[simp, grind =]
theorem mem_leftColon_iff {M N : Submodule R E} {x : E} :
    x ∈ M.leftColon N ↔ ∀ n ∈ N, x * n ∈ M := Iff.rfl

/-- Left residual Galois adjunction: $P \le (M :_\ell N)$ if and only if $P \cdot N \le M$. -/
theorem le_leftColon_iff {P M N : Submodule R E} :
    P ≤ M.leftColon N ↔ P * N ≤ M := by
  rw [mul_le]
  exact ⟨fun h p hp n hn ↦ mem_leftColon_iff.1 (h hp) n hn,
    fun h p hp ↦ mem_leftColon_iff.2 fun n hn ↦ h p hp n hn⟩

/-- Evaluation law $(M :_\ell N) \cdot N \le M$ for the left residual colon. -/
theorem leftColon_mul_le (M N : Submodule R E) :
    M.leftColon N * N ≤ M := le_leftColon_iff.1 le_rfl

/-- As $R$-submodules of $E$, the left order $\mathcal{O}_\ell(M)$ coincides with the self-colon
$(M :_\ell M)$. -/
theorem toSubmodule_leftOrder_eq_leftColon_self (M : Submodule R E) :
    Subalgebra.toSubmodule M.leftOrder = M.leftColon M := by ext x; simp

/-- The **right residual colon** $(M :_r N) = \{x \in E \mid \forall n \in N,\, n x \in M\}$ of
two $R$-submodules $M, N \subseteq E$. -/
def rightColon (M N : Submodule R E) : Submodule R E where
  carrier := {x | ∀ n ∈ N, n * x ∈ M}
  add_mem' hx hy n hn := by rw [mul_add]; exact add_mem (hx n hn) (hy n hn)
  zero_mem' := by simp
  smul_mem' r _ hx n hn := by rw [mul_smul_comm]; exact M.smul_mem r (hx n hn)

/-- Underlying set characterization of `Submodule.rightColon`. -/
theorem rightColon_def (M N : Submodule R E) :
    (M.rightColon N : Set E) = {x | ∀ n ∈ N, n * x ∈ M} := by rfl

/-- Membership characterization for `Submodule.rightColon`. -/
@[simp, grind =]
theorem mem_rightColon_iff {M N : Submodule R E} {x : E} :
    x ∈ M.rightColon N ↔ ∀ n ∈ N, n * x ∈ M := Iff.rfl

/-- Right residual Galois adjunction: $P \le (M :_r N)$ if and only if $N \cdot P \le M$. -/
theorem le_rightColon_iff {P M N : Submodule R E} :
    P ≤ M.rightColon N ↔ N * P ≤ M := by
  rw [mul_le]
  exact ⟨fun h n hn p hp ↦ mem_rightColon_iff.1 (h hp) n hn,
    fun h p hp ↦ mem_rightColon_iff.2 fun n hn ↦ h n hn p hp⟩

/-- Evaluation law $N \cdot (M :_r N) \le M$ for the right residual colon. -/
theorem mul_rightColon_le (M N : Submodule R E) :
    N * M.rightColon N ≤ M := le_rightColon_iff.1 le_rfl

/-- As $R$-submodules of $E$, the right order $\mathcal{O}_r(M)$ coincides with the self-colon
$(M :_r M)$. -/
theorem toSubmodule_rightOrder_eq_rightColon_self (M : Submodule R E) :
    Subalgebra.toSubmodule M.rightOrder = M.rightColon M := by ext x; simp

/-- The **two-sided quasi-inverse**
$M^\vee = \{x \in E \mid \forall m \in M,\, \forall m' \in M,\, m x m' \in M\}$ of an
$R$-submodule $M \subseteq E$. -/
def quasiInverse (M : Submodule R E) : Submodule R E where
  carrier := {x | ∀ m ∈ M, ∀ m' ∈ M, m * x * m' ∈ M}
  add_mem' hx hy m hm m' hm' := by
    rw [mul_add, add_mul]; exact add_mem (hx m hm m' hm') (hy m hm m' hm')
  zero_mem' := by simp
  smul_mem' r _ hx m hm m' hm' := by
    rw [mul_smul_comm, smul_mul_assoc]; exact M.smul_mem r (hx m hm m' hm')

/-- Underlying set characterization of `Submodule.quasiInverse`. -/
theorem quasiInverse_def (M : Submodule R E) :
    (M.quasiInverse : Set E) = {x | ∀ m ∈ M, ∀ m' ∈ M, m * x * m' ∈ M} := by rfl

/-- Membership characterization for `Submodule.quasiInverse`. -/
@[simp, grind =]
theorem mem_quasiInverse_iff {M : Submodule R E} {x : E} :
    x ∈ M.quasiInverse ↔ ∀ m ∈ M, ∀ m' ∈ M, m * x * m' ∈ M := Iff.rfl

/-- The quasi-inverse $M^\vee$ coincides with the right residual colon
$(\mathcal{O}_\ell(M) :_r M)$. -/
theorem quasiInverse_eq_rightColon_leftOrder (M : Submodule R E) :
    M.quasiInverse = (Subalgebra.toSubmodule M.leftOrder).rightColon M := by ext x; simp

/-- The quasi-inverse $M^\vee$ coincides with the left residual colon
$(\mathcal{O}_r(M) :_\ell M)$. -/
theorem quasiInverse_eq_leftColon_rightOrder (M : Submodule R E) :
    M.quasiInverse = (Subalgebra.toSubmodule M.rightOrder).leftColon M := by
  ext x
  simp only [mem_quasiInverse_iff, mem_leftColon_iff, Subalgebra.mem_toSubmodule,
    mem_rightOrder_iff, ← mul_assoc]
  exact ⟨fun h m hm m' hm' ↦ h m' hm' m hm, fun h m' hm' m hm ↦ h m hm m' hm'⟩

/-- Multiplying $M$ on the right by its quasi-inverse lands in $\mathcal{O}_\ell(M)$. -/
theorem mul_quasiInverse_le_leftOrder (M : Submodule R E) :
    M * M.quasiInverse ≤ Subalgebra.toSubmodule M.leftOrder := by
  rw [quasiInverse_eq_rightColon_leftOrder]
  exact mul_rightColon_le _ _

/-- Multiplying $M$ on the left by its quasi-inverse lands in $\mathcal{O}_r(M)$. -/
theorem quasiInverse_mul_le_rightOrder (M : Submodule R E) :
    M.quasiInverse * M ≤ Subalgebra.toSubmodule M.rightOrder := by
  rw [quasiInverse_eq_leftColon_rightOrder]
  exact leftColon_mul_le _ _

/-- Every left multiplier of $M$ acts as a right multiplier on $M^\vee$:
$\mathcal{O}_\ell(M) \le \mathcal{O}_r(M^\vee)$. -/
theorem leftOrder_le_rightOrder_quasiInverse (M : Submodule R E) :
    M.leftOrder ≤ M.quasiInverse.rightOrder := by
  intro a ha
  rw [mem_rightOrder_iff]
  intro x hx
  rw [mem_quasiInverse_iff]
  intro m hm m' hm'
  have hmem := mem_quasiInverse_iff.1 hx m hm (a * m') (mem_leftOrder_iff.1 ha m' hm')
  simpa only [mul_assoc] using hmem

/-- Every right multiplier of $M$ acts as a left multiplier on $M^\vee$:
$\mathcal{O}_r(M) \le \mathcal{O}_\ell(M^\vee)$. -/
theorem rightOrder_le_leftOrder_quasiInverse (M : Submodule R E) :
    M.rightOrder ≤ M.quasiInverse.leftOrder := by
  intro b hb
  rw [mem_leftOrder_iff]
  intro x hx
  rw [mem_quasiInverse_iff]
  intro m hm m' hm'
  have hmem := mem_quasiInverse_iff.1 hx (m * b) (mem_rightOrder_iff.1 hb m hm) m' hm'
  simpa only [mul_assoc] using hmem

/-- Double-dual inclusion $M \le (M^\vee)^\vee$ for the two-sided quasi-inverse. -/
theorem le_quasiInverse_quasiInverse (M : Submodule R E) :
    M ≤ M.quasiInverse.quasiInverse := by
  intro m hm
  rw [mem_quasiInverse_iff]
  intro x hx y hy
  rw [mem_quasiInverse_iff]
  intro m₁ hm₁ m₂ hm₂
  have h₁ : m₁ * x * m ∈ M := mem_quasiInverse_iff.1 hx m₁ hm₁ m hm
  have h₂ : (m₁ * x * m) * y * m₂ ∈ M := mem_quasiInverse_iff.1 hy _ h₁ m₂ hm₂
  simpa only [mul_assoc] using h₂

/-- Opposite-algebra duality for right orders: carrying $M \subseteq E$ to $E^{\mathrm{op}}$ sends
$(\mathcal{O}_r(M))^{\mathrm{op}}$ to the left order of $\mathrm{op}(M)$. -/
theorem op_rightOrder (M : Submodule R E) :
    M.rightOrder.op =
      (M.map (MulOpposite.opLinearEquiv R : E ≃ₗ[R] Eᵐᵒᵖ).toLinearMap).leftOrder := by
  have hop : ∀ a : E, (MulOpposite.opLinearEquiv R : E ≃ₗ[R] Eᵐᵒᵖ) a = MulOpposite.op a :=
    fun _ ↦ by simp
  ext y
  simp only [Subalgebra.mem_op, mem_rightOrder_iff, mem_leftOrder_iff, mem_map,
    LinearEquiv.coe_coe, hop]
  refine ⟨?_, fun hy m hm ↦ ?_⟩
  · rintro hy _ ⟨m, hm, rfl⟩
    exact ⟨m * y.unop, hy m hm, rfl⟩
  obtain ⟨m', hm', heq⟩ := hy (MulOpposite.op m) ⟨m, hm, rfl⟩
  exact (MulOpposite.op_injective heq) ▸ hm'

/-- Opposite-algebra duality for left orders: carrying $M \subseteq E$ to $E^{\mathrm{op}}$ sends
$(\mathcal{O}_\ell(M))^{\mathrm{op}}$ to the right order of $\mathrm{op}(M)$. -/
theorem op_leftOrder (M : Submodule R E) :
    M.leftOrder.op =
      (M.map (MulOpposite.opLinearEquiv R : E ≃ₗ[R] Eᵐᵒᵖ).toLinearMap).rightOrder := by
  have hop : ∀ a : E, (MulOpposite.opLinearEquiv R : E ≃ₗ[R] Eᵐᵒᵖ) a = MulOpposite.op a :=
    fun _ ↦ by simp
  ext y
  simp only [Subalgebra.mem_op, mem_leftOrder_iff, mem_rightOrder_iff, mem_map,
    LinearEquiv.coe_coe, hop]
  refine ⟨?_, fun hy m hm ↦ ?_⟩
  · rintro hy _ ⟨m, hm, rfl⟩
    exact ⟨y.unop * m, hy m hm, rfl⟩
  obtain ⟨m', hm', heq⟩ := hy (MulOpposite.op m) ⟨m, hm, rfl⟩
  exact (MulOpposite.op_injective heq) ▸ hm'

/-- Rescaling an $R$-submodule $M$ by a central right-regular element $a \in Z(E)$ preserves its
right order: $\mathcal{O}_r(a \cdot M) = \mathcal{O}_r(M)$. -/
theorem rightOrder_smul (M : Submodule R E) {a : E} (ha : IsRightRegular a)
    (hc : a ∈ Set.center E) : (a • M).rightOrder = M.rightOrder := by
  have hmem {y : E} : a * y ∈ a • M ↔ y ∈ M := by
    refine ⟨fun h ↦ ?_, smul_mem_pointwise_smul y a M⟩
    obtain ⟨m, hm, hmy⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 h
    rw [smul_eq_mul, ← Semigroup.mem_center_iff.1 hc m, ← Semigroup.mem_center_iff.1 hc y] at hmy
    exact ha hmy ▸ hm
  ext x
  simp only [mem_rightOrder_iff]
  refine ⟨fun hx m hm ↦ ?_, fun hx z hz ↦ ?_⟩
  · rw [← hmem, ← mul_assoc]
    exact hx _ (smul_mem_pointwise_smul m a M hm)
  · obtain ⟨m, hm, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 hz
    rw [smul_eq_mul, mul_assoc]
    exact smul_mem_pointwise_smul (m * x) a M (hx m hm)

/-- Left translation by an ambient unit $u \in E^\times$ leaves the right order unchanged:
$\mathcal{O}_r(u M) = \mathcal{O}_r(M)$. -/
@[simp]
theorem rightOrder_pointwise_smul_unit (u : Eˣ) (M : Submodule R E) :
    (u • M).rightOrder = M.rightOrder := by
  ext x
  simp only [mem_rightOrder_iff]
  refine ⟨fun hx m hm ↦ ?_, fun hx z hz ↦ ?_⟩
  · have h₁ := hx ((u : E) * m) (smul_mem_pointwise_smul m u M hm)
    have h₂ := (mem_pointwise_smul_iff_inv_smul_mem (N := M) (g := u)).1 h₁
    simpa only [Units.smul_def, smul_eq_mul, mul_assoc, Units.inv_mul_cancel_left] using h₂
  · have hz' : (↑u⁻¹ : E) * z ∈ M := by
      simpa only [Units.smul_def, smul_eq_mul] using
        (mem_pointwise_smul_iff_inv_smul_mem (N := M) (g := u)).1 hz
    have h₁ := hx _ hz'
    refine (mem_pointwise_smul_iff_inv_smul_mem (N := M) (g := u)).2 ?_
    simpa only [Units.smul_def, smul_eq_mul, mul_assoc] using h₁

/-- Membership in the left order of a left unit translate $u M$ is tested by conjugating back by
$u$: $x \in \mathcal{O}_\ell(u M) \iff u^{-1} x u \in \mathcal{O}_\ell(M)$. -/
@[grind =]
theorem mem_leftOrder_pointwise_smul_unit_iff {u : Eˣ} {M : Submodule R E} {x : E} :
    x ∈ (u • M).leftOrder ↔ ↑u⁻¹ * x * (u : E) ∈ M.leftOrder := by
  simp only [mem_leftOrder_iff]
  refine ⟨fun hx m hm ↦ ?_, fun hx z hz ↦ ?_⟩
  · have h₁ := hx ((u : E) * m) (smul_mem_pointwise_smul m u M hm)
    have h₂ := (mem_pointwise_smul_iff_inv_smul_mem (N := M) (g := u)).1 h₁
    simpa only [Units.smul_def, smul_eq_mul, mul_assoc] using h₂
  · have hz' : (↑u⁻¹ : E) * z ∈ M := by
      simpa only [Units.smul_def, smul_eq_mul] using
        (mem_pointwise_smul_iff_inv_smul_mem (N := M) (g := u)).1 hz
    have h₁ := hx _ hz'
    refine (mem_pointwise_smul_iff_inv_smul_mem (N := M) (g := u)).2 ?_
    simpa only [Units.smul_def, smul_eq_mul, mul_assoc, Units.mul_inv_cancel_left] using h₁

/-- Left translation of $M$ by $u \in E^\times$ conjugates its left order:
$x \in \mathcal{O}_\ell(u M)$ if and only if $x = u y u^{-1}$ for some
$y \in \mathcal{O}_\ell(M)$. -/
theorem exists_mem_leftOrder_conj_eq {u : Eˣ} {M : Submodule R E} {x : E} :
    x ∈ (u • M).leftOrder ↔ ∃ y ∈ M.leftOrder, (u : E) * y * ↑u⁻¹ = x := by
  rw [mem_leftOrder_pointwise_smul_unit_iff]
  refine ⟨fun hx ↦ ⟨↑u⁻¹ * x * (u : E), hx, ?_⟩, ?_⟩
  · simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  · rintro ⟨y, hy, rfl⟩
    simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using hy

/-- Left translation of an $R$-submodule $M \subseteq E$ by an ambient unit $u \in E^\times$
conjugates its left order:
$\mathcal{O}_\ell(u M) = \mathrm{conj}_R(u)(\mathcal{O}_\ell(M))$. -/
theorem leftOrder_pointwise_smul_unit (u : Eˣ) (M : Submodule R E) :
    (u • M).leftOrder = M.leftOrder.map (PaperLib.Units.conjAlgEquiv R u).toAlgHom := by
  ext x
  rw [exists_mem_leftOrder_conj_eq, Subalgebra.mem_map]
  simp only [AlgEquiv.coe_toAlgHom, PaperLib.Units.conjAlgEquiv_apply]

end Basic

section Commutative

variable {R E : Type*} [CommSemiring R] [CommSemiring E] [Algebra R E]

/-- In a commutative $R$-algebra $E$, right and left orders coincide:
$\mathcal{O}_r(M) = \mathcal{O}_\ell(M)$. -/
theorem rightOrder_eq_leftOrder (M : Submodule R E) :
    M.rightOrder = M.leftOrder := by ext x; simp [mul_comm]

/-- In a commutative $R$-algebra $E$, left and right residual colons coincide:
$(M :_\ell N) = (M :_r N)$. -/
theorem leftColon_eq_rightColon (M N : Submodule R E) :
    M.leftColon N = M.rightColon N := by ext x; simp [mul_comm]

end Commutative

section IsOrder

variable {R F E : Type*} [CommRing R] [IsNoetherianRing R] [Field F] [Ring E] [Algebra R F]
  [IsFractionRing R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]

/-- **The right order of a lattice is an order.** Over a Noetherian commutative ring $R$ with
fraction field $F$, the right order $\mathcal{O}_r(M)$ of a full $R$-lattice $M$ in an $F$-algebra
$E$ is an $R$-order in $E$ over $F$. -/
theorem rightOrder_isOrder (M : Submodule R E) [M.IsFullLattice F] :
    TauCeti.IntegralOrder.IsOrder F M.rightOrder := by
  have hlat : (M.map ((MulOpposite.opLinearEquiv F : E ≃ₗ[F] Eᵐᵒᵖ).toLinearMap.restrictScalars
      R)).IsFullLattice F :=
    M.isFullLattice_map (MulOpposite.opLinearEquiv F : E ≃ₗ[F] Eᵐᵒᵖ).toLinearMap
      (MulOpposite.opLinearEquiv F).surjective
  have hmap : M.map ((MulOpposite.opLinearEquiv F : E ≃ₗ[F] Eᵐᵒᵖ).toLinearMap.restrictScalars R) =
      M.map (MulOpposite.opLinearEquiv R : E ≃ₗ[R] Eᵐᵒᵖ).toLinearMap := rfl
  rw [hmap] at hlat
  rw [← TauCeti.IntegralOrder.isOrder_op_iff, op_rightOrder]
  exact leftOrder_isOrder _

end IsOrder

end Submodule

namespace Subalgebra

variable {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E]

/-- **The right order of a subalgebra is itself.** Viewing an $R$-subalgebra $\Lambda \subseteq E$
as an $R$-submodule, $\mathcal{O}_r(\Lambda) = \Lambda$. -/
@[simp]
theorem rightOrder_toSubmodule (Λ : Subalgebra R E) :
    (toSubmodule Λ).rightOrder = Λ :=
  le_antisymm (fun x hx ↦ by simpa using Submodule.mem_rightOrder_iff.1 hx 1 Λ.one_mem)
    fun _ hx _ hm ↦ Λ.mul_mem hm hx

end Subalgebra

namespace Submodule

section SidedInvertible

variable {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E]

/-- An $R$-submodule $M \subseteq E$ is **sided-invertible** (or **Brandt-invertible**) if
$M \cdot M^\vee = \mathcal{O}_\ell(M)$ and $M^\vee \cdot M = \mathcal{O}_r(M)$ as $R$-submodules of
$E$. -/
def IsSidedInvertible (M : Submodule R E) : Prop :=
  M * M.quasiInverse = Subalgebra.toSubmodule M.leftOrder ∧
    M.quasiInverse * M = Subalgebra.toSubmodule M.rightOrder

/-- Definitional equality for `Submodule.IsSidedInvertible`. -/
theorem isSidedInvertible_def (M : Submodule R E) :
    M.IsSidedInvertible =
      (M * M.quasiInverse = Subalgebra.toSubmodule M.leftOrder ∧
        M.quasiInverse * M = Subalgebra.toSubmodule M.rightOrder) := by rfl

/-- Unfolding equivalence for `Submodule.IsSidedInvertible`. -/
@[grind =]
theorem isSidedInvertible_iff {M : Submodule R E} :
    M.IsSidedInvertible ↔
      M * M.quasiInverse = Subalgebra.toSubmodule M.leftOrder ∧
        M.quasiInverse * M = Subalgebra.toSubmodule M.rightOrder := Iff.rfl

/-- For a sided-invertible submodule $M$, $M \cdot M^\vee = \mathcal{O}_\ell(M)$. -/
theorem IsSidedInvertible.mul_quasiInverse {M : Submodule R E} (hM : M.IsSidedInvertible) :
    M * M.quasiInverse = Subalgebra.toSubmodule M.leftOrder := hM.1

/-- For a sided-invertible submodule $M$, $M^\vee \cdot M = \mathcal{O}_r(M)$. -/
theorem IsSidedInvertible.quasiInverse_mul {M : Submodule R E} (hM : M.IsSidedInvertible) :
    M.quasiInverse * M = Subalgebra.toSubmodule M.rightOrder := hM.2

/-- **Uniqueness of compatible inverse submodules.** Any $R$-submodule $N' \subseteq E$ satisfying
$\mathcal{O}_\ell(M) \le \mathcal{O}_r(N')$, $M \cdot N' \le \mathcal{O}_\ell(M)$, and
$\mathcal{O}_r(M) \le N' \cdot M$ necessarily equals $M^\vee$. -/
theorem eq_quasiInverse_of_compatible {M N' : Submodule R E}
    (hord : M.leftOrder ≤ N'.rightOrder)
    (hmul₁ : M * N' ≤ Subalgebra.toSubmodule M.leftOrder)
    (hmul₂ : Subalgebra.toSubmodule M.rightOrder ≤ N' * M) :
    N' = M.quasiInverse := by
  refine le_antisymm ?_ ?_
  · rw [quasiInverse_eq_rightColon_leftOrder, le_rightColon_iff]
    exact hmul₁
  · calc M.quasiInverse
        = 1 * M.quasiInverse := (one_mul _).symm
      _ ≤ Subalgebra.toSubmodule M.rightOrder * M.quasiInverse :=
          mul_le_mul_left (one_le.2 ((Subalgebra.mem_toSubmodule _).2 M.rightOrder.one_mem)) _
      _ ≤ (N' * M) * M.quasiInverse := mul_le_mul_left hmul₂ _
      _ = N' * (M * M.quasiInverse) := mul_assoc _ _ _
      _ ≤ N' * Subalgebra.toSubmodule M.leftOrder :=
          mul_le_mul_right M.mul_quasiInverse_le_leftOrder _
      _ ≤ N' * Subalgebra.toSubmodule N'.rightOrder :=
          mul_le_mul_right (Subalgebra.toSubmodule.monotone hord) _
      _ ≤ N' := N'.mul_rightOrder_le

/-- An $R$-submodule $M \subseteq E$ is sided-invertible if and only if there exists a compatible
witness $N' \subseteq E$ with $\mathcal{O}_\ell(M) \le \mathcal{O}_r(N')$,
$M \cdot N' = \mathcal{O}_\ell(M)$, and $N' \cdot M = \mathcal{O}_r(M)$. -/
theorem isSidedInvertible_iff_exists {M : Submodule R E} :
    M.IsSidedInvertible ↔
      ∃ N' : Submodule R E, M.leftOrder ≤ N'.rightOrder ∧
        M * N' = Subalgebra.toSubmodule M.leftOrder ∧
        N' * M = Subalgebra.toSubmodule M.rightOrder := by
  refine ⟨fun hM ↦ ⟨M.quasiInverse, M.leftOrder_le_rightOrder_quasiInverse, hM.1, hM.2⟩, ?_⟩
  rintro ⟨N', hord, h₁, h₂⟩
  rcases eq_quasiInverse_of_compatible hord h₁.le h₂.ge with rfl
  exact ⟨h₁, h₂⟩

/-- For a sided-invertible submodule $M$, the left order of $M^\vee$ equals the right order of
$M$: $\mathcal{O}_\ell(M^\vee) = \mathcal{O}_r(M)$. -/
theorem IsSidedInvertible.leftOrder_quasiInverse {M : Submodule R E}
    (hM : M.IsSidedInvertible) : M.quasiInverse.leftOrder = M.rightOrder := by
  refine le_antisymm ?_ M.rightOrder_le_leftOrder_quasiInverse
  have hle : Subalgebra.toSubmodule M.quasiInverse.leftOrder * Subalgebra.toSubmodule M.rightOrder ≤
      Subalgebra.toSubmodule M.rightOrder := by
    calc Subalgebra.toSubmodule M.quasiInverse.leftOrder * Subalgebra.toSubmodule M.rightOrder
        = Subalgebra.toSubmodule M.quasiInverse.leftOrder * (M.quasiInverse * M) := by
            rw [hM.quasiInverse_mul]
      _ = (Subalgebra.toSubmodule M.quasiInverse.leftOrder * M.quasiInverse) * M :=
            (mul_assoc _ _ _).symm
      _ ≤ M.quasiInverse * M := mul_le_mul_left (le_leftOrder_iff.1 le_rfl) _
      _ = Subalgebra.toSubmodule M.rightOrder := hM.quasiInverse_mul
  intro x hx
  have hmem := hle (mul_mem_mul ((Subalgebra.mem_toSubmodule _).2 hx)
    ((Subalgebra.mem_toSubmodule _).2 M.rightOrder.one_mem))
  simpa only [mul_one, Subalgebra.mem_toSubmodule] using hmem

/-- For a sided-invertible submodule $M$, the right order of $M^\vee$ equals the left order of
$M$: $\mathcal{O}_r(M^\vee) = \mathcal{O}_\ell(M)$. -/
theorem IsSidedInvertible.rightOrder_quasiInverse {M : Submodule R E}
    (hM : M.IsSidedInvertible) : M.quasiInverse.rightOrder = M.leftOrder := by
  refine le_antisymm ?_ M.leftOrder_le_rightOrder_quasiInverse
  have hle : Subalgebra.toSubmodule M.leftOrder * Subalgebra.toSubmodule M.quasiInverse.rightOrder ≤
      Subalgebra.toSubmodule M.leftOrder := by
    calc Subalgebra.toSubmodule M.leftOrder * Subalgebra.toSubmodule M.quasiInverse.rightOrder
        = (M * M.quasiInverse) * Subalgebra.toSubmodule M.quasiInverse.rightOrder := by
            rw [hM.mul_quasiInverse]
      _ = M * (M.quasiInverse * Subalgebra.toSubmodule M.quasiInverse.rightOrder) :=
            mul_assoc _ _ _
      _ ≤ M * M.quasiInverse := mul_le_mul_right M.quasiInverse.mul_rightOrder_le _
      _ = Subalgebra.toSubmodule M.leftOrder := hM.mul_quasiInverse
  intro x hx
  have hmem := hle (mul_mem_mul ((Subalgebra.mem_toSubmodule _).2 M.leftOrder.one_mem)
    ((Subalgebra.mem_toSubmodule _).2 hx))
  simpa only [one_mul, Subalgebra.mem_toSubmodule] using hmem

/-- Taking the quasi-inverse is involutive on sided-invertible submodules: $(M^\vee)^\vee = M$. -/
theorem IsSidedInvertible.quasiInverse_quasiInverse {M : Submodule R E}
    (hM : M.IsSidedInvertible) : M.quasiInverse.quasiInverse = M :=
  (eq_quasiInverse_of_compatible (M := M.quasiInverse) (N' := M) hM.leftOrder_quasiInverse.le
    (by rw [hM.quasiInverse_mul, hM.leftOrder_quasiInverse])
    (by rw [hM.rightOrder_quasiInverse, hM.mul_quasiInverse])).symm

/-- The quasi-inverse $M^\vee$ of a sided-invertible submodule $M$ is itself sided-invertible. -/
theorem IsSidedInvertible.quasiInverse {M : Submodule R E} (hM : M.IsSidedInvertible) :
    M.quasiInverse.IsSidedInvertible :=
  ⟨by rw [hM.quasiInverse_quasiInverse, hM.leftOrder_quasiInverse, hM.quasiInverse_mul],
    by rw [hM.quasiInverse_quasiInverse, hM.rightOrder_quasiInverse, hM.mul_quasiInverse]⟩

/-- **Brandt left-order law for compatible products.** If $N$ is sided-invertible and compatible
with $M$ via $\mathcal{O}_r(M) = \mathcal{O}_\ell(N)$, then
$\mathcal{O}_\ell(M \cdot N) = \mathcal{O}_\ell(M)$. -/
theorem IsSidedInvertible.leftOrder_mul {M N : Submodule R E} (hN : N.IsSidedInvertible)
    (hcomp : M.rightOrder = N.leftOrder) : (M * N).leftOrder = M.leftOrder := by
  refine le_antisymm ?_ ?_
  · rw [le_leftOrder_iff]
    calc Subalgebra.toSubmodule (M * N).leftOrder * M
        = Subalgebra.toSubmodule (M * N).leftOrder * (M * Subalgebra.toSubmodule M.rightOrder) := by
            rw [M.mul_rightOrder_eq]
      _ = Subalgebra.toSubmodule (M * N).leftOrder * (M * (N * N.quasiInverse)) := by
            rw [hcomp, ← hN.mul_quasiInverse]
      _ = (Subalgebra.toSubmodule (M * N).leftOrder * (M * N)) * N.quasiInverse := by
            simp only [mul_assoc]
      _ ≤ (M * N) * N.quasiInverse := mul_le_mul_left (le_leftOrder_iff.1 le_rfl) _
      _ = M * (N * N.quasiInverse) := mul_assoc _ _ _
      _ = M * Subalgebra.toSubmodule M.rightOrder := by rw [hN.mul_quasiInverse, ← hcomp]
      _ = M := M.mul_rightOrder_eq
  · rw [le_leftOrder_iff, ← mul_assoc, M.leftOrder_mul_eq]

/-- **Brandt right-order law for compatible products.** If $M$ is sided-invertible and compatible
with $N$ via $\mathcal{O}_r(M) = \mathcal{O}_\ell(N)$, then
$\mathcal{O}_r(M \cdot N) = \mathcal{O}_r(N)$. -/
theorem IsSidedInvertible.rightOrder_mul {M N : Submodule R E} (hM : M.IsSidedInvertible)
    (hcomp : M.rightOrder = N.leftOrder) : (M * N).rightOrder = N.rightOrder := by
  refine le_antisymm ?_ ?_
  · rw [le_rightOrder_iff]
    calc N * Subalgebra.toSubmodule (M * N).rightOrder
        = (Subalgebra.toSubmodule N.leftOrder * N) * Subalgebra.toSubmodule (M * N).rightOrder := by
            rw [N.leftOrder_mul_eq]
      _ = ((M.quasiInverse * M) * N) * Subalgebra.toSubmodule (M * N).rightOrder := by
            rw [← hcomp, ← hM.quasiInverse_mul]
      _ = M.quasiInverse * ((M * N) * Subalgebra.toSubmodule (M * N).rightOrder) := by
            simp only [mul_assoc]
      _ ≤ M.quasiInverse * (M * N) := mul_le_mul_right (M * N).mul_rightOrder_le _
      _ = (M.quasiInverse * M) * N := (mul_assoc _ _ _).symm
      _ = Subalgebra.toSubmodule N.leftOrder * N := by rw [hM.quasiInverse_mul, hcomp]
      _ = N := N.leftOrder_mul_eq
  · rw [le_rightOrder_iff, mul_assoc, N.mul_rightOrder_eq]

private theorem compatible_mul_quasiInverse_left {M N : Submodule R E}
    (hM : M.IsSidedInvertible) (hN : N.IsSidedInvertible) (hcomp : M.rightOrder = N.leftOrder) :
    (M * N) * (N.quasiInverse * M.quasiInverse) = Subalgebra.toSubmodule (M * N).leftOrder := by
  calc (M * N) * (N.quasiInverse * M.quasiInverse)
      = (M * (N * N.quasiInverse)) * M.quasiInverse := by simp only [mul_assoc]
    _ = (M * Subalgebra.toSubmodule M.rightOrder) * M.quasiInverse := by
          rw [hN.mul_quasiInverse, ← hcomp]
    _ = M * M.quasiInverse := by rw [M.mul_rightOrder_eq]
    _ = Subalgebra.toSubmodule M.leftOrder := hM.mul_quasiInverse
    _ = Subalgebra.toSubmodule (M * N).leftOrder := by rw [hN.leftOrder_mul hcomp]

private theorem compatible_mul_quasiInverse_right {M N : Submodule R E}
    (hM : M.IsSidedInvertible) (hN : N.IsSidedInvertible) (hcomp : M.rightOrder = N.leftOrder) :
    (N.quasiInverse * M.quasiInverse) * (M * N) = Subalgebra.toSubmodule (M * N).rightOrder := by
  calc (N.quasiInverse * M.quasiInverse) * (M * N)
      = N.quasiInverse * ((M.quasiInverse * M) * N) := by simp only [mul_assoc]
    _ = N.quasiInverse * (Subalgebra.toSubmodule N.leftOrder * N) := by
          rw [hM.quasiInverse_mul, hcomp]
    _ = N.quasiInverse * N := by rw [N.leftOrder_mul_eq]
    _ = Subalgebra.toSubmodule N.rightOrder := hN.quasiInverse_mul
    _ = Subalgebra.toSubmodule (M * N).rightOrder := by rw [hM.rightOrder_mul hcomp]

/-- **Brandt inverse law for compatible products.** If $M$ and $N$ are sided-invertible with
$\mathcal{O}_r(M) = \mathcal{O}_\ell(N)$, then $(M \cdot N)^\vee = N^\vee \cdot M^\vee$. -/
theorem IsSidedInvertible.quasiInverse_mul_eq {M N : Submodule R E}
    (hM : M.IsSidedInvertible) (hN : N.IsSidedInvertible) (hcomp : M.rightOrder = N.leftOrder) :
    (M * N).quasiInverse = N.quasiInverse * M.quasiInverse := by
  refine (eq_quasiInverse_of_compatible ?_
    (compatible_mul_quasiInverse_left hM hN hcomp).le
    (compatible_mul_quasiInverse_right hM hN hcomp).ge).symm
  rw [le_rightOrder_iff, hN.leftOrder_mul hcomp, ← hM.rightOrder_quasiInverse, mul_assoc,
    M.quasiInverse.mul_rightOrder_eq]

/-- **Brandt compatible product law.** If $M$ and $N$ are sided-invertible with
$\mathcal{O}_r(M) = \mathcal{O}_\ell(N)$, then $M \cdot N$ is sided-invertible. -/
theorem IsSidedInvertible.mul {M N : Submodule R E}
    (hM : M.IsSidedInvertible) (hN : N.IsSidedInvertible) (hcomp : M.rightOrder = N.leftOrder) :
    (M * N).IsSidedInvertible := by
  rw [isSidedInvertible_iff, hM.quasiInverse_mul_eq hN hcomp]
  exact ⟨compatible_mul_quasiInverse_left hM hN hcomp,
    compatible_mul_quasiInverse_right hM hN hcomp⟩

/-- The quasi-inverse of an $R$-subalgebra $\Lambda \subseteq E$, viewed as an $R$-submodule, is
$\Lambda$ itself. -/
@[simp]
theorem quasiInverse_toSubmodule (Λ : Subalgebra R E) :
    (Subalgebra.toSubmodule Λ).quasiInverse = Subalgebra.toSubmodule Λ := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx m hm m' hm' ↦ Λ.mul_mem (Λ.mul_mem hm hx) hm')
  simpa using mem_quasiInverse_iff.1 hx 1 Λ.one_mem 1 Λ.one_mem

/-- Every $R$-subalgebra $\Lambda \subseteq E$, viewed as an $R$-submodule, is sided-invertible. -/
@[simp]
theorem isSidedInvertible_toSubmodule (Λ : Subalgebra R E) :
    (Subalgebra.toSubmodule Λ).IsSidedInvertible := by
  have hmul : Subalgebra.toSubmodule Λ * Subalgebra.toSubmodule Λ = Subalgebra.toSubmodule Λ := by
    refine le_antisymm (mul_le.2 fun x hx y hy ↦ Λ.mul_mem hx hy) fun x hx ↦ ?_
    simpa only [one_mul] using mul_mem_mul ((Subalgebra.mem_toSubmodule Λ).2 Λ.one_mem) hx
  exact ⟨by simp [hmul], by simp [hmul]⟩

/-- For any unit $u \in E^\times$ and $R$-subalgebra $\Lambda \subseteq E$, the left order of the
left unit translate $u \Lambda$ is the conjugate subalgebra $\mathrm{conj}_R(u)(\Lambda)$. -/
theorem leftOrder_pointwise_smul_unit_toSubmodule (u : Eˣ) (Λ : Subalgebra R E) :
    (u • Subalgebra.toSubmodule Λ).leftOrder =
      Λ.map (PaperLib.Units.conjAlgEquiv R u).toAlgHom := by
  rw [leftOrder_pointwise_smul_unit, Subalgebra.leftOrder_toSubmodule]

/-- For any unit $u \in E^\times$ and $R$-subalgebra $\Lambda \subseteq E$, the right order of the
left unit translate $u \Lambda$ is $\Lambda$. -/
theorem rightOrder_pointwise_smul_unit_toSubmodule (u : Eˣ) (Λ : Subalgebra R E) :
    (u • Subalgebra.toSubmodule Λ).rightOrder = Λ := by
  rw [rightOrder_pointwise_smul_unit, Subalgebra.rightOrder_toSubmodule]

/-- For any unit $u \in E^\times$ and $R$-subalgebra $\Lambda \subseteq E$, the quasi-inverse of
the left translate $u \Lambda$ is the right translate $\Lambda u^{-1}$. -/
theorem quasiInverse_pointwise_smul_unit_toSubmodule (u : Eˣ) (Λ : Subalgebra R E) :
    (u • Subalgebra.toSubmodule Λ).quasiInverse =
      (Subalgebra.toSubmodule Λ).map (LinearMap.mulRight R (↑u⁻¹ : E)) := by
  ext x
  simp only [mem_quasiInverse_iff, mem_smul_pointwise_iff_exists, Subalgebra.mem_toSubmodule,
    Units.smul_def, smul_eq_mul, mem_map, LinearMap.mulRight_apply]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨c, hc, hcx⟩ := hx (u : E) ⟨1, Λ.one_mem, mul_one _⟩ (u : E) ⟨1, Λ.one_mem, mul_one _⟩
    have hxc : x * (u : E) = c := by
      have hmul := congr_arg ((↑u⁻¹ : E) * ·) hcx
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using hmul.symm
    refine ⟨c, hc, ?_⟩
    rw [← hxc, mul_assoc, Units.mul_inv, mul_one]
  · rintro ⟨c, hc, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine ⟨a * c * b, Λ.mul_mem (Λ.mul_mem ha hc) hb, ?_⟩
    simp only [mul_assoc, Units.inv_mul_cancel_left]

/-- Every left unit translate $u \Lambda$ of an $R$-subalgebra $\Lambda \subseteq E$ by
$u \in E^\times$ is sided-invertible. -/
theorem isSidedInvertible_pointwise_smul_unit_toSubmodule (u : Eˣ) (Λ : Subalgebra R E) :
    (u • Subalgebra.toSubmodule Λ).IsSidedInvertible := by
  refine ⟨le_antisymm (mul_quasiInverse_le_leftOrder _) (fun x hx ↦ ?_),
    le_antisymm (quasiInverse_mul_le_rightOrder _) (fun x hx ↦ ?_)⟩
  · rw [Subalgebra.mem_toSubmodule, exists_mem_leftOrder_conj_eq,
      Subalgebra.leftOrder_toSubmodule] at hx
    rcases hx with ⟨c, hc, rfl⟩
    have hu : (u : E) ∈ u • Subalgebra.toSubmodule Λ :=
      (mem_pointwise_smul_iff_inv_smul_mem (N := Subalgebra.toSubmodule Λ) (g := u)).2
        (by simp [Units.smul_def])
    have hcu : c * (↑u⁻¹ : E) ∈ (u • Subalgebra.toSubmodule Λ).quasiInverse := by
      rw [quasiInverse_pointwise_smul_unit_toSubmodule]
      exact ⟨c, hc, rfl⟩
    simpa only [mul_assoc] using mul_mem_mul hu hcu
  · rw [Subalgebra.mem_toSubmodule, rightOrder_pointwise_smul_unit,
      Subalgebra.rightOrder_toSubmodule] at hx
    have hxu : x * (↑u⁻¹ : E) ∈ (u • Subalgebra.toSubmodule Λ).quasiInverse := by
      rw [quasiInverse_pointwise_smul_unit_toSubmodule]
      exact ⟨x, hx, rfl⟩
    have hu : (u : E) ∈ u • Subalgebra.toSubmodule Λ :=
      (mem_pointwise_smul_iff_inv_smul_mem (N := Subalgebra.toSubmodule Λ) (g := u)).2
        (by simp [Units.smul_def])
    simpa only [mul_assoc, Units.inv_mul, mul_one] using mul_mem_mul hxu hu

end SidedInvertible

end Submodule

namespace TauCeti.OrderIdeles

/-- **Right order of a finite-idele lattice.** Over a Dedekind domain $A$ that is not a field with
fraction field $F$, for any spanning $A$-subalgebra $\Lambda \subseteq B$ of an $F$-algebra $B$ and
any finite idele $\alpha \in J_f(\Lambda)$, the glued lattice $I(\alpha)$ has exact right order
$\mathcal{O}_r(I(\alpha)) = \Lambda$. -/
theorem rightOrder_lattice {A : Type*} [CommRing A] [IsDedekindDomain A]
    (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
    {B : Type*} [Ring B] [Algebra A B] [Algebra F B] [IsScalarTower A F B]
    {Λ : Subalgebra A B} (hA : ¬ IsField A) (hΛ : Submodule.span F (Λ : Set B) = ⊤)
    (α : FiniteIdeles F Λ) :
    (lattice F Λ α).rightOrder = Λ := by
  refine le_antisymm (fun y hy ↦ ?_)
    (fun y hy ↦ Submodule.mem_rightOrder_iff.2 fun x hx ↦ mul_mem_lattice hx hy)
  rw [← Subalgebra.mem_toSubmodule, ← lattice_one (F := F) (Λ := Λ) hA, mem_lattice_iff]
  intro v
  simp only [RestrictedProduct.one_apply, inv_one, Units.val_one, one_mul]
  have hstab : α v • Subalgebra.toSubmodule (Λ.baseChange (v.adicCompletionIntegers F)) ≤
      (α v • Subalgebra.toSubmodule (Λ.baseChange (v.adicCompletionIntegers F))).comap
        (LinearMap.mulRight (v.adicCompletionIntegers F)
          ((1 : v.adicCompletionIntegers F) ⊗ₜ[A] y)) := by
    rw [← baseChange_lattice hΛ α v, Submodule.baseChange_le_iff_le_comap]
    intro x hx
    change ((1 : v.adicCompletionIntegers F) ⊗ₜ[A] x) *
        ((1 : v.adicCompletionIntegers F) ⊗ₜ[A] y) ∈
      (lattice F Λ α).baseChange (v.adicCompletionIntegers F)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact Submodule.tmul_mem_baseChange_of_mem (1 : v.adicCompletionIntegers F)
      (Submodule.mem_rightOrder_iff.1 hy x hx)
  have hα : (α v : v.adicCompletionIntegers F ⊗[A] B) ∈
      α v • Subalgebra.toSubmodule (Λ.baseChange (v.adicCompletionIntegers F)) :=
    (Submodule.mem_pointwise_smul_iff_inv_smul_mem
      (N := Subalgebra.toSubmodule (Λ.baseChange (v.adicCompletionIntegers F))) (g := α v)).2
      (by simp [Units.smul_def])
  have hinv := (Submodule.mem_pointwise_smul_iff_inv_smul_mem
    (N := Subalgebra.toSubmodule (Λ.baseChange (v.adicCompletionIntegers F)))
    (g := α v)).1 (hstab hα)
  simpa only [Units.smul_def, smul_eq_mul, LinearMap.mulRight_apply,
    Units.inv_mul_cancel_left, Subalgebra.mem_toSubmodule] using hinv

/-- **Left order of a finite-idele left lattice.** Over a Dedekind domain $A$ that is not a field
with fraction field $F$, for any spanning $A$-subalgebra $\Lambda \subseteq B$ of an $F$-algebra
$B$ and any finite idele $\alpha \in J_f(\Lambda^{\mathrm{op}})$, the glued left lattice
$I_\ell(\alpha)$ has exact left order $\mathcal{O}_\ell(I_\ell(\alpha)) = \Lambda$. -/
theorem leftOrder_leftLattice {A : Type*} [CommRing A] [IsDedekindDomain A]
    (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
    {B : Type*} [Ring B] [Algebra A B] [Algebra F B] [IsScalarTower A F B]
    {Λ : Subalgebra A B} (hA : ¬ IsField A) (hΛ : Submodule.span F (Λ : Set B) = ⊤)
    (α : FiniteIdeles F Λ.op) :
    (leftLattice F Λ α).leftOrder = Λ := by
  have hΛop : Submodule.span F (Λ.op : Set Bᵐᵒᵖ) = ⊤ := by
    have hmap : Submodule.span F (Λ.op : Set Bᵐᵒᵖ) =
        (Submodule.span F (Λ : Set B)).map
          ((MulOpposite.opLinearEquiv F : B ≃ₗ[F] Bᵐᵒᵖ) : B →ₗ[F] Bᵐᵒᵖ) := by
      rw [Submodule.map_span]
      congr 1
      ext x
      simp [← MulOpposite.unop_inj]
    rw [hmap, hΛ, Submodule.map_top]
    exact LinearMap.range_eq_top.2 (MulOpposite.opLinearEquiv F).surjective
  have hop : (leftLattice F Λ α).leftOrder.op = Λ.op := by
    rw [Submodule.op_leftOrder, map_op_leftLattice, rightOrder_lattice F hA hΛop α]
  ext x
  exact SetLike.ext_iff.1 hop (MulOpposite.op x)

end TauCeti.OrderIdeles

namespace Submodule

section SeparationWitnesses

/-- For $g_2 = \mathrm{diag}(1, 2) \in M_2(\mathbb{Q})^\times$, the left unit translate
$g_2 \mathcal{M}_2(\mathbb{Z}, \mathbb{Q})$ is a full sided-invertible $\mathbb{Z}$-lattice in
$M_2(\mathbb{Q})$ over $\mathbb{Q}$ whose left and right orders are distinct. -/
theorem isSidedInvertible_and_leftOrder_ne_rightOrder_diagTwo_matrixOrder :
    (PaperLib.IntegralOrder.diagOneElemUnit ℤ ℚ (by decide : (2 : ℤ) ≠ 0) •
        Subalgebra.toSubmodule
          (PaperLib.IntegralOrder.matrixOrder ℤ ℚ (Fin 2))).IsFullLattice ℚ ∧
      (PaperLib.IntegralOrder.diagOneElemUnit ℤ ℚ (by decide : (2 : ℤ) ≠ 0) •
        Subalgebra.toSubmodule
          (PaperLib.IntegralOrder.matrixOrder ℤ ℚ (Fin 2))).IsSidedInvertible ∧
      (PaperLib.IntegralOrder.diagOneElemUnit ℤ ℚ (by decide : (2 : ℤ) ≠ 0) •
        Subalgebra.toSubmodule
          (PaperLib.IntegralOrder.matrixOrder ℤ ℚ (Fin 2))).leftOrder ≠
        (PaperLib.IntegralOrder.diagOneElemUnit ℤ ℚ (by decide : (2 : ℤ) ≠ 0) •
          Subalgebra.toSubmodule
            (PaperLib.IntegralOrder.matrixOrder ℤ ℚ (Fin 2))).rightOrder := by
  let u := PaperLib.IntegralOrder.diagOneElemUnit ℤ ℚ (by decide : (2 : ℤ) ≠ 0)
  let Λ := PaperLib.IntegralOrder.matrixOrder ℤ ℚ (Fin 2)
  have : (Subalgebra.toSubmodule Λ).IsFullLattice ℚ :=
    TauCeti.IntegralOrder.isOrder_iff_isFullLattice.1
      (PaperLib.IntegralOrder.matrixOrder_isOrder ℤ ℚ _)
  have hmap : u • Subalgebra.toSubmodule Λ =
      (Subalgebra.toSubmodule Λ).map ((LinearMap.mulLeft ℚ u.val).restrictScalars ℤ) := by
    ext; simp only [mem_smul_pointwise_iff_exists, Units.smul_def, mem_map,
      LinearMap.restrictScalars_apply, LinearMap.mulLeft_apply, smul_eq_mul]
  have hconj : (PaperLib.Units.conjAlgEquiv ℤ u).toAlgHom =
      ((PaperLib.Units.conjAlgEquiv ℚ u).restrictScalars ℤ).toAlgHom := by
    ext
    simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.restrictScalars_apply,
      PaperLib.Units.conjAlgEquiv_apply]
  refine ⟨hmap ▸ (Subalgebra.toSubmodule Λ).isFullLattice_map (LinearMap.mulLeft ℚ u.val)
      fun Y ↦ ⟨(u⁻¹).val * Y, by simp⟩,
    isSidedInvertible_pointwise_smul_unit_toSubmodule u Λ, ?_⟩
  rw [leftOrder_pointwise_smul_unit_toSubmodule, rightOrder_pointwise_smul_unit_toSubmodule, hconj]
  exact PaperLib.IntegralOrder.matrixOrder_int_fin_two_ne_conj_two.symm

/-- There exists a full sided-invertible $\mathbb{Z}$-lattice in $M_2(\mathbb{Q})$ over
$\mathbb{Q}$ whose left and right orders are distinct. -/
theorem exists_isLattice_isSidedInvertible_leftOrder_ne_rightOrder :
    ∃ M : Submodule ℤ (Matrix (Fin 2) (Fin 2) ℚ),
      M.IsFullLattice ℚ ∧ M.IsSidedInvertible ∧ M.leftOrder ≠ M.rightOrder :=
  ⟨_, isSidedInvertible_and_leftOrder_ne_rightOrder_diagTwo_matrixOrder⟩

/-- The index-$2$ sublattice
$\{x \in \mathbb{Z}^3 \mid 2 \mid x_0 + x_1 + x_2\} \subseteq \mathbb{Q}^3$ of integer triples
with even coordinate sum inside the commutative product algebra $\mathrm{Fin}\,3 \to \mathbb{Q}$. -/
def evenSumLattice : Submodule ℤ (Fin 3 → ℚ) where
  carrier := {x | (∀ i, x i ∈ (algebraMap ℤ ℚ).range) ∧ ∃ k : ℤ, x 0 + x 1 + x 2 = (2 * k : ℚ)}
  add_mem' {x y} hx hy := by
    refine ⟨fun i ↦ add_mem (hx.1 i) (hy.1 i), ?_⟩
    rcases hx.2 with ⟨kx, hkx⟩
    rcases hy.2 with ⟨ky, hky⟩
    refine ⟨kx + ky, ?_⟩
    push_cast
    simp only [Pi.add_apply]
    linarith
  zero_mem' := ⟨fun _ ↦ zero_mem _, 0, by simp⟩
  smul_mem' n x hx := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · rcases hx.1 i with ⟨a, ha⟩
      exact ⟨n * a, by simp [← ha, zsmul_eq_mul]⟩
    · rcases hx.2 with ⟨k, hk⟩
      refine ⟨n * k, ?_⟩
      simp only [Pi.smul_apply, zsmul_eq_mul]
      push_cast
      linear_combination (n : ℚ) * hk

/-- Underlying set characterization of `Submodule.evenSumLattice`. -/
theorem evenSumLattice_def :
    (evenSumLattice : Set (Fin 3 → ℚ)) =
      {x | (∀ i, x i ∈ (algebraMap ℤ ℚ).range) ∧ ∃ k : ℤ, x 0 + x 1 + x 2 = (2 * k : ℚ)} := by rfl

/-- Membership characterization for `Submodule.evenSumLattice`. -/
@[simp, grind =]
theorem mem_evenSumLattice_iff {x : Fin 3 → ℚ} :
    x ∈ evenSumLattice ↔
      (∀ i, x i ∈ (algebraMap ℤ ℚ).range) ∧ ∃ k : ℤ, x 0 + x 1 + x 2 = (2 * k : ℚ) := Iff.rfl

/-- The even-coordinate-sum submodule `evenSumLattice` is a full $\mathbb{Z}$-lattice in
$\mathrm{Fin}\,3 \to \mathbb{Q}$ over $\mathbb{Q}$. -/
theorem isLattice_evenSumLattice : evenSumLattice.IsFullLattice ℚ := by
  let N : Submodule ℤ (Fin 3 → ℚ) :=
    Submodule.pi Set.univ fun _ : Fin 3 ↦ Subalgebra.toSubmodule (⊥ : Subalgebra ℤ ℚ)
  have hbot : (Subalgebra.toSubmodule (⊥ : Subalgebra ℤ ℚ)).IsFullLattice ℚ :=
    TauCeti.IntegralOrder.isOrder_iff_isFullLattice.1
      (TauCeti.IntegralOrder.isOrder_bot (R := ℤ) (F := ℚ))
  have hN : N.IsFullLattice ℚ := inferInstance
  refine Submodule.IsFullLattice.of_nsmul_mem_of_nsmul_mem (N := N) (D := 2) (by decide)
    (fun v hv ↦ ?_) (fun v hv i _ ↦ ?_)
  · choose a ha using fun i : Fin 3 ↦ Algebra.mem_bot.1 (hv i trivial)
    have ha' : ∀ i : Fin 3, v i = (a i : ℚ) := fun i ↦ by
      simpa only [eq_intCast] using (ha i).symm
    refine ⟨fun i ↦ ⟨2 * a i, ?_⟩, a 0 + a 1 + a 2, ?_⟩
    · simp only [eq_intCast, Pi.smul_apply, two_smul, ha' i]
      push_cast
      ring
    · simp only [Pi.smul_apply, two_smul, ha' 0, ha' 1, ha' 2]
      push_cast
      ring
  · rcases hv.1 i with ⟨a, ha⟩
    have ha' : v i = (a : ℚ) := by simpa only [eq_intCast] using ha.symm
    refine Algebra.mem_bot.2 ⟨2 * a, ?_⟩
    simp only [eq_intCast, Pi.smul_apply, two_smul, ha']
    push_cast
    ring

private def evenZeroCoord : Submodule ℤ (Fin 3 → ℚ) where
  carrier := {z | ∃ k : ℤ, z 0 = (2 * k : ℚ)}
  add_mem' := by
    rintro _ _ ⟨kx, hkx⟩ ⟨ky, hky⟩; refine ⟨kx + ky, ?_⟩
    simp only [Pi.add_apply, hkx, hky]; push_cast; ring
  zero_mem' := ⟨0, by simp⟩
  smul_mem' n _ := by
    rintro ⟨k, hk⟩; refine ⟨n * k, ?_⟩
    simp only [Pi.smul_apply, zsmul_eq_mul, hk]; push_cast; ring

/-- The full $\mathbb{Z}$-lattice `evenSumLattice` in $\mathrm{Fin}\,3 \to \mathbb{Q}$ is not
sided-invertible. -/
theorem not_isSidedInvertible_evenSumLattice : ¬ evenSumLattice.IsSidedInvertible := by
  intro hinv
  have hm₁ : (![1, 1, 0] : Fin 3 → ℚ) ∈ evenSumLattice := by
    refine ⟨fun i ↦ ?_, 1, by simp; norm_num⟩
    fin_cases i <;> [exact ⟨1, by simp⟩; exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
  have hm₂ : (![1, 0, 1] : Fin 3 → ℚ) ∈ evenSumLattice := by
    refine ⟨fun i ↦ ?_, 1, by simp; norm_num⟩
    fin_cases i <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]
  have hle : evenSumLattice * evenSumLattice.quasiInverse ≤ evenZeroCoord := by
    refine mul_le.2 fun m hm y hy ↦ ?_
    rcases hm.1 0 with ⟨a, ha⟩
    have hyMem := mem_quasiInverse_iff.1 hy ![1, 1, 0] hm₁ ![1, 0, 1] hm₂
    rcases hyMem.2 with ⟨k, hk⟩
    have hy0 : y 0 = 2 * (k : ℚ) := by
      simpa [Pi.mul_apply] using hk
    refine ⟨a * k, ?_⟩
    have ha' : m 0 = (a : ℚ) := by simpa only [eq_intCast] using ha.symm
    simp only [Pi.mul_apply, ha', hy0]
    push_cast
    ring
  have hone : (1 : Fin 3 → ℚ) ∈ Subalgebra.toSubmodule evenSumLattice.leftOrder :=
    evenSumLattice.leftOrder.one_mem
  rw [← hinv.mul_quasiInverse] at hone
  rcases hle hone with ⟨k, hk⟩
  have h2 : (2 * k : ℤ) = 1 := by
    have hq : (2 * (k : ℚ)) = 1 := hk.symm
    exact_mod_cast hq
  omega

/-- There exists a nontrivial full $\mathbb{Z}$-lattice in $\mathrm{Fin}\,3 \to \mathbb{Q}$ over
$\mathbb{Q}$ that is not sided-invertible. -/
theorem exists_isLattice_not_isSidedInvertible :
    ∃ M : Submodule ℤ (Fin 3 → ℚ),
      Nontrivial M ∧ M.IsFullLattice ℚ ∧ ¬ M.IsSidedInvertible := by
  refine ⟨evenSumLattice, ⟨⟨⟨0, evenSumLattice.zero_mem⟩,
    ⟨![1, 1, 0], ⟨fun i ↦ ?_, 1, by simp; norm_num⟩⟩, fun h ↦ ?_⟩⟩,
    isLattice_evenSumLattice, not_isSidedInvertible_evenSumLattice⟩
  · fin_cases i <;> [exact ⟨1, by simp⟩; exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
  · have h0 := congrFun (congrArg Subtype.val h) 0
    norm_num at h0

end SeparationWitnesses

end Submodule

end
