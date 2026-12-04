module

public import PaperLib.Algebra.Vertex.LocalSystem
public import PaperLib.Algebra.Vertex.Module.Basic
public import PaperLib.Algebra.Vertex.Module.Submodule
public import PaperLib.Algebra.Vertex.Zhu.Basic
public import PaperLib.Algebra.Vertex.Zhu.Induction
public import PaperLib.Algebra.Vertex.Zhu.SimpleModule
public import PaperLib.RepresentationTheory.QuantumVertex.C2Algebra
public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import all PaperLib.Algebra.Vertex.HolomorphicC24.Defs
import all PaperLib.RepresentationTheory.QuantumVertex.VertexOperatorAlgebras
import PaperLib.Algebra.Vertex.Reconstruction
import PaperLib.Algebra.Vertex.Unitary.LiDelta
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.Algebra.Vertex.Commutative

/-!
# Zhu's Associative Algebra $A(V)$, Admissible Modules, $q$-Characters, and Conformal Blocks

Develops Zhu's associative algebra and representation theory for grading-restricted vertex
operator algebras `VertexOperatorAlgebra K V` over fields of characteristic zero under standard
Lean axioms:

1. **Zhu's associative algebra $A(V) = V / O(V)$**: bridges `zhuCirc`, `zhuStar`, `zhuIdeal`,
   `ZhuAlgebra`, `zhuEquiv`, and `zhuMk` from `TauCeti.FormalVertexAxioms`, including ideal
   absorption, associativity modulo $O(V)$, vacuum unit, $(T + L_0) v = 0$, centrality of
   $[\omega]$, and mode commutators.
2. **Zhu filtration and lisse finite-dimensionality**: defines the weight filtration
   `weightSubmoduleLE` on $V$ and the induced ascending filtration `zhuFiltration` on $A(V)$, and
   proves `IsLisse.finite_zhuAlgebra` without assuming CFT type.
3. **Admissible and ordinary modules, induction, rationality, and holomorphicity**: introduces
   `AdmissibleVoAModule` and `IsOrdinaryVoAModule`, bridges `zeroMode`, `singularSubmodule`,
   `zhuActionHom`, `inducedVoAModule`, and `simpleInducedVoAModule`, and defines `IsRationalVOA`
   and `IsHolomorphicVOA` with positive and negative complex witnesses.
4. **Graded $q$-characters and coinvariants / conformal blocks on $\mathbb{P}^1$**: defines
   `zeroModeOnGrad`, `qCharacter`, `traceQCharacter`, `zeroModeTraceQCharacter`, `piTensorSlot`,
   `globalSectionOp`, `coinvariantSubmodule`, `coinvariantSpace`, and `conformalBlockSpace`, with
   both $1$-dimensional and $0$-dimensional conformal-block witnesses.
-/

public section

noncomputable section

open Finset VertexOperator PaperLib.VertexOperatorAlgebra.HolomorphicC24
open scoped DirectSum TensorProduct VertexOperator

namespace VertexOperatorAlgebra

open PaperLib.Algebra.Vertex

/-! ### 1. Zhu's Associative Algebra `ZhuAlgebra A` (`A(V) = V / O(V)`) -/

section ZhuAlgebraBridge

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebra K V)

/-- Zhu's circle product $a \circ b = \sum_{j \ge 0} \binom{m}{j} a_{(j - 2)} b$ for
$a \in V_{(m)}$, extended $K$-bilinearly to $V \times V$. -/
def zhuCirc : V →ₗ[K] V →ₗ[K] V := TauCeti.FormalVertexAxioms.zhuCirc A.isGradingRestricted

/-- Definitional unfolding of `zhuCirc`. -/
lemma zhuCirc_def :
    zhuCirc A = TauCeti.FormalVertexAxioms.zhuCirc A.isGradingRestricted := by rw [zhuCirc]

/-- Evaluation of `zhuCirc A` on a homogeneous state $a \in V_{(m)}$. -/
theorem zhuCirc_of_mem {m : ℤ} {a : V} (ha : a ∈ A.weight m) (b : V) :
    zhuCirc A a b = ∑ᶠ j : ℕ, Ring.choose m j • ((A.va.field a)[[j - 2]]) b := by
  rw [zhuCirc_def]; exact TauCeti.FormalVertexAxioms.zhuCirc_of_mem_weight _ ha b

/-- Zhu's star product $a * b = \sum_{j \ge 0} \binom{m}{j} a_{(j - 1)} b$ for
$a \in V_{(m)}$, extended $K$-bilinearly to $V \times V$. -/
def zhuStar : V →ₗ[K] V →ₗ[K] V := TauCeti.FormalVertexAxioms.zhuStar A.isGradingRestricted

/-- Definitional unfolding of `zhuStar`. -/
lemma zhuStar_def :
    zhuStar A = TauCeti.FormalVertexAxioms.zhuStar A.isGradingRestricted := by rw [zhuStar]

/-- Evaluation of `zhuStar A` on a homogeneous state $a \in V_{(m)}$. -/
theorem zhuStar_of_mem {m : ℤ} {a : V} (ha : a ∈ A.weight m) (b : V) :
    zhuStar A a b = ∑ᶠ j : ℕ, Ring.choose m j • ((A.va.field a)[[j - 1]]) b := by
  rw [zhuStar_def]; exact TauCeti.FormalVertexAxioms.zhuStar_of_mem_weight _ ha b

/-- Zhu's subspace $O(V) = \mathrm{span}_K \{a \circ b \mid a, b \in V\} \subseteq V$. -/
def zhuIdeal : Submodule K V := TauCeti.FormalVertexAxioms.zhuIdeal A.isGradingRestricted

/-- Definitional unfolding of `zhuIdeal`. -/
lemma zhuIdeal_def :
    zhuIdeal A = TauCeti.FormalVertexAxioms.zhuIdeal A.isGradingRestricted := by rw [zhuIdeal]

/-- Every circle product `zhuCirc A a b` lies in `zhuIdeal A`. -/
@[simp] theorem zhuCirc_mem_zhuIdeal (a b : V) : zhuCirc A a b ∈ zhuIdeal A := by
  rw [zhuCirc_def, zhuIdeal_def]; exact TauCeti.FormalVertexAxioms.zhuCirc_mem_zhuIdeal _ a b

/-- For every state $a \in V$, $(T + L_0) a \in O(V)$. -/
theorem translation_add_L_zero_mem_zhuIdeal (a : V) :
    A.va.translation a + A.L 0 a ∈ zhuIdeal A := by
  rw [zhuIdeal_def, A.L_def 0]
  exact TauCeti.FormalVertexAxioms.translation_add_L0_mem_zhuIdeal A.isGradingRestricted a

/-- Reduction of $a_{(-1)} b$ modulo $O(V)$ for $a \in V_{(k)}$ with $k \ge 1$. -/
theorem ncoeff_neg_one_sub_zhuStar_mem_zhuIdeal {k : ℕ} (hk : 1 ≤ k) {a : V}
    (ha : a ∈ A.weight (k : ℤ)) (b : V) :
    ((A.va.field a)[[-1]]) b - (zhuStar A b a -
      ∑ i ∈ range (k - 1), (k - 1).choose (i + 1) • ((A.va.field a)[[i]]) b) ∈ zhuIdeal A := by
  rw [zhuIdeal_def, zhuStar_def]
  exact TauCeti.FormalVertexAxioms.ncoeff_neg_one_sub_zhuStar_mem_zhuIdeal _ hk ha b

/-- Left absorption of $O(V)$ under `zhuStar`. -/
theorem zhuStar_mem_zhuIdeal_left {x : V} (hx : x ∈ zhuIdeal A) (c : V) :
    zhuStar A x c ∈ zhuIdeal A := by
  rw [zhuIdeal_def] at hx; rw [zhuIdeal_def, zhuStar_def]
  exact TauCeti.FormalVertexAxioms.zhuStar_mem_zhuIdeal_left A.isGradingRestricted hx c

/-- Right absorption of $O(V)$ under `zhuStar`. -/
theorem zhuStar_mem_zhuIdeal_right (a : V) {y : V} (hy : y ∈ zhuIdeal A) :
    zhuStar A a y ∈ zhuIdeal A := by
  rw [zhuIdeal_def] at hy; rw [zhuIdeal_def, zhuStar_def]
  exact TauCeti.FormalVertexAxioms.zhuStar_mem_zhuIdeal_right A.isGradingRestricted a hy

/-- Associativity of `*` modulo $O(V)$: $(a * b) * c - a * (b * c) \in O(V)$. -/
theorem zhuStar_assoc_sub_mem_zhuIdeal (a b c : V) :
    zhuStar A (zhuStar A a b) c - zhuStar A a (zhuStar A b c) ∈ zhuIdeal A := by
  rw [zhuIdeal_def, zhuStar_def]
  exact TauCeti.FormalVertexAxioms.zhuStar_assoc_sub_mem_zhuIdeal _ a b c

/-- Centrality of $\omega$ modulo $O(V)$: $\omega * a - a * \omega \in O(V)$. -/
theorem zhuStar_conformalVec_comm_mem_zhuIdeal (a : V) :
    zhuStar A A.conformalVec a - zhuStar A a A.conformalVec ∈ zhuIdeal A := by
  rw [zhuIdeal_def, zhuStar_def]
  exact TauCeti.FormalVertexAxioms.zhuStar_conformal_comm_sub_mem_zhuIdeal
    A.isConformal A.isGradingRestricted a

/-- **Zhu's associative algebra** $A(V) = V / O(V)$ of a grading-restricted VOA. -/
abbrev ZhuAlgebra (A : VertexOperatorAlgebra K V) : Type _ :=
  TauCeti.FormalVertexAxioms.ZhuAlgebra A.isGradingRestricted

/-- Canonical $K$-linear equivalence identifying `ZhuAlgebra A` with $V / O(V)$. -/
def zhuEquiv : ZhuAlgebra A ≃ₗ[K] V ⧸ zhuIdeal A :=
  (TauCeti.FormalVertexAxioms.zhuEquiv A.isGradingRestricted).trans
    (Submodule.quotEquivOfEq _ _ (zhuIdeal_def A).symm)

/-- The canonical surjective $K$-linear quotient projection $V \to_K A(V)$. -/
def zhuMk : V →ₗ[K] ZhuAlgebra A := TauCeti.FormalVertexAxioms.zhuMk A.isGradingRestricted

/-- Definitional unfolding of `zhuMk`. -/
lemma zhuMk_def :
    zhuMk A = TauCeti.FormalVertexAxioms.zhuMk A.isGradingRestricted := by rw [zhuMk]

/-- Surjectivity of `zhuMk A`. -/
theorem zhuMk_surjective : Function.Surjective (zhuMk A) := by
  rw [zhuMk_def]; exact TauCeti.FormalVertexAxioms.zhuMk_surjective A.isGradingRestricted

/-- Kernel of `zhuMk A` equals `zhuIdeal A`. -/
@[simp] theorem ker_zhuMk : LinearMap.ker (zhuMk A) = zhuIdeal A := by
  rw [zhuMk_def, zhuIdeal_def]; exact TauCeti.FormalVertexAxioms.ker_zhuMk A.isGradingRestricted

/-- Equality `zhuMk A v = 0` holds iff `v ∈ zhuIdeal A`. -/
@[simp, grind =] theorem zhuMk_eq_zero_iff {v : V} : zhuMk A v = 0 ↔ v ∈ zhuIdeal A := by
  rw [zhuMk_def, zhuIdeal_def]; exact TauCeti.FormalVertexAxioms.zhuMk_eq_zero_iff _

/-- Equality `zhuMk A u = zhuMk A v` holds iff `u - v ∈ zhuIdeal A`. -/
theorem zhuMk_eq_iff {u v : V} : zhuMk A u = zhuMk A v ↔ u - v ∈ zhuIdeal A := by
  rw [zhuMk_def, zhuIdeal_def]; exact TauCeti.FormalVertexAxioms.zhuMk_eq_iff _

/-- Multiplication in `ZhuAlgebra A`: $[a * b] = [a] \cdot [b]$. -/
@[simp, grind =] theorem zhuMk_zhuStar (a b : V) :
    zhuMk A (zhuStar A a b) = zhuMk A a * zhuMk A b := by
  rw [zhuMk_def, zhuStar_def]; exact TauCeti.FormalVertexAxioms.zhuMk_zhuStar _ a b

/-- Multiplicative unit in `ZhuAlgebra A`: $[\lvert 0 \rangle] = 1$. -/
@[simp, grind =] theorem zhuMk_vacuum : zhuMk A A.va.vacuum = 1 := by
  rw [zhuMk_def]; exact TauCeti.FormalVertexAxioms.zhuMk_vacuum A.isGradingRestricted

/-- In `ZhuAlgebra A`, $[(T + L_0) v] = 0$ for every $v \in V$. -/
@[simp] theorem zhuMk_translation_add_L_zero (v : V) :
    zhuMk A (A.va.translation v + A.L 0 v) = 0 := by
  rw [zhuMk_def, A.L_def 0]; exact TauCeti.FormalVertexAxioms.zhuMk_translation_add_L0 _ v

/-- The conformal class $[\omega]$ lies in the center of `ZhuAlgebra A`. -/
theorem zhuMk_conformalVec_mem_center :
    zhuMk A A.conformalVec ∈ Subalgebra.center K (ZhuAlgebra A) :=
  Subalgebra.mem_center_iff.mpr fun x ↦ by
    rw [zhuMk_def]
    exact (TauCeti.FormalVertexAxioms.zhuMk_conformal_comm
      A.isConformal A.isGradingRestricted x).symm

/-- Commutator formula in `ZhuAlgebra A` for a homogeneous state $a \in V_{(k)}$. -/
theorem zhuMk_comm_of_mem {k : ℤ} {a : V} (ha : a ∈ A.weight k) (b : V) :
    zhuMk A a * zhuMk A b - zhuMk A b * zhuMk A a =
      zhuMk A (∑ᶠ i : ℕ, Ring.choose (k - 1) i • ((A.va.field a)[[i]]) b) := by
  rw [zhuMk_def]; exact TauCeti.FormalVertexAxioms.zhuMk_comm_of_mem_weight _ ha b

/-- Reduction of $[a_{(-1)} b]$ in `ZhuAlgebra A` for $a \in V_{(k)}$ with $k \ge 1$. -/
theorem zhuMk_ncoeff_neg_one_of_mem {k : ℕ} (hk : 1 ≤ k) {a : V}
    (ha : a ∈ A.weight (k : ℤ)) (b : V) :
    zhuMk A (((A.va.field a)[[-1]]) b) = zhuMk A b * zhuMk A a -
      ∑ i ∈ range (k - 1), (k - 1).choose (i + 1) • zhuMk A (((A.va.field a)[[i]]) b) := by
  rw [zhuMk_def]
  exact TauCeti.FormalVertexAxioms.zhuMk_ncoeff_neg_one_of_mem_weight _ hk ha b

end ZhuAlgebraBridge

/-! ### 2. Zhu Filtration & Lisse Finite-Dimensionality of `A(V)` -/

section ZhuFiltrationSection

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebra K V)

/-- The cumulative weight subspace $V_{\le p} = \bigoplus_{m \le p} V_{(m)} \subseteq V$. -/
def weightSubmoduleLE (p : ℤ) : Submodule K V := ⨆ m : ℤ, ⨆ (_ : m ≤ p), A.weight m

/-- Definitional unfolding of `weightSubmoduleLE`. -/
lemma weightSubmoduleLE_def (p : ℤ) :
    weightSubmoduleLE A p = ⨆ m : ℤ, ⨆ (_ : m ≤ p), A.weight m := by rw [weightSubmoduleLE]

/-- Every weight space $V_{(m)}$ with $m \le p$ is contained in `weightSubmoduleLE A p`. -/
theorem weight_le_weightSubmoduleLE {m p : ℤ} (hmp : m ≤ p) :
    A.weight m ≤ weightSubmoduleLE A p := by
  rw [weightSubmoduleLE_def]; exact le_iSup_of_le m (le_iSup_of_le hmp le_rfl)

/-- Monotonicity of `weightSubmoduleLE A`. -/
theorem weightSubmoduleLE_mono : Monotone (weightSubmoduleLE A) := fun _ _ hpq ↦ by
  rw [weightSubmoduleLE_def, weightSubmoduleLE_def]
  exact iSup_le fun m ↦ iSup_le fun hm ↦ le_iSup_of_le m (le_iSup_of_le (hm.trans hpq) le_rfl)

/-- Exhaustion of $V$ by cumulative weight subspaces: $\bigvee_{p \in \mathbb{Z}} V_{\le p} = \top$.
-/
theorem iSup_weightSubmoduleLE_eq_top : ⨆ p : ℤ, weightSubmoduleLE A p = ⊤ := by
  rw [eq_top_iff, ← A.isGradingRestricted.isInternal.submodule_iSup_eq_top]
  exact iSup_le fun m ↦ (weight_le_weightSubmoduleLE A le_rfl).trans (le_iSup _ m)

/-- Each cumulative weight subspace `weightSubmoduleLE A p` is finite-dimensional over $K$. -/
theorem finite_weightSubmoduleLE (p : ℤ) : Module.Finite K (weightSubmoduleLE A p) := by
  obtain ⟨M₀, hM₀⟩ := A.isGradingRestricted.lowerTrunc
  have heq : weightSubmoduleLE A p = ⨆ m ∈ Finset.Icc M₀ p, A.weight m := by
    refine le_antisymm ?_ (iSup_le fun m ↦ iSup_le fun hm ↦
      weight_le_weightSubmoduleLE A (Finset.mem_Icc.mp hm).2)
    rw [weightSubmoduleLE_def]; refine iSup_le fun m ↦ iSup_le fun hm ↦ ?_
    by_cases hlt : m < M₀
    · rw [hM₀ m hlt]; exact bot_le
    · exact le_iSup_of_le m (le_iSup_of_le (Finset.mem_Icc.mpr ⟨not_lt.mp hlt, hm⟩) le_rfl)
  refine (Module.Finite.iff_fg).mpr (heq ▸ ?_)
  induction (Finset.Icc M₀ p) using Finset.induction_on with
  | empty => simp [Submodule.fg_bot]
  | insert a _ _ ih =>
    rw [Finset.iSup_insert]
    exact ((Module.Finite.iff_fg).mp (A.isGradingRestricted.finiteDim a)).sup ih

/-- Zhu's ascending filtration $F_p A(V) = \mathrm{image}(V_{\le p} \to A(V))$ on `ZhuAlgebra A`.
-/
def zhuFiltration (p : ℤ) : Submodule K (ZhuAlgebra A) := (weightSubmoduleLE A p).map (zhuMk A)

/-- Definitional unfolding of `zhuFiltration`. -/
lemma zhuFiltration_def (p : ℤ) :
    zhuFiltration A p = (weightSubmoduleLE A p).map (zhuMk A) := by rw [zhuFiltration]

/-- Monotonicity of `zhuFiltration A`. -/
theorem zhuFiltration_mono : Monotone (zhuFiltration A) := fun _ _ hpq ↦ by
  rw [zhuFiltration_def, zhuFiltration_def]; exact Submodule.map_mono (weightSubmoduleLE_mono A hpq)

/-- Exhaustion of $A(V)$ by Zhu's filtration: $\bigvee_{p \in \mathbb{Z}} F_p A(V) = \top$. -/
theorem iSup_zhuFiltration_eq_top : ⨆ p : ℤ, zhuFiltration A p = ⊤ := by
  simp_rw [zhuFiltration_def]
  rw [← Submodule.map_iSup, iSup_weightSubmoduleLE_eq_top, Submodule.map_top,
    LinearMap.range_eq_top.mpr (zhuMk_surjective A)]

/-- Every filtration piece `zhuFiltration A p` is finite-dimensional over $K$. -/
theorem finite_zhuFiltration (p : ℤ) : Module.Finite K (zhuFiltration A p) := by
  rw [zhuFiltration_def]
  exact (Module.Finite.iff_fg).mpr
    (((Module.Finite.iff_fg).mp (finite_weightSubmoduleLE A p)).map (zhuMk A))

private lemma finsum_eq_sum_range_of_vanish {M : Type*} [AddCommGroup M] (f : ℕ → M) {N : ℕ}
    (hf : ∀ i : ℕ, N ≤ i → f i = 0) : ∑ᶠ i : ℕ, f i = ∑ i ∈ range N, f i :=
  finsum_eq_sum_of_support_subset f fun i hi ↦ by
    rw [mem_coe, mem_range]; by_contra! hge; exact hi (hf i hge)

private lemma directed_weightSubmoduleLE : Directed (· ≤ ·) (weightSubmoduleLE A) := fun p q ↦
  ⟨max p q, weightSubmoduleLE_mono A (le_max_left _ _),
    weightSubmoduleLE_mono A (le_max_right _ _)⟩

/-- **Finite-dimensionality of Zhu's algebra for lisse VOAs** (without assuming CFT type):
if `IsLisse A`, then `ZhuAlgebra A` is finite-dimensional over $K$. -/
theorem IsLisse.finite_zhuAlgebra {A : VertexOperatorAlgebra K V} (hL : IsLisse A) :
    Module.Finite K (ZhuAlgebra A) := by
  classical
  have : Module.Finite K (C2Algebra A) := (isLisse_iff_moduleFinite A).mp hL
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := C2Algebra A)
  have hmem_N : ∀ v : V, ∃ N : ℤ, v ∈ weightSubmoduleLE A N := fun v ↦
    (Submodule.mem_iSup_of_directed _ (directed_weightSubmoduleLE A)).mp
      (by rw [iSup_weightSubmoduleLE_eq_top]; trivial)
  have hc2_exist : ∃ N : ℤ, (weightSubmoduleLE A N).map (c2Mk A) = ⊤ := by
    suffices h : ∀ t : Finset (C2Algebra A), ∃ N : ℤ,
        (t : Set (C2Algebra A)) ⊆ ((weightSubmoduleLE A N).map (c2Mk A) : Set _) from
      let ⟨N, hNs⟩ := h s; ⟨N, eq_top_iff.mpr (hs ▸ Submodule.span_le.mpr hNs)⟩
    intro t; induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert x t _ ih =>
      obtain ⟨N₁, hN₁⟩ := ih; obtain ⟨v, rfl⟩ := c2Mk_surjective A x; obtain ⟨N₂, hN₂⟩ := hmem_N v
      refine ⟨max N₁ N₂, fun y hy ↦ ?_⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyt
      · exact Submodule.mem_map_of_mem (weightSubmoduleLE_mono A (le_max_right _ _) hN₂)
      · exact Submodule.map_mono (weightSubmoduleLE_mono A (le_max_left _ _)) (hN₁ hyt)
  obtain ⟨N, hc2_map⟩ := hc2_exist
  have hstep : ∀ k : ℤ, N < k → A.weight k ≤ zhuIdeal A ⊔ weightSubmoduleLE A (k - 1) := by
    intro k hk
    let π : V →ₗ[K] V := weightLift A fun m ↦ if m = k then (A.weight m).subtype else 0
    let S : Submodule K V := zhuIdeal A ⊔ weightSubmoduleLE A (k - 1)
    have hπ_c2_pair : ∀ a b : V, π (((A.va.field a)[[-2]]) b) ∈ S :=
      weight_induction₂ A (fun _ ↦ by simp) (fun _ ↦ by simp)
        (fun _ _ _ hu hv ↦ by simpa [map_add] using S.add_mem hu hv)
        (fun _ _ _ hu hv ↦ by simpa [map_add] using S.add_mem hu hv)
        fun {m n a b} ha hb ↦ by
          have hwt : ((A.va.field a)[[-2]]) b ∈ A.weight (m + n + 1) := by
            rw [show m + n + 1 = m + n - (-2 : ℤ) - 1 by omega]
            exact A.ncoeff_mem_weight (-2) ha hb
          by_cases hsum : m + n + 1 = k
          · rw [weightLift_of_mem A _ hwt, ite_eq_left_iff.mpr fun h ↦ absurd hsum h]
            change ((A.va.field a)[[-2]]) b ∈ S
            obtain ⟨M₀, hM₀⟩ := (A.va.field a).exists_forall_ncoeff_apply_eq_zero b
            have hcirc : zhuCirc A a b = ((A.va.field a)[[-2]]) b + ∑ j ∈ range (M₀ + 2),
                Ring.choose m (j + 1) • ((A.va.field a)[[(((j + 1 : ℕ) : ℤ) - 2)]]) b := by
              rw [zhuCirc_of_mem A ha b, finsum_eq_sum_range_of_vanish (N := M₀ + 3) _ fun j hj ↦
                  by rw [hM₀ _ (by omega), smul_zero], Finset.sum_range_succ']
              simp [add_comm]
            rw [eq_sub_of_add_eq hcirc.symm]
            refine S.sub_mem (Submodule.mem_sup_left (zhuCirc_mem_zhuIdeal A a b))
              (Submodule.mem_sup_right (S := zhuIdeal A) (Submodule.sum_mem _ fun j _ ↦ ?_))
            rw [← Int.cast_smul_eq_zsmul K]
            refine Submodule.smul_mem _ _ (weight_le_weightSubmoduleLE A (m := k - (j + 1 : ℤ))
              (by omega) ?_)
            rw [show k - ((j : ℤ) + 1) = m + n - (((j + 1 : ℕ) : ℤ) - 2) - 1 by omega]
            exact A.ncoeff_mem_weight (((j + 1 : ℕ) : ℤ) - 2) ha hb
          · rw [weightLift_of_mem A _ hwt, ite_eq_right_iff.mpr fun h ↦ absurd h hsum]
            exact S.zero_mem
    have hπ_c2 : ∀ c ∈ c2Submodule A.va, π c ∈ S := fun c hc ↦ by
      change c ∈ Submodule.span K {x : V | ∃ a b : V, ((A.va.field a)[[-2]]) b = x} at hc
      induction hc using Submodule.span_induction with
      | mem _ h => rcases h with ⟨a, b, rfl⟩; exact hπ_c2_pair a b
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [map_add]; exact S.add_mem h₁ h₂
      | smul r _ _ h => rw [map_smul]; exact S.smul_mem r h
    have hπ_le : ∀ t ∈ weightSubmoduleLE A N, π t = 0 := fun t ht ↦ by
      rw [weightSubmoduleLE_def] at ht
      exact Submodule.iSup_induction _ ht (motive := fun x ↦ π x = 0)
        (fun m x hx ↦ Submodule.iSup_induction _ hx (motive := fun y ↦ π y = 0)
          (fun hmn y hy ↦ by
            rw [weightLift_of_mem A _ hy, ite_eq_right_iff.mpr (by omega), LinearMap.zero_apply])
          (map_zero π) fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
        (map_zero π) fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero]
    intro v hv
    obtain ⟨t, ht, htv⟩ := Submodule.mem_map.mp (by rw [hc2_map]; trivial : c2Mk A v ∈ _)
    have hπv : π v = v := by
      rw [weightLift_of_mem A _ hv, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; rfl
    have hπ_sub : π (v - t) = v := by rw [map_sub, hπv, hπ_le t ht, sub_zero]
    rw [← hπ_sub]; exact hπ_c2 (v - t) ((c2Mk_eq_iff A).mp htv.symm)
  have hind : ∀ d : ℕ, weightSubmoduleLE A (N + d) ≤ zhuIdeal A ⊔ weightSubmoduleLE A N := by
    intro d; induction d with
    | zero => simp [le_sup_right]
    | succ d ih =>
      refine (show weightSubmoduleLE A (N + (d + 1 : ℕ)) ≤
          weightSubmoduleLE A (N + d) ⊔ A.weight (N + (d + 1 : ℕ)) from by
        rw [weightSubmoduleLE_def]; refine iSup_le fun m ↦ iSup_le fun hm ↦ ?_
        rcases eq_or_lt_of_le hm with rfl | _
        · exact le_sup_right
        · exact (weight_le_weightSubmoduleLE A (by omega)).trans le_sup_left).trans (sup_le ih ?_)
      have hst := hstep (N + (d + 1 : ℕ)) (by omega)
      rw [show N + ((d + 1 : ℕ) : ℤ) - 1 = N + (d : ℤ) by omega] at hst
      exact hst.trans (sup_le le_sup_left ih)
  have htop_le : (⊤ : Submodule K V) ≤ zhuIdeal A ⊔ weightSubmoduleLE A N := by
    rw [← iSup_weightSubmoduleLE_eq_top A]
    exact iSup_le fun p ↦ (weightSubmoduleLE_mono A (by omega : p ≤ N + (p - N).toNat)).trans
      (hind (p - N).toNat)
  have hfil_top : zhuFiltration A N = ⊤ := by
    rw [eq_top_iff, ← LinearMap.range_eq_top.mpr (zhuMk_surjective A), ← Submodule.map_top]
    have hker : (zhuIdeal A).map (zhuMk A) = ⊥ :=
      eq_bot_iff.mpr (Submodule.map_le_iff_le_comap.mpr (by rw [← ker_zhuMk]; rfl))
    simpa [Submodule.map_sup, zhuFiltration_def, hker] using
      Submodule.map_mono (f := zhuMk A) htop_le
  have hfin_top := finite_zhuFiltration A N; rw [hfil_top] at hfin_top
  exact Module.Finite.equiv (Submodule.topEquiv (R := K) (M := ZhuAlgebra A))

/-- Corollary for lisse CFT-type VOAs: `ZhuAlgebra A` is finite-dimensional over $K$. -/
theorem IsLisse.finite_zhuAlgebra_of_isCFTType {A : VertexOperatorAlgebra K V}
    (hL : IsLisse A) (_hCFT : A.IsCFTType) : Module.Finite K (ZhuAlgebra A) :=
  hL.finite_zhuAlgebra

end ZhuFiltrationSection

/-! ### 3. Admissible & Ordinary Modules, Induction, Rationality, and Holomorphicity -/

section ModulesAndInduction
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebra K V)

section AdmissibleDefs
variable {M : Type*} [AddCommGroup M] [Module K M]

/-- A vertex module `W` over `A.va` is **admissible** ($\mathbb{N}$-gradable) with grading
`grad : ℕ → Submodule K M` if `W` is $\mathbb{N}$-gradable with respect to `A.weight`. -/
def IsAdmissibleVoAModule (W : FormalVertexModule A.va M)
    (grad : ℕ → Submodule K M) : Prop :=
  VertexAlgebra.IsNatGradable W A.weight grad

/-- Definitional unfolding of `IsAdmissibleVoAModule`. -/
lemma isAdmissibleVoAModule_def (W : FormalVertexModule A.va M)
    (grad : ℕ → Submodule K M) :
    IsAdmissibleVoAModule A W grad = VertexAlgebra.IsNatGradable W A.weight grad := by
  rw [IsAdmissibleVoAModule]

/-- Characterization of `IsAdmissibleVoAModule`. -/
@[simp, grind =] theorem isAdmissibleVoAModule_iff {W : FormalVertexModule A.va M}
    {grad : ℕ → Submodule K M} :
    IsAdmissibleVoAModule A W grad ↔ VertexAlgebra.IsNatGradable W A.weight grad := Iff.rfl
end AdmissibleDefs

/-- Bundled **admissible** ($\mathbb{N}$-gradable) module over `A`. -/
structure AdmissibleVoAModule (A : VertexOperatorAlgebra K V) (M : Type*)
    [AddCommGroup M] [Module K M] where
  /-- The underlying formal vertex module over `A.va`. -/
  toFormalVertexModule : FormalVertexModule A.va M
  /-- The $\mathbb{N}$-grading on $M$. -/
  grad : ℕ → Submodule K M
  /-- Witness that `grad` makes `toFormalVertexModule` admissible over `A`. -/
  isAdmissible : IsAdmissibleVoAModule A toFormalVertexModule grad

section ZeroModeAndZhuAction
variable {M : Type*} [AddCommGroup M] [Module K M]

/-- Extensionality for `AdmissibleVoAModule`. -/
@[ext] theorem AdmissibleVoAModule.ext {W₁ W₂ : AdmissibleVoAModule A M}
    (hm : W₁.toFormalVertexModule = W₂.toFormalVertexModule) (hg : W₁.grad = W₂.grad) :
    W₁ = W₂ := by cases W₁; cases W₂; simp_all

/-- The **zero-mode operator map** $o_W : V \to_K \mathrm{End}_K(M)$ on a vertex module `W`,
sending homogeneous $a \in V_{(k)}$ to $a^W_{(k - 1)}$. -/
def zeroMode (W : FormalVertexModule A.va M) : V →ₗ[K] Module.End K M :=
  VertexAlgebra.moduleZeroMode W A.isGradingRestricted

/-- Definitional unfolding of `zeroMode`. -/
lemma zeroMode_def (W : FormalVertexModule A.va M) :
    zeroMode A W = VertexAlgebra.moduleZeroMode W A.isGradingRestricted := by rw [zeroMode]

/-- Evaluation of `zeroMode A W` on a homogeneous state $v \in V_{(k)}$. -/
theorem zeroMode_of_mem (W : FormalVertexModule A.va M) {k : ℤ} {v : V}
    (hv : v ∈ A.weight k) : zeroMode A W v = (W.field v)[[k - 1]] := by
  rw [zeroMode_def]; exact VertexAlgebra.moduleZeroMode_of_mem_weight W A.isGradingRestricted hv

/-- The zero mode of the vacuum vector acts as the identity on every module. -/
@[simp] theorem zeroMode_vacuum (W : FormalVertexModule A.va M) :
    zeroMode A W A.va.vacuum = 1 := by
  rw [zeroMode_def]; exact VertexAlgebra.moduleZeroMode_vacuum W A.isGradingRestricted

/-- The zero mode of the conformal vector equals $L_0^W = \omega^W_{(1)}$. -/
theorem zeroMode_conformalVec (W : FormalVertexModule A.va M) :
    zeroMode A W A.conformalVec = (W.field A.conformalVec)[[1]] := by
  rw [zeroMode_def]
  exact VertexAlgebra.moduleZeroMode_conformal W A.isConformal A.isGradingRestricted

/-- The **singular (vacuum/top-level) subspace** $\Omega(W) \subseteq M$ annihilated by all
positive-weight modes $v^W_{(m)}$ ($v \in V_{(k)}$, $m \ge k$). -/
@[expose] def singularSubmodule (W : FormalVertexModule A.va M) : Submodule K M :=
  VertexAlgebra.singularSubmodule W A.weight

/-- Definitional unfolding of `singularSubmodule`. -/
lemma singularSubmodule_def (W : FormalVertexModule A.va M) :
    singularSubmodule A W = VertexAlgebra.singularSubmodule W A.weight := by rw [singularSubmodule]

/-- Membership characterization for `singularSubmodule A W`. -/
@[simp, grind =] theorem mem_singularSubmodule_iff {W : FormalVertexModule A.va M} {w : M} :
    w ∈ singularSubmodule A W ↔
      ∀ (k : ℤ) ⦃v : V⦄, v ∈ A.weight k → ∀ m : ℤ, k ≤ m → ((W.field v)[[m]]) w = 0 := by
  rw [singularSubmodule_def, TauCeti.FormalVertexModule.mem_singularSubmodule_iff]

/-- The canonical $K$-algebra homomorphism $A(V) \to_K \mathrm{End}_K(\Omega(W))$ induced by
zero modes on the singular subspace. -/
def zhuActionHom (W : FormalVertexModule A.va M) :
    ZhuAlgebra A →ₐ[K] Module.End K (singularSubmodule A W) :=
  VertexAlgebra.zhuActionHom W A.isGradingRestricted

/-- Definitional unfolding of `zhuActionHom`. -/
lemma zhuActionHom_def (W : FormalVertexModule A.va M) :
    zhuActionHom A W = VertexAlgebra.zhuActionHom W A.isGradingRestricted := by rw [zhuActionHom]

/-- Action of `[v] ∈ ZhuAlgebra A` on `singularSubmodule A W` agrees with `zeroMode A W v`. -/
@[simp, grind =] theorem zhuActionHom_zhuMk_apply (W : FormalVertexModule A.va M)
    (v : V) (w : singularSubmodule A W) :
    ((zhuActionHom A W (zhuMk A v) w : singularSubmodule A W) : M) = zeroMode A W v w := by
  rw [zhuActionHom_def, zhuMk_def, zeroMode_def]
  exact VertexAlgebra.zhuActionHom_zhuMk_apply W _ v w
end ZeroModeAndZhuAction

section InductionOps
open TauCeti.FormalVertexAxioms
variable (Z : Type*) [AddCommGroup Z] [Module K Z] [Module (ZhuAlgebra A) Z]
  [IsScalarTower K (ZhuAlgebra A) Z]

/-- Zhu's universal induced admissible module $M(Z)$ associated to a `ZhuAlgebra A`-module `Z`. -/
def inducedVoAModule : AdmissibleVoAModule A (InducedModule A.isGradingRestricted Z) where
  toFormalVertexModule := inducedModule A.isGradingRestricted Z
  grad := inducedModuleGrad A.isGradingRestricted Z
  isAdmissible := inducedModule_isNatGradable A.isGradingRestricted Z

/-- Underlying formal vertex module of `inducedVoAModule A Z`. -/
@[simp] theorem toFormalVertexModule_inducedVoAModule :
    (inducedVoAModule A Z).toFormalVertexModule = inducedModule A.isGradingRestricted Z := by
  rw [inducedVoAModule]

/-- Grading of `inducedVoAModule A Z`. -/
@[simp] theorem grad_inducedVoAModule :
    (inducedVoAModule A Z).grad = inducedModuleGrad A.isGradingRestricted Z := by
  rw [inducedVoAModule]

/-- Zhu's simple-quotient admissible module $L(Z) = M(Z) / J(Z)$ for a `ZhuAlgebra A`-module `Z`.
-/
def simpleInducedVoAModule : AdmissibleVoAModule A
    (InducedModule A.isGradingRestricted Z ⧸
      inducedMaxGradedSubmodule A.isGradingRestricted Z) where
  toFormalVertexModule := simpleInducedModule A.isGradingRestricted Z
  grad := simpleInducedModuleGrad A.isGradingRestricted Z
  isAdmissible := simpleInducedModule_isNatGradable A.isGradingRestricted Z

/-- Underlying formal vertex module of `simpleInducedVoAModule A Z`. -/
@[simp] theorem toFormalVertexModule_simpleInducedVoAModule :
    (simpleInducedVoAModule A Z).toFormalVertexModule =
      simpleInducedModule A.isGradingRestricted Z := by rw [simpleInducedVoAModule]

/-- Grading of `simpleInducedVoAModule A Z`. -/
@[simp] theorem grad_simpleInducedVoAModule :
    (simpleInducedVoAModule A Z).grad = simpleInducedModuleGrad A.isGradingRestricted Z := by
  rw [simpleInducedVoAModule]
end InductionOps
end ModulesAndInduction

/-- Over $\mathbb{C}$, `simpleInducedVoAModule A Z` is irreducible for every simple
`ZhuAlgebra A`-module `Z`. -/
theorem simpleInducedVoAModule_isIrreducible_complex {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : VertexOperatorAlgebra ℂ V) (Z : Type*) [AddCommGroup Z] [Module ℂ Z]
    [Module (ZhuAlgebra A) Z] [IsScalarTower ℂ (ZhuAlgebra A) Z]
    [IsSimpleModule (ZhuAlgebra A) Z] :
    (simpleInducedVoAModule A Z).toFormalVertexModule.IsIrreducible := by
  rw [toFormalVertexModule_simpleInducedVoAModule]
  exact TauCeti.FormalVertexAxioms.simpleInducedModule_isIrreducible_complex A.isConformal _ Z

private lemma mem_eig_of_apply_eq_smul {K M : Type*} [Field K] [DecidableEq K] [AddCommGroup M]
    [Module K M] {eig : K → Submodule K M} (hInt : DirectSum.IsInternal eig) (T : Module.End K M)
    (hT : ∀ (μ : K) {u : M}, u ∈ eig μ → T u = μ • u)
    {ν : K} {y : M} (hy : T y = ν • y) : y ∈ eig ν := by
  let _ : DirectSum.Decomposition eig := hInt.chooseDecomposition
  let d := DirectSum.decomposeLinearEquiv eig
  have hTdec : ∀ (x : M) (η : K), ((d (T x) η : eig η) : M) = η • ((d x η : eig η) : M) :=
    fun x η ↦ DirectSum.Decomposition.inductionOn (ℳ := eig) (motive := fun z ↦
      ((d (T z) η : eig η) : M) = η • ((d z η : eig η) : M)) (by simp)
      (fun {μ} z ↦ by
        rw [hT μ z.2, map_smul, DirectSum.decomposeLinearEquiv_apply_coe eig μ z,
          DirectSum.smul_apply, Submodule.coe_smul, DirectSum.lof_eq_of]
        by_cases hμη : μ = η
        · subst hμη; simp
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hμη)]; simp)
      (fun _ _ hz₁ hz₂ ↦ by simp [map_add, hz₁, hz₂, smul_add]) x
  have hη0 : ∀ η : K, η ≠ ν → ((d y η : eig η) : M) = 0 := fun η hη ↦ by
    have h1 := hTdec y η; rw [hy, map_smul, DirectSum.smul_apply, Submodule.coe_smul] at h1
    exact (smul_eq_zero.mp (by rw [sub_smul, h1, sub_self] :
      (ν - η) • ((d y η : eig η) : M) = 0)).resolve_left (sub_ne_zero.mpr hη.symm)
  rw [← d.symm_apply_apply y, DirectSum.decomposeLinearEquiv_symm_apply]
  change DirectSum.coeAddMonoidHom eig (d y) ∈ eig ν; classical
  rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
  refine Submodule.sum_mem _ fun η _ ↦ ?_
  by_cases hη : η = ν
  · subst hη; exact (d y η).2
  · rw [hη0 η hη]; exact Submodule.zero_mem _

section OrdinaryAndRationality
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebra K V)

/-- An `A.va`-module `W` is **ordinary** with conformal-weight decomposition `eig` if $M =
\bigoplus_{\mu \in K} \mathrm{eig}(\mu)$, $L_0^W = \omega^W_{(1)}$ acts by $\mu$ on
$\mathrm{eig}(\mu)$, each $\mathrm{eig}(\mu)$ is finite-dimensional, and every coset
$\mu + \mathbb{Z}$ is bounded below. -/
structure IsOrdinaryVoAModule {M : Type*} [AddCommGroup M] [Module K M]
    (W : FormalVertexModule A.va M) (eig : K → Submodule K M) : Prop where
  /-- `M` decomposes internally as the direct sum `⨁ μ : K, eig μ`
  (`iSupIndep eig ∧ iSup eig = ⊤`). -/
  isInternal : iSupIndep eig ∧ iSup eig = ⊤
  /-- `L_0^W = ω^W_{(1)}` acts as scalar multiplication by `μ` on `eig μ`. -/
  eigenspace : ∀ (μ : K) {u : M}, u ∈ eig μ → ((W.field A.conformalVec)[[1]]) u = μ • u
  /-- Each conformal weight space `eig μ` is finite-dimensional over `K`. -/
  finiteDim : ∀ μ : K, Module.Finite K (eig μ)
  /-- On every `ℤ`-coset `μ + ℤ`, `eig (μ + n) = ⊥` for sufficiently small `n`. -/
  lowerBounded : ∀ μ : K, ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ → eig (μ + (n : K)) = ⊥

/-- Explicit characterization of `IsOrdinaryVoAModule`. -/
theorem isOrdinaryVoAModule_iff {M : Type*} [AddCommGroup M] [Module K M]
    {W : FormalVertexModule A.va M} {eig : K → Submodule K M} :
    IsOrdinaryVoAModule A W eig ↔
      (iSupIndep eig ∧ iSup eig = ⊤) ∧
      (∀ (μ : K) {u : M}, u ∈ eig μ → ((W.field A.conformalVec)[[1]]) u = μ • u) ∧
      (∀ μ : K, Module.Finite K (eig μ)) ∧
      (∀ μ : K, ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ → eig (μ + (n : K)) = ⊥) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- The adjoint module `A.va.selfModule` is ordinary with conformal-weight decomposition indexed by
the image of `ℤ` in `K`. -/
theorem IsOrdinaryVoAModule.selfModule :
    IsOrdinaryVoAModule A (FormalVertexAxioms.selfModule A.va)
      (fun μ : K ↦ ⨆ n : ℤ, ⨆ (_ : (n : K) = μ), A.weight n) := by
  classical
  let eig : K → Submodule K V := fun μ ↦ ⨆ n : ℤ, ⨆ (_ : (n : K) = μ), A.weight n
  change IsOrdinaryVoAModule A (FormalVertexAxioms.selfModule A.va) eig
  have heig_cast : ∀ n : ℤ, eig (n : K) = A.weight n := fun n ↦ le_antisymm
    (iSup_le fun m ↦ iSup_le fun hm ↦ by rw [Int.cast_injective hm])
    (le_iSup_of_le n (le_iSup_of_le rfl le_rfl))
  have heig_not : ∀ μ : K, (¬ ∃ n : ℤ, (n : K) = μ) → eig μ = ⊥ := fun μ hμ ↦
    eq_bot_iff.mpr (iSup_le fun n ↦ iSup_le fun hn ↦ absurd ⟨n, hn⟩ hμ)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine iSupIndep_def.mpr fun μ ↦ ?_
    rcases em (∃ n : ℤ, (n : K) = μ) with ⟨n, rfl⟩ | hμ
    · rw [heig_cast n]
      refine (iSupIndep_def.mp A.isGradingRestricted.isInternal.submodule_iSupIndep n).mono_right
        (iSup_le fun ν ↦ iSup_le fun hν ↦ iSup_le fun m ↦ iSup_le fun hm ↦ ?_)
      exact le_iSup_of_le m
        (le_iSup_of_le (fun h ↦ hν (hm.symm.trans (congrArg Int.cast h))) le_rfl)
    · rw [heig_not μ hμ]; exact disjoint_bot_left
  · rw [eq_top_iff, ← A.isGradingRestricted.isInternal.submodule_iSup_eq_top]
    exact iSup_le fun n ↦ (heig_cast n).symm ▸ le_iSup eig (n : K)
  · intro μ u hu; rw [FormalVertexAxioms.selfModule_field]
    rcases em (∃ n : ℤ, (n : K) = μ) with ⟨n, rfl⟩ | hμ
    · have hL := A.L_zero_apply_of_mem (heig_cast n ▸ hu); rwa [A.L_apply, zero_add] at hL
    · rw [heig_not μ hμ, Submodule.mem_bot] at hu; simp [hu]
  · intro μ; rcases em (∃ n : ℤ, (n : K) = μ) with ⟨n, rfl⟩ | hμ
    · rw [heig_cast n]; exact A.isGradingRestricted.finiteDim n
    · rw [heig_not μ hμ]; infer_instance
  · intro μ; rcases em (∃ n : ℤ, (n : K) = μ) with ⟨n, rfl⟩ | hμ
    · obtain ⟨M₀, hM₀⟩ := A.isGradingRestricted.lowerTrunc
      refine ⟨M₀ - n, fun m hm ↦ ?_⟩
      rw [show (n : K) + (m : K) = ((n + m : ℤ) : K) by push_cast; ring, heig_cast]
      exact hM₀ (n + m) (by omega)
    · exact ⟨0, fun m _ ↦ heig_not _ fun ⟨k, hk⟩ ↦ hμ ⟨k - m, by push_cast; linear_combination hk⟩⟩

/-- Every ordinary `A`-module is admissible ($\mathbb{N}$-gradable). -/
theorem IsOrdinaryVoAModule.isAdmissible {M : Type*} [AddCommGroup M] [Module K M]
    {W : FormalVertexModule A.va M} {eig : K → Submodule K M}
    (h : IsOrdinaryVoAModule A W eig) :
    ∃ grad : ℕ → Submodule K M, IsAdmissibleVoAModule A W grad := by
  classical
  let Base : K → Prop := fun μ ↦ eig μ ≠ ⊥ ∧ ∀ m : ℤ, m < 0 → eig (μ + (m : K)) = ⊥
  have huniq : ∀ {μ₁ μ₂ : K}, Base μ₁ → Base μ₂ → ∀ k : ℤ, μ₂ = μ₁ + (k : K) → k = 0 := by
    intro μ₁ μ₂ h₁ h₂ k hk; by_contra hk0
    rcases lt_or_gt_of_ne hk0 with hlt | _
    · exact h₂.1 (hk ▸ h₁.2 k hlt)
    · have hk' : μ₁ = μ₂ + ((-k : ℤ) : K) := by push_cast; linear_combination -hk
      exact h₁.1 (hk' ▸ h₂.2 (-k) (by omega))
  have huniq_nat : ∀ {μ₁ μ₂ : K}, Base μ₁ → Base μ₂ → ∀ d₁ d₂ : ℕ,
      μ₁ + (d₁ : K) = μ₂ + (d₂ : K) → d₁ = d₂ := by
    intro μ₁ μ₂ h₁ h₂ d₁ d₂ hsum
    have hk : μ₂ = μ₁ + (((d₁ : ℤ) - (d₂ : ℤ) : ℤ) : K) := by push_cast; linear_combination -hsum
    have := huniq h₁ h₂ ((d₁ : ℤ) - (d₂ : ℤ)) hk; omega
  have hex_base : ∀ ν : K, eig ν ≠ ⊥ → ∃ μ : K, ∃ d : ℕ, Base μ ∧ ν = μ + (d : K) := by
    intro ν hν; obtain ⟨n₀, hn₀⟩ := h.lowerBounded ν
    have hn₀_le : n₀ ≤ 0 := by by_contra! hpos; exact hν (by simpa using hn₀ 0 hpos)
    let P : ℕ → Prop := fun t ↦ eig (ν + ((n₀ + (t : ℤ) : ℤ) : K)) ≠ ⊥
    have ht₀ : P (-n₀).toNat := by
      dsimp [P]; rw [show n₀ + ((-n₀).toNat : ℤ) = 0 by omega, Int.cast_zero, add_zero]; exact hν
    let t := Nat.find ⟨(-n₀).toNat, ht₀⟩
    have ht_le : t ≤ (-n₀).toNat := Nat.find_min' ⟨(-n₀).toNat, ht₀⟩ ht₀
    refine ⟨ν + ((n₀ + (t : ℤ) : ℤ) : K), (-n₀).toNat - t,
      ⟨Nat.find_spec ⟨(-n₀).toNat, ht₀⟩, fun m hm ↦ ?_⟩, ?_⟩
    · rw [show ν + ((n₀ + (t : ℤ) : ℤ) : K) + (m : K) = ν + ((n₀ + (t + m : ℤ) : ℤ) : K) by
        push_cast; ring]
      rcases lt_or_ge (t + m : ℤ) 0 with _ | _
      · exact hn₀ _ (by omega)
      · have hnot := Nat.find_min ⟨(-n₀).toNat, ht₀⟩ (m := (t + m).toNat) (by omega)
        rw [← show n₀ + ((t + m).toNat : ℤ) = n₀ + (t + m : ℤ) by omega]
        exact not_ne_iff.mp hnot
    · have hz : ((n₀ + (t : ℤ) : ℤ) : K) + (((-n₀).toNat - t : ℕ) : K) = 0 := by
        have hsum : n₀ + (t : ℤ) + (((-n₀).toNat - t : ℕ) : ℤ) = 0 := by omega
        calc _ = ((n₀ + (t : ℤ) + (((-n₀).toNat - t : ℕ) : ℤ) : ℤ) : K) := by push_cast; ring
          _ = 0 := by rw [hsum, Int.cast_zero]
      linear_combination -hz
  let grad : ℕ → Submodule K M := fun d ↦ ⨆ (μ : K) (_ : Base μ), eig (μ + (d : K))
  refine ⟨grad, (isAdmissibleVoAModule_iff A).mpr ⟨?_, ?_⟩⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_def.mpr fun i ↦ ?_, ?_⟩
    · let S : Set K := {ν : K | ∃ μ, Base μ ∧ ν = μ + (i : K)}
      let T : Set K := {ν : K | ∃ μ, Base μ ∧ ∃ j : ℕ, j ≠ i ∧ ν = μ + (j : K)}
      have hST : Disjoint S T := Set.disjoint_left.mpr fun ν ⟨μ₁, h₁, hν₁⟩ ⟨μ₂, h₂, j, hj, hν₂⟩ ↦
        hj (huniq_nat h₁ h₂ i j (hν₁.symm.trans hν₂)).symm
      exact (h.isInternal.1.disjoint_biSup_biSup hST).mono
        (iSup_le fun μ ↦ iSup_le fun hμ ↦ le_iSup₂_of_le (μ + (i : K)) ⟨μ, hμ, rfl⟩ le_rfl)
        (iSup_le fun j ↦ iSup_le fun hj ↦ iSup_le fun μ ↦ iSup_le fun hμ ↦
          le_iSup₂_of_le (μ + (j : K)) ⟨μ, hμ, j, hj, rfl⟩ le_rfl)
    · rw [eq_top_iff, ← h.isInternal.2]; refine iSup_le fun ν ↦ ?_
      by_cases hν : eig ν = ⊥
      · rw [hν]; exact bot_le
      · obtain ⟨μ, d, hμ, rfl⟩ := hex_base ν hν
        exact (le_iSup_of_le μ (le_iSup (fun _ : Base μ ↦ eig (μ + (d : K))) hμ)).trans
          (le_iSup grad d)
  · intro k a ha n u hu m
    have hshift : ∀ (ν : K) {x : M}, x ∈ eig ν →
        ((W.field a)[[m]]) x ∈ eig (ν + ((k - m - 1 : ℤ) : K)) := fun ν x hx ↦
      mem_eig_of_apply_eq_smul
        ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top eig).mpr h.isInternal)
        ((W.field A.conformalVec)[[1]]) h.eigenspace (by
        have hlie := LinearMap.congr_fun (W.lie_ncoeff_natCast A.conformalVec a 1 m) x
        rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, Nat.cast_one,
          LinearMap.sum_apply, sum_range_succ, sum_range_one] at hlie
        simp only [Nat.cast_zero, Nat.cast_one, Nat.choose_zero_right, Nat.choose_self, one_smul,
          sub_zero, add_sub_cancel_left, A.isConformal.ncoeff_zero_eq_translation,
          W.ncoeff_field_translation, LinearMap.smul_apply] at hlie
        have ha1 : ((A.va.field A.conformalVec)[[1]]) a = (k : K) • a := by
          simpa [A.L_apply] using A.L_zero_apply_of_mem ha
        rw [ha1, map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply,
          ← Int.cast_smul_eq_zsmul K, ← add_smul, h.eigenspace ν hx, map_smul] at hlie
        rw [eq_add_of_sub_eq hlie, ← add_smul, add_comm]; congr 1; push_cast; ring)
    have hmem_base : ∀ (μ : K), Base μ → ∀ {x : M}, x ∈ eig (μ + (n : K)) →
        (k + (n : ℤ) - m - 1 < 0 → ((W.field a)[[m]]) x = 0) ∧
        (∀ r : ℕ, (r : ℤ) = k + (n : ℤ) - m - 1 → ((W.field a)[[m]]) x ∈ grad r) := by
      intro μ hμ x hx; have hact := hshift (μ + (n : K)) hx
      rw [show μ + (n : K) + ((k - m - 1 : ℤ) : K) = μ + ((k + (n : ℤ) - m - 1 : ℤ) : K) by
        push_cast; ring] at hact
      refine ⟨fun hlt ↦ by rwa [hμ.2 _ hlt, Submodule.mem_bot] at hact, fun r hr ↦ ?_⟩
      rw [← hr, Int.cast_natCast] at hact
      exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hact)
    have hgrad_ind : ∀ (P : M → Prop), P 0 → (∀ x y, P x → P y → P (x + y)) →
        (∀ (μ : K), Base μ → ∀ x ∈ eig (μ + (n : K)), P x) → P u :=
      fun P h0 hadd hall ↦ Submodule.iSup_induction _ hu (motive := P)
        (fun μ _ hy ↦ Submodule.iSup_induction _ hy (motive := P) (hall μ) h0 hadd) h0 hadd
    exact ⟨fun hlt ↦ hgrad_ind _ (by simp)
        (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero]) fun μ hμ x hx ↦
          (hmem_base μ hμ hx).1 hlt,
      fun r hr ↦ hgrad_ind _ (by simp)
        (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact (grad r).add_mem h₁ h₂) fun μ hμ x hx ↦
          (hmem_base μ hμ hx).2 r hr⟩

end OrdinaryAndRationality

section RationalAndHolomorphic

/-- A grading-restricted VOA `A` (with `V : Type u`) is **rational** if every admissible
`A`-module in `Type u` is completely reducible. -/
def IsRationalVOA.{u, uK} {K : Type uK} {V : Type u} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (A : VertexOperatorAlgebra K V) : Prop :=
  A.va.IsRational A.weight

/-- Definitional unfolding of `IsRationalVOA`. -/
lemma isRationalVOA_def.{u, uK} {K : Type uK} {V : Type u} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (A : VertexOperatorAlgebra K V) :
    IsRationalVOA A = A.va.IsRational A.weight := by rw [IsRationalVOA]

/-- Explicit characterization of `IsRationalVOA`. -/
@[simp, grind =] theorem isRationalVOA_iff.{u, uK} {K : Type uK} {V : Type u} [Field K]
    [CharZero K] [AddCommGroup V] [Module K V] {A : VertexOperatorAlgebra K V} :
    IsRationalVOA A ↔ A.va.IsRational A.weight := Iff.rfl

/-- A grading-restricted VOA `A` (with `V : Type u`) is **holomorphic** if `A.va.selfModule` is
irreducible and every irreducible admissible `A`-module in `Type u` is isomorphic to
`A.va.selfModule`. -/
def IsHolomorphicVOA.{u, uK} {K : Type uK} {V : Type u} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (A : VertexOperatorAlgebra K V) : Prop :=
  A.va.IsHolomorphic A.weight

/-- Definitional unfolding of `IsHolomorphicVOA`. -/
lemma isHolomorphicVOA_def.{u, uK} {K : Type uK} {V : Type u} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (A : VertexOperatorAlgebra K V) :
    IsHolomorphicVOA A = A.va.IsHolomorphic A.weight := by rw [IsHolomorphicVOA]

/-- Explicit characterization of `IsHolomorphicVOA`. -/
@[simp, grind =] theorem isHolomorphicVOA_iff.{u, uK} {K : Type uK} {V : Type u} [Field K]
    [CharZero K] [AddCommGroup V] [Module K V] {A : VertexOperatorAlgebra K V} :
    IsHolomorphicVOA A ↔ A.va.IsHolomorphic A.weight := Iff.rfl

private lemma mem_weight_zero_zeroDerivation (a : ℂ) : a ∈ (zeroDerivationVOA ℂ).weight 0 := by
  have htop : (zeroDerivationVOA ℂ).weight 0 = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [((isCFTType_iff (zeroDerivationVOA ℂ)).mp (isCFTType_zeroDerivationVOA ℂ)).2,
      Module.finrank_self])
  rw [htop]; trivial

private lemma exists_smul_vacuum_zeroDerivation {M : Type*} [AddCommGroup M] [Module ℂ M]
    (W : FormalVertexModule (zeroDerivationVOA ℂ).va M) (a : ℂ) (n : ℤ) (u : M) :
    ((W.field a)[[n]]) u = if n = -1 then (Classical.choose (Submodule.mem_span_singleton.mp
      ((isCFTType_zeroDerivationVOA ℂ).weight_zero_eq_span_vacuum ▸
        mem_weight_zero_zeroDerivation a))) • u else 0 := by
  have hspec := Classical.choose_spec (Submodule.mem_span_singleton.mp
    ((isCFTType_zeroDerivationVOA ℂ).weight_zero_eq_span_vacuum ▸
      mem_weight_zero_zeroDerivation a))
  conv_lhs => rw [← hspec, map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply,
    W.ncoeff_field_vacuum]
  split_ifs <;> simp

private lemma isSubmodule_of_zeroDerivation {M : Type*} [AddCommGroup M] [Module ℂ M]
    (W : FormalVertexModule (zeroDerivationVOA ℂ).va M) (U : Submodule ℂ M) :
    W.IsSubmodule U := by
  rw [FormalVertexModule.isSubmodule_iff]
  intro a u hu n; rw [exists_smul_vacuum_zeroDerivation]; split_ifs <;> simp [U.smul_mem _ hu]

/-- Positive witness: `zeroDerivationVOA ℂ` is rational. -/
theorem isRationalVOA_zeroDerivationVOA : IsRationalVOA (zeroDerivationVOA ℂ) := by
  classical
  rw [isRationalVOA_iff, TauCeti.FormalVertexAxioms.isRational_iff,
    TauCeti.FormalVertexAxioms.isRationalIn_iff]
  intro M _ _ W _ _
  rw [TauCeti.FormalVertexModule.isCompletelyReducible_iff]
  let b := Module.Basis.ofVectorSpace ℂ M; let ι := Module.Basis.ofVectorSpaceIndex ℂ M
  let U : ι → Submodule ℂ M := fun i ↦ Submodule.span ℂ {b i}
  refine ⟨ι, inferInstance, U, fun i ↦ isSubmodule_of_zeroDerivation W (U i),
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top U).mpr
      ⟨b.linearIndependent.iSupIndep_span_singleton,
        by rw [Submodule.iSup_span, ← Set.range_eq_iUnion, b.span_eq]⟩, fun i ↦ ?_⟩
  rw [FormalVertexModule.isIrreducible_iff]
  refine ⟨⟨⟨0, Submodule.zero_mem _⟩, ⟨b i, Submodule.subset_span rfl⟩,
      fun h ↦ b.ne_zero i (congrArg Subtype.val h).symm⟩,
    fun S _ ↦ or_iff_not_imp_left.mpr fun hbot ↦ ?_⟩
  obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
  have hc0 : c ≠ 0 := fun h0 ↦ hx0 (Subtype.ext (by rw [← hc, h0, zero_smul]; rfl))
  have hbi : (⟨b i, Submodule.subset_span rfl⟩ : U i) ∈ S := by
    convert S.smul_mem c⁻¹ hxS using 1; apply Subtype.ext; simp [← hc, inv_smul_smul₀ hc0]
  exact eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp y.2
    convert S.smul_mem d hbi using 1; exact Subtype.ext hd.symm

/-- Positive witness: `zeroDerivationVOA ℂ` is holomorphic. -/
theorem isHolomorphicVOA_zeroDerivationVOA : IsHolomorphicVOA (zeroDerivationVOA ℂ) := by
  rw [isHolomorphicVOA_iff, TauCeti.FormalVertexAxioms.isHolomorphic_iff]
  have hvac0 : (zeroDerivationVOA ℂ).va.vacuum ≠ 0 := fun h0 ↦ by
    have h1 := ((isCFTType_iff (zeroDerivationVOA ℂ)).mp (isCFTType_zeroDerivationVOA ℂ)).2
    rw [(isCFTType_zeroDerivationVOA ℂ).weight_zero_eq_span_vacuum, h0,
      Submodule.span_zero_singleton, finrank_bot] at h1; omega
  have hselfIrr :
      (FormalVertexAxioms.selfModule (zeroDerivationVOA ℂ).va).IsIrreducible := by
    rw [FormalVertexModule.isIrreducible_iff]
    refine ⟨⟨⟨0, (zeroDerivationVOA ℂ).va.vacuum, hvac0.symm⟩⟩, fun U _ ↦ ?_⟩
    by_cases hU : U = ⊥
    · exact Or.inl hU
    · obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
      refine Or.inr (eq_top_iff.mpr fun y _ ↦ ?_)
      convert U.smul_mem (y * x⁻¹) hxU using 1; simp [hx0]
  refine ⟨hselfIrr, fun M _ _ W _ _ hIrr ↦ ?_⟩
  have : Nontrivial M := hIrr.nontrivial; obtain ⟨u, hu⟩ := exists_ne (0 : M)
  have hspan : Submodule.span ℂ ({u} : Set M) = ⊤ :=
    (hIrr.eq_bot_or_eq_top (isSubmodule_of_zeroDerivation W _)).resolve_left fun hbot ↦
      hu (by simpa [hbot] using Submodule.subset_span (R := ℂ) (Set.mem_singleton u))
  let f : ℂ →ₗ[ℂ] M :=
    { toFun := (· • u), map_add' := fun _ _ ↦ add_smul _ _ u,
      map_smul' := fun _ _ ↦ by simp [mul_smul] }
  have hf_bij : Function.Bijective f :=
    ⟨fun c₁ c₂ h ↦ sub_eq_zero.mp ((smul_eq_zero.mp
      (by rw [sub_smul, sub_eq_zero]; exact h)).resolve_right hu),
     fun x ↦ Submodule.mem_span_singleton.mp (by rw [hspan]; trivial : x ∈ _)⟩
  have hsc : ∀ c : ℂ, ∃ r : ℂ, c = r • (zeroDerivationVOA ℂ).va.vacuum := fun c ↦
    let ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      ((isCFTType_zeroDerivationVOA ℂ).weight_zero_eq_span_vacuum ▸
        mem_weight_zero_zeroDerivation c)
    ⟨r, hr.symm⟩
  let equiv₀ : ℂ ≃ₗ[ℂ] ℂ :=
    { toFun := (· • (zeroDerivationVOA ℂ).va.vacuum), invFun := fun c ↦ (hsc c).choose,
      left_inv := fun c ↦ smul_left_injective ℂ hvac0 (hsc _).choose_spec.symm,
      right_inv := fun c ↦ (hsc c).choose_spec.symm,
      map_add' := fun _ _ ↦ add_smul _ _ _, map_smul' := fun _ _ ↦ smul_assoc _ _ _ }
  let eqv := equiv₀.symm.trans (LinearEquiv.ofBijective f hf_bij)
  refine ⟨(⟨eqv, fun a n c ↦ ?_⟩ :
      FormalVertexModuleEquiv (FormalVertexAxioms.selfModule (zeroDerivationVOA ℂ).va) W).symm⟩
  rw [exists_smul_vacuum_zeroDerivation W a n (eqv c),
    exists_smul_vacuum_zeroDerivation
      (FormalVertexAxioms.selfModule (zeroDerivationVOA ℂ).va) a n c]
  split_ifs
  · exact map_smul eqv _ c
  · exact map_zero eqv

/-- The $2$-dimensional commutative non-semisimple VOA on `DualNumber ℂ = ℂ[ε]/(ε²)` with
trivial derivation, conformal vector `0`, central charge `0`, and weight concentrated in degree `0`.
-/
def dualNumberVOA : VertexOperatorAlgebra ℂ (DualNumber ℂ) where
  va := (0 : Derivation ℂ (DualNumber ℂ) (DualNumber ℂ)).formalVertexAxioms
  conformalVec := 0; centralCharge := 0; weight n := if n = 0 then ⊤ else ⊥
  isConformal := by rw [TauCeti.FormalVertexAxioms.isConformalVector_iff_field]; simp
  isGradingRestricted := by
    let wt : ℤ → Submodule ℂ (DualNumber ℂ) := fun n ↦ if n = 0 then ⊤ else ⊥
    refine
      { isInternal := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top wt).mpr
          ⟨iSupIndep_def.mpr fun i ↦ by
            rcases eq_or_ne i 0 with rfl | hi
            · simp [(by simp [wt] : (⨆ (j : ℤ) (_ : j ≠ 0), wt j) = ⊥)]
            · simp [wt, hi], eq_top_iff.mpr (by simpa [wt] using le_iSup wt 0)⟩
        eigenspace := fun n v hv ↦ by
          rcases eq_or_ne n 0 with rfl | hn
          · simp
          · simp [show v = 0 by simpa [wt, hn] using hv]
        lowerTrunc := ⟨0, fun n hn ↦ by simp [hn.ne]⟩
        finiteDim := fun n ↦ by
          rcases eq_or_ne n 0 with rfl | hn
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            exact Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := DualNumber ℂ)).symm
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]; infer_instance
        vacuum_mem := by simp
        ncoeff_mem := fun {m n} k {u v} hu hv ↦ ?_ }
    rcases eq_or_ne m 0 with rfl | hm; swap; · simp [show u = 0 by simpa [hm] using hu]
    rcases eq_or_ne n 0 with rfl | hn; swap; · simp [show v = 0 by simpa [hn] using hv]
    rcases eq_or_ne k (-1) with rfl | hk
    · simp
    · have hz : (((0 : Derivation ℂ (DualNumber ℂ) (DualNumber ℂ)).formalVertexAxioms.field
          u)[[k]]) = 0 := by
        rcases le_or_gt 0 k with hk0 | _
        · exact Derivation.ncoeff_formalVertexAxioms_field_of_nonneg 0 u hk0
        · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -(j + 1 : ℕ) - 1 := ⟨(-k - 2).toNat, by omega⟩
          rw [Derivation.ncoeff_formalVertexAxioms_field_neg 0 u (j + 1)]; simp [pow_succ]
      rw [LinearMap.congr_fun hz v]; exact Submodule.zero_mem _

/-- Underlying formal vertex algebra of `dualNumberVOA`. -/
@[simp] theorem dualNumberVOA_va :
    dualNumberVOA.va = (0 : Derivation ℂ (DualNumber ℂ) (DualNumber ℂ)).formalVertexAxioms := by
  rw [dualNumberVOA]

/-- Weight subspaces of `dualNumberVOA`. -/
@[simp] theorem dualNumberVOA_weight (n : ℤ) :
    dualNumberVOA.weight n = if n = 0 then ⊤ else ⊥ := by rw [dualNumberVOA]

private abbrev dualEpsSubmodule : Submodule ℂ (DualNumber ℂ) :=
  (Ideal.span ({DualNumber.eps} : Set (DualNumber ℂ))).restrictScalars ℂ

private lemma isSubmodule_eps_dualNumber :
    (FormalVertexAxioms.selfModule dualNumberVOA.va).IsSubmodule dualEpsSubmodule := by
  rw [FormalVertexModule.isSubmodule_iff]
  intro a u hu n; rw [FormalVertexAxioms.selfModule_field, dualNumberVOA_va]
  rcases le_or_gt 0 n with hn | _
  · rw [Derivation.ncoeff_formalVertexAxioms_field_of_nonneg 0 a hn, LinearMap.zero_apply]
    exact Ideal.zero_mem _
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    rw [Derivation.ncoeff_formalVertexAxioms_field_neg]
    cases k with
    | zero => simpa [LinearMap.mulLeft_apply] using Ideal.mul_mem_left _ a hu
    | succ k => simp [pow_succ]

private lemma span_eps_ne_bot : dualEpsSubmodule ≠ ⊥ := fun hbot ↦
  DualNumber.eps_ne_zero ((Submodule.mem_bot ℂ).mp
    (by rw [← hbot]; exact Ideal.subset_span (Set.mem_singleton _)))

private lemma span_eps_ne_top : dualEpsSubmodule ≠ ⊤ := fun htop ↦ by
  obtain ⟨_, hq⟩ := Ideal.mem_span_singleton.mp
    (show (1 : DualNumber ℂ) ∈ dualEpsSubmodule by rw [htop]; trivial)
  simpa using congrArg TrivSqZeroExt.fst hq

/-- Negative witness: `dualNumberVOA` is not holomorphic because `(ε)` is a proper nonzero vertex
submodule of its adjoint module. -/
theorem not_isHolomorphicVOA_dualNumberVOA : ¬ IsHolomorphicVOA dualNumberVOA := fun hHol ↦ by
  rw [isHolomorphicVOA_iff, TauCeti.FormalVertexAxioms.isHolomorphic_iff] at hHol
  exact (hHol.1.eq_bot_or_eq_top isSubmodule_eps_dualNumber).elim span_eps_ne_bot span_eps_ne_top

/-- Negative witness: `dualNumberVOA` is not rational because its $\mathbb{N}$-gradable adjoint
module admits no vertex-submodule complement to `(ε)`. -/
theorem not_isRationalVOA_dualNumberVOA : ¬ IsRationalVOA dualNumberVOA := fun hRat ↦ by
  classical
  rw [isRationalVOA_iff, TauCeti.FormalVertexAxioms.isRational_iff,
    TauCeti.FormalVertexAxioms.isRationalIn_iff] at hRat
  obtain ⟨grad, hgrad⟩ := (IsOrdinaryVoAModule.selfModule dualNumberVOA).isAdmissible
  rw [isAdmissibleVoAModule_iff] at hgrad
  obtain ⟨ι, _, U, hU, hInt, hIrr⟩ := (TauCeti.FormalVertexModule.isCompletelyReducible_iff).mp
    (hRat (DualNumber ℂ) (FormalVertexAxioms.selfModule dualNumberVOA.va) grad hgrad)
  obtain ⟨i, hi⟩ : ∃ i : ι, ¬ U i ≤ dualEpsSubmodule := by
    by_contra! hall
    exact span_eps_ne_top (eq_top_iff.mpr (hInt.submodule_iSup_eq_top ▸ iSup_le hall))
  let S : Submodule ℂ (U i) := (U i ⊓ dualEpsSubmodule).comap (U i).subtype
  have hS_sub : (hU i).submodule.IsSubmodule S := by
    rw [FormalVertexModule.isSubmodule_iff]; intro a u hu n
    change (((hU i).submodule.field a)[[n]]) u ∈ (U i ⊓ dualEpsSubmodule).comap (U i).subtype
    rw [Submodule.mem_comap, Submodule.coe_subtype, (hU i).coe_ncoeff_submodule_field_apply]
    exact ⟨(hU i).ncoeff_mem a u.2 n, isSubmodule_eps_dualNumber.ncoeff_mem a hu.2 n⟩
  have hUI : U i ⊓ dualEpsSubmodule = ⊥ := by
    rcases (hIrr i).eq_bot_or_eq_top hS_sub with hbot | htop
    · refine eq_bot_iff.mpr fun x hx ↦ ?_
      have hxS : (⟨x, hx.1⟩ : U i) ∈ S := hx
      rw [hbot, Submodule.mem_bot] at hxS; exact congrArg Subtype.val hxS
    · exact absurd (fun x hx ↦ (by rw [htop]; trivial : (⟨x, hx⟩ : U i) ∈ S).2) hi
  apply hi; intro u hu
  have hmul_U : DualNumber.eps * u ∈ U i := by
    have hact := (hU i).ncoeff_mem DualNumber.eps hu (-1)
    rwa [FormalVertexAxioms.selfModule_field, dualNumberVOA_va,
      Derivation.ncoeff_neg_one_formalVertexAxioms_field_apply] at hact
  have hmul_0 : DualNumber.eps * u = 0 := (Submodule.mem_bot ℂ).mp
    (hUI ▸ ⟨hmul_U, Ideal.mul_mem_right u _ (Ideal.subset_span (Set.mem_singleton _))⟩)
  have hfst : u.fst = 0 := by simpa using congrArg TrivSqZeroExt.snd hmul_0
  have hu_eq : u = TrivSqZeroExt.inl u.snd * DualNumber.eps := by
    rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq u, hfst, TrivSqZeroExt.inl_zero, zero_add]
    ext <;> simp
  rw [hu_eq]
  exact Ideal.mul_mem_left _ (TrivSqZeroExt.inl u.snd) (Ideal.subset_span (Set.mem_singleton _))

end RationalAndHolomorphic

/-! ### 4. Graded $q$-Characters and Conformal Blocks on $\mathbb{P}^1$ -/

section QCharacters

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebra K V)

section QCharDefs

variable {M : Type*} [AddCommGroup M] [Module K M] (W : FormalVertexModule A.va M)
  (grad : ℕ → Submodule K M)

/-- Restriction of `zeroMode A W a` to the $n$-th admissible graded piece `grad n`. -/
def zeroModeOnGrad (hgrad : IsAdmissibleVoAModule A W grad) (a : V) (n : ℕ) :
    Module.End K (grad n) :=
  (zeroMode A W a).restrict fun u hu ↦
    weight_induction A (P := fun x ↦ zeroMode A W x u ∈ grad n) (by simp)
      (fun _ _ hx hy ↦ by rw [map_add, LinearMap.add_apply]; exact (grad n).add_mem hx hy)
      (fun {k b} hb ↦ by
        rw [zeroMode_of_mem A W hb]
        exact (((isAdmissibleVoAModule_iff A).mp hgrad).ncoeff_mem hb hu (k - 1)).2 n (by omega))
      a

/-- Coercion of `zeroModeOnGrad A W grad hgrad a n u` to `M`. -/
@[simp, grind =] theorem coe_zeroModeOnGrad_apply (hgrad : IsAdmissibleVoAModule A W grad)
    (a : V) (n : ℕ) (u : grad n) :
    ((zeroModeOnGrad A W grad hgrad a n u : grad n) : M) = zeroMode A W a u := by
  rw [zeroModeOnGrad, LinearMap.restrict_apply]

/-- On `grad n`, the zero mode of the vacuum vector acts as the identity. -/
@[simp] theorem zeroModeOnGrad_vacuum (hgrad : IsAdmissibleVoAModule A W grad) (n : ℕ) :
    zeroModeOnGrad A W grad hgrad A.va.vacuum n = 1 :=
  LinearMap.ext fun u ↦ Subtype.ext (by simp)

/-- The **$1$-point $q$-trace** $\mathrm{tr}_W\,o_W(a)\,q^{L_0} = \sum_{n \ge 0}
\mathrm{tr}_{W_n}(o_W(a))\,q^n \in K\llbracket q \rrbracket$ on an admissible module `(W, grad)`
with finite-dimensional graded pieces. -/
def traceQCharacter (hgrad : IsAdmissibleVoAModule A W grad)
    (hfin : ∀ n, Module.Finite K (grad n)) (a : V) : PowerSeries K :=
  PowerSeries.mk fun n ↦
    let _ := hfin n
    Matrix.trace (LinearMap.toMatrix (Module.finBasis K (grad n))
      (Module.finBasis K (grad n)) (zeroModeOnGrad A W grad hgrad a n))

/-- The $n$-th coefficient of `traceQCharacter A W grad hgrad hfin a` equals the trace of
`zeroModeOnGrad A W grad hgrad a n`. -/
@[simp, grind =] theorem coeff_traceQCharacter (hgrad : IsAdmissibleVoAModule A W grad)
    (hfin : ∀ n, Module.Finite K (grad n)) (a : V) (n : ℕ) :
    PowerSeries.coeff n (traceQCharacter A W grad hgrad hfin a) =
      LinearMap.trace K (grad n) (zeroModeOnGrad A W grad hgrad a n) := by
  rw [traceQCharacter, PowerSeries.coeff_mk]; let _ := hfin n
  exact (LinearMap.trace_eq_matrix_trace K (Module.finBasis K (grad n)) _).symm

/-- The **graded $q$-character** $\chi_W(q) = \sum_{n \ge 0} (\dim_K W_n)\,q^n$ of an admissible
module `(W, grad)` with finite-dimensional graded pieces. -/
def qCharacter (hgrad : IsAdmissibleVoAModule A W grad)
    (hfin : ∀ n, Module.Finite K (grad n)) : PowerSeries K :=
  traceQCharacter A W grad hgrad hfin A.va.vacuum

/-- Definitional unfolding of `qCharacter`. -/
lemma qCharacter_def (hgrad : IsAdmissibleVoAModule A W grad)
    (hfin : ∀ n, Module.Finite K (grad n)) :
    qCharacter A W grad hgrad hfin = traceQCharacter A W grad hgrad hfin A.va.vacuum := by
  rw [qCharacter]

/-- The $n$-th coefficient of `qCharacter A W grad hgrad hfin` equals `dim_K (grad n)`. -/
@[simp, grind =] theorem coeff_qCharacter (hgrad : IsAdmissibleVoAModule A W grad)
    (hfin : ∀ n, Module.Finite K (grad n)) (n : ℕ) :
    PowerSeries.coeff n (qCharacter A W grad hgrad hfin) = (Module.finrank K (grad n) : K) := by
  rw [qCharacter_def, coeff_traceQCharacter, zeroModeOnGrad_vacuum]
  let _ := hfin n; exact LinearMap.trace_one K (grad n)

end QCharDefs

/-- **Top-level vanishing of $q$-traces for $O(V)$**: for every $a \in O(V)$, the $q^0$-term of
`traceQCharacter A W grad hgrad hfin a` vanishes. -/
theorem zeroModeTraceQCharacter {M : Type*} [AddCommGroup M] [Module K M]
    {W : FormalVertexModule A.va M} {grad : ℕ → Submodule K M}
    (hgrad : IsAdmissibleVoAModule A W grad) (hfin : ∀ n, Module.Finite K (grad n))
    {a : V} (ha : a ∈ zhuIdeal A) :
    PowerSeries.coeff 0 (traceQCharacter A W grad hgrad hfin a) = 0 := by
  rw [coeff_traceQCharacter]
  have hzero : zeroModeOnGrad A W grad hgrad a 0 = 0 := LinearMap.ext fun u ↦ Subtype.ext (by
    rw [coe_zeroModeOnGrad_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero, zeroMode_def]
    refine VertexAlgebra.moduleZeroMode_eq_zero_of_mem_zhuIdeal W A.isGradingRestricted
      (zhuIdeal_def A ▸ ha) ?_
    rw [TauCeti.FormalVertexModule.mem_singularSubmodule_iff]
    exact fun k v hv m hm ↦
      (((isAdmissibleVoAModule_iff A).mp hgrad).ncoeff_mem hv u.2 m).1 (by omega))
  rw [hzero, map_zero]

end QCharacters

section ConformalBlocks

variable {K : Type*} [Field K]

section PiTensorSlotSec

variable {N : ℕ} {M : Fin N → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]

/-- Action of an endomorphism `T` on the $j$-th factor of `⨂[K] i : Fin N, M i`. -/
def piTensorSlot (j : Fin N) (T : Module.End K (M j)) :
    Module.End K (⨂[K] i : Fin N, M i) :=
  PiTensorProduct.map fun i ↦ if h : i = j then (h.symm ▸ T) else LinearMap.id

/-- Action of `piTensorSlot j T` on a pure tensor `PiTensorProduct.tprod K v`. -/
@[simp, grind =] theorem piTensorSlot_tprod (j : Fin N) (T : Module.End K (M j)) (v : ∀ i, M i) :
    piTensorSlot (K := K) j T (PiTensorProduct.tprod K v) =
      PiTensorProduct.tprod K (Function.update v j (T (v j))) := by
  rw [piTensorSlot, PiTensorProduct.map_tprod]; congr 1; funext i
  rcases eq_or_ne i j with rfl | h <;> simp [*]

/-- Inserting the identity operator into slot `j` yields the identity on the tensor product. -/
@[simp] theorem piTensorSlot_id (j : Fin N) :
    piTensorSlot (K := K) (M := M) j (1 : Module.End K (M j)) = 1 :=
  PiTensorProduct.ext <| MultilinearMap.ext fun _ ↦ by simp [Function.update_eq_self]

/-- Inserting `0` into slot `j` yields the zero endomorphism. -/
@[simp] theorem piTensorSlot_zero (j : Fin N) :
    piTensorSlot (K := K) (M := M) j (0 : Module.End K (M j)) = 0 :=
  PiTensorProduct.ext <| MultilinearMap.ext fun _ ↦ by
    simp [(PiTensorProduct.tprod K).map_update_zero]

/-- Additivity of `piTensorSlot j` in the slot operator. -/
theorem piTensorSlot_add (j : Fin N) (T₁ T₂ : Module.End K (M j)) :
    piTensorSlot (K := K) j (T₁ + T₂) = piTensorSlot j T₁ + piTensorSlot j T₂ :=
  PiTensorProduct.ext <| MultilinearMap.ext fun _ ↦ by simp [MultilinearMap.map_update_add]

/-- Scalar linearity of `piTensorSlot j` in the slot operator. -/
theorem piTensorSlot_smul (j : Fin N) (c : K) (T : Module.End K (M j)) :
    piTensorSlot (K := K) j (c • T) = c • piTensorSlot j T :=
  PiTensorProduct.ext <| MultilinearMap.ext fun _ ↦ by simp [MultilinearMap.map_update_smul]

/-- Multiplicativity of `piTensorSlot j` in the slot operator. -/
theorem piTensorSlot_mul (j : Fin N) (T₁ T₂ : Module.End K (M j)) :
    piTensorSlot (K := K) j (T₁ * T₂) = piTensorSlot j T₁ * piTensorSlot j T₂ :=
  PiTensorProduct.ext <| MultilinearMap.ext fun _ ↦ by simp [Function.update_idem]

end PiTensorSlotSec

/-- Regularity at $\infty \in \mathbb{P}^1$ of a rational section
$P(t) + \sum_{j, r} Q_j(r) (t - z_j)^{-r - 1}$ paired with a state of conformal weight $m$,
requiring $P(t) = O(t^{2m - 2})$ and vanishing of negative powers of $1/t$ of order $< 1 - 2m$. -/
def IsRegularSectionAtInfty {N : ℕ} (z : Fin N → K) (m : ℤ) (P : Polynomial K)
    (Q : Fin N → (ℕ →₀ K)) : Prop :=
  (∀ d : ℕ, P.coeff d ≠ 0 → (d : ℤ) ≤ 2 * m - 2) ∧
  ∀ s : ℕ, (s : ℤ) < 1 - 2 * m →
    ∑ j : Fin N, ∑ r ∈ range (s + 1), (s.choose r : K) • (Q j r * z j ^ (s - r)) = 0

/-- Definitional unfolding of `IsRegularSectionAtInfty`. -/
lemma isRegularSectionAtInfty_def {N : ℕ} (z : Fin N → K) (m : ℤ) (P : Polynomial K)
    (Q : Fin N → (ℕ →₀ K)) :
    IsRegularSectionAtInfty z m P Q =
      ((∀ d : ℕ, P.coeff d ≠ 0 → (d : ℤ) ≤ 2 * m - 2) ∧
       ∀ s : ℕ, (s : ℤ) < 1 - 2 * m →
         ∑ j : Fin N, ∑ r ∈ range (s + 1), (s.choose r : K) • (Q j r * z j ^ (s - r)) = 0) := by
  rw [IsRegularSectionAtInfty]

/-- Explicit characterization of `IsRegularSectionAtInfty`. -/
theorem isRegularSectionAtInfty_iff {N : ℕ} {z : Fin N → K} {m : ℤ} {P : Polynomial K}
    {Q : Fin N → (ℕ →₀ K)} :
    IsRegularSectionAtInfty z m P Q ↔
      (∀ d : ℕ, P.coeff d ≠ 0 → (d : ℤ) ≤ 2 * m - 2) ∧
      ∀ s : ℕ, (s : ℤ) < 1 - 2 * m →
        ∑ j : Fin N, ∑ r ∈ range (s + 1), (s.choose r : K) • (Q j r * z j ^ (s - r)) = 0 :=
  Iff.rfl

/-- Weight-$0$ regularity at $\infty$: $P = 0$ and the residues at all marked points sum to $0$.
-/
theorem isRegularSectionAtInfty_zero_iff {N : ℕ} {z : Fin N → K} {P : Polynomial K}
    {Q : Fin N → (ℕ →₀ K)} :
    IsRegularSectionAtInfty z 0 P Q ↔ P = 0 ∧ ∑ j : Fin N, Q j 0 = 0 := by
  rw [isRegularSectionAtInfty_iff]
  refine ⟨fun ⟨hP, hQ⟩ ↦ ⟨AddMonoidAlgebra.ext <| Finsupp.ext fun d ↦ by
      by_contra hd; have := hP d (by simpa using hd); omega, by simpa using hQ 0 (by omega)⟩,
    fun ⟨hP, hsum⟩ ↦ ⟨fun d hd ↦ by simp [hP] at hd, fun s hs ↦ ?_⟩⟩
  obtain rfl : s = 0 := by omega
  simpa using hsum

/-- Weight-$1$ regularity at $\infty$: $P$ is a constant polynomial and $Q$ is unconstrained. -/
theorem isRegularSectionAtInfty_one_iff {N : ℕ} {z : Fin N → K} {P : Polynomial K}
    {Q : Fin N → (ℕ →₀ K)} :
    IsRegularSectionAtInfty z 1 P Q ↔ ∃ c : K, P = Polynomial.C c := by
  rw [isRegularSectionAtInfty_iff]
  refine ⟨fun ⟨hP, _⟩ ↦ ⟨P.coeff 0, AddMonoidAlgebra.ext <| Finsupp.ext fun d ↦ ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨fun d hd ↦ ?_, fun _ hs ↦ by omega⟩⟩
  · cases d with
    | zero => simp
    | succ d => by_contra hd; have := hP (d + 1) (by simpa using hd); omega
  · cases d with | zero => omega | succ d => simp [hc] at hd

private def taylorCoeffOp {V M : Type*} [AddCommGroup V] [Module K V] [AddCommGroup M]
    [Module K M] {A : TauCeti.FormalVertexAxioms K V} (W : FormalVertexModule A M)
    (a : V) (c : Kˣ) (r : ℕ) : Module.End K M where
  toFun u := ∑ᶠ s : ℕ,
    ((-1 : K) ^ s * ((r + s).choose s : K) * (c : K)⁻¹ ^ (r + 1 + s)) • ((W.field a)[[s]]) u
  map_add' u₁ u₂ := by
    obtain ⟨S₁, hS₁⟩ := (W.field a).exists_forall_ncoeff_apply_eq_zero u₁
    obtain ⟨S₂, hS₂⟩ := (W.field a).exists_forall_ncoeff_apply_eq_zero u₂
    rw [finsum_eq_sum_range_of_vanish _ (N := max S₁ S₂)
        (fun s _ ↦ by rw [map_add, hS₁ s (by omega), hS₂ s (by omega), add_zero, smul_zero]),
      finsum_eq_sum_range_of_vanish _ (N := max S₁ S₂)
        (fun s _ ↦ by rw [hS₁ s (by omega), smul_zero]),
      finsum_eq_sum_range_of_vanish _ (N := max S₁ S₂)
        (fun s _ ↦ by rw [hS₂ s (by omega), smul_zero]), ← sum_add_distrib]
    exact sum_congr rfl fun s _ ↦ by rw [map_add, smul_add]
  map_smul' α u := by
    obtain ⟨S, hS⟩ := (W.field a).exists_forall_ncoeff_apply_eq_zero u; simp only [RingHom.id_apply]
    rw [finsum_eq_sum_range_of_vanish _ (N := S)
        (fun s _ ↦ by rw [map_smul, hS s (by omega), smul_zero, smul_zero]),
      finsum_eq_sum_range_of_vanish _ (N := S) (fun s _ ↦ by rw [hS s (by omega), smul_zero]),
      smul_sum]
    exact sum_congr rfl fun s _ ↦ by rw [map_smul, smul_comm]

section GlobalSectionSec

variable {V : Type*} [AddCommGroup V] [Module K V] {A : TauCeti.FormalVertexAxioms K V}
  {N : ℕ} {M : Fin N → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]

private def slotSectionOp (W : ∀ i, FormalVertexModule A (M i)) (z : Fin N → K)
    (hz : Function.Injective z) (a : V) (P : Polynomial K) (Q : Fin N → (ℕ →₀ K))
    (j : Fin N) : Module.End K (M j) :=
  (∑ s ∈ range (P.natDegree + 1), (Polynomial.hasseDeriv s P).eval (z j) • ((W j).field a)[[s]]) +
  (∑ r ∈ (Q j).support, Q j r • ((W j).field a)[[-(r : ℤ) - 1]]) +
  ∑ i : Fin N, if h : i = j then 0 else ∑ r ∈ (Q i).support,
    Q i r • taylorCoeffOp (W j) a (Units.mk0 (z j - z i) (sub_ne_zero.mpr (hz.ne (Ne.symm h)))) r

/-- The **global rational-section operator** $\sum_{j=1}^N \mathrm{Res}_{t=z_j}(f(t)\,
Y_{W_j}(a, t - z_j)\,dt)$ acting on $\bigotimes_{i=1}^N M_i$ for $f(t) = P(t) +
\sum_{i, r} Q_i(r)(t - z_i)^{-r - 1}$ and pairwise distinct marked points $z : \mathrm{Fin}\,N
\hookrightarrow K$. -/
def globalSectionOp (W : ∀ i, FormalVertexModule A (M i)) (z : Fin N → K)
    (hz : Function.Injective z) (a : V) (P : Polynomial K) (Q : Fin N → (ℕ →₀ K)) :
    Module.End K (⨂[K] i : Fin N, M i) :=
  ∑ j : Fin N, piTensorSlot j (slotSectionOp W z hz a P Q j)

/-- Action of `globalSectionOp` on a pure tensor `PiTensorProduct.tprod K v`. -/
theorem globalSectionOp_tprod (W : ∀ i, FormalVertexModule A (M i)) (z : Fin N → K)
    (hz : Function.Injective z) (a : V) (P : Polynomial K) (Q : Fin N → (ℕ →₀ K))
    (v : ∀ i, M i) :
    globalSectionOp W z hz a P Q (PiTensorProduct.tprod K v) =
      ∑ j : Fin N, PiTensorProduct.tprod K (Function.update v j
        ((∑ s ∈ range (P.natDegree + 1),
            (Polynomial.hasseDeriv s P).eval (z j) • (((W j).field a)[[s]]) (v j)) +
          (∑ r ∈ (Q j).support, Q j r • (((W j).field a)[[-(r : ℤ) - 1]]) (v j)) +
          ∑ i : Fin N, if i = j then 0 else
            ∑ r ∈ (Q i).support, Q i r •
              ∑ᶠ s : ℕ, ((-1 : K) ^ s * ((r + s).choose s : K) *
                (z j - z i)⁻¹ ^ (r + 1 + s)) • (((W j).field a)[[s]]) (v j))) := by
  rw [globalSectionOp, LinearMap.sum_apply]; refine sum_congr rfl fun j _ ↦ ?_
  rw [piTensorSlot_tprod]; congr 2; rw [slotSectionOp]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]; congr 1
  refine sum_congr rfl fun i _ ↦ ?_; split_ifs
  · simp
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply]; rfl

/-- Evaluating `globalSectionOp` at `a = 0` gives `0`. -/
@[simp] theorem globalSectionOp_zero_state (W : ∀ i, FormalVertexModule A (M i))
    (z : Fin N → K) (hz : Function.Injective z) (P : Polynomial K) (Q : Fin N → (ℕ →₀ K)) :
    globalSectionOp W z hz 0 P Q = 0 := by
  have ht : ∀ j, taylorCoeffOp (W j) 0 = fun _ _ ↦ 0 := fun j ↦ by
    funext c r; exact LinearMap.ext fun u ↦ by simp [taylorCoeffOp]
  rw [globalSectionOp]; refine sum_eq_zero fun j _ ↦ ?_
  have hs : slotSectionOp W z hz 0 P Q j = 0 := by rw [slotSectionOp]; simp [ht j]
  rw [hs, piTensorSlot_zero]

end GlobalSectionSec

section CoinvariantSec

variable [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebra K V) {N : ℕ} {M : Fin N → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]

/-- The **coinvariant submodule** inside $\bigotimes_{i=1}^N M_i$ spanned by the images of all
global rational-section operators regular at $\infty \in \mathbb{P}^1$. -/
def coinvariantSubmodule (W : ∀ i, FormalVertexModule A.va (M i)) (z : Fin N → K)
    (hz : Function.Injective z) : Submodule K (⨂[K] i : Fin N, M i) :=
  Submodule.span K { y | ∃ (m : ℤ) (a : V) (_ : a ∈ A.weight m) (P : Polynomial K)
    (Q : Fin N → (ℕ →₀ K)) (_ : IsRegularSectionAtInfty z m P Q) (u : ⨂[K] i : Fin N, M i),
    y = globalSectionOp W z hz a P Q u }

/-- Definitional unfolding of `coinvariantSubmodule`. -/
lemma coinvariantSubmodule_def (W : ∀ i, FormalVertexModule A.va (M i)) (z : Fin N → K)
    (hz : Function.Injective z) :
    coinvariantSubmodule A W z hz = Submodule.span K { y | ∃ (m : ℤ) (a : V) (_ : a ∈ A.weight m)
      (P : Polynomial K) (Q : Fin N → (ℕ →₀ K)) (_ : IsRegularSectionAtInfty z m P Q)
      (u : ⨂[K] i : Fin N, M i), y = globalSectionOp W z hz a P Q u } := by
  rw [coinvariantSubmodule]

/-- Every global regular section image lies in `coinvariantSubmodule A W z hz`. -/
theorem globalSectionOp_mem_coinvariantSubmodule (W : ∀ i, FormalVertexModule A.va (M i))
    (z : Fin N → K) (hz : Function.Injective z) {m : ℤ} {a : V} (ha : a ∈ A.weight m)
    {P : Polynomial K} {Q : Fin N → (ℕ →₀ K)} (hreg : IsRegularSectionAtInfty z m P Q)
    (u : ⨂[K] i : Fin N, M i) :
    globalSectionOp W z hz a P Q u ∈ coinvariantSubmodule A W z hz := by
  rw [coinvariantSubmodule_def]; exact Submodule.subset_span ⟨m, a, ha, P, Q, hreg, u, rfl⟩

/-- Containment criterion for `coinvariantSubmodule A W z hz`. -/
theorem coinvariantSubmodule_le_iff {W : ∀ i, FormalVertexModule A.va (M i)}
    {z : Fin N → K} {hz : Function.Injective z} {S : Submodule K (⨂[K] i : Fin N, M i)} :
    coinvariantSubmodule A W z hz ≤ S ↔
      ∀ (m : ℤ) {a : V}, a ∈ A.weight m → ∀ {P : Polynomial K} {Q : Fin N → (ℕ →₀ K)},
        IsRegularSectionAtInfty z m P Q → ∀ u : ⨂[K] i : Fin N, M i,
          globalSectionOp W z hz a P Q u ∈ S := by
  rw [coinvariantSubmodule_def, Submodule.span_le]
  exact ⟨fun h m a ha P Q hreg u ↦ h ⟨m, a, ha, P, Q, hreg, u, rfl⟩,
    fun h _ ⟨m, a, ha, P, Q, hreg, u, hy⟩ ↦ hy ▸ h m ha hreg u⟩

/-- The **space of coinvariants** $(\bigotimes_{i=1}^N M_i) / \mathrm{coinv}$. -/
abbrev coinvariantSpace (W : ∀ i, FormalVertexModule A.va (M i)) (z : Fin N → K)
    (hz : Function.Injective z) : Type _ :=
  (⨂[K] i : Fin N, M i) ⧸ coinvariantSubmodule A W z hz

/-- The **space of conformal blocks** on $(\mathbb{P}^1, z_1, \dots, z_N)$, defined as the
$K$-linear dual of `coinvariantSpace A W z hz`. -/
abbrev conformalBlockSpace (W : ∀ i, FormalVertexModule A.va (M i)) (z : Fin N → K)
    (hz : Function.Injective z) : Type _ :=
  Module.Dual K (coinvariantSpace A W z hz)

/-- The conformal block space vanishes iff the coinvariant submodule equals `⊤`. -/
theorem subsingleton_conformalBlockSpace_iff (W : ∀ i, FormalVertexModule A.va (M i))
    (z : Fin N → K) (hz : Function.Injective z) :
    Subsingleton (conformalBlockSpace A W z hz) ↔ coinvariantSubmodule A W z hz = ⊤ :=
  (Module.subsingleton_dual_iff K).trans Submodule.Quotient.subsingleton_iff

/-- The dimension of `conformalBlockSpace A W z hz` equals the dimension of
`coinvariantSpace A W z hz`. -/
theorem finrank_conformalBlockSpace_eq (W : ∀ i, FormalVertexModule A.va (M i))
    (z : Fin N → K) (hz : Function.Injective z) :
    Module.finrank K (conformalBlockSpace A W z hz) =
      Module.finrank K (coinvariantSpace A W z hz) :=
  Subspace.dual_finrank_eq

end CoinvariantSec

end ConformalBlocks

section ConformalBlockWitnesses

open TauCeti.CurrentAlgebra

/-- Positive $1$-dimensional conformal-block witness: on `zeroDerivationVOA ℂ` at one marked
point with adjoint module `selfModule`, the conformal block space is $1$-dimensional. -/
theorem conformalBlockSpace_zeroDerivationVOA_finrank :
    Module.finrank ℂ (conformalBlockSpace (zeroDerivationVOA ℂ)
      (fun _ : Fin 1 ↦ FormalVertexAxioms.selfModule (zeroDerivationVOA ℂ).va)
      (fun _ : Fin 1 ↦ (0 : ℂ)) (Function.injective_of_subsingleton _)) = 1 := by
  have hbot : coinvariantSubmodule (zeroDerivationVOA ℂ)
      (fun _ : Fin 1 ↦ FormalVertexAxioms.selfModule (zeroDerivationVOA ℂ).va)
      (fun _ : Fin 1 ↦ (0 : ℂ)) (Function.injective_of_subsingleton _) = ⊥ := by
    refine eq_bot_iff.mpr ((coinvariantSubmodule_le_iff _).mpr fun m a ha P Q hreg u ↦ ?_)
    by_cases hm : m = 0
    · subst hm; obtain ⟨rfl, hq0⟩ := isRegularSectionAtInfty_zero_iff.mp hreg
      have hq0' : Q 0 0 = 0 := by simpa using hq0
      have hloc : ∑ r ∈ (Q 0).support, Q 0 r •
          ((FormalVertexAxioms.selfModule (zeroDerivationVOA ℂ).va).field a)[[-(r : ℤ) - 1]] =
          0 :=
        sum_eq_zero fun r _ ↦ LinearMap.ext fun x ↦ by
          rw [LinearMap.smul_apply, exists_smul_vacuum_zeroDerivation]
          rcases eq_or_ne r 0 with rfl | _
          · simp [hq0']
          · simp [show -(r : ℤ) - 1 ≠ -1 by omega]
      have hsl : slotSectionOp
          (fun _ : Fin 1 ↦ FormalVertexAxioms.selfModule (zeroDerivationVOA ℂ).va)
          (fun _ : Fin 1 ↦ (0 : ℂ)) (Function.injective_of_subsingleton _) a 0 Q 0 = 0 := by
        rw [slotSectionOp, Fin.sum_univ_one, hloc]; simp
      rw [globalSectionOp, Fin.sum_univ_one, hsl, piTensorSlot_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · have haz : a = 0 := Submodule.disjoint_def.mp
        ((zeroDerivationVOA ℂ).isGradingRestricted.isInternal.submodule_iSupIndep.pairwiseDisjoint
          hm) a ha (mem_weight_zero_zeroDerivation a)
      rw [haz, globalSectionOp_zero_state, LinearMap.zero_apply]; exact Submodule.zero_mem _
  rw [finrank_conformalBlockSpace_eq]
  have e := (Submodule.quotEquivOfEqBot _ hbot).trans
    (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Fin 1 ↦ ℂ) 0)
  rw [LinearEquiv.finrank_eq e, Module.finrank_self]

/-- The canonical weight-$1$ generator $e_0{}_{(-1)}\lvert 0 \rangle$ of `ratHeisenbergVOA 1`. -/
def ratHeisenbergGenZero : VacuumModule (ratHeisenbergBilin 1)
    (lieInvariant_of_isLieAbelian (ratHeisenbergBilin 1)) (ratHeisenbergBilin_isSymm 1) (-1) :=
  affineStateEmbedding _ _ _ (-1 : ℚ) (ratHeisenbergGen 1 0)

/-- The Heisenberg generator `ratHeisenbergGenZero` has conformal weight $1$. -/
theorem ratHeisenbergGenZero_mem_weight_one :
    ratHeisenbergGenZero ∈ (ratHeisenbergVOA 1).weight 1 := by
  change ratHeisenbergGenZero ∈ vacuumWeight _ _ _ (-1) 1
  rw [vacuumWeight_of_nonneg _ _ _ _ (by omega), ratHeisenbergGenZero, affineStateEmbedding_apply]
  have h := ncoeff_currentField_apply_mem_eigenspace_vacuumDegreeOperator
    (Φ := ratHeisenbergBilin 1) (hΦ := lieInvariant_of_isLieAbelian (ratHeisenbergBilin 1))
    (hΦs := ratHeisenbergBilin_isSymm 1) (a := (-1 : ℚ))
    (ratHeisenbergGen 1 0) (-1) vacuum_mem_eigenspace_vacuumDegreeOperator
  simpa using h

private lemma ncoeff_zero_affineStateEmbedding_abelian {K H : Type*} [Field K] [CharZero K]
    [LieRing H] [LieAlgebra K H] [IsLieAbelian H] (Φ : LinearMap.BilinForm K H)
    (hΦ : Φ.lieInvariant H) (hΦs : Φ.IsSymm) (a : K) (x : H) :
    (((affineVertexAlgebra Φ hΦ hΦs a).field (affineStateEmbedding Φ hΦ hΦs a x))[[0]]) = 0 := by
  have h0 : (((affineVertexAlgebra Φ hΦ hΦs a).field
      (affineStateEmbedding Φ hΦ hΦs a x))[[0]]) = ((vacuumCurrentField Φ hΦ hΦs a x)[[0]]) :=
    congrArg (fun f ↦ (f)[[0]]) (affineVertexAlgebra_field_affineStateEmbedding Φ hΦ hΦs a x)
  rw [h0]
  refine LinearMap.ext fun v ↦ negModeSpan_induction
    (by rw [negModeSpan_vacuumCurrentField Φ hΦ hΦs a]; trivial : v ∈ _)
    (p := fun w ↦ ((vacuumCurrentField Φ hΦ hΦs a x)[[0]]) w = 0)
    (ncoeff_vacuumCurrentField_vacuum_eq_zero Φ hΦ hΦs a x (le_refl 0))
    (((vacuumCurrentField Φ hΦ hΦs a x)[[0]]).map_zero)
    (fun u₁ u₂ hu₁ hu₂ ↦ by rw [LinearMap.map_add, hu₁, hu₂, add_zero])
    (fun c u hu ↦ by rw [LinearMap.map_smul, hu, smul_zero])
    fun y k w hw ↦ ?_
  rw [ncoeff_vacuumCurrentField, envelopingAction_apply] at hw ⊢
  rw [ncoeff_vacuumCurrentField, envelopingAction_apply]
  have hcomm := envelopingι_single_tmul_mul_sub_mul Φ hΦ hΦs a x y 0 (-(k : ℤ) - 1)
  have hxy : (⁅x, y⁆ : H) = 0 := trivial_lie_zero H H x y
  have hne : (0 : ℤ) + (-(k : ℤ) - 1) ≠ 0 := by omega
  rw [hxy, TensorProduct.tmul_zero,
    LinearMap.map_zero (LieAlgebra.ofTwoCocycle.envelopingι _ a),
    ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    RingHom.map_zero (algebraMap K _), add_zero, sub_eq_zero] at hcomm
  rw [← mul_smul, hcomm, mul_smul, hw, smul_zero]

private lemma ratHeisenbergGenZero_ncoeff_zero :
    (((ratHeisenbergVOA 1).va.field ratHeisenbergGenZero)[[0]]) = 0 :=
  ncoeff_zero_affineStateEmbedding_abelian _ _ _ (-1 : ℚ) (ratHeisenbergGen 1 0)

/-- Li's $\Delta$-shifted Fock module $M_\lambda$ over `ratHeisenbergVOA 1` shifted by
`ratHeisenbergGenZero`. -/
def ratHeisenbergShiftedModule (lam : ℚ) :
    FormalVertexModule (ratHeisenbergVOA 1).va (VacuumModule (ratHeisenbergBilin 1)
      (lieInvariant_of_isLieAbelian (ratHeisenbergBilin 1)) (ratHeisenbergBilin_isSymm 1) (-1)) :=
  TauCeti.FormalVertexAxioms.liShiftedModule (ratHeisenbergVOA 1).va
    (ratHeisenbergVOA 1).isGradingRestricted ratHeisenbergGenZero_mem_weight_one
    ratHeisenbergGenZero_ncoeff_zero lam

/-- On `ratHeisenbergShiftedModule lam`, the $0$-mode of `ratHeisenbergGenZero` acts as scalar
multiplication by `lam`. -/
theorem ratHeisenbergShiftedModule_ncoeff_zero (lam : ℚ) :
    ((ratHeisenbergShiftedModule lam).field ratHeisenbergGenZero)[[0]] =
      lam • (1 : Module.End ℚ _) := by
  dsimp only [ratHeisenbergShiftedModule]
  refine TauCeti.FormalVertexAxioms.liShiftedModule_ncoeff_h_zero (ratHeisenbergVOA 1).va
    (ratHeisenbergVOA 1).isGradingRestricted ratHeisenbergGenZero_mem_weight_one
    ratHeisenbergGenZero_ncoeff_zero ?_ (fun _ hn ↦ ?_) lam
  · exact (ncoeff_one_affineStateEmbedding _ _ _ _ _ _).trans (by
      rw [ratHeisenbergGen_norm (d := 1) 0, one_smul]
      exact (affineVertexAlgebra_vacuum _ _ _ _).symm)
  · exact ncoeff_affineStateEmbedding_eq_zero_of_two_le _ _ _ _ _ _ hn

private lemma coinvariantSubmodule_eq_top_of_fin_one_mode_zero_eq_one
    {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    {A : VertexOperatorAlgebra K V} {M : Type*} [AddCommGroup M] [Module K M]
    (W : FormalVertexModule A.va M) (z₀ : K) {a : V} (ha : a ∈ A.weight 1)
    (h0 : ((W.field a)[[0]]) = 1) :
    coinvariantSubmodule A (fun _ : Fin 1 ↦ W) (fun _ : Fin 1 ↦ z₀)
      (Function.injective_of_subsingleton _) = ⊤ := by
  have hsl : slotSectionOp (fun _ : Fin 1 ↦ W) (fun _ : Fin 1 ↦ z₀)
      (Function.injective_of_subsingleton _) a (Polynomial.C 1) 0 0 = 1 := by
    rw [slotSectionOp, Fin.sum_univ_one]; simp [h0]
  have hglob : globalSectionOp (fun _ : Fin 1 ↦ W) (fun _ : Fin 1 ↦ z₀)
      (Function.injective_of_subsingleton _) a (Polynomial.C 1) 0 = 1 := by
    rw [globalSectionOp, Fin.sum_univ_one, hsl, piTensorSlot_id]
  refine eq_top_iff.mpr fun u _ ↦ ?_
  have hmem := globalSectionOp_mem_coinvariantSubmodule A (fun _ : Fin 1 ↦ W)
    (fun _ : Fin 1 ↦ z₀) (Function.injective_of_subsingleton _) ha
    (isRegularSectionAtInfty_one_iff (Q := 0).mpr ⟨1, rfl⟩) u
  rwa [hglob, one_apply_eq_self] at hmem

/-- Vanishing $0$-dimensional conformal-block witness: on `ratHeisenbergVOA 1` at one marked
point with the $\lambda = 1$ shifted Fock module, the conformal block space is $0$-dimensional. -/
theorem conformalBlockSpace_ratHeisenbergVOA_shifted_finrank :
    Module.finrank ℚ (conformalBlockSpace (ratHeisenbergVOA 1)
      (fun _ : Fin 1 ↦ ratHeisenbergShiftedModule 1)
      (fun _ : Fin 1 ↦ (0 : ℚ)) (Function.injective_of_subsingleton _)) = 0 := by
  have _ := (subsingleton_conformalBlockSpace_iff _ _ _ _).mpr
    (coinvariantSubmodule_eq_top_of_fin_one_mode_zero_eq_one
      (ratHeisenbergShiftedModule 1) (0 : ℚ) ratHeisenbergGenZero_mem_weight_one
      (by rw [ratHeisenbergShiftedModule_ncoeff_zero 1, one_smul]))
  exact Module.finrank_eq_zero_of_subsingleton ℚ _

end ConformalBlockWitnesses

end VertexOperatorAlgebra
