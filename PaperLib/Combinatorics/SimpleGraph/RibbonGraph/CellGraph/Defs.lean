module

public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.WittenKontsevich
public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.Enumerations
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.MvPowerSeries.Equiv

/-!
# Cell-Graph Higher-Genus Catalan Core Definitions and Base Laurent Witnesses

This module provides the foundational definitions and basic algebraic API for labeled cell-graph
enumeration $C_{g,n}(\mu_1, \dots, \mu_n)$, the Harer--Zagier orbifold Euler characteristic
$\chi(\mathcal{M}_{g,n})$, multivariate Laurent polynomials $\mathbb{Q}[t_0^{\pm 1}, \dots,
t_{n-1}^{\pm 1}]$, spectral Catalan series evaluation $\mathrm{ev}_u$, Witten--Kontsevich top
homogeneous polynomials $W_{g,n}$, and explicit verified base witnesses in types $(1, 1)$ and
$(0, 3)$, under standard Lean axioms.

## Main definitions

* `PaperLib.CellGraph.DartType`, `PaperLib.CellGraph.vertexRot`,
  `PaperLib.CellGraph.IsCellGraphMatching`, `PaperLib.CellGraph.cellGraphCount`: labeled
  cell-graph matchings and generalized higher-genus Catalan counts.
* `PaperLib.CellGraph.moduliCurveEulerChar`: Harer--Zagier orbifold Euler characteristic
  $\chi(\mathcal{M}_{g,n})$.
* `PaperLib.CellGraph.LaurentPoly`, `PaperLib.CellGraph.invVarsLaurent`,
  `PaperLib.CellGraph.HasLaurentDegLE`, `PaperLib.CellGraph.topPositivePart`,
  `PaperLib.CellGraph.evalLaurent`, `PaperLib.CellGraph.evalLaurentAtOne`,
  `PaperLib.CellGraph.catalanOddSeries`, `PaperLib.CellGraph.catalanTUnitUnivar`,
  `PaperLib.CellGraph.catalanZSeries`, `PaperLib.CellGraph.catalanTUnit`,
  `PaperLib.CellGraph.evalLaurentInSeries`, `PaperLib.CellGraph.cellGraphGenSeries`,
  `PaperLib.CellGraph.wkExponentSet`, `PaperLib.CellGraph.wkTopLaurentPoly`: multivariate Laurent
  polynomials, spectral Catalan series bridge, and Witten--Kontsevich top polynomials.
* `PaperLib.CellGraph.laurentWitness11`, `PaperLib.CellGraph.laurentWitness03`: explicit base
  Laurent witnesses for $(g, n) = (1, 1)$ and $(0, 3)$.

## Main results

* `PaperLib.CellGraph.orbitCount_vertexRot`, `PaperLib.CellGraph.IsCellGraphMatching.even_sum`,
  `PaperLib.CellGraph.cellGraphCount_comp_equiv`, `PaperLib.CellGraph.cellGraphCount_of_odd_sum`,
  `PaperLib.CellGraph.cellGraphCount_oneVertex_even`: basic structural properties of
  `cellGraphCount`.
* `PaperLib.CellGraph.moduliCurveEulerChar_one_one`,
  `PaperLib.CellGraph.moduliCurveEulerChar_zero_three`,
  `PaperLib.CellGraph.moduliCurveEulerChar_succ_right`: base values and forgetful-morphism
  recursion for $\chi(\mathcal{M}_{g,n})$.
* `PaperLib.CellGraph.hasLaurentDegLE_laurentWitness11`,
  `PaperLib.CellGraph.evalLaurentAtOne_laurentWitness11`,
  `PaperLib.CellGraph.topPositivePart_laurentWitness11`,
  `PaperLib.CellGraph.hasLaurentDegLE_laurentWitness03`,
  `PaperLib.CellGraph.evalLaurentAtOne_laurentWitness03`,
  `PaperLib.CellGraph.topPositivePart_laurentWitness03`: verified properties of the base witnesses.

## References

* J. Harer and D. Zagier, *The Euler characteristic of the moduli space of curves*, Invent. Math.
  **85** (1986), 457–485.
* M. Mulase and M. Penkava, *Topological recursion for the Poincaré polynomial of the combinatorial
  moduli space of curves*, Adv. Math. **230** (2012), 1322–1339.
* O. Dumitrescu, M. Mulase, B. Safnuk, and A. Sorkin, *The spectral curve of the Eynard–Orantin
  recursion via the Laplace transform*, Contemp. Math. **593** (2013), 263–315.
-/

public section

open Finset
open scoped Nat

namespace PaperLib.CellGraph

/-! ### 1. Labeled Cell-Graph Dart Matchings and Higher-Genus Catalan Counts -/

/-- The finite type of labeled darts (half-edges) for `n` labeled vertices of valencies
`μ : Fin n → ℕ`, realized as the dependent disjoint union `Σ i : Fin n, Fin (μ i)`. -/
abbrev DartType {n : ℕ} (μ : Fin n → ℕ) : Type := Σ i : Fin n, Fin (μ i)

/-- The canonical cyclic vertex rotation on `DartType μ`, rotating incident darts around each
labeled vertex `i : Fin n` via `finRotate (μ i)`. -/
@[expose] def vertexRot {n : ℕ} (μ : Fin n → ℕ) : Equiv.Perm (DartType μ) :=
  Equiv.sigmaCongrRight fun i ↦ finRotate (μ i)

/-- Definitional unfolding of `vertexRot`. -/
theorem vertexRot_def {n : ℕ} (μ : Fin n → ℕ) :
    vertexRot μ = Equiv.sigmaCongrRight fun i ↦ finRotate (μ i) := rfl

/-- Action of `vertexRot μ` on a labeled dart `⟨i, j⟩`. -/
@[simp] theorem vertexRot_apply {n : ℕ} (μ : Fin n → ℕ) (i : Fin n) (j : Fin (μ i)) :
    vertexRot μ ⟨i, j⟩ = ⟨i, finRotate (μ i) j⟩ := rfl

private lemma vertexRot_pow_apply {n : ℕ} (μ : Fin n → ℕ) (k : ℕ) (i : Fin n) (j : Fin (μ i)) :
    (vertexRot μ ^ k) ⟨i, j⟩ = ⟨i, (finRotate (μ i) ^ k) j⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, vertexRot_apply, ← Equiv.Perm.mul_apply, ← pow_succ']

private lemma vertexRot_zpow_apply {n : ℕ} (μ : Fin n → ℕ) (z : ℤ) (i : Fin n) (j : Fin (μ i)) :
    (vertexRot μ ^ z) ⟨i, j⟩ = ⟨i, (finRotate (μ i) ^ z) j⟩ := by
  cases z with
  | ofNat k => exact vertexRot_pow_apply μ k i j
  | negSucc k =>
    simp only [zpow_negSucc]; apply (vertexRot μ ^ (k + 1)).injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, vertexRot_pow_apply,
      ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private lemma sameCycle_vertexRot_iff {n : ℕ} {μ : Fin n → ℕ} (hpos : ∀ i, 0 < μ i)
    (x y : DartType μ) : (vertexRot μ).SameCycle x y ↔ x.1 = y.1 := by
  rcases x with ⟨i, j₁⟩; rcases y with ⟨i', j₂⟩
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun hi ↦ ?_⟩
  · rw [vertexRot_zpow_apply] at hz; exact (Sigma.mk.inj_iff.mp hz).1
  · subst hi; have _ : Nonempty (Fin (μ i)) := ⟨⟨0, hpos i⟩⟩
    have horb : TauCeti.orbitCount (finRotate (μ i)) ≤ 1 := by
      rw [TauCeti.orbitCount_finRotate, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (ne_of_gt (hpos i))]
    obtain ⟨z, hz⟩ := (TauCeti.orbitCount_le_one_iff.mp horb) j₁ j₂
    exact ⟨z, by rw [vertexRot_zpow_apply, hz]⟩

/-- When every vertex degree `μ i` is positive, `vertexRot μ` has exactly `n` disjoint cycles. -/
theorem orbitCount_vertexRot {n : ℕ} {μ : Fin n → ℕ} (hpos : ∀ i, 0 < μ i) :
    TauCeti.orbitCount (vertexRot μ) = n := by
  rw [TauCeti.orbitCount_def]
  let f : Quotient (Equiv.Perm.SameCycle.setoid (vertexRot μ)) → Fin n :=
    Quotient.lift Sigma.fst fun x y hxy ↦ (sameCycle_vertexRot_iff hpos x y).mp hxy
  have hbij : Function.Bijective f :=
    ⟨Quotient.ind₂ fun x y hxy ↦ Quotient.sound ((sameCycle_vertexRot_iff hpos x y).mpr hxy),
      fun i ↦ ⟨Quotient.mk _ ⟨i, ⟨0, hpos i⟩⟩, rfl⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

/-- Predicate that `τ : Equiv.Perm (DartType μ)` is a genus-`g` cell-graph matching on `n` labeled
vertices of positive degrees `μ`: `n > 0`, every `μ i > 0`, `τ` is a fixed-point-free involution,
the cartographic group generated by `vertexRot μ` and `τ` acts transitively on `DartType μ`, and
Euler's formula `n - (∑ i, μ i) / 2 + orbitCount (vertexRot μ * τ) = 2 - 2g` holds. -/
@[expose]
def IsCellGraphMatching (g : ℕ) {n : ℕ} (μ : Fin n → ℕ) (τ : Equiv.Perm (DartType μ)) : Prop :=
  0 < n ∧ (∀ i, 0 < μ i) ∧ (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧
    MulAction.IsPretransitive (Subgroup.closure {vertexRot μ, τ}) (DartType μ) ∧
    (n : ℤ) - ((∑ i, μ i : ℕ) / 2 : ℤ) +
      (TauCeti.orbitCount (vertexRot μ * τ) : ℤ) = 2 - 2 * (g : ℤ)

/-- Unfolding equivalence for `IsCellGraphMatching`. -/
theorem isCellGraphMatching_iff (g : ℕ) {n : ℕ} (μ : Fin n → ℕ) (τ : Equiv.Perm (DartType μ)) :
    IsCellGraphMatching g μ τ ↔
      0 < n ∧ (∀ i, 0 < μ i) ∧ (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧
        MulAction.IsPretransitive (Subgroup.closure {vertexRot μ, τ}) (DartType μ) ∧
        (n : ℤ) - ((∑ i, μ i : ℕ) / 2 : ℤ) +
          (TauCeti.orbitCount (vertexRot μ * τ) : ℤ) = 2 - 2 * (g : ℤ) := Iff.rfl

/-- Every cell-graph matching forces the total valency `∑ i, μ i` to be even. -/
theorem IsCellGraphMatching.even_sum {g n : ℕ} {μ : Fin n → ℕ} {τ : Equiv.Perm (DartType μ)}
    (h : IsCellGraphMatching g μ τ) : Even (∑ i, μ i) := by
  have hpm : TauCeti.IsPerfectMatching τ := TauCeti.isPerfectMatching_iff.mpr ⟨h.2.2.1, h.2.2.2.1⟩
  have hcard : Nat.card (DartType μ) = ∑ i, μ i := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]; simp
  have htwo := hpm.two_mul_orbitCount; rw [hcard] at htwo
  exact ⟨TauCeti.orbitCount τ, by omega⟩

/-- Every cell-graph matching defines a finite `PaperLib.RibbonGraph` on `DartType μ` with vertex
rotation `vertexRot μ` and edge-reversal involution `τ`. -/
@[expose]
def IsCellGraphMatching.toRibbonGraph {g n : ℕ} {μ : Fin n → ℕ} {τ : Equiv.Perm (DartType μ)}
    (h : IsCellGraphMatching g μ τ) : PaperLib.RibbonGraph where
  D := DartType μ
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := vertexRot μ
  edgeRev := τ
  isPerfectMatching_edgeRev := TauCeti.isPerfectMatching_iff.mpr ⟨h.2.2.1, h.2.2.2.1⟩

/-- The ribbon graph associated with a genus-`g` cell-graph matching is connected and has `n`
vertices and topological genus `g`. -/
theorem IsCellGraphMatching.isConnected_and_genus_toRibbonGraph {g n : ℕ} {μ : Fin n → ℕ}
    {τ : Equiv.Perm (DartType μ)} (h : IsCellGraphMatching g μ τ) :
    h.toRibbonGraph.IsConnected ∧ h.toRibbonGraph.vertexCount = n ∧ h.toRibbonGraph.genus = g := by
  have hconn : h.toRibbonGraph.IsConnected := by
    rw [PaperLib.RibbonGraph.isConnected_iff, h.toRibbonGraph.monodromyGroup_def]
    exact ⟨⟨⟨⟨0, h.1⟩, ⟨0, h.2.1 ⟨0, h.1⟩⟩⟩⟩, h.2.2.2.2.1⟩
  have hv := h.toRibbonGraph.vertexCount_eq_orbitCount.trans (orbitCount_vertexRot h.2.1)
  have he : h.toRibbonGraph.edgeCount = (∑ i, μ i) / 2 := by
    have htwo := h.toRibbonGraph.two_mul_edgeCount
    have hcard : Fintype.card h.toRibbonGraph.D = ∑ i, μ i := by
      change Fintype.card (DartType μ) = ∑ i, μ i; rw [Fintype.card_sigma]; simp
    omega
  have hf := h.toRibbonGraph.faceCount_eq_orbitCount_mul.trans
    (TauCeti.orbitCount_mul_comm τ (vertexRot μ))
  have hχ : h.toRibbonGraph.eulerChar = 2 - 2 * (g : ℤ) := by
    rw [h.toRibbonGraph.eulerChar_def, hv, he, hf]; exact h.2.2.2.2.2
  refine ⟨hconn, hv, ?_⟩; rw [h.toRibbonGraph.genus_def, hχ]; omega

/-- The **generalized Catalan number** (or **cell-graph count**) $C_{g,n}(\mu_1, \dots, \mu_n)$
counting genus-`g` cell-graph matchings on `n` labeled vertices of degrees `μ`. -/
@[expose] noncomputable def cellGraphCount (g : ℕ) {n : ℕ} (μ : Fin n → ℕ) : ℕ :=
  Nat.card {τ : Equiv.Perm (DartType μ) // IsCellGraphMatching g μ τ}

/-- Definitional unfolding of `cellGraphCount`. -/
theorem cellGraphCount_def (g : ℕ) {n : ℕ} (μ : Fin n → ℕ) :
    cellGraphCount g μ = Nat.card {τ : Equiv.Perm (DartType μ) // IsCellGraphMatching g μ τ} := rfl

/-- With zero vertices (`n = 0`), `cellGraphCount` vanishes. -/
@[simp] theorem cellGraphCount_zero_vertices (g : ℕ) (μ : Fin 0 → ℕ) : cellGraphCount g μ = 0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun x ↦ Nat.not_lt_zero 0 x.2.1⟩)

/-- If any vertex has degree `0`, `cellGraphCount` vanishes. -/
theorem cellGraphCount_of_exists_zero (g : ℕ) {n : ℕ} {μ : Fin n → ℕ} (h : ∃ i, μ i = 0) :
    cellGraphCount g μ = 0 := by
  obtain ⟨i, hi⟩ := h
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun x ↦ by have := x.2.2.1 i; omega⟩)

/-- **Parity selection rule**: if `∑ i, μ i` is odd, `cellGraphCount g μ = 0`. -/
theorem cellGraphCount_of_odd_sum (g : ℕ) {n : ℕ} {μ : Fin n → ℕ} (h : Odd (∑ i, μ i)) :
    cellGraphCount g μ = 0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun x ↦ (Nat.not_even_iff_odd.mpr h) x.2.even_sum⟩)

private lemma permCongr_mul_eq {α β : Type*} (e : α ≃ β) (p q : Equiv.Perm α) :
    e.permCongr (p * q) = e.permCongr p * e.permCongr q :=
  Equiv.ext fun _ ↦ by simp [Equiv.permCongr_apply]

private lemma permCongr_inv_eq {α β : Type*} (e : α ≃ β) (p : Equiv.Perm α) :
    e.permCongr p⁻¹ = (e.permCongr p)⁻¹ :=
  (inv_eq_of_mul_eq_one_right ((permCongr_mul_eq e p p⁻¹).symm.trans
    (by rw [mul_inv_cancel]; exact Equiv.ext fun _ ↦ by simp [Equiv.permCongr_apply]))).symm

private lemma pretransitive_permCongr {α β : Type*} (e : α ≃ β) {σ τ : Equiv.Perm α}
    (h : MulAction.IsPretransitive (Subgroup.closure {σ, τ}) α) :
    MulAction.IsPretransitive (Subgroup.closure {e.permCongr σ, e.permCongr τ}) β := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨g, hg⟩ := h.exists_smul_eq (e.symm x) (e.symm y)
  have hmem : e.permCongr g.1 ∈ Subgroup.closure {e.permCongr σ, e.permCongr τ} :=
    Subgroup.closure_induction
      (fun p hp ↦ Subgroup.subset_closure (by rcases hp with rfl | rfl <;> simp))
      (by convert one_mem (Subgroup.closure {e.permCongr σ, e.permCongr τ})
          exact Equiv.ext fun _ ↦ by simp [Equiv.permCongr_apply])
      (fun p q _ _ hp hq ↦ by rw [permCongr_mul_eq]; exact mul_mem hp hq)
      (fun p _ hp ↦ by rw [permCongr_inv_eq]; exact inv_mem hp) g.2
  refine ⟨⟨e.permCongr g.1, hmem⟩, ?_⟩
  change e (g.1 (e.symm x)) = y
  have hg' : g.1 (e.symm x) = e.symm y := hg; rw [hg', e.apply_symm_apply]

/-- **Permutation invariance**: relabeling the vertices by `e : Fin m ≃ Fin n` preserves
`cellGraphCount`. -/
theorem cellGraphCount_comp_equiv (g : ℕ) {m n : ℕ} (μ : Fin n → ℕ) (e : Fin m ≃ Fin n) :
    cellGraphCount g (μ ∘ e) = cellGraphCount g μ := by
  have hmn : m = n := by simpa using Fintype.card_congr e
  subst hmn
  let E : DartType (μ ∘ e) ≃ DartType μ := Equiv.sigmaCongrLeft (β := fun j ↦ Fin (μ j)) e
  have hrot : E.permCongr (vertexRot (μ ∘ e)) = vertexRot μ := by
    apply Equiv.ext; rintro ⟨i, j⟩; obtain ⟨k, rfl⟩ := e.surjective i
    change E (vertexRot (μ ∘ e) (E.symm ⟨e k, j⟩)) = ⟨e k, finRotate (μ (e k)) j⟩
    have hs : E.symm ⟨e k, j⟩ = ⟨k, j⟩ := E.symm_apply_apply ⟨k, j⟩
    rw [hs]; rfl
  have hiff : ∀ τ : Equiv.Perm (DartType (μ ∘ e)),
      IsCellGraphMatching g (μ ∘ e) τ ↔ IsCellGraphMatching g μ (E.permCongr τ) := fun τ ↦ by
    have hsum : ∑ i : Fin m, (μ ∘ e) i = ∑ j : Fin m, μ j := Equiv.sum_comp e μ
    have horb : TauCeti.orbitCount (vertexRot μ * E.permCongr τ) =
        TauCeti.orbitCount (vertexRot (μ ∘ e) * τ) := by
      rw [← hrot, ← permCongr_mul_eq, Equiv.orbitCount_permCongr]
    constructor
    · intro h
      refine ⟨h.1, fun j ↦ by obtain ⟨i, rfl⟩ := e.surjective j; exact h.2.1 i,
        fun y ↦ by simp [Equiv.permCongr_apply, h.2.2.1],
        fun y hy ↦ h.2.2.2.1 (E.symm y) (by simpa [Equiv.permCongr_apply] using congrArg E.symm hy),
        by have hp := pretransitive_permCongr E h.2.2.2.2.1; rwa [hrot] at hp,
        by rw [horb, ← hsum]; exact h.2.2.2.2.2⟩
    · intro h
      refine ⟨h.1, fun i ↦ h.2.1 (e i),
        fun x ↦ E.injective (by simpa [Equiv.permCongr_apply] using h.2.2.1 (E x)),
        fun x hx ↦ h.2.2.2.1 (E x) (by simpa [Equiv.permCongr_apply] using congrArg E hx), ?_,
        by rw [hsum, ← horb]; exact h.2.2.2.2.2⟩
      have hp := pretransitive_permCongr E.symm h.2.2.2.2.1
      have hrot' : E.symm.permCongr (vertexRot μ) = vertexRot (μ ∘ e) := by
        rw [← hrot]; exact Equiv.ext fun _ ↦ by simp [Equiv.permCongr_apply]
      have hτ' : E.symm.permCongr (E.permCongr τ) = τ :=
        Equiv.ext fun _ ↦ by simp [Equiv.permCongr_apply]
      rwa [hrot', hτ'] at hp
  exact Nat.card_congr (Equiv.subtypeEquiv E.permCongr hiff)

private def oneVertexDartEquiv (d : ℕ) : DartType ![d] ≃ Fin d where
  toFun x := Fin.cast (by rw [Subsingleton.elim x.1 0]; rfl) x.2
  invFun j := ⟨0, j⟩
  left_inv x := by rcases x with ⟨i, j⟩; have hi := Subsingleton.elim i 0; subst hi; rfl
  right_inv _ := rfl

private lemma permCongr_oneVertex_vertexRot (d : ℕ) :
    (oneVertexDartEquiv d).permCongr (vertexRot ![d]) = finRotate d := by ext j; rfl

/-- **One-vertex polygon-gluing reduction**: for a single vertex of even positive degree `2 * m`
(`m > 0`), `cellGraphCount g ![2 * m]` equals the number of fixed-point-free involutions `τ` on
`Fin (2 * m)` satisfying `1 - m + orbitCount (finRotate (2 * m) * τ) = 2 - 2 * g`. -/
theorem cellGraphCount_oneVertex_even (g m : ℕ) (hm : 0 < m) :
    cellGraphCount g ![2 * m] =
      Nat.card {τ : Equiv.Perm (Fin (2 * m)) //
        (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧
          (1 : ℤ) - (m : ℤ) + (TauCeti.orbitCount (finRotate (2 * m) * τ) : ℤ) =
            2 - 2 * (g : ℤ)} := by
  let E := oneVertexDartEquiv (2 * m)
  have hiff : ∀ τ : Equiv.Perm (DartType ![2 * m]),
      IsCellGraphMatching g ![2 * m] τ ↔
        (∀ x, (E.permCongr τ) ((E.permCongr τ) x) = x) ∧ (∀ x, (E.permCongr τ) x ≠ x) ∧
          (1 : ℤ) - (m : ℤ) + (TauCeti.orbitCount (finRotate (2 * m) * E.permCongr τ) : ℤ) =
            2 - 2 * (g : ℤ) := fun τ ↦ by
    have horb : TauCeti.orbitCount (finRotate (2 * m) * E.permCongr τ) =
        TauCeti.orbitCount (vertexRot ![2 * m] * τ) := by
      rw [← permCongr_oneVertex_vertexRot (2 * m), ← permCongr_mul_eq E, Equiv.orbitCount_permCongr]
    have hsum : (∑ i : Fin 1, ![2 * m] i) / 2 = m := by simp
    constructor
    · intro h
      refine ⟨fun x ↦ by simp [Equiv.permCongr_apply, h.2.2.1],
        fun x hx ↦ h.2.2.2.1 (E.symm x) (by simpa [Equiv.permCongr_apply] using congrArg E.symm hx),
        by rw [horb]; simpa [hsum] using h.2.2.2.2.2⟩
    · rintro ⟨hinv, hfpf, heuler⟩
      refine ⟨by decide, fun i ↦ by rw [Subsingleton.elim i 0]; simp; omega,
        fun x ↦ E.injective (by simpa [Equiv.permCongr_apply] using hinv (E x)),
        fun x hx ↦ hfpf (E x) (by simpa [Equiv.permCongr_apply] using congrArg E hx),
        ⟨fun x y ↦ ?_⟩, by rw [← horb]; simpa [hsum] using heuler⟩
      have _ : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
      have horb1 : TauCeti.orbitCount (finRotate (2 * m)) ≤ 1 := by
        rw [TauCeti.orbitCount_finRotate, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)]
      obtain ⟨z, hz⟩ := (TauCeti.orbitCount_le_one_iff.mp horb1) (E x) (E y)
      refine ⟨⟨vertexRot ![2 * m] ^ z, zpow_mem (Subgroup.subset_closure (by simp)) z⟩, ?_⟩
      apply E.injective; rcases x with ⟨ix, jx⟩; rcases y with ⟨iy, jy⟩
      have hix := Subsingleton.elim ix 0; subst hix
      have hiy := Subsingleton.elim iy 0; subst hiy
      change E ((vertexRot ![2 * m] ^ z) ⟨0, jx⟩) = E ⟨0, jy⟩
      rw [vertexRot_zpow_apply]; exact hz
  exact Nat.card_congr (Equiv.subtypeEquiv E.permCongr hiff)

/-! ### 2. Harer--Zagier Orbifold Euler Characteristic of $\mathcal{M}_{g,n}$ -/

/-- The **Harer--Zagier orbifold Euler characteristic** $\chi(\mathcal{M}_{g,n}) \in \mathbb{Q}$ of
the moduli stack of smooth `n`-pointed genus-`g` algebraic curves (Harer--Zagier, *Invent. Math.*
**85** (1986), 457--485), vanishing on `2 * g + n ≤ 2` and given on `2 * g + n > 2` by
`(-1)^(n - 3) * (n - 3)!` for `g = 0` and `(-1)^n * (2g + n - 3)! / (2g - 2)! * (B_{2g} / (2g))`
for `g ≥ 1`. -/
@[expose] def moduliCurveEulerChar (g n : ℕ) : ℚ :=
  if 2 * g + n ≤ 2 then 0
  else if g = 0 then (-1 : ℚ) ^ (n - 3) * ((n - 3).factorial : ℚ)
  else
    (-1 : ℚ) ^ n * ((2 * g + n - 3).factorial : ℚ) / ((2 * g - 2).factorial : ℚ) *
      (bernoulli (2 * g) / (2 * (g : ℚ)))

/-- Definitional unfolding of `moduliCurveEulerChar`. -/
theorem moduliCurveEulerChar_def (g n : ℕ) :
    moduliCurveEulerChar g n =
      if 2 * g + n ≤ 2 then 0
      else if g = 0 then (-1 : ℚ) ^ (n - 3) * ((n - 3).factorial : ℚ)
      else
        (-1 : ℚ) ^ n * ((2 * g + n - 3).factorial : ℚ) / ((2 * g - 2).factorial : ℚ) *
          (bernoulli (2 * g) / (2 * (g : ℚ))) := rfl

/-- Unstable vanishing of `moduliCurveEulerChar` when `2 * g + n ≤ 2`. -/
@[simp] theorem moduliCurveEulerChar_of_unstable {g n : ℕ} (h : 2 * g + n ≤ 2) :
    moduliCurveEulerChar g n = 0 := by
  rw [moduliCurveEulerChar_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

/-- Closed formula in genus `0` (`n ≥ 3`): `χ(𝓜_{0,n}) = (-1)^(n - 3) * (n - 3)!`. -/
theorem moduliCurveEulerChar_zero_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    moduliCurveEulerChar 0 n = (-1 : ℚ) ^ (n - 3) * ((n - 3).factorial : ℚ) := by
  rw [moduliCurveEulerChar_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- `χ(𝓜_{0,3}) = 1`. -/
@[simp] theorem moduliCurveEulerChar_zero_three : moduliCurveEulerChar 0 3 = 1 := by
  rw [moduliCurveEulerChar_zero_of_three_le (le_refl 3)]; norm_num

/-- Closed formula in genus `1` (`n ≥ 1`): `χ(𝓜_{1,n}) = (-1)^n * (n - 1)! / 12`. -/
theorem moduliCurveEulerChar_one_of_pos {n : ℕ} (hn : 1 ≤ n) :
    moduliCurveEulerChar 1 n = (-1 : ℚ) ^ n * ((n - 1).factorial : ℚ) / 12 := by
  rw [moduliCurveEulerChar_def]
  have hnot : ¬ (2 * 1 + n ≤ 2) := by omega
  have hsub : 2 * 1 + n - 3 = n - 1 := by omega
  simp only [hnot, ↓reduceIte, one_ne_zero, hsub, show 2 * 1 - 2 = 0 from rfl, Nat.factorial_zero,
    Nat.cast_one, div_one, show 2 * 1 = 2 from rfl, bernoulli_two]; ring

/-- `χ(𝓜_{1,1}) = -1 / 12`. -/
@[simp] theorem moduliCurveEulerChar_one_one : moduliCurveEulerChar 1 1 = -1 / 12 := by
  rw [moduliCurveEulerChar_one_of_pos (le_refl 1)]; norm_num

/-- Harer--Zagier one-pointed identity `χ(𝓜_{g,1}) = -B_{2g} / (2g)` for every `g ≥ 1`. -/
theorem moduliCurveEulerChar_one_marking {g : ℕ} (hg : 1 ≤ g) :
    moduliCurveEulerChar g 1 = -bernoulli (2 * g) / (2 * (g : ℚ)) := by
  rw [moduliCurveEulerChar_def]
  have hnot : ¬ (2 * g + 1 ≤ 2) := by omega
  have hg0 : g ≠ 0 := by omega
  have hsub : 2 * g + 1 - 3 = 2 * g - 2 := by omega
  have hfac : ((2 * g - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [hnot, ↓reduceIte, hg0, pow_one, hsub]; field_simp [hfac]

/-- Forgetful-morphism fibration recursion: for every stable pair `2 < 2 * g + n`,
`χ(𝓜_{g,n+1}) = (2 - 2g - n) * χ(𝓜_{g,n})`. -/
theorem moduliCurveEulerChar_succ_right {g n : ℕ} (hstab : 2 < 2 * g + n) :
    moduliCurveEulerChar g (n + 1) =
      (2 - 2 * (g : ℚ) - (n : ℚ)) * moduliCurveEulerChar g n := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have hn3 : 3 ≤ n := by omega
    rw [moduliCurveEulerChar_zero_of_three_le (by omega), moduliCurveEulerChar_zero_of_three_le hn3]
    have hsub : n + 1 - 3 = (n - 3) + 1 := by omega
    have hcast : ((n - 3 + 1 : ℕ) : ℚ) = (n : ℚ) - 2 := by
      rw [Nat.cast_add, Nat.cast_sub hn3]; norm_num; ring
    rw [hsub, pow_succ, Nat.factorial_succ, Nat.cast_mul, hcast]; ring
  · rw [moduliCurveEulerChar_def, moduliCurveEulerChar_def]
    have hnot1 : ¬ (2 * g + (n + 1) ≤ 2) := by omega
    have hnot0 : ¬ (2 * g + n ≤ 2) := by omega
    have hg0 : g ≠ 0 := Nat.ne_of_gt hg
    have hsub : 2 * g + (n + 1) - 3 = (2 * g + n - 3) + 1 := by omega
    have hcast : ((2 * g + n - 3 + 1 : ℕ) : ℚ) = 2 * (g : ℚ) + (n : ℚ) - 2 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : 3 ≤ 2 * g + n)]; push_cast; ring
    simp only [hnot1, hnot0, ↓reduceIte, hg0, hsub, pow_succ, Nat.factorial_succ, Nat.cast_mul,
      hcast]; ring

/-! ### 3. Multivariate Laurent Polynomials and Spectral Series Evaluation -/

/-- The `ℚ`-algebra `ℚ[t_1^{±1}, ..., t_n^{±1}]` of multivariate Laurent polynomials in `n`
variables, realized as `AddMonoidAlgebra ℚ (Fin n →₀ ℤ)`. -/
abbrev LaurentPoly (n : ℕ) : Type := AddMonoidAlgebra ℚ (Fin n →₀ ℤ)

/-- Single Laurent monomial `c * t^e` in `LaurentPoly n`. -/
@[expose] noncomputable def laurentMonomial {n : ℕ} (e : Fin n →₀ ℤ) (c : ℚ) : LaurentPoly n :=
  AddMonoidAlgebra.single e c

/-- The `i`-th Laurent coordinate `t_i ∈ LaurentPoly n`. -/
@[expose] noncomputable def laurentVar {n : ℕ} (i : Fin n) : LaurentPoly n :=
  AddMonoidAlgebra.single (Finsupp.single i 1) 1

/-- Monomial representation of `laurentVar i`. -/
theorem laurentVar_eq_single {n : ℕ} (i : Fin n) :
    laurentVar i = AddMonoidAlgebra.single (Finsupp.single i 1) 1 := rfl

/-- The `i`-th inverse Laurent coordinate `t_i⁻¹ ∈ LaurentPoly n`. -/
@[expose] noncomputable def laurentInvVar {n : ℕ} (i : Fin n) : LaurentPoly n :=
  AddMonoidAlgebra.single (Finsupp.single i (-1)) 1

/-- Monomial representation of `laurentInvVar i`. -/
theorem laurentInvVar_eq_single {n : ℕ} (i : Fin n) :
    laurentInvVar i = AddMonoidAlgebra.single (Finsupp.single i (-1)) 1 := rfl

@[simp] theorem laurentVar_mul_laurentInvVar {n : ℕ} (i : Fin n) :
    laurentVar i * laurentInvVar i = 1 := by
  simp [laurentVar, laurentInvVar, AddMonoidAlgebra.one_def]

@[simp] theorem laurentInvVar_mul_laurentVar {n : ℕ} (i : Fin n) :
    laurentInvVar i * laurentVar i = 1 := by rw [mul_comm, laurentVar_mul_laurentInvVar]

/-- The reciprocal `ℚ`-algebra involution `t_i ↦ t_i⁻¹` (`e ↦ -e`) on `LaurentPoly n`. -/
@[expose] noncomputable def invVarsLaurent (n : ℕ) : LaurentPoly n ≃ₐ[ℚ] LaurentPoly n :=
  AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg (Fin n →₀ ℤ))

@[simp] theorem invVarsLaurent_single {n : ℕ} (e : Fin n →₀ ℤ) (c : ℚ) :
    invVarsLaurent n (AddMonoidAlgebra.single e c) = AddMonoidAlgebra.single (-e) c := by
  simp [invVarsLaurent]

@[simp] theorem invVarsLaurent_laurentVar {n : ℕ} (i : Fin n) :
    invVarsLaurent n (laurentVar i) = laurentInvVar i := by simp [laurentVar, laurentInvVar]

@[simp] theorem invVarsLaurent_laurentInvVar {n : ℕ} (i : Fin n) :
    invVarsLaurent n (laurentInvVar i) = laurentVar i := by simp [laurentVar, laurentInvVar]

/-- Simultaneous variable inversion `invVarsLaurent` is an involution. -/
@[simp] theorem invVarsLaurent_involutive {n : ℕ} (F : LaurentPoly n) :
    invVarsLaurent n (invVarsLaurent n F) = F := by ext e; simp [invVarsLaurent]

/-- Total `ℓ¹` absolute degree `∑ i, |e i|` of an exponent `e : Fin n →₀ ℤ`. -/
@[expose] def expAbsDeg {n : ℕ} (e : Fin n →₀ ℤ) : ℕ := ∑ i : Fin n, (e i).natAbs

/-- Sum representation of `expAbsDeg e`. -/
theorem expAbsDeg_eq_sum {n : ℕ} (e : Fin n →₀ ℤ) :
    expAbsDeg e = ∑ i : Fin n, (e i).natAbs := rfl

/-- Total signed algebraic degree `∑ i, e i` of an exponent `e : Fin n →₀ ℤ`. -/
@[expose] def expTotalDeg {n : ℕ} (e : Fin n →₀ ℤ) : ℤ := ∑ i : Fin n, e i

/-- Predicate that every monomial in the support of `F : LaurentPoly n` has `ℓ¹` degree `≤ D`. -/
@[expose] def HasLaurentDegLE {n : ℕ} (D : ℕ) (F : LaurentPoly n) : Prop :=
  ∀ e ∈ F.coeff.support, expAbsDeg e ≤ D

/-- Unfolding equivalence for `HasLaurentDegLE`. -/
theorem hasLaurentDegLE_iff {n : ℕ} (D : ℕ) (F : LaurentPoly n) :
    HasLaurentDegLE D F ↔ ∀ e ∈ F.coeff.support, expAbsDeg e ≤ D := Iff.rfl

/-- Addition preserves `HasLaurentDegLE D`. -/
theorem hasLaurentDegLE_add {n D : ℕ} {F G : LaurentPoly n}
    (hF : HasLaurentDegLE D F) (hG : HasLaurentDegLE D G) : HasLaurentDegLE D (F + G) :=
  fun e he ↦ (mem_union.mp (Finsupp.support_add he)).elim (hF e) (hG e)

/-- Scalar multiplication preserves `HasLaurentDegLE D`. -/
theorem hasLaurentDegLE_smul {n D : ℕ} (c : ℚ) {F : LaurentPoly n}
    (hF : HasLaurentDegLE D F) : HasLaurentDegLE D (c • F) :=
  fun e he ↦ hF e (Finsupp.support_smul he)

/-- Zero has `HasLaurentDegLE D` for every `D`. -/
theorem hasLaurentDegLE_zero {n D : ℕ} : HasLaurentDegLE D (0 : LaurentPoly n) := by
  intro e he; simp at he

/-- Monotonicity of `HasLaurentDegLE` in the degree bound. -/
theorem hasLaurentDegLE_mono {n D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) {F : LaurentPoly n}
    (hF : HasLaurentDegLE D₁ F) : HasLaurentDegLE D₂ F :=
  fun e he ↦ le_trans (hF e he) hD

open Pointwise in
/-- Multiplication adds `HasLaurentDegLE` bounds. -/
theorem hasLaurentDegLE_mul {n D₁ D₂ : ℕ} {F G : LaurentPoly n}
    (hF : HasLaurentDegLE D₁ F) (hG : HasLaurentDegLE D₂ G) :
    HasLaurentDegLE (D₁ + D₂) (F * G) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset F G he)
  refine le_trans ?_ (Nat.add_le_add (hF a ha) (hG b hb))
  unfold expAbsDeg; simp only [Finsupp.coe_add, Pi.add_apply]
  rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le (a i) (b i)

/-- A single Laurent monomial has `ℓ¹` degree at most `expAbsDeg a`. -/
theorem hasLaurentDegLE_single {n : ℕ} (a : Fin n →₀ ℤ) (c : ℚ) :
    HasLaurentDegLE (expAbsDeg a) (AddMonoidAlgebra.single a c) := by
  classical
  intro e he; rw [AddMonoidAlgebra.coeff_single] at he
  by_cases hc : c = 0
  · simp [hc] at he
  · rw [Finsupp.support_single _ hc, mem_singleton] at he; subst he; exact le_rfl

/-- Natural number constants have `ℓ¹` degree `0`. -/
theorem hasLaurentDegLE_natCast {n : ℕ} (k : ℕ) :
    HasLaurentDegLE 0 (k : LaurentPoly n) := by
  rw [AddMonoidAlgebra.natCast_def]
  simpa [expAbsDeg] using hasLaurentDegLE_single (0 : Fin n →₀ ℤ) (k : ℚ)

/-- `expAbsDeg` of a single-coordinate exponent `Finsupp.single i m` is `m.natAbs`. -/
theorem expAbsDeg_single {n : ℕ} (i : Fin n) (m : ℤ) :
    expAbsDeg (Finsupp.single i m) = m.natAbs := by
  unfold expAbsDeg; rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Finsupp.single_eq_of_ne hji]
  · intro hi; exact absurd (mem_univ i) hi

/-- Each coordinate `laurentVar i` has `ℓ¹` degree at most `1`. -/
theorem hasLaurentDegLE_var {n : ℕ} (i : Fin n) : HasLaurentDegLE 1 (laurentVar i) := by
  rw [laurentVar]; simpa only [expAbsDeg_single, Int.natAbs_one] using
    hasLaurentDegLE_single (Finsupp.single i 1) 1

/-- Each inverse coordinate `laurentInvVar i` has `ℓ¹` degree at most `1`. -/
theorem hasLaurentDegLE_invVar {n : ℕ} (i : Fin n) :
    HasLaurentDegLE 1 (laurentInvVar i) := by
  rw [laurentInvVar]; simpa only [expAbsDeg_single, Int.natAbs_neg, Int.natAbs_one] using
    hasLaurentDegLE_single (Finsupp.single i (-1)) 1

/-- Top positive homogeneous projection retaining monomials of `F` with `e i ≥ 0` for all `i` and
total degree `∑ i, e i = D`. -/
@[expose] noncomputable def topPositivePart {n : ℕ} (D : ℕ) (F : LaurentPoly n) : LaurentPoly n :=
  let p : (Fin n →₀ ℤ) → Prop := fun e ↦ (∀ i : Fin n, 0 ≤ e i) ∧ expTotalDeg e = (D : ℤ)
  AddMonoidAlgebra.ofCoeff (@Finsupp.filter (Fin n →₀ ℤ) ℚ _ p (Classical.decPred p) F.coeff)

@[simp] theorem coeff_topPositivePart {n : ℕ} (D : ℕ) (F : LaurentPoly n) (e : Fin n →₀ ℤ) :
    (topPositivePart D F).coeff e =
      if (∀ i : Fin n, 0 ≤ e i) ∧ expTotalDeg e = (D : ℤ) then F.coeff e else 0 := by
  let p : (Fin n →₀ ℤ) → Prop := fun e ↦ (∀ i : Fin n, 0 ≤ e i) ∧ expTotalDeg e = (D : ℤ)
  have hf : (topPositivePart D F).coeff =
      @Finsupp.filter (Fin n →₀ ℤ) ℚ _ p (Classical.decPred p) F.coeff := rfl
  rw [hf, @Finsupp.filter_apply (Fin n →₀ ℤ) ℚ _ p (Classical.decPred p) F.coeff e]
  congr

/-- Additivity of `topPositivePart D`. -/
theorem topPositivePart_add {n D : ℕ} (F G : LaurentPoly n) :
    topPositivePart D (F + G) = topPositivePart D F + topPositivePart D G := by
  ext e; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_topPositivePart]
  split_ifs <;> simp

/-- Scalar-homogeneity of `topPositivePart D`. -/
theorem topPositivePart_smul {n D : ℕ} (c : ℚ) (F : LaurentPoly n) :
    topPositivePart D (c • F) = c • topPositivePart D F := by
  ext e
  simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_topPositivePart, smul_eq_mul]
  split_ifs <;> ring

/-- `topPositivePart D` fixes a single positive monomial of total degree `D`. -/
theorem topPositivePart_single_eq_self {n D : ℕ} (e : Fin n →₀ ℤ) (c : ℚ)
    (hpos : ∀ i : Fin n, 0 ≤ e i) (htot : expTotalDeg e = (D : ℤ)) :
    topPositivePart D (AddMonoidAlgebra.single e c) = AddMonoidAlgebra.single e c := by
  ext a; rw [coeff_topPositivePart]
  by_cases ha : e = a
  · subst ha; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hpos, htot⟩ hnot]
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm ha), ite_self]

/-- Canonical `ℚ`-algebra evaluation of `LaurentPoly n` at a tuple of units `u : Fin n → Sˣ` in any
commutative `ℚ`-algebra `S`. -/
@[expose]
noncomputable def evalLaurent {n : ℕ} {S : Type*} [CommRing S] [Algebra ℚ S] (u : Fin n → Sˣ) :
    LaurentPoly n →ₐ[ℚ] S :=
  AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId ℚ S)
    { toFun := fun m ↦ ∏ i : Fin n, ((u i ^ (Multiplicative.toAdd m i) : Sˣ) : S)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, Finsupp.coe_add, Pi.add_apply, zpow_add, Units.val_mul,
          Finset.prod_mul_distrib] }
    fun _ _ ↦ Algebra.commutes _ _

@[simp] theorem evalLaurent_single {n : ℕ} {S : Type*} [CommRing S] [Algebra ℚ S]
    (u : Fin n → Sˣ) (e : Fin n →₀ ℤ) (c : ℚ) :
    evalLaurent u (AddMonoidAlgebra.single e c) =
      algebraMap ℚ S c * ∏ i : Fin n, ((u i ^ (e i) : Sˣ) : S) := by
  change AddMonoidAlgebra.liftNC (Algebra.ofId ℚ S).toAddMonoidHom _
    (AddMonoidAlgebra.single e c) = _
  simp

@[simp] theorem evalLaurent_laurentVar {n : ℕ} {S : Type*} [CommRing S] [Algebra ℚ S]
    (u : Fin n → Sˣ) (i : Fin n) : evalLaurent u (laurentVar i) = (u i : S) := by
  rw [laurentVar, evalLaurent_single, map_one, one_mul, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Finsupp.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp] theorem evalLaurent_laurentInvVar {n : ℕ} {S : Type*} [CommRing S] [Algebra ℚ S]
    (u : Fin n → Sˣ) (i : Fin n) : evalLaurent u (laurentInvVar i) = ((u i)⁻¹ : Sˣ) := by
  rw [laurentInvVar, evalLaurent_single, map_one, one_mul, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Finsupp.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Evaluation `F(1, ..., 1) ∈ ℚ` of a multivariate Laurent polynomial at `(1, ..., 1)`. -/
@[expose]
noncomputable def evalLaurentAtOne {n : ℕ} : LaurentPoly n →ₐ[ℚ] ℚ := evalLaurent fun _ ↦ (1 : ℚˣ)

@[simp] theorem evalLaurentAtOne_single {n : ℕ} (e : Fin n →₀ ℤ) (c : ℚ) :
    evalLaurentAtOne (AddMonoidAlgebra.single e c) = c := by
  simp [evalLaurentAtOne]

@[simp] theorem evalLaurentAtOne_laurentVar {n : ℕ} (i : Fin n) :
    evalLaurentAtOne (laurentVar i) = 1 := by simp [evalLaurentAtOne]

@[simp] theorem evalLaurentAtOne_laurentInvVar {n : ℕ} (i : Fin n) :
    evalLaurentAtOne (laurentInvVar i) = 1 := by simp [evalLaurentAtOne]

/-- Univariate odd Catalan generating series $z(u) = \sum_{m=0}^\infty C_m u^{2m+1} \in
\mathbb{Q}[\![u]\!]$. -/
@[expose] noncomputable def catalanOddSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ if k % 2 = 1 then (catalan (k / 2) : ℚ) else 0

@[simp] theorem coeff_catalanOddSeries_even (m : ℕ) :
    PowerSeries.coeff (2 * m) catalanOddSeries = 0 := by simp [catalanOddSeries]

@[simp] theorem coeff_catalanOddSeries_odd (m : ℕ) :
    PowerSeries.coeff (2 * m + 1) catalanOddSeries = (catalan m : ℚ) := by
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [catalanOddSeries, hmod, hdiv]

@[simp] theorem constantCoeff_catalanOddSeries :
    PowerSeries.constantCoeff catalanOddSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simpa using coeff_catalanOddSeries_even 0

/-- **Catalan spectral curve equation in $\mathbb{Q}[\![u]\!]$**:
`catalanOddSeries = X * (1 + catalanOddSeries ^ 2)`, i.e. $z = u(1 + z^2)$ ($x = z + z^{-1}$). -/
theorem catalanOddSeries_eq :
    catalanOddSeries = PowerSeries.X * (1 + catalanOddSeries ^ 2) := by
  ext k; cases k with
  | zero => simp
  | succ k =>
    rw [mul_comm PowerSeries.X _, PowerSeries.coeff_succ_mul_X]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · cases m with
      | zero => rw [coeff_catalanOddSeries_odd 0]; simp [sq, catalan_zero]
      | succ m =>
        rw [coeff_catalanOddSeries_odd (m + 1), map_add, PowerSeries.coeff_one,
          ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega), zero_add, sq, PowerSeries.coeff_mul]
        let emb : ℕ × ℕ → ℕ × ℕ := fun ab ↦ (2 * ab.1 + 1, 2 * ab.2 + 1)
        have hinj : Set.InjOn emb (antidiagonal m) := by
          rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq; simp only [emb, Prod.mk.injEq] at heq ⊢; omega
        have hbij : ∑ ij ∈ antidiagonal (2 * (m + 1)),
            PowerSeries.coeff ij.1 catalanOddSeries * PowerSeries.coeff ij.2 catalanOddSeries =
            ∑ ab ∈ antidiagonal m, PowerSeries.coeff (2 * ab.1 + 1) catalanOddSeries *
              PowerSeries.coeff (2 * ab.2 + 1) catalanOddSeries := by
          rw [← Finset.sum_subset (s₁ := (antidiagonal m).image emb) (fun ij hij ↦ ?_)
            (fun ij hij hnot ↦ ?_), Finset.sum_image hinj]
          · rcases mem_image.mp hij with ⟨ab, hab, rfl⟩
            rw [mem_antidiagonal] at hab ⊢; dsimp only [emb]; omega
          · rw [mem_antidiagonal] at hij
            by_cases h1 : ij.1 % 2 = 1
            · exact absurd (mem_image.mpr ⟨(ij.1 / 2, ij.2 / 2),
                by rw [mem_antidiagonal]; omega, by dsimp only [emb]; ext <;> omega⟩) hnot
            · rw [show ij.1 = 2 * (ij.1 / 2) by omega, coeff_catalanOddSeries_even, zero_mul]
        rw [hbij]; simp only [coeff_catalanOddSeries_odd]; exact_mod_cast catalan_succ' m
    · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, coeff_catalanOddSeries_even, map_add,
        PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega), zero_add, sq,
        PowerSeries.coeff_mul]
      symm; refine Finset.sum_eq_zero fun ij hij ↦ ?_; rw [mem_antidiagonal] at hij
      by_cases h1 : ij.1 % 2 = 0
      · rw [show ij.1 = 2 * (ij.1 / 2) by omega, coeff_catalanOddSeries_even, zero_mul]
      · rw [show ij.2 = 2 * (ij.2 / 2) by omega, coeff_catalanOddSeries_even, mul_zero]

/-- Univariate spectral unit $t(u) = -(1 + z(u))(1 - z(u))^{-1} \in \mathbb{Q}[\![u]\!]^\times$. -/
@[expose] noncomputable def catalanTUnitUnivar : (PowerSeries ℚ)ˣ :=
  let v := -(1 + catalanOddSeries) * PowerSeries.invOfUnit (1 - catalanOddSeries) (1 : ℚˣ)
  let w := -(1 - catalanOddSeries) * PowerSeries.invOfUnit (1 + catalanOddSeries) (1 : ℚˣ)
  have hvw : v * w = 1 := by
    have h1 : PowerSeries.constantCoeff (1 - catalanOddSeries) = ((1 : ℚˣ) : ℚ) := by simp
    have h2 : PowerSeries.constantCoeff (1 + catalanOddSeries) = ((1 : ℚˣ) : ℚ) := by simp
    calc v * w = ((1 + catalanOddSeries) * PowerSeries.invOfUnit (1 + catalanOddSeries) (1 : ℚˣ)) *
          ((1 - catalanOddSeries) * PowerSeries.invOfUnit (1 - catalanOddSeries) (1 : ℚˣ)) := by
          dsimp [v, w]; ring
      _ = 1 := by rw [PowerSeries.mul_invOfUnit _ _ h2, PowerSeries.mul_invOfUnit _ _ h1, mul_one]
  ⟨v, w, hvw, (mul_comm w v).trans hvw⟩

/-- Cleared-denominator identities for `catalanTUnitUnivar` and its inverse. -/
theorem mul_catalanTUnitUnivar :
    (1 - catalanOddSeries) * (catalanTUnitUnivar : PowerSeries ℚ) = -(1 + catalanOddSeries) ∧
      (1 + catalanOddSeries) * ((catalanTUnitUnivar⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
        -(1 - catalanOddSeries) := by
  have h1 : PowerSeries.constantCoeff (1 - catalanOddSeries) = ((1 : ℚˣ) : ℚ) := by simp
  have h2 : PowerSeries.constantCoeff (1 + catalanOddSeries) = ((1 : ℚˣ) : ℚ) := by simp
  refine ⟨?_, ?_⟩
  · change (1 - catalanOddSeries) *
      (-(1 + catalanOddSeries) * PowerSeries.invOfUnit (1 - catalanOddSeries) (1 : ℚˣ)) = _
    rw [mul_left_comm, PowerSeries.mul_invOfUnit _ (1 : ℚˣ) h1, mul_one]
  · change (1 + catalanOddSeries) *
      (-(1 - catalanOddSeries) * PowerSeries.invOfUnit (1 + catalanOddSeries) (1 : ℚˣ)) = _
    rw [mul_left_comm, PowerSeries.mul_invOfUnit _ (1 : ℚˣ) h2, mul_one]

/-- The `i`-th Catalan spectral series $z_i(u) = \sum_{m=0}^\infty C_m u_i^{2m+1} \in
\mathbb{Q}[\![u_1, \dots, u_n]\!]$. -/
@[expose] noncomputable def catalanZSeries {n : ℕ} (i : Fin n) : MvPowerSeries (Fin n) ℚ :=
  catalanOddSeries.toMvPowerSeries i

/-- Realization of `catalanZSeries i` as the coordinate embedding of `catalanOddSeries`. -/
theorem catalanZSeries_eq_toMvPowerSeries {n : ℕ} (i : Fin n) :
    catalanZSeries i = catalanOddSeries.toMvPowerSeries i := rfl

/-- Multivariate Catalan spectral equation $z_i = u_i (1 + z_i^2)$ in
`MvPowerSeries (Fin n) ℚ`. -/
theorem catalanZSeries_eq {n : ℕ} (i : Fin n) :
    catalanZSeries i = MvPowerSeries.X i * (1 + catalanZSeries i ^ 2) := by
  unfold catalanZSeries; conv_lhs => rw [catalanOddSeries_eq]
  simp [map_mul, map_add, map_pow]

/-- The `i`-th spectral rational coordinate $t_i(u) = (z_i(u) + 1)/(z_i(u) - 1)$ as a unit of
`MvPowerSeries (Fin n) ℚ`. -/
@[expose] noncomputable def catalanTUnit {n : ℕ} (i : Fin n) : (MvPowerSeries (Fin n) ℚ)ˣ :=
  Units.map (PowerSeries.toMvPowerSeries (R := ℚ) i).toRingHom.toMonoidHom catalanTUnitUnivar

/-- Realization of `catalanTUnit i` as the coordinate embedding of `catalanTUnitUnivar`. -/
theorem catalanTUnit_eq_map {n : ℕ} (i : Fin n) :
    catalanTUnit i =
      Units.map (PowerSeries.toMvPowerSeries (R := ℚ) i).toRingHom.toMonoidHom
        catalanTUnitUnivar := rfl

/-- Canonical `ℚ`-algebra homomorphism evaluating a multivariate Laurent polynomial
`F ∈ ℚ[t_1^{±1}, ..., t_n^{±1}]` into `MvPowerSeries (Fin n) ℚ` via $t_i \mapsto t_i(u)$. -/
@[expose]
noncomputable def evalLaurentInSeries {n : ℕ} : LaurentPoly n →ₐ[ℚ] MvPowerSeries (Fin n) ℚ :=
  evalLaurent catalanTUnit

/-- Evaluation of a single Laurent monomial under `evalLaurentInSeries`. -/
theorem evalLaurentInSeries_single {n : ℕ} (e : Fin n →₀ ℤ) (c : ℚ) :
    evalLaurentInSeries (AddMonoidAlgebra.single e c) =
      algebraMap ℚ (MvPowerSeries (Fin n) ℚ) c *
        ∏ i : Fin n, ((catalanTUnit i ^ (e i) : (MvPowerSeries (Fin n) ℚ)ˣ) :
          MvPowerSeries (Fin n) ℚ) :=
  evalLaurent_single catalanTUnit e c

@[simp] theorem evalLaurentInSeries_laurentVar {n : ℕ} (i : Fin n) :
    evalLaurentInSeries (laurentVar i) = (catalanTUnit i : MvPowerSeries (Fin n) ℚ) :=
  evalLaurent_laurentVar catalanTUnit i

@[simp] theorem evalLaurentInSeries_laurentInvVar {n : ℕ} (i : Fin n) :
    evalLaurentInSeries (laurentInvVar i) =
      (((catalanTUnit i)⁻¹ : (MvPowerSeries (Fin n) ℚ)ˣ) : MvPowerSeries (Fin n) ℚ) :=
  evalLaurent_laurentInvVar catalanTUnit i

/-- The higher-genus cell-graph generating series
$\mathcal{F}_{g,n}(u_1, \dots, u_n) = \sum_{\mu_i > 0} \frac{C_{g,n}(\mu)}{\prod_i \mu_i}
\prod_i u_i^{\mu_i} \in \mathbb{Q}[\![u_1, \dots, u_n]\!]$. -/
@[expose] noncomputable def cellGraphGenSeries (g n : ℕ) : MvPowerSeries (Fin n) ℚ :=
  fun e ↦ if ∀ i : Fin n, 0 < e i then
    (cellGraphCount g (fun i ↦ e i) : ℚ) / ∏ i : Fin n, (e i : ℚ) else 0

@[simp] theorem coeff_cellGraphGenSeries (g n : ℕ) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (cellGraphGenSeries g n) =
      if ∀ i : Fin n, 0 < e i then
        (cellGraphCount g (fun i ↦ e i) : ℚ) / ∏ i : Fin n, (e i : ℚ) else 0 := rfl

/-- Finite index set of `d : Fin n → ℕ` satisfying the virtual-dimension hyperplane
`∑ i, d i = 3 * g + n - 3`. -/
@[expose] def wkExponentSet (g n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range ((3 * g + n - 3) + 1)).filter fun d ↦
    ∑ i : Fin n, d i = 3 * g + n - 3

@[simp] theorem mem_wkExponentSet {g n : ℕ} {d : Fin n → ℕ} :
    d ∈ wkExponentSet g n ↔ ∑ i : Fin n, d i = 3 * g + n - 3 := by
  simp only [wkExponentSet, mem_filter, Fintype.mem_piFinset, mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  have hle : d i ≤ ∑ j : Fin n, d j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  omega

/-- The **Witten--Kontsevich homogeneous top polynomial** $W_{g,n}(t_1, \dots, t_n)$ of degree
`6 * g + 3 * n - 6` inside `LaurentPoly n`. -/
@[expose] noncomputable def wkTopLaurentPoly (g n : ℕ) : LaurentPoly n :=
  ((-1 : ℚ) ^ n / (2 : ℚ) ^ (2 * g + n - 2)) •
    ∑ d ∈ wkExponentSet g n,
      PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun g d •
        ∏ i : Fin n,
          (((2 * d i - 1)‼ : ℚ) / (2 : ℚ) ^ (2 * d i + 1)) • (laurentVar i) ^ (2 * d i + 1)

/-- Definitional unfolding of `wkTopLaurentPoly`. -/
theorem wkTopLaurentPoly_def (g n : ℕ) :
    wkTopLaurentPoly g n =
      ((-1 : ℚ) ^ n / (2 : ℚ) ^ (2 * g + n - 2)) •
        ∑ d ∈ wkExponentSet g n,
          PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun g d •
            ∏ i : Fin n,
              (((2 * d i - 1)‼ : ℚ) / (2 : ℚ) ^ (2 * d i + 1)) • (laurentVar i) ^ (2 * d i + 1) :=
  rfl

/-! ### 4. Explicit Base Witnesses for $(g, n) = (1, 1)$ and $(g, n) = (0, 3)$ -/

/-- Explicit Laurent polynomial witness for `(g, n) = (1, 1)`:
$F_{1,1}(t_1) = -\frac{1}{384}(t_1 + t_1^{-1} + 2)^3 + \frac{1}{64}(t_1 + t_1^{-1} + 2)^2$. -/
@[expose] noncomputable def laurentWitness11 : LaurentPoly 1 :=
  let w := laurentVar 0 + laurentInvVar 0 + 2
  (-1 / 384 : ℚ) • w ^ 3 + (1 / 64 : ℚ) • w ^ 2

/-- Closed algebraic formula for `laurentWitness11`. -/
theorem laurentWitness11_eq :
    laurentWitness11 =
      (-1 / 384 : ℚ) • (laurentVar 0 + laurentInvVar 0 + 2) ^ 3 +
        (1 / 64 : ℚ) • (laurentVar 0 + laurentInvVar 0 + 2) ^ 2 := rfl

/-- `laurentWitness11` has Laurent `ℓ¹`-degree at most `3 = 6 * 1 + 3 * 1 - 6`. -/
theorem hasLaurentDegLE_laurentWitness11 : HasLaurentDegLE 3 laurentWitness11 := by
  unfold laurentWitness11
  have hw : HasLaurentDegLE 1 (laurentVar (0 : Fin 1) + laurentInvVar 0 + 2) :=
    hasLaurentDegLE_add (hasLaurentDegLE_add (hasLaurentDegLE_var 0) (hasLaurentDegLE_invVar 0))
      (fun e he ↦ le_trans (hasLaurentDegLE_natCast 2 e he) (Nat.zero_le 1))
  have hw2 : HasLaurentDegLE 2 ((laurentVar (0 : Fin 1) + laurentInvVar 0 + 2) ^ 2) := by
    rw [pow_two]; exact hasLaurentDegLE_mul hw hw
  have hw3 : HasLaurentDegLE 3 ((laurentVar (0 : Fin 1) + laurentInvVar 0 + 2) ^ 3) := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]; exact hasLaurentDegLE_mul hw hw2
  exact hasLaurentDegLE_add (hasLaurentDegLE_smul _ hw3)
    (hasLaurentDegLE_smul _ fun e he ↦ le_trans (hw2 e he) (by decide))

/-- `laurentWitness11` is invariant under `t_1 ↦ t_1⁻¹`. -/
theorem invVarsLaurent_laurentWitness11 : invVarsLaurent 1 laurentWitness11 = laurentWitness11 := by
  unfold laurentWitness11
  simp only [map_add, map_smul, map_pow, map_ofNat, invVarsLaurent_laurentVar,
    invVarsLaurent_laurentInvVar]; rw [add_comm (laurentInvVar (0 : Fin 1)) (laurentVar 0)]

/-- At `t_1 = 1`, `laurentWitness11` evaluates to `1 / 12 = (-1)^1 * moduliCurveEulerChar 1 1`. -/
theorem evalLaurentAtOne_laurentWitness11 :
    evalLaurentAtOne laurentWitness11 = (-1 : ℚ) ^ 1 * moduliCurveEulerChar 1 1 := by
  unfold laurentWitness11; rw [moduliCurveEulerChar_one_one]
  simp only [map_add, map_smul, map_pow, map_ofNat, evalLaurentAtOne_laurentVar,
    evalLaurentAtOne_laurentInvVar, smul_eq_mul]; norm_num

private def HasTotalDegLE {n : ℕ} (d : ℤ) (F : LaurentPoly n) : Prop :=
  ∀ e ∈ F.coeff.support, expTotalDeg e ≤ d

private lemma hasTotalDegLE_add {n : ℕ} {d : ℤ} {F G : LaurentPoly n}
    (hF : HasTotalDegLE d F) (hG : HasTotalDegLE d G) : HasTotalDegLE d (F + G) :=
  fun e he ↦ (mem_union.mp (Finsupp.support_add he)).elim (hF e) (hG e)

open Pointwise in
private lemma hasTotalDegLE_mul {n : ℕ} {d₁ d₂ : ℤ} {F G : LaurentPoly n}
    (hF : HasTotalDegLE d₁ F) (hG : HasTotalDegLE d₂ G) :
    HasTotalDegLE (d₁ + d₂) (F * G) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset F G he)
  have htot : expTotalDeg (a + b) = expTotalDeg a + expTotalDeg b := by
    simp [expTotalDeg, Finset.sum_add_distrib]
  linarith [hF a ha, hG b hb]

private lemma expTotalDeg_le_expAbsDeg {n : ℕ} (e : Fin n →₀ ℤ) :
    expTotalDeg e ≤ (expAbsDeg e : ℤ) := by
  simp only [expTotalDeg, expAbsDeg, Nat.cast_sum]; exact Finset.sum_le_sum fun _ _ ↦ Int.le_natAbs

private lemma hasTotalDegLE_natCast {n : ℕ} (k : ℕ) : HasTotalDegLE 0 (k : LaurentPoly n) :=
  fun e he ↦ le_trans (expTotalDeg_le_expAbsDeg e)
    (by exact_mod_cast hasLaurentDegLE_natCast k e he)

private lemma hasTotalDegLE_var {n : ℕ} (i : Fin n) : HasTotalDegLE 1 (laurentVar i) :=
  fun e he ↦ le_trans (expTotalDeg_le_expAbsDeg e) (by exact_mod_cast hasLaurentDegLE_var i e he)

private lemma hasTotalDegLE_invVar {n : ℕ} (i : Fin n) : HasTotalDegLE 0 (laurentInvVar i) := by
  classical
  intro e he
  rw [laurentInvVar, AddMonoidAlgebra.coeff_single,
    Finsupp.support_single _ one_ne_zero, mem_singleton] at he
  subst he; unfold expTotalDeg; rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Finsupp.single_eq_of_ne hji]
  · intro hi; exact absurd (mem_univ i) hi

private lemma topPositivePart_eq_zero_of_totalDeg_lt {n D : ℕ} {d : ℤ} {F : LaurentPoly n}
    (hF : HasTotalDegLE d F) (hd : d < (D : ℤ)) : topPositivePart D F = 0 := by
  ext e; rw [coeff_topPositivePart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with hcond
  · by_contra hne; have := hF e (Finsupp.mem_support_iff.mpr hne); omega
  · rfl

/-- The top degree-`3` positive homogeneous part of `laurentWitness11` equals `wkTopLaurentPoly 1 1`
(`= (-1 / 384) * t_1^3`). -/
theorem topPositivePart_laurentWitness11 :
    topPositivePart 3 laurentWitness11 = wkTopLaurentPoly 1 1 := by
  have hwk : wkExponentSet 1 1 = {![1]} := by
    ext d; rw [mem_wkExponentSet, mem_singleton]; simp only [Fin.sum_univ_one]
    exact ⟨fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; simpa using h,
      fun h ↦ by rw [h]; rfl⟩
  have hpsi : PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun 1 ![1] = 1 / 24 := by
    rw [PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun_def,
      show (Finset.univ.val.map (![1] : Fin 1 → ℕ)) = {1} from rfl,
      PaperLib.AlgebraicGeometry.wittenKontsevichPsi_one_one]
  rw [wkTopLaurentPoly_def, hwk, Finset.sum_singleton, hpsi, Fin.prod_univ_one,
    show (![1] : Fin 1 → ℕ) 0 = 1 from rfl, show (2 * 1 - 1)‼ = 1 from rfl]
  simp only [show 2 * 1 + 1 - 2 = 1 from rfl, show 2 * 1 + 1 = 3 from rfl, pow_one, Nat.cast_one,
    smul_smul]
  unfold laurentWitness11
  set t := laurentVar (0 : Fin 1); set u := laurentInvVar (0 : Fin 1) + 2
  have hw_eq : laurentVar (0 : Fin 1) + laurentInvVar 0 + 2 = t + u := by dsimp [t, u]; abel
  rw [hw_eq, topPositivePart_add, topPositivePart_smul, topPositivePart_smul]
  have hu : HasTotalDegLE 0 u :=
    hasTotalDegLE_add (hasTotalDegLE_invVar 0) (hasTotalDegLE_natCast 2)
  have ht : HasTotalDegLE 1 t := hasTotalDegLE_var 0
  have htu : HasTotalDegLE 1 (t + u) :=
    hasTotalDegLE_add ht (fun e he ↦ le_trans (hu e he) (by decide))
  have hw2_zero : topPositivePart 3 ((t + u) ^ 2) = 0 := by
    rw [pow_two]
    exact topPositivePart_eq_zero_of_totalDeg_lt (hasTotalDegLE_mul htu htu) (by decide)
  have hcube : (t + u) ^ 3 = t ^ 3 + (3 * (t * (t * u)) + 3 * (t * (u * u)) + u * (u * u)) := by
    ring
  have hrem : HasTotalDegLE 2 (3 * (t * (t * u)) + 3 * (t * (u * u)) + u * (u * u)) := by
    have h3 : HasTotalDegLE 0 (3 : LaurentPoly 1) := hasTotalDegLE_natCast 3
    exact hasTotalDegLE_add
      (hasTotalDegLE_add (hasTotalDegLE_mul h3 (hasTotalDegLE_mul ht (hasTotalDegLE_mul ht hu)))
        (fun e he ↦ le_trans
          (hasTotalDegLE_mul h3 (hasTotalDegLE_mul ht (hasTotalDegLE_mul hu hu)) e he) (by decide)))
      (fun e he ↦ le_trans (hasTotalDegLE_mul hu (hasTotalDegLE_mul hu hu) e he) (by decide))
  have ht3_top : topPositivePart 3 (t ^ 3) = t ^ 3 := by
    have ht3 : t ^ 3 = AddMonoidAlgebra.single (Finsupp.single 0 3) 1 := by
      dsimp [t]; unfold laurentVar
      rw [pow_three, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        ← Finsupp.single_add, ← Finsupp.single_add]; congr 1; norm_num
    rw [ht3]; refine topPositivePart_single_eq_self _ _
      (fun i ↦ by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]; norm_num)
      (by simp [expTotalDeg])
  rw [hcube, topPositivePart_add, topPositivePart_eq_zero_of_totalDeg_lt hrem (by decide),
    add_zero, ht3_top, hw2_zero, smul_zero, add_zero]; congr 1; norm_num

/-- Explicit three-variable Laurent polynomial witness for `(g, n) = (0, 3)`:
$F_{0,3}(t_1, t_2, t_3) = -\frac{1}{16}\prod_{i=1}^3(t_i + 1) -
\frac{1}{16}\prod_{i=1}^3(t_i^{-1} + 1)$. -/
@[expose] noncomputable def laurentWitness03 : LaurentPoly 3 :=
  (-1 / 16 : ℚ) • ((laurentVar 0 + 1) * (laurentVar 1 + 1) * (laurentVar 2 + 1)) +
    (-1 / 16 : ℚ) • ((laurentInvVar 0 + 1) * (laurentInvVar 1 + 1) * (laurentInvVar 2 + 1))

/-- Closed algebraic formula for `laurentWitness03`. -/
theorem laurentWitness03_eq :
    laurentWitness03 =
      (-1 / 16 : ℚ) • ((laurentVar 0 + 1) * (laurentVar 1 + 1) * (laurentVar 2 + 1)) +
        (-1 / 16 : ℚ) • ((laurentInvVar 0 + 1) * (laurentInvVar 1 + 1) * (laurentInvVar 2 + 1)) :=
  rfl

/-- `laurentWitness03` has Laurent `ℓ¹`-degree at most `3 = 6 * 0 + 3 * 3 - 6`. -/
theorem hasLaurentDegLE_laurentWitness03 : HasLaurentDegLE 3 laurentWitness03 := by
  unfold laurentWitness03
  have hv (i : Fin 3) : HasLaurentDegLE 1 (laurentVar i + 1) :=
    hasLaurentDegLE_add (hasLaurentDegLE_var i)
      (fun e he ↦ le_trans (by simpa using hasLaurentDegLE_natCast 1 e he) (Nat.zero_le 1))
  have hi (i : Fin 3) : HasLaurentDegLE 1 (laurentInvVar i + 1) :=
    hasLaurentDegLE_add (hasLaurentDegLE_invVar i)
      (fun e he ↦ le_trans (by simpa using hasLaurentDegLE_natCast 1 e he) (Nat.zero_le 1))
  exact hasLaurentDegLE_add
    (hasLaurentDegLE_smul _ (show HasLaurentDegLE (1 + 1 + 1) _ from
      hasLaurentDegLE_mul (hasLaurentDegLE_mul (hv 0) (hv 1)) (hv 2)))
    (hasLaurentDegLE_smul _ (show HasLaurentDegLE (1 + 1 + 1) _ from
      hasLaurentDegLE_mul (hasLaurentDegLE_mul (hi 0) (hi 1)) (hi 2)))

/-- `laurentWitness03` is invariant under `(t_1, t_2, t_3) ↦ (t_1⁻¹, t_2⁻¹, t_3⁻¹)`. -/
theorem invVarsLaurent_laurentWitness03 : invVarsLaurent 3 laurentWitness03 = laurentWitness03 := by
  unfold laurentWitness03
  simp only [map_add, map_smul, map_mul, map_one, invVarsLaurent_laurentVar,
    invVarsLaurent_laurentInvVar]; abel

/-- At `(1, 1, 1)`, `laurentWitness03` evaluates to `-1 = (-1)^3 * moduliCurveEulerChar 0 3`. -/
theorem evalLaurentAtOne_laurentWitness03 :
    evalLaurentAtOne laurentWitness03 = (-1 : ℚ) ^ 3 * moduliCurveEulerChar 0 3 := by
  unfold laurentWitness03; rw [moduliCurveEulerChar_zero_three]
  simp only [map_add, map_smul, map_mul, map_one, evalLaurentAtOne_laurentVar,
    evalLaurentAtOne_laurentInvVar, smul_eq_mul]; norm_num

/-- The top degree-`3` positive homogeneous part of `laurentWitness03` equals `wkTopLaurentPoly 0 3`
(`= (-1 / 16) * t_1 * t_2 * t_3`). -/
theorem topPositivePart_laurentWitness03 :
    topPositivePart 3 laurentWitness03 = wkTopLaurentPoly 0 3 := by
  have hwk : wkExponentSet 0 3 = {![0, 0, 0]} := by
    ext d; rw [mem_wkExponentSet, mem_singleton]
    simp only [show 3 * 0 + 3 - 3 = 0 from rfl, Finset.sum_eq_zero_iff, mem_univ, forall_true_left]
    exact ⟨fun h ↦ funext fun i ↦ by fin_cases i <;> simp [h],
      fun h i ↦ by rw [h]; fin_cases i <;> rfl⟩
  have hpsi : PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun 0 ![0, 0, 0] = 1 := by
    rw [PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun_def,
      show (Finset.univ.val.map (![0, 0, 0] : Fin 3 → ℕ)) = 0 ::ₘ 0 ::ₘ {0} by decide,
      PaperLib.AlgebraicGeometry.wittenKontsevichPsi_zero_three]
  rw [wkTopLaurentPoly_def, hwk, Finset.sum_singleton, hpsi, Fin.prod_univ_three,
    show (![0, 0, 0] : Fin 3 → ℕ) 0 = 0 from rfl, show (![0, 0, 0] : Fin 3 → ℕ) 1 = 0 from rfl,
    show (![0, 0, 0] : Fin 3 → ℕ) 2 = 0 from rfl]
  simp only [Nat.mul_zero, Nat.zero_sub, show 0‼ = 1 from rfl, Nat.cast_one, zero_add, pow_one,
    show 2 * 0 + 3 - 2 = 1 from rfl, smul_mul_assoc, mul_smul_comm, smul_smul]
  unfold laurentWitness03; rw [topPositivePart_add, topPositivePart_smul, topPositivePart_smul]
  have h1 : HasTotalDegLE 0 (1 : LaurentPoly 3) := by simpa using hasTotalDegLE_natCast 1
  have hinv (i : Fin 3) : HasTotalDegLE 0 (laurentInvVar i + 1) :=
    hasTotalDegLE_add (hasTotalDegLE_invVar i) h1
  have hneg_zero : topPositivePart 3
      ((laurentInvVar 0 + 1) * (laurentInvVar 1 + 1) * (laurentInvVar 2 + 1)) = 0 :=
    topPositivePart_eq_zero_of_totalDeg_lt
      (hasTotalDegLE_mul (hasTotalDegLE_mul (hinv 0) (hinv 1)) (hinv 2)) (by decide)
  have hexp : (laurentVar (0 : Fin 3) + 1) * (laurentVar 1 + 1) * (laurentVar 2 + 1) =
      laurentVar 0 * laurentVar 1 * laurentVar 2 +
        ((laurentVar 0 * laurentVar 1 + laurentVar 0 * laurentVar 2 +
            laurentVar 1 * laurentVar 2) +
          (laurentVar 0 + laurentVar 1 + laurentVar 2 + 1)) := by ring
  have hlow : HasTotalDegLE 2
      ((laurentVar (0 : Fin 3) * laurentVar 1 + laurentVar 0 * laurentVar 2 +
          laurentVar 1 * laurentVar 2) +
        (laurentVar 0 + laurentVar 1 + laurentVar 2 + 1)) := by
    have hq (i j : Fin 3) : HasTotalDegLE 2 (laurentVar i * laurentVar j) :=
      hasTotalDegLE_mul (hasTotalDegLE_var i) (hasTotalDegLE_var j)
    have hl (i : Fin 3) : HasTotalDegLE 2 (laurentVar i) :=
      fun e he ↦ le_trans (hasTotalDegLE_var i e he) (by decide)
    exact hasTotalDegLE_add (hasTotalDegLE_add (hasTotalDegLE_add (hq 0 1) (hq 0 2)) (hq 1 2))
      (hasTotalDegLE_add (hasTotalDegLE_add (hasTotalDegLE_add (hl 0) (hl 1)) (hl 2))
        (fun e he ↦ le_trans (h1 e he) (by decide)))
  have htop_prod : topPositivePart 3 (laurentVar (0 : Fin 3) * laurentVar 1 * laurentVar 2) =
      laurentVar 0 * laurentVar 1 * laurentVar 2 := by
    have hs : laurentVar (0 : Fin 3) * laurentVar 1 * laurentVar 2 =
        AddMonoidAlgebra.single
          (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
      unfold laurentVar; simp only [AddMonoidAlgebra.single_mul_single, mul_one]
    rw [hs]
    refine topPositivePart_single_eq_self _ _ (fun i ↦ by fin_cases i <;> simp) ?_
    simp [expTotalDeg, Fin.sum_univ_three]
  rw [hexp, topPositivePart_add, topPositivePart_eq_zero_of_totalDeg_lt hlow (by decide),
    add_zero, htop_prod, hneg_zero, smul_zero, add_zero]
  congr 1; norm_num

end PaperLib.CellGraph
