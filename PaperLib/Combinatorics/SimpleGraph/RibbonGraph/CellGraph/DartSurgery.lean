module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.Defs
public import PaperLib.Combinatorics.RibbonGraph.EdgeDeletion

/-!
# Dart-Level Permutation Surgery for Labeled Cell Graphs

This module provides the vertex-valency profile operations (`mergeProfile`, `splitProfile`,
`subProfile`), general permutation-conjugation and `skipPerm` matching transport lemmas, and
explicit dart equivalences with vertex-rotation intertwining for non-loop edge contraction,
adjacent-loop deletion, non-adjacent loop splitting, and connected-component decomposition
(all under standard Lean axioms).

## Main definitions

* `PaperLib.CellGraph.mergeProfile`, `PaperLib.CellGraph.splitProfile`,
  `PaperLib.CellGraph.subProfile`: vertex-valency profile transformations under edge surgery.
* `PaperLib.CellGraph.restrictMatching`, `PaperLib.CellGraph.transportMatching`,
  `PaperLib.CellGraph.rotateVertex`: dart-matching restriction and transport operators.
* `PaperLib.CellGraph.mergeDartEquiv`, `PaperLib.CellGraph.adjDartEquiv`,
  `PaperLib.CellGraph.splitDartEquiv`, `PaperLib.CellGraph.subDartEquiv`: explicit dart
  bijections for the four edge-contraction surgery cases.

## Main results

* `PaperLib.CellGraph.mergeDartEquiv_rot`, `PaperLib.CellGraph.adjDartEquiv_rot`,
  `PaperLib.CellGraph.splitDartEquiv_rot`, `PaperLib.CellGraph.subDartEquiv_rot`: intertwining of
  cyclic vertex rotations with dart surgery bijections.

## References

* M. Mulase and M. Penkava, *Topological recursion for the Poincaré polynomial of the combinatorial
  moduli space of curves*, Adv. Math. **230** (2012), 1322–1339, Section 2.
* O. Dumitrescu, M. Mulase, B. Safnuk, and A. Sorkin, *The spectral curve of the Eynard–Orantin
  recursion via the Laplace transform*, Contemp. Math. **593** (2013), 263–315, Section 2.
-/

public section

open Finset Equiv Equiv.Perm

namespace PaperLib.CellGraph

/-! ### 1. Vertex-Valency Profile Surgery Helpers -/

/-- Merge vertex `0` into vertex `k.succ`, replacing index `k` with `μ 0 + μ k.succ - 2` and
keeping every other vertex `j ≠ k` at valency `μ j.succ`. -/
@[expose] def mergeProfile {n : ℕ} (μ : Fin (n + 1) → ℕ) (k : Fin n) : Fin n → ℕ :=
  Function.update (fun j : Fin n ↦ μ j.succ) k (μ 0 + μ k.succ - 2)

/-- Definitional unfolding of `mergeProfile`. -/
theorem mergeProfile_def {n : ℕ} (μ : Fin (n + 1) → ℕ) (k : Fin n) :
    mergeProfile μ k = Function.update (fun j : Fin n ↦ μ j.succ) k (μ 0 + μ k.succ - 2) := (rfl)

/-- Value of `mergeProfile μ k` at the merged vertex `k`. -/
@[simp] theorem mergeProfile_self {n : ℕ} (μ : Fin (n + 1) → ℕ) (k : Fin n) :
    mergeProfile μ k k = μ 0 + μ k.succ - 2 := by
  rw [mergeProfile_def, Function.update_self]

/-- Value of `mergeProfile μ k` at any untouched vertex `j ≠ k`. -/
@[simp] theorem mergeProfile_of_ne {n : ℕ} (μ : Fin (n + 1) → ℕ) {k j : Fin n} (h : j ≠ k) :
    mergeProfile μ k j = μ j.succ := by
  rw [mergeProfile_def, Function.update_of_ne h]

/-- Split vertex `0` into two vertices `0` (valency `a`) and `1` (valency `b`), shifting every
remaining vertex `j : Fin n` to `j.succ.succ` with valency `μ j.succ`. -/
@[expose] def splitProfile {n : ℕ} (μ : Fin (n + 1) → ℕ) (a b : ℕ) : Fin (n + 2) → ℕ :=
  Fin.cons a (Fin.cons b fun j : Fin n ↦ μ j.succ)

/-- Definitional unfolding of `splitProfile`. -/
theorem splitProfile_def {n : ℕ} (μ : Fin (n + 1) → ℕ) (a b : ℕ) :
    splitProfile μ a b = Fin.cons a (Fin.cons b fun j : Fin n ↦ μ j.succ) := (rfl)

/-- Value of `splitProfile μ a b` at vertex `0`. -/
@[simp] theorem splitProfile_zero {n : ℕ} (μ : Fin (n + 1) → ℕ) (a b : ℕ) :
    splitProfile μ a b 0 = a := (rfl)

/-- Value of `splitProfile μ a b` at vertex `1`. -/
@[simp] theorem splitProfile_one {n : ℕ} (μ : Fin (n + 1) → ℕ) (a b : ℕ) :
    splitProfile μ a b 1 = b := (rfl)

/-- Value of `splitProfile μ a b` at a shifted vertex `j.succ.succ`. -/
@[simp] theorem splitProfile_succ_succ {n : ℕ} (μ : Fin (n + 1) → ℕ) (a b : ℕ) (j : Fin n) :
    splitProfile μ a b j.succ.succ = μ j.succ := (rfl)

/-- Sub-profile on vertex `0` (valency `a`) together with the subset `I : Finset (Fin n)` of
remaining vertices ordered increasingly via `I.orderEmbOfFin rfl`. -/
@[expose] def subProfile {n : ℕ} (μ : Fin (n + 1) → ℕ) (a : ℕ) (I : Finset (Fin n)) :
    Fin (I.card + 1) → ℕ :=
  Fin.cons a fun j : Fin I.card ↦ μ (I.orderEmbOfFin rfl j).succ

/-- Definitional unfolding of `subProfile`. -/
theorem subProfile_def {n : ℕ} (μ : Fin (n + 1) → ℕ) (a : ℕ) (I : Finset (Fin n)) :
    subProfile μ a I = Fin.cons a fun j : Fin I.card ↦ μ (I.orderEmbOfFin rfl j).succ := (rfl)

/-- Value of `subProfile μ a I` at vertex `0`. -/
@[simp] theorem subProfile_zero {n : ℕ} (μ : Fin (n + 1) → ℕ) (a : ℕ) (I : Finset (Fin n)) :
    subProfile μ a I 0 = a := (rfl)

/-- Value of `subProfile μ a I` at a retained vertex `j.succ`. -/
@[simp] theorem subProfile_succ {n : ℕ} (μ : Fin (n + 1) → ℕ) (a : ℕ) (I : Finset (Fin n))
    (j : Fin I.card) :
    subProfile μ a I j.succ = μ (I.orderEmbOfFin rfl j).succ := (rfl)

/-- Merging vertices `0` and `k.succ` reduces the total valency sum by `2`. -/
theorem sum_mergeProfile {n : ℕ} (μ : Fin (n + 1) → ℕ) (k : Fin n)
    (h2 : 2 ≤ μ 0 + μ k.succ) :
    (∑ j : Fin n, mergeProfile μ k j) + 2 = ∑ i : Fin (n + 1), μ i := by
  rw [Fin.sum_univ_succ, ← Finset.add_sum_erase _ (fun j : Fin n ↦ mergeProfile μ k j)
    (mem_univ k), ← Finset.add_sum_erase _ (fun j : Fin n ↦ μ j.succ) (mem_univ k),
    mergeProfile_self]
  have hrest : ∑ j ∈ univ.erase k, mergeProfile μ k j = ∑ j ∈ univ.erase k, μ j.succ :=
    Finset.sum_congr rfl fun j hj ↦ mergeProfile_of_ne μ (Finset.ne_of_mem_erase hj)
  rw [hrest]; omega

/-- Decreasing the valency of vertex `0` by `2` reduces the total valency sum by `2`. -/
theorem sum_update_zero {n : ℕ} (μ : Fin (n + 1) → ℕ) (h2 : 2 ≤ μ 0) :
    (∑ i : Fin (n + 1), Function.update μ 0 (μ 0 - 2) i) + 2 = ∑ i : Fin (n + 1), μ i := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Function.update_self]
  have hrest : ∑ j : Fin n, Function.update μ 0 (μ 0 - 2) j.succ = ∑ j : Fin n, μ j.succ :=
    Finset.sum_congr rfl fun j _ ↦ Function.update_of_ne (Fin.succ_ne_zero j) _ _
  rw [hrest]; omega

/-- Total valency sum of `splitProfile μ a b`. -/
theorem sum_splitProfile {n : ℕ} (μ : Fin (n + 1) → ℕ) (a b : ℕ) :
    ∑ i : Fin (n + 2), splitProfile μ a b i = a + b + ∑ j : Fin n, μ j.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, splitProfile_zero]
  change a + (b + ∑ j : Fin n, μ j.succ) = a + b + ∑ j : Fin n, μ j.succ
  omega

/-- Total valency sum of `subProfile μ a I`. -/
theorem sum_subProfile {n : ℕ} (μ : Fin (n + 1) → ℕ) (a : ℕ) (I : Finset (Fin n)) :
    ∑ i : Fin (I.card + 1), subProfile μ a I i = a + ∑ j ∈ I, μ j.succ := by
  rw [Fin.sum_univ_succ, subProfile_zero]
  congr 1
  simp only [subProfile_succ]
  rw [← Finset.sum_coe_sort I (fun j ↦ μ j.succ)]
  exact Fintype.sum_equiv (I.orderIsoOfFin rfl).toEquiv _ _ fun _ ↦ rfl

/-- The valency sums of complementary sub-profiles add up to the split profile valency sum. -/
theorem sum_subProfile_add_compl {n : ℕ} (μ : Fin (n + 1) → ℕ) (a b : ℕ)
    (I : Finset (Fin n)) :
    (∑ i : Fin (I.card + 1), subProfile μ a I i) +
        (∑ i : Fin (Iᶜ.card + 1), subProfile μ b Iᶜ i) =
      ∑ i : Fin (n + 2), splitProfile μ a b i := by
  rw [sum_subProfile, sum_subProfile, sum_splitProfile]
  have hcompl : ∑ j ∈ I, μ j.succ + ∑ j ∈ Iᶜ, μ j.succ = ∑ j : Fin n, μ j.succ := by
    rw [Finset.sum_add_sum_compl]
  omega

/-! ### 2. Permutation Conjugation, Matching Transport, and `skipPerm` Surgery -/

private lemma permCongr_mul_eq {α β : Type*} (e : α ≃ β) (p q : Perm α) :
    e.permCongr (p * q) = e.permCongr p * e.permCongr q :=
  Equiv.ext fun _ ↦ by simp [permCongr_apply]

private lemma permCongr_inv_eq {α β : Type*} (e : α ≃ β) (p : Perm α) :
    e.permCongr p⁻¹ = (e.permCongr p)⁻¹ :=
  (inv_eq_of_mul_eq_one_right ((permCongr_mul_eq e p p⁻¹).symm.trans
    (by rw [mul_inv_cancel]; exact Equiv.ext fun _ ↦ by simp [permCongr_apply]))).symm

private lemma permCongr_mem_closure {α β : Type*} (e : α ≃ β) {σ τ g : Perm α}
    (hg : g ∈ Subgroup.closure ({σ, τ} : Set (Perm α))) :
    e.permCongr g ∈ Subgroup.closure ({e.permCongr σ, e.permCongr τ} : Set (Perm β)) :=
  Subgroup.closure_induction
    (fun _ hp ↦ Subgroup.subset_closure (by rcases hp with rfl | rfl <;> simp))
    ((show e.permCongr 1 = 1 from Equiv.ext fun _ ↦ by simp [permCongr_apply]) ▸ one_mem _)
    (fun _ _ _ _ hp hq ↦ by rw [permCongr_mul_eq]; exact mul_mem hp hq)
    (fun _ _ hp ↦ by rw [permCongr_inv_eq]; exact inv_mem hp) hg

/-- Conjugation preserves pretransitivity of two-generator permutation subgroups. -/
theorem pretransitive_permCongr {α β : Type*} (e : α ≃ β) {σ τ : Perm α}
    (h : MulAction.IsPretransitive (Subgroup.closure ({σ, τ} : Set (Perm α))) α) :
    MulAction.IsPretransitive
      (Subgroup.closure ({e.permCongr σ, e.permCongr τ} : Set (Perm β))) β :=
  ⟨fun x y ↦ by
    obtain ⟨g, hg⟩ := h.exists_smul_eq (e.symm x) (e.symm y)
    exact ⟨⟨e.permCongr g.1, permCongr_mem_closure e g.2⟩, by
      change e (g.1 (e.symm x)) = y
      rw [show g.1 (e.symm x) = e.symm y from hg, e.apply_symm_apply]⟩⟩

/-- Conjugation preserves membership in the same orbit of a two-generator subgroup. -/
theorem sameOrbit_permCongr_iff {α β : Type*} (e : α ≃ β) (σ τ : Perm α) (x y : α) :
    (∃ g : Subgroup.closure ({e.permCongr σ, e.permCongr τ} : Set (Perm β)),
        (g : Perm β) (e x) = e y) ↔
      ∃ g : Subgroup.closure ({σ, τ} : Set (Perm α)), (g : Perm α) x = y := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨g, hg⟩ ↦
    ⟨⟨e.permCongr g.1, permCongr_mem_closure e g.2⟩, by
      change e (g.1 (e.symm (e x))) = e y; rw [e.symm_apply_apply, hg]⟩⟩
  have hmem := permCongr_mem_closure e.symm g.2
  have hc : ∀ p : Perm α, e.symm.permCongr (e.permCongr p) = p := fun _ ↦
    Equiv.ext fun _ ↦ by simp [permCongr_apply]
  rw [hc σ, hc τ] at hmem
  exact ⟨⟨e.symm.permCongr g.1, hmem⟩, by
    change e.symm (g.1 (e x)) = y; rw [hg, e.symm_apply_apply]⟩

private lemma involution_pres_compl {α : Type*} {τ : Perm α} {d₀ d₁ : α}
    (hinv : ∀ x, τ (τ x) = x) (hd01 : τ d₀ = d₁) (x : α) :
    (τ x ≠ d₀ ∧ τ x ≠ d₁) ↔ (x ≠ d₀ ∧ x ≠ d₁) := by
  have hd10 : τ d₁ = d₀ := by rw [← hd01, hinv]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (by rw [h, hd01]), fun h ↦ h1 (by rw [h, hd10])⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (by rw [← hinv x, h, hd01]),
      fun h ↦ h1 (by rw [← hinv x, h, hd10])⟩⟩

/-- Restrict an involution `τ` pairing `d₀` with `d₁` to the complement `{x // x ≠ d₀ ∧ x ≠ d₁}`. -/
def restrictMatching {α : Type*} {τ : Perm α} {d₀ d₁ : α}
    (hinv : ∀ x, τ (τ x) = x) (hd01 : τ d₀ = d₁) : Perm {x : α // x ≠ d₀ ∧ x ≠ d₁} :=
  τ.subtypePerm (involution_pres_compl hinv hd01)

private def extendMatching {α : Type*} [DecidableEq α] {d₀ d₁ : α} (hd : d₀ ≠ d₁)
    (τ' : Perm {x : α // x ≠ d₀ ∧ x ≠ d₁}) : Perm α where
  toFun x := if h0 : x = d₀ then d₁ else if h1 : x = d₁ then d₀ else (τ' ⟨x, h0, h1⟩).1
  invFun x := if h0 : x = d₀ then d₁ else if h1 : x = d₁ then d₀ else (τ'⁻¹ ⟨x, h0, h1⟩).1
  left_inv x := by
    by_cases h0 : x = d₀; · subst h0; simp [hd.symm]
    · by_cases h1 : x = d₁; · subst h1; simp
      · simp only [h0, h1, ↓reduceDIte, (τ' ⟨x, h0, h1⟩).2.1, (τ' ⟨x, h0, h1⟩).2.2]
        exact congrArg Subtype.val (τ'.symm_apply_apply ⟨x, h0, h1⟩)
  right_inv x := by
    by_cases h0 : x = d₀; · subst h0; simp [hd.symm]
    · by_cases h1 : x = d₁; · subst h1; simp
      · simp only [h0, h1, ↓reduceDIte, (τ'⁻¹ ⟨x, h0, h1⟩).2.1, (τ'⁻¹ ⟨x, h0, h1⟩).2.2]
        exact congrArg Subtype.val (τ'.apply_symm_apply ⟨x, h0, h1⟩)

private lemma extendMatching_inv_fpf {α : Type*} [DecidableEq α] {d₀ d₁ : α} (hd : d₀ ≠ d₁)
    {τ' : Perm {x : α // x ≠ d₀ ∧ x ≠ d₁}} (hinv' : ∀ x, τ' (τ' x) = x) (hfpf' : ∀ x, τ' x ≠ x) :
    (∀ x, extendMatching hd τ' (extendMatching hd τ' x) = x) ∧
      (∀ x, extendMatching hd τ' x ≠ x) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    by_cases h0 : x = d₀
  · subst h0; simp [extendMatching, hd.symm]
  · by_cases h1 : x = d₁; · subst h1; simp [extendMatching, hd.symm]
    · simp only [extendMatching, Equiv.coe_fn_mk, h0, h1, ↓reduceDIte,
        (τ' ⟨x, h0, h1⟩).2.1, (τ' ⟨x, h0, h1⟩).2.2, Subtype.coe_eta, hinv']
  · subst h0; simp [extendMatching, hd.symm]
  · by_cases h1 : x = d₁; · subst h1; simp [extendMatching, hd, hd.symm]
    · simp only [extendMatching, Equiv.coe_fn_mk, h0, h1, ↓reduceDIte]
      exact fun h ↦ hfpf' ⟨x, h0, h1⟩ (Subtype.ext h)

private lemma skipPerm_mul_restrictMatching {α : Type*} [DecidableEq α]
    (σ τ : Perm α) {d₀ d₁ : α} (hinv : ∀ x, τ (τ x) = x) (hd01 : τ d₀ = d₁) :
    TauCeti.skipPerm (σ * Equiv.swap d₀ d₁) d₀ d₁ * restrictMatching hinv hd01 =
      TauCeti.skipPerm (σ * τ) d₀ d₁ := by
  refine Equiv.ext fun x ↦ Subtype.ext ?_
  have hd10 : τ d₁ = d₀ := by rw [← hd01, hinv]
  let ρ : Perm α := σ * Equiv.swap d₀ d₁; let φ : Perm α := σ * τ
  have h1 : ρ (τ x.1) = φ x.1 := by
    have htx := (involution_pres_compl hinv hd01 x.1).mpr x.2
    simp only [ρ, φ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne htx.1 htx.2]
  have hstep : ∀ z : α, ¬ (z ≠ d₀ ∧ z ≠ d₁) → ρ z = φ z := fun z hz ↦ by
    rcases (by tauto : z = d₀ ∨ z = d₁) with rfl | rfl <;> simp [ρ, φ, hd01, hd10]
  change TauCeti.skipStep ρ d₀ d₁ (τ x.1) = TauCeti.skipStep φ d₀ d₁ x.1
  simp only [TauCeti.skipStep_def, h1]
  split_ifs with ha hb hc hd_if
  · rfl
  · exact hstep _ ha
  · exact absurd (hstep _ ha ▸ hb) hc
  · exact absurd (hstep _ ha ▸ hd_if) hb
  · rw [hstep _ ha] at hb ⊢; exact hstep _ hb

/-- Explicit case formula for `TauCeti.droppedCycles (σ * τ) d₀ d₁` when `τ` is an involution
pairing `d₀` with `d₁`. -/
theorem droppedCycles_mul_eq {α : Type*} [DecidableEq α]
    (σ τ : Perm α) {d₀ d₁ : α} (hinv : ∀ x, τ (τ x) = x) (hd01 : τ d₀ = d₁) :
    TauCeti.droppedCycles (σ * τ) d₀ d₁ =
      if σ d₁ = d₀ ∧ σ d₀ = d₁ then 2
      else if σ d₁ = d₀ ∨ σ d₀ = d₁ ∨ (σ d₁ = d₁ ∧ σ d₀ = d₀) then 1 else 0 := by
  have hd10 : τ d₁ = d₀ := by rw [← hd01, hinv]
  simp [TauCeti.droppedCycles_def, hd01, hd10]

/-- Orbit count is additive under `Equiv.Perm.sumCongr`. -/
theorem orbitCount_sumCongr {α β : Type*} [Finite α] [Finite β] (p : Perm α) (q : Perm β) :
    TauCeti.orbitCount (Equiv.Perm.sumCongr p q) = TauCeti.orbitCount p + TauCeti.orbitCount q := by
  classical
  have hz : ∀ k : ℤ, Equiv.Perm.sumCongr p q ^ k = Equiv.Perm.sumCongr (p ^ k) (q ^ k) := fun k ↦
    (map_zpow (Equiv.Perm.sumCongrHom α β) (p, q) k).symm
  have hl (a₁ a₂) : (Equiv.Perm.sumCongr p q).SameCycle (Sum.inl a₁) (Sum.inl a₂) ↔
      p.SameCycle a₁ a₂ :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simpa [hz] using hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, by simp [hz, hk]⟩⟩
  have hr (b₁ b₂) : (Equiv.Perm.sumCongr p q).SameCycle (Sum.inr b₁) (Sum.inr b₂) ↔
      q.SameCycle b₁ b₂ :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simpa [hz] using hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, by simp [hz, hk]⟩⟩
  have hne (a b) : ¬ (Equiv.Perm.sumCongr p q).SameCycle (Sum.inl a) (Sum.inr b) := fun ⟨k, hk⟩ ↦ by
    rw [hz, Equiv.Perm.sumCongr_apply, Sum.map_inl] at hk; exact nomatch hk
  let φ : Quotient (SameCycle.setoid p) ⊕ Quotient (SameCycle.setoid q) →
      Quotient (SameCycle.setoid (Equiv.Perm.sumCongr p q)) :=
    Sum.elim (Quotient.map Sum.inl fun _ _ h ↦ (hl _ _).mpr h)
      (Quotient.map Sum.inr fun _ _ h ↦ (hr _ _).mpr h)
  have hbij : Function.Bijective φ := ⟨fun x y h ↦ by
    rcases x with x | x <;> rcases y with y | y <;>
      induction x using Quotient.inductionOn <;> induction y using Quotient.inductionOn
    · exact congrArg Sum.inl (Quotient.sound ((hl _ _).mp (Quotient.exact h)))
    · exact (hne _ _ (Quotient.exact h)).elim
    · exact (hne _ _ (Quotient.exact h).symm).elim
    · exact congrArg Sum.inr (Quotient.sound ((hr _ _).mp (Quotient.exact h))),
    fun z ↦ by
      obtain ⟨a | b, rfl⟩ := Quotient.exists_rep z
      · exact ⟨Sum.inl (Quotient.mk _ a), rfl⟩
      · exact ⟨Sum.inr (Quotient.mk _ b), rfl⟩⟩
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def, TauCeti.orbitCount_def,
    ← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_sum]

/-- Elements in the same orbit after edge contraction (`skipPerm` and `restrictMatching`) lie in
the same orbit of the original monodromy subgroup `⟨σ, τ⟩`. -/
theorem sameOrbit_of_sameOrbit_skip {α : Type*} [DecidableEq α]
    (σ τ : Perm α) {d₀ d₁ : α} (hinv : ∀ x, τ (τ x) = x) (hd01 : τ d₀ = d₁)
    {x y : {z : α // z ≠ d₀ ∧ z ≠ d₁}}
    (h : ∃ g : Subgroup.closure ({TauCeti.skipPerm (σ * Equiv.swap d₀ d₁) d₀ d₁,
          restrictMatching hinv hd01} : Set (Perm {z : α // z ≠ d₀ ∧ z ≠ d₁})),
        (g : Perm _) x = y) :
    ∃ g : Subgroup.closure ({σ, τ} : Set (Perm α)), (g : Perm α) x.1 = y.1 := by
  have hd10 : τ d₁ = d₀ := by rw [← hd01, hinv]
  have hσ : σ ∈ Subgroup.closure ({σ, τ} : Set (Perm α)) := Subgroup.subset_closure (by simp)
  have hτ : τ ∈ Subgroup.closure ({σ, τ} : Set (Perm α)) := Subgroup.subset_closure (by simp)
  have hρ (z : α) : ∃ g : Subgroup.closure ({σ, τ} : Set (Perm α)),
      (g : Perm α) z = (σ * Equiv.swap d₀ d₁) z := by
    by_cases h0 : z = d₀; · subst h0; exact ⟨⟨σ * τ, mul_mem hσ hτ⟩, by simp [hd01]⟩
    · by_cases h1 : z = d₁; · subst h1; exact ⟨⟨σ * τ, mul_mem hσ hτ⟩, by simp [hd10]⟩
      · exact ⟨⟨σ, hσ⟩, by simp [Equiv.swap_apply_of_ne_of_ne h0 h1]⟩
  have htr {a b c : α} (h1 : ∃ g : Subgroup.closure ({σ, τ} : Set (Perm α)), (g : Perm α) a = b)
      (h2 : ∃ g : Subgroup.closure ({σ, τ} : Set (Perm α)), (g : Perm α) b = c) :
      ∃ g : Subgroup.closure ({σ, τ} : Set (Perm α)), (g : Perm α) a = c := by
    obtain ⟨g1, rfl⟩ := h1; obtain ⟨g2, rfl⟩ := h2; exact ⟨g2 * g1, rfl⟩
  obtain ⟨g, rfl⟩ := h
  refine Subgroup.closure_induction
    (p := fun p _ ↦ ∀ z : {z : α // z ≠ d₀ ∧ z ≠ d₁},
      ∃ g : Subgroup.closure ({σ, τ} : Set (Perm α)), (g : Perm α) z.1 = (p z).1)
    (fun p hp z ↦ by
      rcases (by simpa using hp : p = _ ∨ p = _) with rfl | rfl
      · rw [TauCeti.skipPerm_apply_val, TauCeti.skipStep_def]; split_ifs
        · exact hρ z.1
        · exact htr (hρ z.1) (hρ _)
        · exact htr (htr (hρ z.1) (hρ _)) (hρ _)
      · exact ⟨⟨τ, hτ⟩, rfl⟩)
    (fun _ ↦ ⟨1, rfl⟩) (fun _ _ _ _ ihp ihq z ↦ htr (ihq z) (ihp _))
    (fun p _ ihp z ↦ by
      obtain ⟨g', hg'⟩ := ihp (p⁻¹ z)
      exact ⟨g'⁻¹, (congrArg (⇑(g' : Perm α)⁻¹) (by simpa using hg' : (g' : Perm α) (p⁻¹ z).1 =
        z.1).symm).trans ((g' : Perm α).symm_apply_apply _)⟩) g.2 x

/-- A predicate on the surviving darts invariant under the contracted generators and satisfied at
the four neighbors `σ^{± 1}(d₀), σ^{± 1}(d₁)` holds everywhere when `⟨σ, τ⟩` acts transitively. -/
theorem mem_closure_invariant_skip {α : Type*} [DecidableEq α]
    (σ τ : Perm α) {d₀ d₁ : α} (hinv : ∀ x, τ (τ x) = x) (hd01 : τ d₀ = d₁)
    (P : {z : α // z ≠ d₀ ∧ z ≠ d₁} → Prop)
    (hPσ : ∀ x, P (TauCeti.skipPerm (σ * Equiv.swap d₀ d₁) d₀ d₁ x) ↔ P x)
    (hPτ : ∀ x, P (restrictMatching hinv hd01 x) ↔ P x)
    (hσ0 : ∀ h : σ d₀ ≠ d₀ ∧ σ d₀ ≠ d₁, P ⟨σ d₀, h⟩)
    (hσ1 : ∀ h : σ d₁ ≠ d₀ ∧ σ d₁ ≠ d₁, P ⟨σ d₁, h⟩)
    (hσi0 : ∀ h : σ⁻¹ d₀ ≠ d₀ ∧ σ⁻¹ d₀ ≠ d₁, P ⟨σ⁻¹ d₀, h⟩)
    (hσi1 : ∀ h : σ⁻¹ d₁ ≠ d₀ ∧ σ⁻¹ d₁ ≠ d₁, P ⟨σ⁻¹ d₁, h⟩)
    (hpre : MulAction.IsPretransitive (Subgroup.closure ({σ, τ} : Set (Perm α))) α) :
    ∀ x : {z : α // z ≠ d₀ ∧ z ≠ d₁}, P x := by
  have hd10 : τ d₁ = d₀ := by rw [← hd01, hinv]
  let S (z : α) : Prop := z = d₀ ∨ z = d₁ ∨ ∃ h : z ≠ d₀ ∧ z ≠ d₁, P ⟨z, h⟩
  have hS_mk : ∀ {z : α} (_ : ∀ h' : z ≠ d₀ ∧ z ≠ d₁, P ⟨z, h'⟩), S z := fun {z} h ↦ by
    by_cases h0 : z = d₀; · exact Or.inl h0
    · by_cases h1 : z = d₁; · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨⟨h0, h1⟩, h ⟨h0, h1⟩⟩)
  let H : Subgroup (Perm α) :=
    { carrier := {p | ∀ z, S (p z) ↔ S z}, one_mem' := fun _ ↦ Iff.rfl,
      mul_mem' := fun h1 h2 z ↦ (h1 _).trans (h2 z),
      inv_mem' := fun {p} hp z ↦ by
        have h := (hp (p⁻¹ z)).symm; rwa [Perm.inv_def, Equiv.apply_symm_apply] at h }
  have hle : Subgroup.closure ({σ, τ} : Set (Perm α)) ≤ H := by
    rw [Subgroup.closure_le]; intro p hp z
    rcases (by simpa using hp : p = σ ∨ p = τ) with rfl | rfl
    · by_cases h0 : z = d₀; · subst h0; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hS_mk hσ0⟩
      · by_cases h1 : z = d₁; · subst h1; exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ hS_mk hσ1⟩
        · by_cases hs0 : p z = d₀
          · have hz : z = p⁻¹ d₀ := by rw [← hs0, Perm.inv_def, Equiv.symm_apply_apply]
            exact ⟨fun _ ↦ Or.inr (Or.inr ⟨⟨h0, h1⟩, by
              convert hσi0 (hz ▸ ⟨h0, h1⟩) using 1; exact Subtype.ext hz⟩), fun _ ↦ Or.inl hs0⟩
          · by_cases hs1 : p z = d₁
            · have hz : z = p⁻¹ d₁ := by rw [← hs1, Perm.inv_def, Equiv.symm_apply_apply]
              exact ⟨fun _ ↦ Or.inr (Or.inr ⟨⟨h0, h1⟩, by
                convert hσi1 (hz ▸ ⟨h0, h1⟩) using 1; exact Subtype.ext hz⟩),
                fun _ ↦ Or.inr (Or.inl hs1)⟩
            · have hskip : TauCeti.skipPerm (p * Equiv.swap d₀ d₁) d₀ d₁ ⟨z, h0, h1⟩ =
                  ⟨p z, hs0, hs1⟩ := Subtype.ext (by
                simp [TauCeti.skipPerm_apply_val, TauCeti.skipStep_def,
                  Equiv.swap_apply_of_ne_of_ne h0 h1, hs0, hs1])
              have hiff := hPσ ⟨z, h0, h1⟩; rw [hskip] at hiff
              simp only [S, h0, h1, hs0, hs1, false_or]
              exact ⟨fun ⟨_, h⟩ ↦ ⟨⟨h0, h1⟩, hiff.mp h⟩, fun ⟨_, h⟩ ↦ ⟨⟨hs0, hs1⟩, hiff.mpr h⟩⟩
    · by_cases h0 : z = d₀; · subst h0; simp [S, hd01]
      · by_cases h1 : z = d₁; · subst h1; simp [S, hd10]
        · have htz := (involution_pres_compl hinv hd01 z).mpr ⟨h0, h1⟩
          have hiff := hPτ ⟨z, h0, h1⟩; simp only [S, h0, h1, htz.1, htz.2, false_or]
          exact ⟨fun ⟨_, h⟩ ↦ ⟨⟨h0, h1⟩, hiff.mp h⟩, fun ⟨_, h⟩ ↦ ⟨htz, hiff.mpr h⟩⟩
  intro x; obtain ⟨g, hg⟩ := hpre.exists_smul_eq d₀ x.1
  have hSx : S x.1 := by
    have := (hle g.2 d₀).mpr (Or.inl rfl); rwa [show (g : Perm α) d₀ = x.1 from hg] at this
  exact hSx.elim (fun h ↦ absurd h x.2.1) (fun h ↦ h.elim (fun h ↦ absurd h x.2.2) (fun ⟨_, h⟩ ↦ h))

/-- Numerical value of `finRotate m x` as `(x.1 + 1) % m`. -/
theorem finRotate_val {m : ℕ} (x : Fin m) : (finRotate m x).1 = (x.1 + 1) % m := by
  cases m with | zero => exact x.elim0 | succ m => simp [finRotate_apply, Fin.val_add]

private lemma skipStep_of_eq₁ {α : Type*} [DecidableEq α] {ρ : Perm α} {a b x y : α}
    (hy : y ≠ a ∧ y ≠ b) (h1 : ρ x = y) : TauCeti.skipStep ρ a b x = y := by
  rw [TauCeti.skipStep_def, h1, ite_eq_left_iff.mpr fun h ↦ absurd hy h]

private lemma skipStep_of_eq₂ {α : Type*} [DecidableEq α] {ρ : Perm α} {a b x y : α}
    (hy : y ≠ a ∧ y ≠ b) (h1 : ρ x = a ∨ ρ x = b) (h2 : ρ (ρ x) = y) :
    TauCeti.skipStep ρ a b x = y := by
  rw [TauCeti.skipStep_def, ite_eq_right_iff.mpr fun h ↦ (h1.elim h.1 h.2).elim,
    h2, ite_eq_left_iff.mpr fun h ↦ absurd hy h]

private lemma skipStep_of_eq₃ {α : Type*} [DecidableEq α] {ρ : Perm α} {a b x y : α}
    (h1 : ρ x = a ∨ ρ x = b) (h2 : ρ (ρ x) = a ∨ ρ (ρ x) = b) (h3 : ρ (ρ (ρ x)) = y) :
    TauCeti.skipStep ρ a b x = y := by
  rw [TauCeti.skipStep_def, ite_eq_right_iff.mpr fun h ↦ (h1.elim h.1 h.2).elim,
    ite_eq_right_iff.mpr fun h ↦ (h2.elim h.1 h.2).elim, h3]

/-- If `{d₀, d₁}` is closed under both generators `σ` and `τ` of a pretransitive group, then
every element equals `d₀` or `d₁`. -/
theorem closed_pair_of_pretransitive {α : Type*} {σ τ : Perm α} {d₀ d₁ : α} (hd : d₀ ≠ d₁)
    (hσ0 : σ d₀ = d₀ ∨ σ d₀ = d₁) (hσ1 : σ d₁ = d₀ ∨ σ d₁ = d₁)
    (hτ0 : τ d₀ = d₁) (hτ1 : τ d₁ = d₀)
    (hpre : MulAction.IsPretransitive (Subgroup.closure ({σ, τ} : Set (Perm α))) α) :
    ∀ x : α, x = d₀ ∨ x = d₁ := fun x ↦ by
  obtain ⟨w, hw⟩ := hpre.exists_smul_eq d₀ x
  have hH : Subgroup.closure ({σ, τ} : Set (Perm α)) ≤
      { carrier := {p | (p d₀ = d₀ ∨ p d₀ = d₁) ∧ (p d₁ = d₀ ∨ p d₁ = d₁)}
        one_mem' := ⟨Or.inl rfl, Or.inr rfl⟩
        mul_mem' := fun {p q} hp hq ↦
          ⟨hq.1.elim (fun h ↦ by simp [h, hp.1]) (fun h ↦ by simp [h, hp.2]),
           hq.2.elim (fun h ↦ by simp [h, hp.1]) (fun h ↦ by simp [h, hp.2])⟩
        inv_mem' := fun {p} hp ↦ by
          have hsub : ∀ y, (y = d₀ ∨ y = d₁) → p⁻¹ y = d₀ ∨ p⁻¹ y = d₁ := fun y hy ↦ by
            have hne : p d₀ ≠ p d₁ := fun heq ↦ hd (p.injective heq)
            have hsurj : p d₀ = y ∨ p d₁ = y := by
              rcases hp.1 with h00 | h01 <;> rcases hp.2 with h10 | h11
              · exact absurd (h00.trans h10.symm) hne
              · rcases hy with rfl | rfl <;> [exact Or.inl h00; exact Or.inr h11]
              · rcases hy with rfl | rfl <;> [exact Or.inr h10; exact Or.inl h01]
              · exact absurd (h01.trans h11.symm) hne
            exact hsurj.elim (fun h ↦ Or.inl (by rw [← h, Perm.inv_def, Equiv.symm_apply_apply]))
              (fun h ↦ Or.inr (by rw [← h, Perm.inv_def, Equiv.symm_apply_apply]))
          exact ⟨hsub d₀ (Or.inl rfl), hsub d₁ (Or.inr rfl)⟩ } := by
    rw [Subgroup.closure_le]; intro p hp
    rcases (by simpa using hp : p = σ ∨ p = τ) with rfl | rfl
    · exact ⟨hσ0, hσ1⟩
    · exact ⟨Or.inr hτ0, Or.inl hτ1⟩
  have := (hH w.2).1; rwa [show (w : Perm α) d₀ = x from hw] at this

/-- Two darts incident to the same positive-valency vertex lie in the same orbit of
`⟨vertexRot ν, τ⟩`. -/
theorem sameOrbit_of_fst_eq {m : ℕ} {ν : Fin m → ℕ} (hpos : ∀ i, 0 < ν i)
    (τ : Perm (DartType ν)) {x y : DartType ν} (hxy : x.1 = y.1) :
    ∃ g : Subgroup.closure ({vertexRot ν, τ} : Set (Perm (DartType ν))),
      (g : Perm (DartType ν)) x = y := by
  rcases x with ⟨i, j₁⟩; rcases y with ⟨i', j₂⟩; dsimp only at hxy; subst hxy
  have _ : Nonempty (Fin (ν i)) := ⟨⟨0, hpos i⟩⟩
  have horb : TauCeti.orbitCount (finRotate (ν i)) ≤ 1 := by
    rw [TauCeti.orbitCount_finRotate, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (ne_of_gt (hpos i))]
  obtain ⟨z, hz⟩ := (TauCeti.orbitCount_le_one_iff.mp horb) j₁ j₂
  refine ⟨⟨vertexRot ν ^ z, zpow_mem (Subgroup.subset_closure (by simp)) z⟩, ?_⟩
  have hpow : ∀ (k : ℕ) (a : Fin (ν i)),
      (vertexRot ν ^ k) ⟨i, a⟩ = ⟨i, (finRotate (ν i) ^ k) a⟩ := fun k a ↦ by
    induction k with | zero => rfl | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, vertexRot_apply, ← Perm.mul_apply, ← pow_succ']
  have hzpow : ∀ (k : ℤ) (a : Fin (ν i)),
      (vertexRot ν ^ k) ⟨i, a⟩ = ⟨i, (finRotate (ν i) ^ k) a⟩ := fun k a ↦ by
    cases k with | ofNat k => exact hpow k a | negSucc k =>
      simp only [zpow_negSucc]; apply (vertexRot ν ^ (k + 1)).injective
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hpow, ← Perm.mul_apply,
        mul_inv_cancel, Perm.one_apply]
  change (vertexRot ν ^ z) ⟨i, j₁⟩ = ⟨i, j₂⟩; rw [hzpow, hz]

/-- Cyclically rotate the darts at vertex `v` by `d : ℤ`, fixing all darts at other vertices. -/
def rotateVertex {m : ℕ} (ν : Fin m → ℕ) (v : Fin m) (d : ℤ) : Perm (DartType ν) :=
  Equiv.sigmaCongrRight fun i ↦ if i = v then finRotate (ν i) ^ d else 1

/-- Action of `rotateVertex ν v d` on a dart at vertex `v`. -/
@[simp] theorem rotateVertex_apply_self {m : ℕ} (ν : Fin m → ℕ) (v : Fin m) (d : ℤ)
    (a : Fin (ν v)) :
    rotateVertex ν v d ⟨v, a⟩ = ⟨v, (finRotate (ν v) ^ d) a⟩ := by
  simp [rotateVertex]

/-- Action of `rotateVertex ν v d` on a dart at a vertex `i ≠ v`. -/
@[simp] theorem rotateVertex_apply_of_ne {m : ℕ} (ν : Fin m → ℕ) {v i : Fin m} (h : i ≠ v)
    (d : ℤ) (a : Fin (ν i)) :
    rotateVertex ν v d ⟨i, a⟩ = ⟨i, a⟩ := by
  simp [rotateVertex, h]

/-- Conjugation by `rotateVertex ν v d` fixes `vertexRot ν`. -/
theorem rotateVertex_comm {m : ℕ} (ν : Fin m → ℕ) (v : Fin m) (d : ℤ) :
    (rotateVertex ν v d).permCongr (vertexRot ν) = vertexRot ν :=
  Equiv.ext fun ⟨i, a⟩ ↦ by
    simp only [Equiv.permCongr_apply, rotateVertex, Equiv.sigmaCongrRight_symm,
      Equiv.sigmaCongrRight_apply, vertexRot_apply]
    refine Sigma.ext rfl (heq_of_eq ?_)
    by_cases hi : i = v
    · subst hi; simp only [↓reduceIte]
      change (finRotate (ν i) ^ d * finRotate (ν i) * (finRotate (ν i) ^ d)⁻¹) a = finRotate (ν i) a
      rw [← zpow_add_one, add_comm, zpow_add, zpow_one, mul_assoc, mul_inv_cancel, mul_one]
    · simp only [hi, ↓reduceIte]; rfl

/-- Bijection transporting fixed-point-free involutions on `α` pairing `d₀` with `d₁` to
fixed-point-free involutions on `β` along `e : β ≃ {x // x ≠ d₀ ∧ x ≠ d₁}`. -/
def transportMatching {α β : Type*} [DecidableEq α] {d₀ d₁ : α} (hd : d₀ ≠ d₁)
    (e : β ≃ {x : α // x ≠ d₀ ∧ x ≠ d₁}) :
    {τ : Perm α // (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧ τ d₀ = d₁} ≃
      {τ' : Perm β // (∀ x, τ' (τ' x) = x) ∧ (∀ x, τ' x ≠ x)} where
  toFun := fun ⟨τ, hinv, hfpf, hd01⟩ ↦
    ⟨e.symm.permCongr (restrictMatching hinv hd01),
      fun x ↦ e.injective (by
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, e.apply_symm_apply]
        exact Subtype.ext (hinv (e x).1)),
      fun x hx ↦ hfpf (e x).1 (by
        simpa [restrictMatching, Equiv.permCongr_apply] using congrArg (fun z ↦ (e z).1) hx)⟩
  invFun := fun ⟨τ', hinv', hfpf'⟩ ↦
    have hinv_s : ∀ x, e.permCongr τ' (e.permCongr τ' x) = x := fun _ ↦ by
      simp [Equiv.permCongr_apply, hinv']
    have hfpf_s : ∀ x, e.permCongr τ' x ≠ x := fun x hx ↦
      hfpf' (e.symm x) (by simpa [Equiv.permCongr_apply] using congrArg e.symm hx)
    ⟨extendMatching hd (e.permCongr τ'), (extendMatching_inv_fpf hd hinv_s hfpf_s).1,
      (extendMatching_inv_fpf hd hinv_s hfpf_s).2, by simp [extendMatching]⟩
  left_inv := fun ⟨τ, hinv, _, hd01⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by
    dsimp only [extendMatching, Equiv.coe_fn_mk]
    by_cases h0 : x = d₀; · subst h0; simp [hd01]
    · by_cases h1 : x = d₁; · subst h1; simp [← hd01, hinv]
      · simp [h0, h1, restrictMatching, Equiv.permCongr_apply])
  right_inv := fun ⟨τ', _, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by
    dsimp only [restrictMatching, extendMatching, Equiv.permCongr_apply, Perm.subtypePerm_apply,
      Equiv.symm_symm, Equiv.coe_fn_mk]
    simp [(e x).2.1, (e x).2.2])

/-- Conjugating `transportMatching hd e τ` back along `e` recovers `restrictMatching`. -/
theorem permCongr_transportMatching {α β : Type*} [DecidableEq α] {d₀ d₁ : α} (hd : d₀ ≠ d₁)
    (e : β ≃ {x : α // x ≠ d₀ ∧ x ≠ d₁})
    (τ : {τ : Perm α // (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧ τ d₀ = d₁}) :
    e.permCongr (transportMatching hd e τ).1 = restrictMatching τ.2.1 τ.2.2.2 :=
  Equiv.ext fun _ ↦ by simp [transportMatching, Equiv.permCongr_apply]

/-- Conjugating `restrictMatching` along `e.symm` equals `(transportMatching hd e τ).1`. -/
theorem symm_permCongr_restrictMatching {α β : Type*} [DecidableEq α] {d₀ d₁ : α} (hd : d₀ ≠ d₁)
    (e : β ≃ {x : α // x ≠ d₀ ∧ x ≠ d₁})
    (τ : {τ : Perm α // (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧ τ d₀ = d₁}) :
    e.symm.permCongr (restrictMatching τ.2.1 τ.2.2.2) = (transportMatching hd e τ).1 := by
  rfl

/-- Face-orbit balance under `transportMatching` when `e` intertwines `σ'` with `skipPerm`. -/
theorem transportMatching_orbitCount {α β : Type*} [DecidableEq α] [Finite α]
    {d₀ d₁ : α} (hd : d₀ ≠ d₁) (e : β ≃ {x : α // x ≠ d₀ ∧ x ≠ d₁}) (σ : Perm α) (σ' : Perm β)
    (hrot : e.permCongr σ' = TauCeti.skipPerm (σ * Equiv.swap d₀ d₁) d₀ d₁)
    (τ : {τ : Perm α // (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧ τ d₀ = d₁}) :
    TauCeti.orbitCount (σ' * (transportMatching hd e τ).1) +
        TauCeti.droppedCycles (σ * τ.1) d₀ d₁ = TauCeti.orbitCount (σ * τ.1) := by
  rw [← Equiv.orbitCount_permCongr e, permCongr_mul_eq, hrot,
    permCongr_transportMatching hd e τ, skipPerm_mul_restrictMatching σ τ.1 τ.2.1 τ.2.2.2]
  exact TauCeti.orbitCount_skipPerm_add_dropped (σ * τ.1) hd

/-- Every element in the subgroup generated by two `sumCongr` permutations decomposes as a
`sumCongr` of elements from the two component subgroups. -/
theorem mem_closure_sumCongr {α β : Type*} {σ₁ τ₁ : Perm α} {σ₂ τ₂ : Perm β}
    {g : Perm (α ⊕ β)}
    (hg : g ∈ Subgroup.closure
      ({Equiv.Perm.sumCongr σ₁ σ₂, Equiv.Perm.sumCongr τ₁ τ₂} : Set (Perm (α ⊕ β)))) :
    ∃ (g₁ : Subgroup.closure ({σ₁, τ₁} : Set (Perm α)))
      (g₂ : Subgroup.closure ({σ₂, τ₂} : Set (Perm β))),
      g = Equiv.Perm.sumCongr g₁.1 g₂.1 :=
  Subgroup.closure_induction
    (fun p hp ↦ by
      rcases (by simpa using hp : p = _ ∨ p = _) with rfl | rfl
      · exact ⟨⟨σ₁, Subgroup.subset_closure (by simp)⟩,
          ⟨σ₂, Subgroup.subset_closure (by simp)⟩, rfl⟩
      · exact ⟨⟨τ₁, Subgroup.subset_closure (by simp)⟩,
          ⟨τ₂, Subgroup.subset_closure (by simp)⟩, rfl⟩)
    ⟨1, 1, Equiv.ext fun x ↦ by cases x <;> rfl⟩
    (fun _ _ _ _ ⟨g₁, g₂, h1⟩ ⟨k₁, k₂, h2⟩ ↦
      ⟨g₁ * k₁, g₂ * k₂, by rw [h1, h2]; exact Equiv.ext fun x ↦ by cases x <;> rfl⟩)
    (fun _ _ ⟨g₁, g₂, h1⟩ ↦
      ⟨g₁⁻¹, g₂⁻¹, by rw [h1]; exact Equiv.ext fun x ↦ by cases x <;> rfl⟩) hg

/-- Every element of `⟨σ₁, τ₁⟩` lifts to the left component of some element in
`⟨sumCongr σ₁ σ₂, sumCongr τ₁ τ₂⟩`. -/
theorem sumCongr_mem_left {α β : Type*} {σ₁ τ₁ : Perm α} {σ₂ τ₂ : Perm β}
    {p : Perm α} (hp : p ∈ Subgroup.closure ({σ₁, τ₁} : Set (Perm α))) :
    ∃ q : Perm β, Equiv.Perm.sumCongr p q ∈
      Subgroup.closure ({Equiv.Perm.sumCongr σ₁ σ₂, Equiv.Perm.sumCongr τ₁ τ₂} :
        Set (Perm (α ⊕ β))) :=
  Subgroup.closure_induction
    (fun r hr ↦ by
      rcases (by simpa using hr : r = σ₁ ∨ r = τ₁) with rfl | rfl
      · exact ⟨σ₂, Subgroup.subset_closure (by simp)⟩
      · exact ⟨τ₂, Subgroup.subset_closure (by simp)⟩)
    ⟨1, (show Equiv.Perm.sumCongr (1 : Perm α) (1 : Perm β) = 1 from
      Equiv.ext fun x ↦ by cases x <;> rfl) ▸ one_mem _⟩
    (fun a b _ _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ↦
      ⟨q₁ * q₂, (show Equiv.Perm.sumCongr (a * b) (q₁ * q₂) =
        Equiv.Perm.sumCongr a q₁ * Equiv.Perm.sumCongr b q₂ from
        Equiv.ext fun x ↦ by cases x <;> rfl) ▸ mul_mem hq₁ hq₂⟩)
    (fun a _ ⟨q, hq⟩ ↦
      ⟨q⁻¹, (show Equiv.Perm.sumCongr a⁻¹ q⁻¹ = (Equiv.Perm.sumCongr a q)⁻¹ from
        Equiv.ext fun x ↦ by cases x <;> rfl) ▸ inv_mem hq⟩) hp

/-- Every element of `⟨σ₂, τ₂⟩` lifts to the right component of some element in
`⟨sumCongr σ₁ σ₂, sumCongr τ₁ τ₂⟩`. -/
theorem sumCongr_mem_right {α β : Type*} {σ₁ τ₁ : Perm α} {σ₂ τ₂ : Perm β}
    {q : Perm β} (hq : q ∈ Subgroup.closure ({σ₂, τ₂} : Set (Perm β))) :
    ∃ p : Perm α, Equiv.Perm.sumCongr p q ∈
      Subgroup.closure ({Equiv.Perm.sumCongr σ₁ σ₂, Equiv.Perm.sumCongr τ₁ τ₂} :
        Set (Perm (α ⊕ β))) :=
  Subgroup.closure_induction
    (fun r hr ↦ by
      rcases (by simpa using hr : r = σ₂ ∨ r = τ₂) with rfl | rfl
      · exact ⟨σ₁, Subgroup.subset_closure (by simp)⟩
      · exact ⟨τ₁, Subgroup.subset_closure (by simp)⟩)
    ⟨1, (show Equiv.Perm.sumCongr (1 : Perm α) (1 : Perm β) = 1 from
      Equiv.ext fun x ↦ by cases x <;> rfl) ▸ one_mem _⟩
    (fun a b _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ ↦
      ⟨p₁ * p₂, (show Equiv.Perm.sumCongr (p₁ * p₂) (a * b) =
        Equiv.Perm.sumCongr p₁ a * Equiv.Perm.sumCongr p₂ b from
        Equiv.ext fun x ↦ by cases x <;> rfl) ▸ mul_mem hp₁ hp₂⟩)
    (fun a _ ⟨p, hp⟩ ↦
      ⟨p⁻¹, (show Equiv.Perm.sumCongr p⁻¹ a⁻¹ = (Equiv.Perm.sumCongr p a)⁻¹ from
        Equiv.ext fun x ↦ by cases x <;> rfl) ▸ inv_mem hp⟩) hq

/-- A permutation of `α ⊕ β` preserving both summands decomposes as `Equiv.Perm.sumCongr p q`. -/
theorem perm_eq_sumCongr_of_pres {α β : Type*} (ρ : Perm (α ⊕ β))
    (hl : ∀ a, ∃ a', ρ (Sum.inl a) = Sum.inl a') (hr : ∀ b, ∃ b', ρ (Sum.inr b) = Sum.inr b') :
    ∃ (p : Perm α) (q : Perm β), ρ = Equiv.Perm.sumCongr p q := by
  classical
  have hli : ∀ a, ∃ a', ρ⁻¹ (Sum.inl a) = Sum.inl a' := fun a ↦ by
    cases h : ρ⁻¹ (Sum.inl a) with
    | inl a' => exact ⟨a', rfl⟩
    | inr b =>
      obtain ⟨b', hb'⟩ := hr b
      have h1 : Sum.inl a = Sum.inr b' := by
        rw [← hb', ← h, Perm.inv_def, Equiv.apply_symm_apply]
      exact nomatch h1
  have hri : ∀ b, ∃ b', ρ⁻¹ (Sum.inr b) = Sum.inr b' := fun b ↦ by
    cases h : ρ⁻¹ (Sum.inr b) with
    | inr b' => exact ⟨b', rfl⟩
    | inl a =>
      obtain ⟨a', ha'⟩ := hl a
      have h1 : Sum.inr b = Sum.inl a' := by
        rw [← ha', ← h, Perm.inv_def, Equiv.apply_symm_apply]
      exact nomatch h1
  let p : Perm α :=
    { toFun := fun a ↦ (hl a).choose, invFun := fun a ↦ (hli a).choose
      left_inv := fun a ↦ Sum.inl.inj (by
        rw [← (hli _).choose_spec, ← (hl a).choose_spec, Perm.inv_def, Equiv.symm_apply_apply])
      right_inv := fun a ↦ Sum.inl.inj (by
        rw [← (hl _).choose_spec, ← (hli a).choose_spec, Perm.inv_def, Equiv.apply_symm_apply]) }
  let q : Perm β :=
    { toFun := fun b ↦ (hr b).choose, invFun := fun b ↦ (hri b).choose
      left_inv := fun b ↦ Sum.inr.inj (by
        rw [← (hri _).choose_spec, ← (hr b).choose_spec, Perm.inv_def, Equiv.symm_apply_apply])
      right_inv := fun b ↦ Sum.inr.inj (by
        rw [← (hr _).choose_spec, ← (hri b).choose_spec, Perm.inv_def, Equiv.apply_symm_apply]) }
  refine ⟨p, q, Equiv.ext fun x ↦ ?_⟩
  cases x with
  | inl a => exact (hl a).choose_spec
  | inr b => exact (hr b).choose_spec

/-! ### 3. Dart-Level Equivalences and Vertex-Rotation Intertwining -/

/-! #### 3a. Non-Loop Edge Contraction (`mergeDartEquiv`) -/

private def mergeDartTo {n : ℕ} (μ : Fin (n + 1) → ℕ) (hpos : ∀ i, 0 < μ i)
    (k : Fin n) (h2 : 2 < μ 0 + μ k.succ) (x : DartType (mergeProfile μ k)) :
    {y : DartType μ // y ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧ y ≠ ⟨k.succ, ⟨0, hpos k.succ⟩⟩} :=
  if h : x.1 = k then
    let a' : Fin (μ 0 + μ k.succ - 2) := Fin.cast (by rw [h, mergeProfile_self]) x.2
    if hr0 : a'.1 < μ 0 - 1 then
      ⟨⟨0, ⟨a'.1 + 1, by omega⟩⟩,
        ⟨fun h0 ↦ by have h' := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h0).2); omega,
         fun h1 ↦ Fin.succ_ne_zero k (Sigma.mk.inj_iff.mp h1).1.symm⟩⟩
    else
      ⟨⟨k.succ, ⟨a'.1 - (μ 0 - 1) + 1, by have := hpos 0; omega⟩⟩,
        ⟨fun h0 ↦ Fin.succ_ne_zero k (Sigma.mk.inj_iff.mp h0).1,
         fun h1 ↦ by have h' := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h1).2); omega⟩⟩
  else
    ⟨⟨x.1.succ, Fin.cast (mergeProfile_of_ne μ h) x.2⟩,
      ⟨fun h0 ↦ Fin.succ_ne_zero x.1 (Sigma.mk.inj_iff.mp h0).1,
       fun h1 ↦ h (Fin.succ_injective _ (Sigma.mk.inj_iff.mp h1).1)⟩⟩

private def mergeDartInv {n : ℕ} (μ : Fin (n + 1) → ℕ) (hpos : ∀ i, 0 < μ i)
    (k : Fin n) (h2 : 2 < μ 0 + μ k.succ)
    (y : {y : DartType μ // y ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧ y ≠ ⟨k.succ, ⟨0, hpos k.succ⟩⟩}) :
    DartType (mergeProfile μ k) :=
  if h0 : y.1.1 = 0 then
    have hv0 : y.1.2.1 ≠ 0 := fun hz ↦ y.2.1 (Sigma.ext h0 ((Fin.heq_ext_iff (by rw [h0])).mpr hz))
    have ha : y.1.2.1 < μ 0 := Nat.lt_of_lt_of_eq y.1.2.2 (congrArg μ h0)
    have hpk : 0 < μ k.succ := hpos k.succ
    ⟨k, ⟨y.1.2.1 - 1, by rw [mergeProfile_self]; omega⟩⟩
  else
    let idx : Fin n := y.1.1.pred h0
    have hi : idx.succ = y.1.1 := Fin.succ_pred y.1.1 h0
    if hik : idx = k then
      have hik_y : y.1.1 = k.succ := hi.symm.trans (congrArg Fin.succ hik)
      have ha' : y.1.2.1 < μ k.succ := Nat.lt_of_lt_of_eq y.1.2.2 (congrArg μ hik_y)
      have hp0 : 0 < μ 0 := hpos 0
      have hne : y.1.2.1 ≠ 0 := fun heq ↦
        y.2.2 (Sigma.ext hik_y ((Fin.heq_ext_iff (by rw [hik_y])).mpr heq))
      ⟨k, ⟨(μ 0 - 1) + (y.1.2.1 - 1), by rw [mergeProfile_self]; omega⟩⟩
    else ⟨idx, Fin.cast (by rw [mergeProfile_of_ne μ hik, hi]) y.1.2⟩

private lemma mergeDartTo_lt {n : ℕ} (μ : Fin (n + 1) → ℕ) (hpos : ∀ i, 0 < μ i)
    (k : Fin n) (h2 : 2 < μ 0 + μ k.succ) (a : Fin (mergeProfile μ k k)) (hr0 : a.1 < μ 0 - 1) :
    (mergeDartTo μ hpos k h2 ⟨k, a⟩).1 = ⟨0, ⟨a.1 + 1, by omega⟩⟩ := by
  unfold mergeDartTo; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true rfl),
    dite_eq_left_of_eq_true (eq_true (by simpa [Fin.val_cast] using hr0))]
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp)))

private lemma mergeDartTo_ge {n : ℕ} (μ : Fin (n + 1) → ℕ) (hpos : ∀ i, 0 < μ i)
    (k : Fin n) (h2 : 2 < μ 0 + μ k.succ) (a : Fin (mergeProfile μ k k))
    (hr0 : ¬ a.1 < μ 0 - 1) :
    (mergeDartTo μ hpos k h2 ⟨k, a⟩).1 =
      ⟨k.succ, ⟨a.1 - (μ 0 - 1) + 1, by
        have ha : a.1 < μ 0 + μ k.succ - 2 := by simpa [mergeProfile_self] using a.2
        have := hpos 0; omega⟩⟩ := by
  unfold mergeDartTo; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true rfl),
    dite_eq_right_of_eq_false (eq_false (by simpa [Fin.val_cast] using hr0))]
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp)))

private lemma mergeDartTo_ne {n : ℕ} (μ : Fin (n + 1) → ℕ) (hpos : ∀ i, 0 < μ i)
    (k : Fin n) (h2 : 2 < μ 0 + μ k.succ) {i : Fin n} (hik : i ≠ k) (a : Fin (mergeProfile μ k i)) :
    (mergeDartTo μ hpos k h2 ⟨i, a⟩).1 = ⟨i.succ, Fin.cast (mergeProfile_of_ne μ hik) a⟩ := by
  unfold mergeDartTo; dsimp only; rw [dite_eq_right_of_eq_false (eq_false hik)]

private lemma mergeDartInv_zero {n : ℕ} (μ : Fin (n + 1) → ℕ) (hpos : ∀ i, 0 < μ i)
    (k : Fin n) (h2 : 2 < μ 0 + μ k.succ) (a : Fin (μ 0))
    (hy : (⟨0, a⟩ : DartType μ) ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧
      (⟨0, a⟩ : DartType μ) ≠ ⟨k.succ, ⟨0, hpos k.succ⟩⟩) :
    mergeDartInv μ hpos k h2 ⟨⟨0, a⟩, hy⟩ =
      ⟨k, ⟨a.1 - 1, by rw [mergeProfile_self]; have := hpos k.succ; omega⟩⟩ := by
  unfold mergeDartInv; dsimp only; rw [dite_eq_left_of_eq_true (eq_true rfl)]

private lemma mergeDartInv_self {n : ℕ} (μ : Fin (n + 1) → ℕ) (hpos : ∀ i, 0 < μ i)
    (k : Fin n) (h2 : 2 < μ 0 + μ k.succ) (a : Fin (μ k.succ))
    (hy : (⟨k.succ, a⟩ : DartType μ) ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧
      (⟨k.succ, a⟩ : DartType μ) ≠ ⟨k.succ, ⟨0, hpos k.succ⟩⟩) :
    mergeDartInv μ hpos k h2 ⟨⟨k.succ, a⟩, hy⟩ =
      ⟨k, ⟨(μ 0 - 1) + (a.1 - 1), by
        rw [mergeProfile_self]
        have ha0 : a.1 ≠ 0 := fun h ↦ hy.2 (Sigma.ext rfl (heq_of_eq (Fin.ext h)))
        have := hpos 0; have := a.2; omega⟩⟩ := by
  unfold mergeDartInv; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false (Fin.succ_ne_zero k)),
    dite_eq_left_of_eq_true (eq_true (Fin.pred_succ k))]

private lemma mergeDartInv_ne {n : ℕ} (μ : Fin (n + 1) → ℕ) (hpos : ∀ i, 0 < μ i)
    (k : Fin n) (h2 : 2 < μ 0 + μ k.succ) {i : Fin n} (hik : i ≠ k) (a : Fin (μ i.succ))
    (hy : (⟨i.succ, a⟩ : DartType μ) ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧
      (⟨i.succ, a⟩ : DartType μ) ≠ ⟨k.succ, ⟨0, hpos k.succ⟩⟩) :
    mergeDartInv μ hpos k h2 ⟨⟨i.succ, a⟩, hy⟩ =
      ⟨i, Fin.cast (mergeProfile_of_ne μ hik).symm a⟩ := by
  unfold mergeDartInv; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false (Fin.succ_ne_zero i)),
    dite_eq_right_of_eq_false (eq_false (fun h ↦ hik ((Fin.pred_succ i).symm.trans h)))]
  refine Sigma.ext (by simp) ?_; exact (Fin.heq_ext_iff (by simp)).mpr (by simp)

/-- Dart bijection identifying `DartType (mergeProfile μ k)` with the darts surviving contraction
of the non-loop edge between `⟨0, 0⟩` and `⟨k.succ, 0⟩`. -/
def mergeDartEquiv {n : ℕ} (μ : Fin (n + 1) → ℕ) (hpos : ∀ i, 0 < μ i)
    (k : Fin n) (h2 : 2 < μ 0 + μ k.succ) :
    DartType (mergeProfile μ k) ≃
      {x : DartType μ // x ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧ x ≠ ⟨k.succ, ⟨0, hpos k.succ⟩⟩} where
  toFun := mergeDartTo μ hpos k h2
  invFun := mergeDartInv μ hpos k h2
  left_inv := fun ⟨i, a⟩ ↦ by
    by_cases hik : i = k
    · subst hik; have ha : a.1 < μ 0 + μ i.succ - 2 := by simpa [mergeProfile_self] using a.2
      by_cases hr0 : a.1 < μ 0 - 1
      · have heq : mergeDartTo μ hpos i h2 ⟨i, a⟩ =
            ⟨⟨0, ⟨a.1 + 1, by omega⟩⟩, mergeDartTo_lt μ hpos i h2 a hr0 ▸
              (mergeDartTo μ hpos i h2 ⟨i, a⟩).2⟩ := Subtype.ext (mergeDartTo_lt μ hpos i h2 a hr0)
        rw [heq, mergeDartInv_zero]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      · have heq : mergeDartTo μ hpos i h2 ⟨i, a⟩ =
            ⟨⟨i.succ, ⟨a.1 - (μ 0 - 1) + 1, by have := hpos 0; omega⟩⟩,
              mergeDartTo_ge μ hpos i h2 a hr0 ▸ (mergeDartTo μ hpos i h2 ⟨i, a⟩).2⟩ :=
          Subtype.ext (mergeDartTo_ge μ hpos i h2 a hr0)
        rw [heq, mergeDartInv_self]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
    · have heq : mergeDartTo μ hpos k h2 ⟨i, a⟩ =
          ⟨⟨i.succ, Fin.cast (mergeProfile_of_ne μ hik) a⟩,
            mergeDartTo_ne μ hpos k h2 hik a ▸ (mergeDartTo μ hpos k h2 ⟨i, a⟩).2⟩ :=
        Subtype.ext (mergeDartTo_ne μ hpos k h2 hik a)
      rw [heq, mergeDartInv_ne μ hpos k h2 hik]; exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
  right_inv := fun ⟨⟨i, a⟩, hy⟩ ↦ by
    apply Subtype.ext
    induction i using Fin.cases with
    | zero =>
      have hv0 : a.1 ≠ 0 := fun hz ↦ hy.1 (Sigma.ext rfl (heq_of_eq (Fin.ext hz)))
      rw [mergeDartInv_zero, mergeDartTo_lt μ hpos k h2 _ (by dsimp only; omega)]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
    | succ idx =>
      by_cases hik : idx = k
      · subst hik; have hne : a.1 ≠ 0 := fun hz ↦ hy.2 (Sigma.ext rfl (heq_of_eq (Fin.ext hz)))
        rw [mergeDartInv_self, mergeDartTo_ge μ hpos idx h2 _ (by dsimp only; omega)]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      · rw [mergeDartInv_ne μ hpos k h2 hik, mergeDartTo_ne μ hpos k h2 hik]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))

/-- Surviving darts at vertex `0` or vertex `k.succ` map under `(mergeDartEquiv μ hpos k h2).symm`
to the merged vertex `k`. -/
theorem mergeDartEquiv_symm_fst_of_zero_or_succ {n : ℕ} (μ : Fin (n + 1) → ℕ)
    (hpos : ∀ i, 0 < μ i) (k : Fin n) (h2 : 2 < μ 0 + μ k.succ)
    (y : {x : DartType μ // x ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧ x ≠ ⟨k.succ, ⟨0, hpos k.succ⟩⟩})
    (hy : y.1.1 = 0 ∨ y.1.1 = k.succ) :
    ((mergeDartEquiv μ hpos k h2).symm y).1 = k := by
  rcases y with ⟨⟨i, a⟩, hne⟩
  rcases hy with rfl | rfl
  · exact congrArg Sigma.fst (mergeDartInv_zero μ hpos k h2 a hne)
  · exact congrArg Sigma.fst (mergeDartInv_self μ hpos k h2 a hne)

/-- `mergeDartEquiv` intertwines `vertexRot (mergeProfile μ k)` with the contracted vertex
rotation `skipPerm (vertexRot μ * swap d₀ d₁) d₀ d₁`. -/
theorem mergeDartEquiv_rot {n : ℕ} (μ : Fin (n + 1) → ℕ) (hpos : ∀ i, 0 < μ i)
    (k : Fin n) (h2 : 2 < μ 0 + μ k.succ) :
    (mergeDartEquiv μ hpos k h2).permCongr (vertexRot (mergeProfile μ k)) =
      TauCeti.skipPerm (vertexRot μ * Equiv.swap ⟨0, ⟨0, hpos 0⟩⟩ ⟨k.succ, ⟨0, hpos k.succ⟩⟩)
        ⟨0, ⟨0, hpos 0⟩⟩ ⟨k.succ, ⟨0, hpos k.succ⟩⟩ := by
  let e := mergeDartEquiv μ hpos k h2
  let ρ : Perm (DartType μ) :=
    vertexRot μ * Equiv.swap ⟨0, ⟨0, hpos 0⟩⟩ ⟨k.succ, ⟨0, hpos k.succ⟩⟩
  have hρ0 : ρ ⟨0, ⟨0, hpos 0⟩⟩ = ⟨k.succ, finRotate (μ k.succ) ⟨0, hpos k.succ⟩⟩ := by simp [ρ]
  have hρ1 : ρ ⟨k.succ, ⟨0, hpos k.succ⟩⟩ = ⟨0, finRotate (μ 0) ⟨0, hpos 0⟩⟩ := by simp [ρ]
  refine Equiv.ext fun y ↦ ?_; obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective y; apply Subtype.ext
  change (e (vertexRot (mergeProfile μ k) (e.symm (e ⟨i, a⟩)))).1 =
    TauCeti.skipStep ρ ⟨0, ⟨0, hpos 0⟩⟩ ⟨k.succ, ⟨0, hpos k.succ⟩⟩ (e ⟨i, a⟩).1
  rw [e.symm_apply_apply]; symm
  have hρx : ρ (e ⟨i, a⟩).1 = vertexRot μ (e ⟨i, a⟩).1 := by
    simp only [ρ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (e ⟨i, a⟩).2.1 (e ⟨i, a⟩).2.2]
  have hy_ne := (e (vertexRot (mergeProfile μ k) ⟨i, a⟩)).2
  by_cases hik : i = k
  · subst hik
    have hmp : mergeProfile μ i i = μ 0 + μ i.succ - 2 := mergeProfile_self μ i
    have ha : a.1 < μ 0 + μ i.succ - 2 := hmp ▸ a.2
    have hrot_a : (finRotate (mergeProfile μ i i) a).1 = (a.1 + 1) % (μ 0 + μ i.succ - 2) :=
      (finRotate_val a).trans (congrArg ((a.1 + 1) % ·) hmp)
    have hlt := mergeDartTo_lt μ hpos i h2; have hge := mergeDartTo_ge μ hpos i h2
    by_cases hr0 : a.1 < μ 0 - 1
    · have hex : (e ⟨i, a⟩).1 = ⟨0, ⟨a.1 + 1, by omega⟩⟩ := hlt a hr0
      by_cases hlast0 : a.1 + 1 < μ 0 - 1
      · have hra : (finRotate (mergeProfile μ i i) a).1 = a.1 + 1 := by
          rw [hrot_a, Nat.mod_eq_of_lt (by have := hpos i.succ; omega)]
        refine skipStep_of_eq₁ hy_ne ?_
        rw [hρx, hex, vertexRot_apply, vertexRot_apply]
        change _ = (mergeDartTo μ hpos i h2 _).1; rw [hlt _ (by omega)]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
          dsimp only; rw [finRotate_val, hra]; dsimp only; exact Nat.mod_eq_of_lt (by omega))))
      · have hhit : ρ (e ⟨i, a⟩).1 = ⟨0, ⟨0, hpos 0⟩⟩ := by
          rw [hρx, hex, vertexRot_apply]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
            dsimp only; rw [finRotate_val]; dsimp only
            rw [show a.1 + 1 + 1 = μ 0 by omega, Nat.mod_self])))
        by_cases hk1 : 1 < μ i.succ
        · have hra : (finRotate (mergeProfile μ i i) a).1 = μ 0 - 1 := by
            rw [hrot_a, show a.1 + 1 = μ 0 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          refine skipStep_of_eq₂ hy_ne (Or.inl hhit) ?_
          rw [hhit, hρ0, vertexRot_apply]; change _ = (mergeDartTo μ hpos i h2 _).1
          rw [hge _ (by omega)]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
            dsimp only; rw [finRotate_val, hra]; dsimp only; rw [Nat.mod_eq_of_lt hk1]; omega)))
        · have hμk : μ i.succ = 1 := by have := hpos i.succ; omega
          have hhit1 : ρ (ρ (e ⟨i, a⟩).1) = ⟨i.succ, ⟨0, hpos i.succ⟩⟩ := by
            rw [hhit, hρ0]; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
              change (finRotate (μ i.succ) ⟨0, hpos i.succ⟩).1 = 0
              rw [finRotate_val]; exact (congrArg (1 % ·) hμk).trans rfl)))
          have hra : (finRotate (mergeProfile μ i i) a).1 = 0 := by
            rw [hrot_a, show a.1 + 1 = μ 0 + μ i.succ - 2 by omega, Nat.mod_self]
          refine skipStep_of_eq₃ (Or.inl hhit) (Or.inr hhit1) ?_
          rw [hhit1, hρ1, vertexRot_apply]; change _ = (mergeDartTo μ hpos i h2 _).1
          rw [hlt _ (by omega)]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
            dsimp only; rw [finRotate_val, hra]; dsimp only; exact Nat.mod_eq_of_lt (by omega))))
    · have hex : (e ⟨i, a⟩).1 =
          ⟨i.succ, ⟨a.1 - (μ 0 - 1) + 1, by have := hpos 0; omega⟩⟩ := hge a hr0
      by_cases hlast : a.1 + 1 < μ 0 + μ i.succ - 2
      · have hra : (finRotate (mergeProfile μ i i) a).1 = a.1 + 1 := by
          rw [hrot_a, Nat.mod_eq_of_lt hlast]
        refine skipStep_of_eq₁ hy_ne ?_
        rw [hρx, hex, vertexRot_apply, vertexRot_apply]
        change _ = (mergeDartTo μ hpos i h2 _).1; rw [hge _ (by omega)]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
          dsimp only; rw [finRotate_val, hra]; dsimp only
          have := hpos 0; rw [Nat.mod_eq_of_lt (by omega)]; omega)))
      · have hhit : ρ (e ⟨i, a⟩).1 = ⟨i.succ, ⟨0, hpos i.succ⟩⟩ := by
          rw [hρx, hex, vertexRot_apply]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
            dsimp only; rw [finRotate_val]; dsimp only
            have := hpos 0; rw [show a.1 - (μ 0 - 1) + 1 + 1 = μ i.succ by omega, Nat.mod_self])))
        have hra : (finRotate (mergeProfile μ i i) a).1 = 0 := by
          rw [hrot_a, show a.1 + 1 = μ 0 + μ i.succ - 2 by omega, Nat.mod_self]
        by_cases h01 : 1 < μ 0
        · refine skipStep_of_eq₂ hy_ne (Or.inr hhit) ?_
          rw [hhit, hρ1, vertexRot_apply]; change _ = (mergeDartTo μ hpos i h2 _).1
          rw [hlt _ (by omega)]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
            dsimp only; rw [finRotate_val, hra]; dsimp only; exact Nat.mod_eq_of_lt h01)))
        · have hμ0 : μ 0 = 1 := by have := hpos 0; omega
          have hhit0 : ρ (ρ (e ⟨i, a⟩).1) = ⟨0, ⟨0, hpos 0⟩⟩ := by
            rw [hhit, hρ1]; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
              change (finRotate (μ 0) ⟨0, hpos 0⟩).1 = 0
              rw [finRotate_val]; exact (congrArg (1 % ·) hμ0).trans rfl)))
          refine skipStep_of_eq₃ (Or.inr hhit) (Or.inl hhit0) ?_
          rw [hhit0, hρ0, vertexRot_apply]; change _ = (mergeDartTo μ hpos i h2 _).1
          rw [hge _ (by omega)]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
            dsimp only; rw [finRotate_val, hra, hμ0]; dsimp only
            exact Nat.mod_eq_of_lt (by omega))))
  · refine skipStep_of_eq₁ hy_ne ?_
    have hex : (e ⟨i, a⟩).1 = ⟨i.succ, Fin.cast (mergeProfile_of_ne μ hik) a⟩ :=
      mergeDartTo_ne μ hpos k h2 hik a
    rw [hρx, hex, vertexRot_apply, vertexRot_apply]; change _ = (mergeDartTo μ hpos k h2 _).1
    rw [mergeDartTo_ne μ hpos k h2 hik]
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
      simp only [finRotate_val, Fin.val_cast, mergeProfile_of_ne μ hik])))

/-! #### 3b. Adjacent-Loop Deletion (`adjDartEquiv`) -/

/-- Dart bijection identifying `DartType (Function.update μ 0 (μ 0 - 2))` with the darts surviving
removal of the adjacent loop `{⟨0, 0⟩, ⟨0, 1⟩}`. -/
def adjDartEquiv {n : ℕ} (μ : Fin (n + 1) → ℕ) (hpos : ∀ i, 0 < μ i) (hμ0 : 2 < μ 0) :
    DartType (Function.update μ 0 (μ 0 - 2)) ≃
      {x : DartType μ // x ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧ x ≠ ⟨0, ⟨1, by omega⟩⟩} where
  toFun := fun ⟨i, a⟩ ↦
    Fin.cases (motive := fun i ↦ Fin (Function.update μ 0 (μ 0 - 2) i) → _)
      (fun a ↦
        have ha : a.1 < μ 0 - 2 := by simpa using a.2
        ⟨⟨0, ⟨a.1 + 2, by omega⟩⟩,
          ⟨fun h0 ↦ by have h' := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h0).2); omega,
           fun h1 ↦ by have h' := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h1).2); omega⟩⟩)
      (fun idx a ↦
        ⟨⟨idx.succ, Fin.cast (Function.update_of_ne (Fin.succ_ne_zero idx) (μ 0 - 2) μ) a⟩,
          ⟨fun h0 ↦ Fin.succ_ne_zero idx (Sigma.mk.inj_iff.mp h0).1,
           fun h1 ↦ Fin.succ_ne_zero idx (Sigma.mk.inj_iff.mp h1).1⟩⟩) i a
  invFun := fun ⟨⟨i, a⟩, hy0, hy1⟩ ↦
    Fin.cases (motive := fun i ↦ (a : Fin (μ i)) →
        (⟨i, a⟩ : DartType μ) ≠ ⟨0, ⟨0, hpos 0⟩⟩ → (⟨i, a⟩ : DartType μ) ≠ ⟨0, ⟨1, by omega⟩⟩ →
        DartType (Function.update μ 0 (μ 0 - 2)))
      (fun a h0 h1 ↦
        have hne0 : a.1 ≠ 0 := fun hz ↦ h0 (Sigma.ext rfl (heq_of_eq (Fin.ext hz)))
        have : a.1 ≠ 1 := fun hz ↦ h1 (Sigma.ext rfl (heq_of_eq (Fin.ext hz)))
        ⟨0, ⟨a.1 - 2, by rw [Function.update_self]; omega⟩⟩)
      (fun idx a _ _ ↦
        ⟨idx.succ, Fin.cast (Function.update_of_ne (Fin.succ_ne_zero idx) (μ 0 - 2) μ).symm a⟩)
      i a hy0 hy1
  left_inv := fun ⟨i, a⟩ ↦ by
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
    | succ idx => simp only [Fin.cases_succ]; exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
  right_inv := fun ⟨⟨i, a⟩, hy0, hy1⟩ ↦ by
    induction i using Fin.cases with
    | zero =>
      have hne0 : a.1 ≠ 0 := fun hz ↦ hy0 (Sigma.ext rfl (heq_of_eq (Fin.ext hz)))
      have hne1 : a.1 ≠ 1 := fun hz ↦ hy1 (Sigma.ext rfl (heq_of_eq (Fin.ext hz)))
      apply Subtype.ext; simp only [Fin.cases_zero]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
    | succ idx =>
      apply Subtype.ext; simp only [Fin.cases_succ]; exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))

/-- Any surviving dart at vertex `0` maps under `(adjDartEquiv μ hpos hμ0).symm` to vertex `0`. -/
theorem adjDartEquiv_symm_fst_of_zero {n : ℕ} (μ : Fin (n + 1) → ℕ)
    (hpos : ∀ i, 0 < μ i) (hμ0 : 2 < μ 0)
    (y : {x : DartType μ // x ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧ x ≠ ⟨0, ⟨1, by omega⟩⟩})
    (hy : y.1.1 = 0) :
    ((adjDartEquiv μ hpos hμ0).symm y).1 = 0 := by
  rcases y with ⟨⟨i, a⟩, hy0, hy1⟩
  dsimp only at hy; subst hy; rfl

/-- `adjDartEquiv` intertwines `vertexRot (Function.update μ 0 (μ 0 - 2))` with the contracted
vertex rotation `skipPerm (vertexRot μ * swap ⟨0, 0⟩ ⟨0, 1⟩) ⟨0, 0⟩ ⟨0, 1⟩`. -/
theorem adjDartEquiv_rot {n : ℕ} (μ : Fin (n + 1) → ℕ) (hpos : ∀ i, 0 < μ i) (hμ0 : 2 < μ 0) :
    (adjDartEquiv μ hpos hμ0).permCongr (vertexRot (Function.update μ 0 (μ 0 - 2))) =
      TauCeti.skipPerm (vertexRot μ * Equiv.swap ⟨0, ⟨0, hpos 0⟩⟩ ⟨0, ⟨1, by omega⟩⟩)
        ⟨0, ⟨0, hpos 0⟩⟩ ⟨0, ⟨1, by omega⟩⟩ := by
  let e := adjDartEquiv μ hpos hμ0
  let ρ : Perm (DartType μ) := vertexRot μ * Equiv.swap ⟨0, ⟨0, hpos 0⟩⟩ ⟨0, ⟨1, by omega⟩⟩
  refine Equiv.ext fun y ↦ ?_; obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective y; apply Subtype.ext
  change (e (vertexRot (Function.update μ 0 (μ 0 - 2)) (e.symm (e ⟨i, a⟩)))).1 =
    TauCeti.skipStep ρ ⟨0, ⟨0, hpos 0⟩⟩ ⟨0, ⟨1, by omega⟩⟩ (e ⟨i, a⟩).1
  rw [e.symm_apply_apply]; symm
  induction i using Fin.cases with
  | zero =>
    have hρx : ρ (e ⟨0, a⟩).1 = vertexRot μ (e ⟨0, a⟩).1 := by
      simp only [ρ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (e ⟨0, a⟩).2.1 (e ⟨0, a⟩).2.2]
    have hy_ne := (e (vertexRot (Function.update μ 0 (μ 0 - 2)) ⟨0, a⟩)).2
    have hup : Function.update μ 0 (μ 0 - 2) 0 = μ 0 - 2 := Function.update_self 0 _ μ
    have ha : a.1 < μ 0 - 2 := by simpa [hup] using a.2
    have hrot_a : (finRotate (Function.update μ 0 (μ 0 - 2) 0) a).1 = (a.1 + 1) % (μ 0 - 2) :=
      (finRotate_val a).trans (congrArg ((a.1 + 1) % ·) hup)
    have hex : (e ⟨0, a⟩).1 = ⟨0, ⟨a.1 + 2, by omega⟩⟩ := rfl
    have hrot_e : (e (vertexRot (Function.update μ 0 (μ 0 - 2)) ⟨0, a⟩)).1 =
        ⟨0, ⟨(finRotate (Function.update μ 0 (μ 0 - 2) 0) a).1 + 2, by omega⟩⟩ := rfl
    by_cases hlast : a.1 + 1 < μ 0 - 2
    · refine skipStep_of_eq₁ hy_ne ?_; rw [hρx, hex, hrot_e, vertexRot_apply]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
        dsimp only; rw [finRotate_val, hrot_a]; dsimp only
        rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega)])))
    · have hhit : ρ (e ⟨0, a⟩).1 = ⟨0, ⟨0, hpos 0⟩⟩ := by
        rw [hρx, hex, vertexRot_apply]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
          dsimp only; rw [finRotate_val]; dsimp only
          rw [show a.1 + 2 + 1 = μ 0 by omega, Nat.mod_self])))
      refine skipStep_of_eq₂ hy_ne (Or.inl hhit) ?_
      rw [hhit, hrot_e]; simp only [ρ, Perm.mul_apply, Equiv.swap_apply_left, vertexRot_apply]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
        dsimp only; rw [finRotate_val, hrot_a]; dsimp only
        rw [show a.1 + 1 = μ 0 - 2 by omega, Nat.mod_self, Nat.mod_eq_of_lt hμ0])))
  | succ idx =>
    have hρx : ρ (e ⟨idx.succ, a⟩).1 = vertexRot μ (e ⟨idx.succ, a⟩).1 := by
      simp only [ρ, Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (e ⟨idx.succ, a⟩).2.1 (e ⟨idx.succ, a⟩).2.2]
    refine skipStep_of_eq₁ (e (vertexRot (Function.update μ 0 (μ 0 - 2)) ⟨idx.succ, a⟩)).2 ?_
    rw [hρx]; simp only [e, adjDartEquiv, Equiv.coe_fn_mk, vertexRot_apply, Fin.cases_succ]
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
      simp only [finRotate_val, Fin.val_cast, Function.update_of_ne (Fin.succ_ne_zero idx)])))

/-! #### 3c. Non-Adjacent Loop Splitting (`splitDartEquiv`) -/

private def splitDartTo {n : ℕ} (μ : Fin (n + 1) → ℕ) (hpos : ∀ i, 0 < μ i)
    {a b : ℕ} (hab : a + b + 2 = μ 0) (x : DartType (splitProfile μ a b)) :
    {y : DartType μ // y ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧ y ≠ ⟨0, ⟨a + 1, by omega⟩⟩} :=
  Fin.cases (motive := fun i ↦ Fin (splitProfile μ a b i) → _)
    (fun r ↦
      have hr : r.1 < a := by simpa [splitProfile_zero] using r.2
      ⟨⟨0, ⟨r.1 + 1, by omega⟩⟩,
       ⟨fun h0 ↦ by have h' := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h0).2); omega,
        fun h1 ↦ by have h' := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h1).2); omega⟩⟩)
    (fun i' ↦ Fin.cases (motive := fun i' ↦ Fin (splitProfile μ a b i'.succ) → _)
      (fun r ↦
        have hr : r.1 < b := by simpa [splitProfile_one] using r.2
        ⟨⟨0, ⟨a + 2 + r.1, by omega⟩⟩,
         ⟨fun h0 ↦ by have h' := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h0).2); omega,
          fun h1 ↦ by have h' := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h1).2); omega⟩⟩)
      (fun j r ↦ ⟨⟨j.succ, r⟩,
        ⟨fun h0 ↦ Fin.succ_ne_zero j (Sigma.mk.inj_iff.mp h0).1,
         fun h1 ↦ Fin.succ_ne_zero j (Sigma.mk.inj_iff.mp h1).1⟩⟩) i') x.1 x.2

/-- Dart bijection identifying `DartType (splitProfile μ a b)` with the darts surviving removal of
the non-adjacent loop `{⟨0, 0⟩, ⟨0, a + 1⟩}`. -/
def splitDartEquiv {n : ℕ} (μ : Fin (n + 1) → ℕ) (hpos : ∀ i, 0 < μ i)
    {a b : ℕ} (hab : a + b + 2 = μ 0) :
    DartType (splitProfile μ a b) ≃
      {x : DartType μ // x ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧ x ≠ ⟨0, ⟨a + 1, by omega⟩⟩} where
  toFun := splitDartTo μ hpos hab
  invFun := fun ⟨⟨i, r⟩, hy0, hy1⟩ ↦
    Fin.cases (motive := fun i ↦ (r : Fin (μ i)) →
        (⟨i, r⟩ : DartType μ) ≠ ⟨0, ⟨0, hpos 0⟩⟩ → (⟨i, r⟩ : DartType μ) ≠ ⟨0, ⟨a + 1, by omega⟩⟩ →
        DartType (splitProfile μ a b))
      (fun r h0 h1 ↦
        if hr : r.1 < a + 1 then
          ⟨0, ⟨r.1 - 1, by
            have : r.1 ≠ 0 := fun hz ↦ h0 (Sigma.ext rfl (heq_of_eq (Fin.ext hz)))
            rw [splitProfile_zero]; omega⟩⟩
        else ⟨Fin.succ 0, ⟨r.1 - (a + 2), by
          have : r.1 ≠ a + 1 := fun hz ↦ h1 (Sigma.ext rfl (heq_of_eq (Fin.ext hz)))
          have := r.2
          simpa [splitProfile_one] using (show r.1 - (a + 2) < b by omega)⟩⟩)
      (fun j r _ _ ↦ ⟨j.succ.succ, r⟩) i r hy0 hy1
  left_inv := fun ⟨i, r⟩ ↦ by
    induction i using Fin.cases with
    | zero =>
      have h' : r.1 < a := by simpa [splitProfile_zero] using r.2
      have hr : r.1 + 1 < a + 1 := by omega
      simp only [splitDartTo, Fin.cases_zero, hr, ↓reduceDIte]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
    | succ i' =>
      induction i' using Fin.cases with
      | zero =>
        have hr : ¬ (a + 2 + r.1 < a + 1) := by omega
        simp only [splitDartTo, Fin.cases_succ, Fin.cases_zero, hr, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      | succ j => simp only [splitDartTo, Fin.cases_succ]
  right_inv := fun ⟨⟨i, r⟩, hy0, hy1⟩ ↦ by
    induction i using Fin.cases with
    | zero =>
      have hne0 : r.1 ≠ 0 := fun hz ↦ hy0 (Sigma.ext rfl (heq_of_eq (Fin.ext hz)))
      have hne1 : r.1 ≠ a + 1 := fun hz ↦ hy1 (Sigma.ext rfl (heq_of_eq (Fin.ext hz)))
      apply Subtype.ext; simp only [Fin.cases_zero]
      by_cases hr : r.1 < a + 1
      · simp only [hr, ↓reduceDIte]; simp only [splitDartTo, Fin.cases_zero]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      · simp only [hr, ↓reduceDIte]; simp only [splitDartTo, Fin.cases_succ, Fin.cases_zero]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
    | succ j => apply Subtype.ext; simp only [splitDartTo, Fin.cases_succ]

/-- Underlying dart value of `splitDartEquiv` on vertex `0`. -/
theorem splitDartEquiv_apply_zero {n : ℕ} (μ : Fin (n + 1) → ℕ) (hpos : ∀ i, 0 < μ i)
    {a b : ℕ} (hab : a + b + 2 = μ 0) (r : Fin a) :
    (splitDartEquiv μ hpos hab ⟨0, r⟩).1 = ⟨0, ⟨r.1 + 1, by omega⟩⟩ := by
  rfl

/-- Underlying dart value of `splitDartEquiv` on vertex `1`. -/
theorem splitDartEquiv_apply_one {n : ℕ} (μ : Fin (n + 1) → ℕ) (hpos : ∀ i, 0 < μ i)
    {a b : ℕ} (hab : a + b + 2 = μ 0) (r : Fin b) :
    (splitDartEquiv μ hpos hab ⟨1, r⟩).1 = ⟨0, ⟨a + 2 + r.1, by omega⟩⟩ := by
  rfl

/-- Every surviving dart at vertex `0` maps under `(splitDartEquiv μ hpos hab).symm` to vertex `0`
or vertex `1`. -/
theorem splitDartEquiv_symm_fst_of_zero {n : ℕ} (μ : Fin (n + 1) → ℕ) (hpos : ∀ i, 0 < μ i)
    {a b : ℕ} (hab : a + b + 2 = μ 0) (r : Fin (μ 0))
    (hr : (⟨0, r⟩ : DartType μ) ≠ ⟨0, ⟨0, hpos 0⟩⟩ ∧
      (⟨0, r⟩ : DartType μ) ≠ ⟨0, ⟨a + 1, by omega⟩⟩) :
    ((splitDartEquiv μ hpos hab).symm ⟨⟨0, r⟩, hr⟩).1 = 0 ∨
      ((splitDartEquiv μ hpos hab).symm ⟨⟨0, r⟩, hr⟩).1 = 1 := by
  simp only [splitDartEquiv, Equiv.symm_mk, Equiv.coe_fn_mk, Fin.cases_zero]
  split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- `splitDartEquiv` intertwines `vertexRot (splitProfile μ a b)` with the split vertex rotation
`skipPerm (vertexRot μ * swap ⟨0, 0⟩ ⟨0, a + 1⟩) ⟨0, 0⟩ ⟨0, a + 1⟩`. -/
theorem splitDartEquiv_rot {n : ℕ} (μ : Fin (n + 1) → ℕ) (hpos : ∀ i, 0 < μ i)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b + 2 = μ 0) :
    (splitDartEquiv μ hpos hab).permCongr (vertexRot (splitProfile μ a b)) =
      TauCeti.skipPerm (vertexRot μ * Equiv.swap ⟨0, ⟨0, hpos 0⟩⟩ ⟨0, ⟨a + 1, by omega⟩⟩)
        ⟨0, ⟨0, hpos 0⟩⟩ ⟨0, ⟨a + 1, by omega⟩⟩ := by
  let e := splitDartEquiv μ hpos hab
  let ρ : Perm (DartType μ) := vertexRot μ * Equiv.swap ⟨0, ⟨0, hpos 0⟩⟩ ⟨0, ⟨a + 1, by omega⟩⟩
  refine Equiv.ext fun y ↦ ?_; obtain ⟨⟨i, r⟩, rfl⟩ := e.surjective y; apply Subtype.ext
  change (e (vertexRot (splitProfile μ a b) (e.symm (e ⟨i, r⟩)))).1 =
    TauCeti.skipStep ρ ⟨0, ⟨0, hpos 0⟩⟩ ⟨0, ⟨a + 1, by omega⟩⟩ (e ⟨i, r⟩).1
  rw [e.symm_apply_apply]; symm
  have hρx : ρ (e ⟨i, r⟩).1 = vertexRot μ (e ⟨i, r⟩).1 := by
    simp only [ρ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (e ⟨i, r⟩).2.1 (e ⟨i, r⟩).2.2]
  have hy_ne := (e (vertexRot (splitProfile μ a b) ⟨i, r⟩)).2
  induction i using Fin.cases with
  | zero =>
    have hr : r.1 < a := by simpa [splitProfile_zero] using r.2
    have hrot_a : (finRotate (splitProfile μ a b 0) r).1 = (r.1 + 1) % a :=
      (finRotate_val r).trans (congrArg ((r.1 + 1) % ·) (splitProfile_zero μ a b))
    have hlt_a : (finRotate (splitProfile μ a b 0) r).1 < a := hrot_a ▸ Nat.mod_lt _ ha
    have hex : (e ⟨0, r⟩).1 = ⟨0, ⟨r.1 + 1, by omega⟩⟩ := rfl
    have hrot_e : (e (vertexRot (splitProfile μ a b) ⟨0, r⟩)).1 =
        ⟨0, ⟨(finRotate (splitProfile μ a b 0) r).1 + 1, by omega⟩⟩ := rfl
    by_cases hlast : r.1 + 1 < a
    · refine skipStep_of_eq₁ hy_ne ?_; rw [hρx, hex, hrot_e, vertexRot_apply]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
        dsimp only; rw [finRotate_val, hrot_a]; dsimp only
        rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega)])))
    · have hhit : ρ (e ⟨0, r⟩).1 = ⟨0, ⟨a + 1, by omega⟩⟩ := by
        rw [hρx, hex, vertexRot_apply]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
          dsimp only; rw [finRotate_val]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)))
      refine skipStep_of_eq₂ hy_ne (Or.inr hhit) ?_
      rw [hhit, hrot_e]; simp only [ρ, Perm.mul_apply, Equiv.swap_apply_right, vertexRot_apply]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
        dsimp only; rw [finRotate_val, hrot_a]; dsimp only
        rw [show r.1 + 1 = a by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)])))
  | succ i' =>
    induction i' using Fin.cases with
    | zero =>
      have hr : r.1 < b := by simpa [splitProfile_one] using r.2
      have hrot_b : (finRotate (splitProfile μ a b (Fin.succ 0)) r).1 = (r.1 + 1) % b :=
        (finRotate_val r).trans (congrArg ((r.1 + 1) % ·) (splitProfile_one μ a b))
      have hlt_b : (finRotate (splitProfile μ a b (Fin.succ 0)) r).1 < b := hrot_b ▸ Nat.mod_lt _ hb
      have hex : (e ⟨Fin.succ 0, r⟩).1 = ⟨0, ⟨a + 2 + r.1, by omega⟩⟩ := rfl
      have hrot_e : (e (vertexRot (splitProfile μ a b) ⟨Fin.succ 0, r⟩)).1 =
          ⟨0, ⟨a + 2 + (finRotate (splitProfile μ a b (Fin.succ 0)) r).1, by omega⟩⟩ := rfl
      by_cases hlast : r.1 + 1 < b
      · refine skipStep_of_eq₁ hy_ne ?_; rw [hρx, hex, hrot_e, vertexRot_apply]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
          dsimp only; rw [finRotate_val, hrot_b]; dsimp only
          rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega)]; omega)))
      · have hhit : ρ (e ⟨Fin.succ 0, r⟩).1 = ⟨0, ⟨0, hpos 0⟩⟩ := by
          rw [hρx, hex, vertexRot_apply]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
            dsimp only; rw [finRotate_val]; dsimp only
            rw [show a + 2 + r.1 + 1 = μ 0 by omega, Nat.mod_self])))
        refine skipStep_of_eq₂ hy_ne (Or.inl hhit) ?_
        rw [hhit, hrot_e]; simp only [ρ, Perm.mul_apply, Equiv.swap_apply_left, vertexRot_apply]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
          dsimp only; rw [finRotate_val, hrot_b]; dsimp only
          rw [show r.1 + 1 = b by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)])))
    | succ j =>
      refine skipStep_of_eq₁ hy_ne ?_
      rw [hρx]; rfl

/-! #### 3d. Connected-Component Dart Decomposition (`subDartEquiv`) -/

private lemma sigma_fin_cast_eq {m : ℕ} {ν : Fin m → ℕ} {i j : Fin m} (hij : i = j)
    (r : Fin (ν i)) (hν : ν i = ν j) : (⟨j, Fin.cast hν r⟩ : DartType ν) = ⟨i, r⟩ := by
  subst hij; rfl

/-- Disjoint-union dart bijection decomposing `DartType (splitProfile μ a b)` into complementary
sub-profile components indexed by `I : Finset (Fin n)` and `Iᶜ`. -/
def subDartEquiv {n : ℕ} (μ : Fin (n + 1) → ℕ) (a b : ℕ) (I : Finset (Fin n)) :
    DartType (subProfile μ a I) ⊕ DartType (subProfile μ b Iᶜ) ≃
      DartType (splitProfile μ a b) where
  toFun := Sum.elim
    (fun ⟨i, r⟩ ↦ Fin.cases (motive := fun i ↦ Fin (subProfile μ a I i) → _)
      (fun r ↦ ⟨0, r⟩) (fun j r ↦ ⟨(I.orderEmbOfFin rfl j).succ.succ, r⟩) i r)
    (fun ⟨i, r⟩ ↦ Fin.cases (motive := fun i ↦ Fin (subProfile μ b Iᶜ i) → _)
      (fun r ↦ ⟨Fin.succ 0, r⟩) (fun j r ↦ ⟨(Iᶜ.orderEmbOfFin rfl j).succ.succ, r⟩) i r)
  invFun := fun ⟨i, r⟩ ↦
    Fin.cases (motive := fun i ↦ Fin (splitProfile μ a b i) → _)
      (fun r ↦ Sum.inl ⟨0, r⟩)
      (fun i' ↦ Fin.cases (motive := fun i' ↦ Fin (splitProfile μ a b i'.succ) → _)
        (fun r ↦ Sum.inr ⟨0, r⟩)
        (fun j r ↦
          if hj : j ∈ I then
            Sum.inl ⟨((I.orderIsoOfFin rfl).symm ⟨j, hj⟩).succ,
              Fin.cast (by simp [subProfile_succ, ← Finset.coe_orderIsoOfFin_apply]) r⟩
          else
            Sum.inr ⟨((Iᶜ.orderIsoOfFin rfl).symm ⟨j, Finset.mem_compl.mpr hj⟩).succ,
              Fin.cast (by simp [subProfile_succ, ← Finset.coe_orderIsoOfFin_apply]) r⟩) i') i r
  left_inv := fun x ↦ by
    rcases x with ⟨i, r⟩ | ⟨i, r⟩
    · induction i using Fin.cases with
      | zero => simp only [Sum.elim_inl, Fin.cases_zero]
      | succ j =>
        have hm : I.orderEmbOfFin rfl j ∈ I := Finset.orderEmbOfFin_mem I rfl j
        simp only [Sum.elim_inl, Fin.cases_succ, hm, ↓reduceDIte]
        have hj : (I.orderIsoOfFin rfl).symm ⟨I.orderEmbOfFin rfl j, hm⟩ = j := by
          apply (I.orderIsoOfFin rfl).injective
          apply Subtype.ext; simp [Finset.coe_orderIsoOfFin_apply]
        exact congrArg Sum.inl (sigma_fin_cast_eq (congrArg Fin.succ hj).symm r _)
    · induction i using Fin.cases with
      | zero => simp only [Sum.elim_inr, Fin.cases_succ, Fin.cases_zero]
      | succ j =>
        have hm : Iᶜ.orderEmbOfFin rfl j ∉ I :=
          Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ rfl j)
        simp only [Sum.elim_inr, Fin.cases_succ, hm, ↓reduceDIte]
        have hj : (Iᶜ.orderIsoOfFin rfl).symm
            ⟨Iᶜ.orderEmbOfFin rfl j, Finset.mem_compl.mpr hm⟩ = j := by
          apply (Iᶜ.orderIsoOfFin rfl).injective
          apply Subtype.ext; simp [Finset.coe_orderIsoOfFin_apply]
        exact congrArg Sum.inr (sigma_fin_cast_eq (congrArg Fin.succ hj).symm r _)
  right_inv := fun ⟨i, r⟩ ↦ by
    induction i using Fin.cases with
    | zero => simp only [Fin.cases_zero, Sum.elim_inl]
    | succ i' =>
      induction i' using Fin.cases with
      | zero => simp only [Fin.cases_succ, Fin.cases_zero, Sum.elim_inr]
      | succ j =>
        simp only [Fin.cases_succ]
        split_ifs with hj
        · simp only [Sum.elim_inl, Fin.cases_succ]
          have hje : I.orderEmbOfFin rfl ((I.orderIsoOfFin rfl).symm ⟨j, hj⟩) = j := by
            rw [← Finset.coe_orderIsoOfFin_apply]; simp
          exact sigma_fin_cast_eq (congrArg (Fin.succ ∘ Fin.succ) hje).symm r _
        · simp only [Sum.elim_inr, Fin.cases_succ]
          have hje : Iᶜ.orderEmbOfFin rfl
              ((Iᶜ.orderIsoOfFin rfl).symm ⟨j, Finset.mem_compl.mpr hj⟩) = j := by
            rw [← Finset.coe_orderIsoOfFin_apply]; simp
          exact sigma_fin_cast_eq (congrArg (Fin.succ ∘ Fin.succ) hje).symm r _

/-- Value of `subDartEquiv` on the left base vertex `0`. -/
@[simp] theorem subDartEquiv_inl_zero {n : ℕ} (μ : Fin (n + 1) → ℕ) (a b : ℕ) (I : Finset (Fin n))
    (r : Fin (subProfile μ a I 0)) :
    subDartEquiv μ a b I (Sum.inl ⟨0, r⟩) = ⟨0, r⟩ := by
  rfl

/-- Value of `subDartEquiv` on the right base vertex `0`. -/
@[simp] theorem subDartEquiv_inr_zero {n : ℕ} (μ : Fin (n + 1) → ℕ) (a b : ℕ) (I : Finset (Fin n))
    (r : Fin (subProfile μ b Iᶜ 0)) :
    subDartEquiv μ a b I (Sum.inr ⟨0, r⟩) = ⟨1, r⟩ := by
  rfl

/-- Value of `subDartEquiv` on a retained left vertex `j.succ`. -/
@[simp] theorem subDartEquiv_inl_succ {n : ℕ} (μ : Fin (n + 1) → ℕ) (a b : ℕ) (I : Finset (Fin n))
    (j : Fin I.card) (r : Fin (subProfile μ a I j.succ)) :
    subDartEquiv μ a b I (Sum.inl ⟨j.succ, r⟩) = ⟨(I.orderEmbOfFin rfl j).succ.succ, r⟩ := by
  rfl

/-- Value of `subDartEquiv` on a retained right vertex `j.succ`. -/
@[simp] theorem subDartEquiv_inr_succ {n : ℕ} (μ : Fin (n + 1) → ℕ) (a b : ℕ) (I : Finset (Fin n))
    (j : Fin Iᶜ.card) (r : Fin (subProfile μ b Iᶜ j.succ)) :
    subDartEquiv μ a b I (Sum.inr ⟨j.succ, r⟩) = ⟨(Iᶜ.orderEmbOfFin rfl j).succ.succ, r⟩ := by
  rfl

/-- `subDartEquiv` intertwines the disjoint-union vertex rotation with
`vertexRot (splitProfile μ a b)`. -/
theorem subDartEquiv_rot {n : ℕ} (μ : Fin (n + 1) → ℕ) (a b : ℕ) (I : Finset (Fin n)) :
    (subDartEquiv μ a b I).permCongr
        (Equiv.Perm.sumCongr (vertexRot (subProfile μ a I)) (vertexRot (subProfile μ b Iᶜ))) =
      vertexRot (splitProfile μ a b) := by
  let e := subDartEquiv μ a b I
  refine Equiv.ext fun y ↦ ?_; obtain ⟨x, rfl⟩ := e.surjective y
  change e (Equiv.Perm.sumCongr _ _ (e.symm (e x))) = vertexRot (splitProfile μ a b) (e x)
  rw [e.symm_apply_apply]
  rcases x with ⟨i, r⟩ | ⟨i, r⟩ <;> induction i using Fin.cases <;> rfl

end PaperLib.CellGraph
