module

public import PaperLib.Analysis.OperatorAlgebraClassification.ElliottClassification
public import PaperLib.LinearAlgebra.Determinant.Pfaffian

import PaperLib.Analysis.OperatorAlgebraClassification.TorusBundleK0
import PaperLib.Analysis.OperatorSpace.Choi
import PaperLib.Analysis.OperatorAlgebraClassification.TorusTrace
import Mathlib.RingTheory.Noetherian.Orzech

/-!
# Noncommutative Tori, Sub-Pfaffians, ELPW Bundle Rigidity, and Elliott's Theorem

Formalizes principal sub-Pfaffians and the sub-Pfaffian additive subgroup of an alternating matrix
by reusing `Matrix.IsAlternating.pfaffian`, together with universal $n$-dimensional noncommutative
tori $A_\theta$, canonical torus traces, and continuous $[0, 1]$-bundles of noncommutative tori on
canonical Layer 1–3 carriers. Proves base cases under standard Lean axioms ($n = 0$ on
$\mathbb{C}$ and
$\mathrm{M}_1(\mathbb{C})$), sharpness witnesses ($\mathrm{M}_2(\mathbb{C})$ for Elliott's trace
range; $C([0, 1], \mathbb{C}) \times \mathbb{C}$ for bundle separation), the ELPW bundle
$K_0$-isomorphism theorem, and Elliott's $K_0$-rank and sub-Pfaffian trace-range theorem together
with their standard structural corollaries.

## Main declarations

- **Sub-Pfaffians & even subsets**: `Finset.card_evenFinset`, `Finset.evenFinsetEquivFin`,
  `Matrix.IsAlternating.principalSubPfaffian`, `Matrix.IsAlternating.subPfaffianRange`,
  `Matrix.IsAlternating.principalSubPfaffian_empty`,
  `Matrix.IsAlternating.principalSubPfaffian_pair`,
  `Matrix.IsAlternating.principalSubPfaffian_univ_fin_four`,
  `Matrix.IsAlternating.subPfaffianRange_fin_zero`, `subPfaffianRange_fin_two`,
  `subPfaffianRange_fin_three`, `subPfaffianRange_fin_four`.
- **Noncommutative tori, bundles, base cases & sharpness**: `CStarAlgebra.IsTwistedUnitaryFamily`,
  `CStarAlgebra.IsNoncommutativeTorus`, `nonempty_starAlgEquiv_of_isNoncommutativeTorus`,
  `IsCanonicalTorusTrace`, `torusBundlePhase`, `evalContinuousMap`, `IsNoncommutativeTorusBundle`,
  `isNoncommutativeTorus_complex_zero`, `elliott_base_case_complex`,
  `elliott_base_case_cstarMatrix_one`, `elliott_sharpness_cstarMatrix_two`,
  `elpw_base_case_complex`, `elpw_base_case_cstarMatrix_one`, `elpw_sharpness_prod_complex`.
- **ELPW & Elliott main theorems**: `CStarAlgebra.elpw_noncommutativeTorus_bundle_k0_bijective`,
  `CStarAlgebra.elliott_noncommutativeTorus_k0_and_trace_range`.
- **Structural corollaries**: `elpwFiberEvalEquiv`, `elpwParallelTransport`,
  `elpwParallelTransport_k0Unit`, `elpwParallelTransport_refl`, `elpwParallelTransport_symm`,
  `elpwParallelTransport_trans`, `elpw_basis_transfer_tfae`, `elpw_span_transfer_tfae`,
  `elliott_k0_equiv_fin_two_pow`, `elliott_k0TraceHom_injective_of_linearIndependent_subPfaffian`,
  `elliott_isBasis_of_subPfaffian_traces`, `elliott_trace_range_low_dim`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Matrix Topology

/-! ### standard Lean axioms Principal Sub-Pfaffians, Noncommutative Tori, Bundles & Witnesses
-/

namespace Finset

private def evenFinsetSuccEquiv (m : ℕ) :
    {s : Finset (Fin (m + 1)) // Even s.card} ≃ Finset (Fin m) where
  toFun s := Finset.univ.filter fun i : Fin m ↦ i.succ ∈ s.1
  invFun t :=
    if h : Even t.card then ⟨t.map ⟨Fin.succ, Fin.succ_injective m⟩, by simpa using h⟩
    else ⟨insert 0 (t.map ⟨Fin.succ, Fin.succ_injective m⟩), by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]; exact Nat.even_add_one.mpr h⟩
  left_inv := fun ⟨s, hs⟩ ↦ by
    have hmap : (Finset.univ.filter fun i : Fin m ↦ i.succ ∈ s).map
        ⟨Fin.succ, Fin.succ_injective m⟩ = s.erase 0 := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_erase]
      exact ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ ⟨Fin.succ_ne_zero i, hi⟩, fun ⟨hx0, hxs⟩ ↦
        ⟨x.pred hx0, by simpa [Fin.succ_pred x hx0] using hxs, Fin.succ_pred x hx0⟩⟩
    have ht_card : (Finset.univ.filter fun i : Fin m ↦ i.succ ∈ s).card = (s.erase 0).card := by
      rw [← hmap, Finset.card_map]
    dsimp only; split_ifs with hev
    · by_cases h0 : (0 : Fin (m + 1)) ∈ s
      · exact absurd (ht_card ▸ hev)
          (Nat.even_add_one.mp ((Finset.card_erase_add_one h0).symm ▸ hs))
      · exact Subtype.ext (by dsimp only; rw [hmap, Finset.erase_eq_of_notMem h0])
    · by_cases h0 : (0 : Fin (m + 1)) ∈ s
      · exact Subtype.ext (by dsimp only; rw [hmap, Finset.insert_erase h0])
      · exact absurd (by rw [ht_card, Finset.erase_eq_of_notMem h0]; exact hs) hev
  right_inv t := by
    dsimp only; by_cases h : Even t.card
    · simp only [h, ↓reduceDIte]; ext i; simp
    · simp only [h, ↓reduceDIte]; ext i; simp [Fin.succ_ne_zero]

/-- Cardinality of `{s : Finset (Fin n) // Even s.card}`: `1` if `n = 0`, else `2 ^ (n - 1)`. -/
theorem card_evenFinset (n : ℕ) :
    Fintype.card {s : Finset (Fin n) // Even s.card} = if n = 0 then 1 else 2 ^ (n - 1) := by
  cases n with
  | zero =>
    simp only [↓reduceIte]
    have _ : Unique {s : Finset (Fin 0) // Even s.card} :=
      { default := ⟨∅, ⟨0, rfl⟩⟩, uniq := fun ⟨s, _⟩ ↦ Subtype.ext (Subsingleton.elim s ∅) }
    exact Fintype.card_unique
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Fintype.card_congr (evenFinsetSuccEquiv m), Fintype.card_finset, Fintype.card_fin]

/-- Canonical bijection `{s : Finset (Fin n) // Even s.card} ≃ Fin (2 ^ (n - 1))` for `n ≥ 1`. -/
noncomputable def evenFinsetEquivFin {n : ℕ} (hn : 1 ≤ n) :
    {s : Finset (Fin n) // Even s.card} ≃ Fin (2 ^ (n - 1)) :=
  Fintype.equivFinOfCardEq (by rw [card_evenFinset, ite_eq_right (by omega)])

end Finset

namespace Matrix
section PrincipalSubPfaffian
variable {R : Type*} [CommRing R]

/-- The **principal sub-Pfaffian** $\mathrm{Pf}(\theta_s) \in R$ of an alternating matrix
$\theta \in \mathrm{M}_n(R)$ along an even-cardinality subset $s \subseteq \mathrm{Fin}\,n$,
defined via `Matrix.IsAlternating.pfaffian`. -/
def IsAlternating.principalSubPfaffian {n : ℕ} {θ : Matrix (Fin n) (Fin n) R}
    (hθ : θ.IsAlternating) (s : Finset (Fin n)) (hs : Even s.card) : R :=
  (hθ.submatrix (fun i : Fin (2 * (s.card / 2)) ↦
    s.orderEmbOfFin (by obtain ⟨m, hm⟩ := hs; omega) i)).pfaffian

/-- Definitional unfolding of `Matrix.IsAlternating.principalSubPfaffian`. -/
theorem IsAlternating.principalSubPfaffian_def {n : ℕ} {θ : Matrix (Fin n) (Fin n) R}
    (hθ : θ.IsAlternating) (s : Finset (Fin n)) (hs : Even s.card) :
    hθ.principalSubPfaffian s hs =
      (hθ.submatrix (fun i : Fin (2 * (s.card / 2)) ↦
        s.orderEmbOfFin (by obtain ⟨m, hm⟩ := hs; omega) i)).pfaffian := rfl

/-- The principal sub-Pfaffian of the empty subset is `1`. -/
@[simp]
theorem IsAlternating.principalSubPfaffian_empty {n : ℕ} {θ : Matrix (Fin n) (Fin n) R}
    (hθ : θ.IsAlternating) (hs : Even (∅ : Finset (Fin n)).card := ⟨0, rfl⟩) :
    hθ.principalSubPfaffian ∅ hs = 1 := by
  rw [principalSubPfaffian_def]
  exact (IsAlternating.pfaffian_eq_of_eq _ (Matrix.isAlternating_zero (I := Fin (2 * 0)) (R := R))
    (by simp) fun i _ ↦ (Fin.cast (by simp) i).elim0).trans (IsAlternating.pfaffian_zero _)

private lemma orderEmbOfFin_cast {n k₁ k₂ : ℕ} {s : Finset (Fin n)} (h₁ : s.card = k₁)
    (h₂ : s.card = k₂) (hk : k₁ = k₂) (i : Fin k₁) :
    s.orderEmbOfFin h₁ i = s.orderEmbOfFin h₂ (Fin.cast hk i) := by subst hk; rfl

private lemma orderEmbOfFin_pair_eq {n : ℕ} {i j : Fin n} (hij : i < j)
    (hcard : ({i, j} : Finset (Fin n)).card = 2) :
    ({i, j} : Finset (Fin n)).orderEmbOfFin hcard 0 = i ∧
      ({i, j} : Finset (Fin n)).orderEmbOfFin hcard 1 = j := by
  let e := ({i, j} : Finset (Fin n)).orderEmbOfFin hcard
  have h0_mem : e 0 ∈ ({i, j} : Finset (Fin n)) := Finset.orderEmbOfFin_mem _ hcard 0
  have h1_mem : e 1 ∈ ({i, j} : Finset (Fin n)) := Finset.orderEmbOfFin_mem _ hcard 1
  have hlt : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 2) < 1)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0_mem h1_mem
  rcases h0_mem with h0 | h0 <;> rcases h1_mem with h1 | h1
  · exact absurd (h0.trans h1.symm) hlt.ne
  · exact ⟨h0, h1⟩
  · exact absurd (h0 ▸ h1 ▸ hlt) hij.not_gt
  · exact absurd (h0.trans h1.symm) hlt.ne

/-- For any `i < j` in `Fin n`, the principal sub-Pfaffian along `{i, j}` equals `θ i j`. -/
theorem IsAlternating.principalSubPfaffian_pair {n : ℕ} {θ : Matrix (Fin n) (Fin n) R}
    (hθ : θ.IsAlternating) {i j : Fin n} (hij : i < j)
    (hs : Even ({i, j} : Finset (Fin n)).card) :
    hθ.principalSubPfaffian {i, j} hs = θ i j := by
  have hcard : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair hij.ne
  let e2 := ({i, j} : Finset (Fin n)).orderEmbOfFin hcard
  have hpf := IsAlternating.pfaffian_eq_of_eq
    (hθ.submatrix (fun a : Fin (2 * (({i, j} : Finset (Fin n)).card / 2)) ↦
      ({i, j} : Finset (Fin n)).orderEmbOfFin (by obtain ⟨m, h⟩ := hs; omega) a))
    (hθ.submatrix (fun a : Fin (2 * 1) ↦ e2 a)) (by omega) fun a b ↦ by
      simp only [Matrix.submatrix_apply, e2]
      rw [orderEmbOfFin_cast _ hcard (by omega) a, orderEmbOfFin_cast _ hcard (by omega) b]
  rw [principalSubPfaffian_def, hpf, IsAlternating.pfaffian_one, Matrix.submatrix_apply]
  have ⟨h0, h1⟩ := orderEmbOfFin_pair_eq hij hcard; rw [h0, h1]

private lemma strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) (i : Fin n) :
    f i = i := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hle : ∀ x : Fin (m + 1), (x : ℕ) ≤ (f x : ℕ) := fun x ↦ by
      induction x using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ x ih =>
        have hlt : (f x.castSucc : ℕ) < (f x.succ : ℕ) := hf Fin.castSucc_lt_succ
        simpa [Fin.val_succ] using Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)
    have hge : ∀ k : ℕ, ∀ x : Fin (m + 1), m - (x : ℕ) = k → (f x : ℕ) ≤ (x : ℕ) := fun k ↦ by
      induction k with
      | zero => intro x hx; have := (f x).2; omega
      | succ k ih =>
        intro x hx; have hxs : (x : ℕ) + 1 < m + 1 := by omega
        have hlt : (f x : ℕ) < (f ⟨(x : ℕ) + 1, hxs⟩ : ℕ) :=
          hf (show x < ⟨(x : ℕ) + 1, hxs⟩ by simp [Fin.lt_def])
        have hy := ih ⟨(x : ℕ) + 1, hxs⟩ (by dsimp; omega); dsimp at hy; omega
    exact Fin.ext (le_antisymm (hge (m - (i : ℕ)) i rfl) (hle i))

/-- In dimension `4`, the full principal sub-Pfaffian equals
`θ 0 1 * θ 2 3 - θ 0 2 * θ 1 3 + θ 0 3 * θ 1 2`. -/
theorem IsAlternating.principalSubPfaffian_univ_fin_four {θ : Matrix (Fin 4) (Fin 4) R}
    (hθ : θ.IsAlternating) (hs : Even (Finset.univ : Finset (Fin 4)).card) :
    hθ.principalSubPfaffian Finset.univ hs =
      θ 0 1 * θ 2 3 - θ 0 2 * θ 1 3 + θ 0 3 * θ 1 2 := by
  have hcard : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
  have hm : (Finset.univ : Finset (Fin 4)).card / 2 = 2 := by omega
  have hpf := IsAlternating.pfaffian_eq_of_eq
    (hθ.submatrix (fun a : Fin (2 * ((Finset.univ : Finset (Fin 4)).card / 2)) ↦
      (Finset.univ : Finset (Fin 4)).orderEmbOfFin (by obtain ⟨m, h⟩ := hs; omega) a))
    hθ hm fun a b ↦ by
      simp only [Matrix.submatrix_apply]
      rw [orderEmbOfFin_cast _ hcard (by omega) a, orderEmbOfFin_cast _ hcard (by omega) b,
        strictMono_fin_eq_id ((Finset.univ : Finset (Fin 4)).orderEmbOfFin hcard).strictMono,
        strictMono_fin_eq_id ((Finset.univ : Finset (Fin 4)).orderEmbOfFin hcard).strictMono]
  rw [principalSubPfaffian_def, hpf, hθ.pfaffian_two]

/-- The **sub-Pfaffian additive subgroup** of an alternating matrix $\theta \in \mathrm{M}_n(R)$,
generated by all principal sub-Pfaffians over even-cardinality subsets of `Fin n`. -/
def IsAlternating.subPfaffianRange {n : ℕ} {θ : Matrix (Fin n) (Fin n) R}
    (hθ : θ.IsAlternating) : AddSubgroup R :=
  AddSubgroup.closure
    {r : R | ∃ (s : Finset (Fin n)) (hs : Even s.card), r = hθ.principalSubPfaffian s hs}

/-- Definitional unfolding of `Matrix.IsAlternating.subPfaffianRange`. -/
theorem IsAlternating.subPfaffianRange_def {n : ℕ} {θ : Matrix (Fin n) (Fin n) R}
    (hθ : θ.IsAlternating) :
    hθ.subPfaffianRange =
      AddSubgroup.closure
        {r : R | ∃ (s : Finset (Fin n)) (hs : Even s.card), r = hθ.principalSubPfaffian s hs} :=
  rfl

/-- Every principal sub-Pfaffian lies in `hθ.subPfaffianRange`. -/
theorem IsAlternating.principalSubPfaffian_mem_subPfaffianRange {n : ℕ}
    {θ : Matrix (Fin n) (Fin n) R} (hθ : θ.IsAlternating) (s : Finset (Fin n)) (hs : Even s.card) :
    hθ.principalSubPfaffian s hs ∈ hθ.subPfaffianRange := AddSubgroup.subset_closure ⟨s, hs, rfl⟩

/-- `1` always belongs to `hθ.subPfaffianRange` (via the empty principal sub-Pfaffian). -/
@[simp]
theorem IsAlternating.one_mem_subPfaffianRange {n : ℕ} {θ : Matrix (Fin n) (Fin n) R}
    (hθ : θ.IsAlternating) : (1 : R) ∈ hθ.subPfaffianRange :=
  hθ.principalSubPfaffian_empty ▸ hθ.principalSubPfaffian_mem_subPfaffianRange ∅ ⟨0, rfl⟩

private lemma exists_lt_pair_of_card_eq_two {n : ℕ} {s : Finset (Fin n)} (hs : s.card = 2) :
    ∃ a b : Fin n, a < b ∧ s = {a, b} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, rfl⟩
  · exact ⟨b, a, hgt, Finset.pair_comm a b⟩

private lemma pair_entry_mem_subPfaffian_set {n : ℕ} {θ : Matrix (Fin n) (Fin n) R}
    (hθ : θ.IsAlternating) {i j : Fin n} (hij : i < j) :
    ∃ (s : Finset (Fin n)) (hs : Even s.card), θ i j = hθ.principalSubPfaffian s hs := by
  have hev : Even ({i, j} : Finset (Fin n)).card := by rw [Finset.card_pair hij.ne]; exact ⟨1, rfl⟩
  exact ⟨{i, j}, hev, (hθ.principalSubPfaffian_pair hij hev).symm⟩

/-- In dimension `0`, the sub-Pfaffian subgroup equals `AddSubgroup.zmultiples (1 : R)`. -/
theorem IsAlternating.subPfaffianRange_fin_zero {θ : Matrix (Fin 0) (Fin 0) R}
    (hθ : θ.IsAlternating) : hθ.subPfaffianRange = AddSubgroup.zmultiples (1 : R) := by
  rw [subPfaffianRange_def, AddSubgroup.zmultiples_eq_closure]; congr 1; ext r
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨?_, fun hr ↦ ⟨∅, ⟨0, rfl⟩, hr.trans hθ.principalSubPfaffian_empty.symm⟩⟩
  rintro ⟨s, hs, rfl⟩; obtain rfl : s = ∅ := Subsingleton.elim s ∅
  exact hθ.principalSubPfaffian_empty hs

/-- In dimension `2`, the sub-Pfaffian subgroup is generated by `1` and `θ 0 1`. -/
theorem IsAlternating.subPfaffianRange_fin_two {θ : Matrix (Fin 2) (Fin 2) R}
    (hθ : θ.IsAlternating) : hθ.subPfaffianRange = AddSubgroup.closure {(1 : R), θ 0 1} := by
  rw [subPfaffianRange_def]; congr 1; ext r
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    have hle : s.card ≤ 2 := by simpa using s.card_le_univ
    rcases (by obtain ⟨m, hm⟩ := hs; omega : s.card = 0 ∨ s.card = 2) with h0 | h2
    · obtain rfl : s = ∅ := Finset.card_eq_zero.mp h0
      exact Or.inl (hθ.principalSubPfaffian_empty hs)
    · obtain ⟨a, b, hab, rfl⟩ := exists_lt_pair_of_card_eq_two h2
      rw [hθ.principalSubPfaffian_pair hab hs]
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨∅, ⟨0, rfl⟩, hθ.principalSubPfaffian_empty.symm⟩
    · exact pair_entry_mem_subPfaffian_set hθ (by decide : (0 : Fin 2) < 1)

/-- In dimension `3`, the sub-Pfaffian subgroup is generated by `1`, `θ 0 1`, `θ 0 2`, `θ 1 2`. -/
theorem IsAlternating.subPfaffianRange_fin_three {θ : Matrix (Fin 3) (Fin 3) R}
    (hθ : θ.IsAlternating) :
    hθ.subPfaffianRange = AddSubgroup.closure {(1 : R), θ 0 1, θ 0 2, θ 1 2} := by
  rw [subPfaffianRange_def]; congr 1; ext r
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    have hle : s.card ≤ 3 := by simpa using s.card_le_univ
    rcases (by obtain ⟨m, hm⟩ := hs; omega : s.card = 0 ∨ s.card = 2) with h0 | h2
    · obtain rfl : s = ∅ := Finset.card_eq_zero.mp h0
      exact Or.inl (hθ.principalSubPfaffian_empty hs)
    · obtain ⟨a, b, hab, rfl⟩ := exists_lt_pair_of_card_eq_two h2
      rw [hθ.principalSubPfaffian_pair hab hs]
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨∅, ⟨0, rfl⟩, hθ.principalSubPfaffian_empty.symm⟩
    · exact pair_entry_mem_subPfaffian_set hθ (by decide : (0 : Fin 3) < 1)
    · exact pair_entry_mem_subPfaffian_set hθ (by decide : (0 : Fin 3) < 2)
    · exact pair_entry_mem_subPfaffian_set hθ (by decide : (1 : Fin 3) < 2)

/-- In dimension `4`, the sub-Pfaffian subgroup is generated by `1`, the six upper-triangular
entries `θ i j` (`i < j`), and `θ 0 1 * θ 2 3 - θ 0 2 * θ 1 3 + θ 0 3 * θ 1 2`. -/
theorem IsAlternating.subPfaffianRange_fin_four {θ : Matrix (Fin 4) (Fin 4) R}
    (hθ : θ.IsAlternating) :
    hθ.subPfaffianRange = AddSubgroup.closure
      {(1 : R), θ 0 1, θ 0 2, θ 0 3, θ 1 2, θ 1 3, θ 2 3,
        θ 0 1 * θ 2 3 - θ 0 2 * θ 1 3 + θ 0 3 * θ 1 2} := by
  rw [subPfaffianRange_def]; congr 1; ext r
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    have hle : s.card ≤ 4 := by simpa using s.card_le_univ
    rcases (by obtain ⟨m, hm⟩ := hs; omega : s.card = 0 ∨ s.card = 2 ∨ s.card = 4) with
      h0 | h2 | h4
    · obtain rfl : s = ∅ := Finset.card_eq_zero.mp h0
      exact Or.inl (hθ.principalSubPfaffian_empty hs)
    · obtain ⟨a, b, hab, rfl⟩ := exists_lt_pair_of_card_eq_two h2
      rw [hθ.principalSubPfaffian_pair hab hs]
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp
    · obtain rfl : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using h4)
      simp [hθ.principalSubPfaffian_univ_fin_four hs]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨∅, ⟨0, rfl⟩, hθ.principalSubPfaffian_empty.symm⟩
    · exact pair_entry_mem_subPfaffian_set hθ (by decide : (0 : Fin 4) < 1)
    · exact pair_entry_mem_subPfaffian_set hθ (by decide : (0 : Fin 4) < 2)
    · exact pair_entry_mem_subPfaffian_set hθ (by decide : (0 : Fin 4) < 3)
    · exact pair_entry_mem_subPfaffian_set hθ (by decide : (1 : Fin 4) < 2)
    · exact pair_entry_mem_subPfaffian_set hθ (by decide : (1 : Fin 4) < 3)
    · exact pair_entry_mem_subPfaffian_set hθ (by decide : (2 : Fin 4) < 3)
    · exact ⟨Finset.univ, ⟨2, by simp⟩, (hθ.principalSubPfaffian_univ_fin_four ⟨2, by simp⟩).symm⟩

end PrincipalSubPfaffian
end Matrix

namespace CStarAlgebra

/-! ### Universal Noncommutative Tori, Canonical Traces, and Continuous Bundles -/

section NoncommutativeTorusDefs

/-- A family of unitaries $u : \mathrm{Fin}\,n \to \mathcal{U}(A)$ is a **$\theta$-twisted
unitary family** if $u_j u_k = \exp(2\pi i \theta_{jk}) \, u_k u_j$ for all $j, k$. -/
def IsTwistedUnitaryFamily {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    {A : Type*} [CStarAlgebra A] (u : Fin n → unitary A) : Prop :=
  ∀ j k : Fin n,
    (u j : A) * (u k : A) =
      Complex.exp (2 * Real.pi * Complex.I * θ j k) • ((u k : A) * (u j : A))

/-- Definitional unfolding of `CStarAlgebra.IsTwistedUnitaryFamily`. -/
theorem isTwistedUnitaryFamily_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    {A : Type*} [CStarAlgebra A] (u : Fin n → unitary A) :
    IsTwistedUnitaryFamily θ u =
      ∀ j k : Fin n, (u j : A) * (u k : A) =
        Complex.exp (2 * Real.pi * Complex.I * θ j k) • ((u k : A) * (u j : A)) := rfl

/-- Characterization of `CStarAlgebra.IsTwistedUnitaryFamily` by twisted commutation relations. -/
@[grind =]
theorem isTwistedUnitaryFamily_iff {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    {A : Type*} [CStarAlgebra A] {u : Fin n → unitary A} :
    IsTwistedUnitaryFamily θ u ↔
      ∀ j k : Fin n, (u j : A) * (u k : A) =
        Complex.exp (2 * Real.pi * Complex.I * θ j k) • ((u k : A) * (u j : A)) := Iff.rfl

/-- Pushforward along a unital $*$-homomorphism preserves `IsTwistedUnitaryFamily`. -/
theorem IsTwistedUnitaryFamily.map {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {u : Fin n → unitary A}
    (hu : IsTwistedUnitaryFamily θ u) (φ : A →⋆ₐ[ℂ] B) :
    IsTwistedUnitaryFamily θ (fun j ↦ Unitary.mapStarAlgHom φ (u j)) := fun j k ↦ by
  change φ (u j : A) * φ (u k : A) =
    Complex.exp (2 * Real.pi * Complex.I * θ j k) • (φ (u k : A) * φ (u j : A))
  rw [← map_mul, hu j k, map_smul, map_mul]

/-- A unital $C^*$-algebra $A$ is a **universal $n$-dimensional noncommutative torus** $A_\theta$
if it admits a $\theta$-twisted unitary family $u : \mathrm{Fin}\,n \to \mathcal{U}(A)$ such that
every $\theta$-twisted unitary family $v$ in any unital $C^*$-algebra $B$ extends uniquely to a
unital $*$-homomorphism $\varphi : A \to^{\star}_1 B$ sending $u_j \mapsto v_j$. -/
def IsNoncommutativeTorus.{u} {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    (A : Type u) [CStarAlgebra A] : Prop :=
  ∃ u : Fin n → unitary A, IsTwistedUnitaryFamily θ u ∧
    ∀ (B : Type u) [CStarAlgebra B] (v : Fin n → unitary B),
      IsTwistedUnitaryFamily θ v → ∃! φ : A →⋆ₐ[ℂ] B, ∀ j, φ (u j : A) = (v j : B)

/-- Definitional unfolding of `CStarAlgebra.IsNoncommutativeTorus`. -/
theorem isNoncommutativeTorus_def.{u} {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    (A : Type u) [CStarAlgebra A] :
    IsNoncommutativeTorus θ A =
      ∃ u : Fin n → unitary A, IsTwistedUnitaryFamily θ u ∧
        ∀ (B : Type u) [CStarAlgebra B] (v : Fin n → unitary B),
          IsTwistedUnitaryFamily θ v → ∃! φ : A →⋆ₐ[ℂ] B, ∀ j, φ (u j : A) = (v j : B) := rfl

/-- Universal uniqueness of $A_\theta$: any two universal noncommutative tori for the same
parameter matrix $\theta$ are $*$-isomorphic. -/
theorem nonempty_starAlgEquiv_of_isNoncommutativeTorus.{u} {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (hA : IsNoncommutativeTorus θ A) (hB : IsNoncommutativeTorus θ B) :
    Nonempty (A ≃⋆ₐ[ℂ] B) := by
  obtain ⟨u, hu, hunivA⟩ := hA; obtain ⟨v, hv, hunivB⟩ := hB
  obtain ⟨φ, hφ, _⟩ := hunivA B v hv; obtain ⟨ψ, hψ, _⟩ := hunivB A u hu
  have hψφ : ψ.comp φ = StarAlgHom.id ℂ A := by
    obtain ⟨_, _, huniq⟩ := hunivA A u hu
    exact (huniq (ψ.comp φ) fun j ↦ by simp [hφ j, hψ j]).trans
      (huniq (StarAlgHom.id ℂ A) fun _ ↦ rfl).symm
  have hφψ : φ.comp ψ = StarAlgHom.id ℂ B := by
    obtain ⟨_, _, huniq⟩ := hunivB B v hv
    exact (huniq (φ.comp ψ) fun j ↦ by simp [hψ j, hφ j]).trans
      (huniq (StarAlgHom.id ℂ B) fun _ ↦ rfl).symm
  exact ⟨{ toFun := φ, invFun := ψ, left_inv := DFunLike.congr_fun hψφ,
           right_inv := DFunLike.congr_fun hφψ, map_mul' := φ.map_mul',
           map_add' := φ.map_add', map_smul' := map_smul φ, map_star' := φ.map_star' }⟩

/-- Transport of `IsNoncommutativeTorus` along a unital $*$-isomorphism `e : A ≃⋆ₐ[ℂ] B`. -/
theorem IsNoncommutativeTorus.of_starAlgEquiv.{u} {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (hA : IsNoncommutativeTorus θ A) (e : A ≃⋆ₐ[ℂ] B) : IsNoncommutativeTorus θ B := by
  obtain ⟨u, hu, huniv⟩ := hA
  refine ⟨fun j ↦ Unitary.mapStarAlgHom e.toStarAlgHom (u j), hu.map e.toStarAlgHom,
    fun D _ v hv ↦ ?_⟩
  obtain ⟨φ, hφ, huniq⟩ := huniv D v hv
  refine ⟨φ.comp e.symm.toStarAlgHom, fun j ↦ ?_, fun ψ hψ ↦ ?_⟩
  · change φ (e.symm (e (u j : A))) = (v j : D); rw [e.symm_apply_apply, hφ j]
  · have hcomp : ψ.comp e.toStarAlgHom = φ := huniq (ψ.comp e.toStarAlgHom) hψ
    exact StarAlgHom.ext fun b ↦ by simpa using DFunLike.congr_fun hcomp (e.symm b)

/-- A positive linear functional $\tau : A \to \mathbb{C}$ is a **canonical torus trace** with
respect to $u : \mathrm{Fin}\,n \to \mathcal{U}(A)$ if it is a tracial state vanishing on every
nontrivial ordered monomial $u_0^{k_0} \cdots u_{n-1}^{k_{n-1}}$ ($k \in \mathbb{Z}^n \setminus
\{0\}$). -/
def IsCanonicalTorusTrace {n : ℕ} {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (u : Fin n → unitary A) (τ : A →ₚ[ℂ] ℂ) : Prop :=
  τ.IsTracialState ∧
    ∀ k : Fin n → ℤ, k ≠ 0 →
      τ ((List.ofFn fun j : Fin n ↦ (u j ^ k j : unitary A)).prod : A) = 0

/-- Definitional unfolding of `CStarAlgebra.IsCanonicalTorusTrace`. -/
theorem isCanonicalTorusTrace_def {n : ℕ} {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (u : Fin n → unitary A) (τ : A →ₚ[ℂ] ℂ) :
    IsCanonicalTorusTrace u τ =
      (τ.IsTracialState ∧
        ∀ k : Fin n → ℤ, k ≠ 0 →
          τ ((List.ofFn fun j : Fin n ↦ (u j ^ k j : unitary A)).prod : A) = 0) := rfl

/-- Characterization of `CStarAlgebra.IsCanonicalTorusTrace` by traciality and vanishing on
nontrivial monomials. -/
@[grind =]
theorem isCanonicalTorusTrace_iff {n : ℕ} {A : Type*} [CStarAlgebra A] [PartialOrder A]
    {u : Fin n → unitary A} {τ : A →ₚ[ℂ] ℂ} :
    IsCanonicalTorusTrace u τ ↔
      τ.IsTracialState ∧
        ∀ k : Fin n → ℤ, k ≠ 0 →
          τ ((List.ofFn fun j : Fin n ↦ (u j ^ k j : unitary A)).prod : A) = 0 := Iff.rfl

/-- Pointwise evaluation $f \mapsto f(t)$ on $C([0, 1], E)$ as a unital $*$-homomorphism. -/
def evalContinuousMap (E : Type*) [CStarAlgebra E] (t : unitInterval) :
    C(unitInterval, E) →⋆ₐ[ℂ] E :=
  { toFun := fun f ↦ f t, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
    map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }

/-- Pointwise evaluation of `CStarAlgebra.evalContinuousMap`. -/
@[simp, grind =]
theorem evalContinuousMap_apply (E : Type*) [CStarAlgebra E] (t : unitInterval)
    (f : C(unitInterval, E)) : evalContinuousMap E t f = f t := rfl

/-- The continuous phase function $t \mapsto \exp(2\pi i \theta_{jk}(t))$ on $[0, 1]$ associated
to a continuous family $\theta : [0, 1] \to \mathrm{M}_n(\mathbb{R})$. -/
noncomputable def torusBundlePhase {n : ℕ} {θ : unitInterval → Matrix (Fin n) (Fin n) ℝ}
    (hθ : Continuous θ) (j k : Fin n) : C(unitInterval, ℂ) :=
  ⟨fun t ↦ Complex.exp (2 * Real.pi * Complex.I * θ t j k),
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_apply k).comp ((continuous_apply j).comp hθ))))⟩

/-- Pointwise evaluation of `CStarAlgebra.torusBundlePhase`. -/
@[simp, grind =]
theorem torusBundlePhase_apply {n : ℕ} {θ : unitInterval → Matrix (Fin n) (Fin n) ℝ}
    (hθ : Continuous θ) (j k : Fin n) (t : unitInterval) :
    torusBundlePhase hθ j k t = Complex.exp (2 * Real.pi * Complex.I * θ t j k) := rfl

/-- A unital $C^*$-algebra $B$ with fiber evaluations $\mathrm{ev}_t : B \to^{\star}_1 A_t$
($t \in [0, 1]$) is a **continuous $[0, 1]$-bundle of $n$-dimensional noncommutative tori** along
$\theta : [0, 1] \to \mathrm{Alt}_n(\mathbb{R})$ if $\theta$ is continuous and alternating, each
fiber $A_t$ is $A_{\theta(t)}$, each $\mathrm{ev}_t$ is surjective, fiber norms
$t \mapsto \|\mathrm{ev}_t(b)\|$ are continuous and separate $B$, and $B$ is the universal
$C^*$-algebra generated by a central copy $\iota : C([0, 1], \mathbb{C}) \to B$ and global
unitaries $U : \mathrm{Fin}\,n \to \mathcal{U}(B)$ satisfying the fiberwise twisted commutation
relations and universally generating each fiber via $\mathrm{ev}_t$. -/
def IsNoncommutativeTorusBundle.{u} {n : ℕ}
    (θ : unitInterval → Matrix (Fin n) (Fin n) ℝ)
    (B : Type u) [CStarAlgebra B]
    (A : unitInterval → Type u) [∀ t, CStarAlgebra (A t)]
    (ev : ∀ t, B →⋆ₐ[ℂ] A t) : Prop :=
  ∃ hθ : Continuous θ,
    (∀ t, (θ t).IsAlternating) ∧ (∀ t, IsNoncommutativeTorus (θ t) (A t)) ∧
    (∀ t, Function.Surjective (ev t)) ∧ (∀ b : B, Continuous fun t ↦ ‖ev t b‖) ∧
    (∀ b : B, (∀ t, ev t b = 0) → b = 0) ∧
    (∃ (ι : C(unitInterval, ℂ) →⋆ₐ[ℂ] B) (U : Fin n → unitary B),
      (∀ f b, ι f * b = b * ι f) ∧ (∀ t f, ev t (ι f) = f t • (1 : A t)) ∧
      (∀ j k, (U j : B) * (U k : B) =
        ι (torusBundlePhase hθ j k) * ((U k : B) * (U j : B))) ∧
      (∀ (D : Type u) [CStarAlgebra D]
          (ι' : C(unitInterval, ℂ) →⋆ₐ[ℂ] D) (V : Fin n → unitary D),
        (∀ f d, ι' f * d = d * ι' f) →
        (∀ j k, (V j : D) * (V k : D) =
          ι' (torusBundlePhase hθ j k) * ((V k : D) * (V j : D))) →
        ∃! Φ : B →⋆ₐ[ℂ] D, (∀ f, Φ (ι f) = ι' f) ∧ ∀ j, Φ (U j : B) = (V j : D)) ∧
      (∀ t (D : Type u) [CStarAlgebra D] (v : Fin n → unitary D),
        IsTwistedUnitaryFamily (θ t) v →
        ∃! φ : A t →⋆ₐ[ℂ] D, ∀ j, φ (ev t (U j : B)) = (v j : D)))

section BundleAccessors
universe u
variable {n : ℕ} {θ : unitInterval → Matrix (Fin n) (Fin n) ℝ} {B : Type u} [CStarAlgebra B]
  {A : unitInterval → Type u} [∀ t, CStarAlgebra (A t)] {ev : ∀ t, B →⋆ₐ[ℂ] A t}
/-- Extract continuity of `θ` from `IsNoncommutativeTorusBundle`. -/
theorem IsNoncommutativeTorusBundle.continuous_theta
    (h : IsNoncommutativeTorusBundle θ B A ev) : Continuous θ := h.1

/-- Extract fiberwise alternating property from `IsNoncommutativeTorusBundle`. -/
theorem IsNoncommutativeTorusBundle.isAlternating
    (h : IsNoncommutativeTorusBundle θ B A ev) (t : unitInterval) : (θ t).IsAlternating := h.2.1 t

/-- Extract fiberwise `IsNoncommutativeTorus` from `IsNoncommutativeTorusBundle`. -/
theorem IsNoncommutativeTorusBundle.isNoncommutativeTorus
    (h : IsNoncommutativeTorusBundle θ B A ev) (t : unitInterval) :
    IsNoncommutativeTorus (θ t) (A t) := h.2.2.1 t

/-- Extract fiberwise surjectivity of `ev t` from `IsNoncommutativeTorusBundle`. -/
theorem IsNoncommutativeTorusBundle.surjective_ev
    (h : IsNoncommutativeTorusBundle θ B A ev) (t : unitInterval) :
    Function.Surjective (ev t) := h.2.2.2.1 t

/-- Extract fiber separation of `B` from `IsNoncommutativeTorusBundle`. -/
theorem IsNoncommutativeTorusBundle.eq_zero_of_ev_eq_zero
    (h : IsNoncommutativeTorusBundle θ B A ev) {b : B} (hb : ∀ t, ev t b = 0) : b = 0 :=
  h.2.2.2.2.2.1 b hb
end BundleAccessors
end NoncommutativeTorusDefs

/-! ### Base Cases (under standard Lean axioms) & Hypothesis-Sharpness Witnesses -/

section StandardAxiomsBaseCasesAndSharpness

/-- Positive non-vacuity witness for `IsTwistedUnitaryFamily`: the constant family `1` in `ℂ`. -/
theorem exists_isTwistedUnitaryFamily_complex_zero (n : ℕ) :
    ∃ u : Fin n → unitary ℂ, IsTwistedUnitaryFamily (0 : Matrix (Fin n) (Fin n) ℝ) u :=
  ⟨fun _ ↦ 1, fun _ _ ↦ by simp⟩

/-- Negative non-tautology witness for `IsTwistedUnitaryFamily`: no unitary family in $\mathbb{C}$
satisfies the half-turn twist $\theta_{01} = 1/2$. -/
theorem not_exists_isTwistedUnitaryFamily_complex_half :
    let θ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.ofStrictUpper (fun _ ↦ (1 / 2 : ℝ))
    θ.IsAlternating ∧ ¬ ∃ u : Fin 2 → unitary ℂ, IsTwistedUnitaryFamily θ u := by
  dsimp only; refine ⟨Matrix.isAlternating_ofStrictUpper _, fun ⟨u, hu⟩ ↦ ?_⟩
  have h01 := hu 0 1
  rw [Matrix.ofStrictUpper_apply_of_lt _ ⟨(0, 1), by decide⟩,
    show (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = Real.pi * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I, neg_one_smul, mul_comm (u 1 : ℂ) (u 0 : ℂ)] at h01
  have hne : ∀ v : unitary ℂ, (v : ℂ) ≠ 0 := fun v hv ↦ by
    have h1 := Unitary.coe_star_mul_self v; rw [hv, mul_zero] at h1; exact zero_ne_one h1
  exact mul_ne_zero (hne (u 0)) (hne (u 1)) ((mul_eq_zero.mp
    (by linear_combination h01 : (2 : ℂ) * ((u 0 : ℂ) * (u 1 : ℂ)) = 0)).resolve_left (by norm_num))

/-- **Under standard Lean axioms, dimension-`0` universal torus:** $\mathbb{C}$ satisfies
`IsNoncommutativeTorus (0 : Matrix (Fin 0) (Fin 0) ℝ) ℂ`. -/
theorem isNoncommutativeTorus_complex_zero :
    IsNoncommutativeTorus (0 : Matrix (Fin 0) (Fin 0) ℝ) ℂ := by
  refine ⟨Fin.elim0, fun j ↦ j.elim0, fun B _ _ _ ↦ ?_⟩
  let φ : ℂ →⋆ₐ[ℂ] B :=
    { toFun := fun c ↦ c • (1 : B), map_one' := one_smul ℂ (1 : B),
      map_mul' := fun _ _ ↦ by rw [smul_mul_smul_comm, mul_one],
      map_zero' := zero_smul ℂ (1 : B), map_add' := fun a b ↦ add_smul a b (1 : B),
      commutes' := fun c ↦ (Algebra.algebraMap_eq_smul_one c).symm,
      map_star' := fun _ ↦ by rw [star_smul, star_one] }
  refine ⟨φ, fun j ↦ j.elim0, fun ψ _ ↦ StarAlgHom.ext fun c ↦ ?_⟩
  change ψ c = c • (1 : B)
  have hc : c = c • (1 : ℂ) := by simp
  conv_lhs => rw [hc, map_smul, map_one]

/-- **standard Lean axioms Elliott base case 1 ($\mathbb{C}$, $n = 0$):** $\mathbb{C}$ is the
$0$-dimensional
noncommutative torus, $K_0(\mathbb{C}) \simeq_+ (\{s \subseteq \mathrm{Fin}\,0 : |s|\text{ even}\}
\to \mathbb{Z})$, and the unique tracial state pairing has range `hθ.subPfaffianRange`. -/
theorem elliott_base_case_complex :
    let hθ : (0 : Matrix (Fin 0) (Fin 0) ℝ).IsAlternating := Matrix.isAlternating_zero
    IsNoncommutativeTorus (0 : Matrix (Fin 0) (Fin 0) ℝ) ℂ ∧
      Nonempty (StarProjection.OrderedK0 ℂ ≃+ ({s : Finset (Fin 0) // Even s.card} → ℤ)) ∧
      AddMonoidHom.range (default : TracialStateSpace ℂ).k0TraceHom = hθ.subPfaffianRange := by
  dsimp only
  have _ : Unique {s : Finset (Fin 0) // Even s.card} :=
    { default := ⟨∅, ⟨0, rfl⟩⟩, uniq := fun ⟨s, _⟩ ↦ Subtype.ext (Subsingleton.elim s ∅) }
  let eInt := StarProjection.orderedK0EquivIntOfEquivNat
    StarProjection.projectionMonoidComplexEquivNat
  refine ⟨isNoncommutativeTorus_complex_zero,
    ⟨eInt.trans (AddEquiv.funUnique {s : Finset (Fin 0) // Even s.card} ℤ).symm⟩, ?_⟩
  rw [(Matrix.isAlternating_zero (I := Fin 0) (R := ℝ)).subPfaffianRange_fin_zero]
  ext r; simp only [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff]
  refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨k • StarProjection.k0Unit ℂ, by
    rw [map_zsmul, TracialStateSpace.k0TraceHom_k0Unit, hk]⟩⟩
  rintro ⟨g, rfl⟩; refine ⟨eInt g, ?_⟩
  have hg : eInt g • StarProjection.k0Unit ℂ = g :=
    (show eInt.symm (eInt g) = eInt g • StarProjection.k0Unit ℂ by
      dsimp only [eInt]; rw [StarProjection.orderedK0EquivIntOfEquivNat_symm_apply,
        StarProjection.projectionMonoidComplexEquivNat_symm_apply, one_nsmul,
        ← StarProjection.k0Unit_def]).symm.trans (eInt.symm_apply_apply g)
  conv_rhs => rw [← hg]; rw [map_zsmul, TracialStateSpace.k0TraceHom_k0Unit]

/-- **standard Lean axioms Elliott base case 2 ($\mathrm{M}_1(\mathbb{C})$, $n = 0$):**
$\mathrm{M}_1(\mathbb{C})$ is the $0$-dimensional noncommutative torus, has
$K_0(\mathrm{M}_1(\mathbb{C})) \simeq_+ (\{s \subseteq \mathrm{Fin}\,0 : |s|\text{ even}\} \to
\mathbb{Z})$, and its unique tracial state has $K_0$-trace range `hθ.subPfaffianRange`. -/
theorem elliott_base_case_cstarMatrix_one :
    let hθ : (0 : Matrix (Fin 0) (Fin 0) ℝ).IsAlternating := Matrix.isAlternating_zero
    let τ₁ : TracialStateSpace (CStarMatrix (Fin 1) (Fin 1) ℂ) :=
      (TracialStateSpace.uniqueCStarMatrix le_rfl).default
    IsNoncommutativeTorus (0 : Matrix (Fin 0) (Fin 0) ℝ) (CStarMatrix (Fin 1) (Fin 1) ℂ) ∧
      Nonempty (StarProjection.OrderedK0 (CStarMatrix (Fin 1) (Fin 1) ℂ) ≃+
        ({s : Finset (Fin 0) // Even s.card} → ℤ)) ∧
      AddMonoidHom.range τ₁.k0TraceHom = hθ.subPfaffianRange := by
  dsimp only
  let e : CStarMatrix (Fin 1) (Fin 1) ℂ ≃⋆ₐ[ℂ] ℂ := (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm
  obtain ⟨hC, ⟨eC⟩, hrangeC⟩ := elliott_base_case_complex
  refine ⟨hC.of_starAlgEquiv e.symm,
    ⟨(StarProjection.OrderedK0.congrStarAlgEquiv e).trans eC⟩, ?_⟩
  let _ : Unique (TracialStateSpace (CStarMatrix (Fin 1) (Fin 1) ℂ)) :=
    TracialStateSpace.uniqueCStarMatrix le_rfl
  rw [show (TracialStateSpace.uniqueCStarMatrix le_rfl).default =
    TracialStateSpace.equivOfStarAlgEquiv e (default : TracialStateSpace ℂ) from
    Subsingleton.elim _ _, ← hrangeC]
  ext r; simp only [AddMonoidHom.mem_range, TracialStateSpace.k0TraceHom_equivOfStarAlgEquiv]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨StarProjection.OrderedK0.congrStarAlgEquiv e g, hg⟩,
    fun ⟨g, hg⟩ ↦ ⟨(StarProjection.OrderedK0.congrStarAlgEquiv e).symm g, by
      rw [AddEquiv.apply_symm_apply]; exact hg⟩⟩

/-- **Sharpness (under standard Lean axioms) witness for Elliott's theorem
($\mathrm{M}_2(\mathbb{C})$):**
$\mathrm{M}_2(\mathbb{C})$ does not satisfy `IsNoncommutativeTorus 0`, and its unique tracial
state pairing has range $\frac{1}{2}\mathbb{Z} \ne \mathbb{Z} = \mathrm{subPfaffianRange}(0)$,
witnessed by $\frac{1}{2}$ lying in the trace range but not in the sub-Pfaffian subgroup. -/
theorem elliott_sharpness_cstarMatrix_two :
    let hθ : (0 : Matrix (Fin 0) (Fin 0) ℝ).IsAlternating := Matrix.isAlternating_zero
    let τ₂ : TracialStateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
      (TracialStateSpace.uniqueCStarMatrix (by omega : 1 ≤ 2)).default
    ¬ IsNoncommutativeTorus (0 : Matrix (Fin 0) (Fin 0) ℝ) (CStarMatrix (Fin 2) (Fin 2) ℂ) ∧
      (1 / 2 : ℝ) ∈ AddMonoidHom.range τ₂.k0TraceHom ∧
      (1 / 2 : ℝ) ∉ hθ.subPfaffianRange ∧
      AddMonoidHom.range τ₂.k0TraceHom ≠ hθ.subPfaffianRange := by
  dsimp only
  let τ₂ := (TracialStateSpace.uniqueCStarMatrix (by omega : 1 ≤ 2)).default
  have hnot_torus :
      ¬ IsNoncommutativeTorus (0 : Matrix (Fin 0) (Fin 0) ℝ) (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    fun h2 ↦ by
      obtain ⟨φ⟩ := nonempty_starAlgEquiv_of_isNoncommutativeTorus
        isNoncommutativeTorus_complex_zero h2
      exact absurd ((CStarMatrix.nonempty_starAlgEquiv_iff_eq 1 2).mp
        ⟨(CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm.trans φ⟩) (by decide)
  let e₀ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.stdBasis (0 : Fin 2) 0
  have he₀ : IsStarProjection e₀ :=
    ⟨by dsimp [e₀]; rw [IsIdempotentElem, CStarMatrix.stdBasis_mul]; simp,
     by rw [IsSelfAdjoint, CStarMatrix.star_stdBasis]⟩
  have hmem : (1 / 2 : ℝ) ∈ AddMonoidHom.range τ₂.k0TraceHom := by
    refine ⟨StarProjection.k0OfLevelOne e₀ he₀, ?_⟩
    change (TracialStateSpace.ofTracialState (CStarMatrix.normalizedTrace 2)
      (CStarMatrix.isTracialState_and_isFaithful_normalizedTrace 2).1).k0TraceHom
        (StarProjection.k0OfLevelOne e₀ he₀) = 1 / 2
    rw [TracialStateSpace.k0TraceHom_ofTracialState,
      PositiveLinearMap.IsTracialState.k0TraceHom_k0OfLevelOne, CStarMatrix.normalizedTrace_apply]
    have htr : Matrix.trace (CStarMatrix.ofMatrix.symm e₀) = 1 := by
      rw [Matrix.trace, Fin.sum_univ_two]
      change e₀ 0 0 + e₀ 1 1 = 1
      simp [e₀]
    change (((2 : ℂ)⁻¹ * Matrix.trace (CStarMatrix.ofMatrix.symm e₀))).re = 1 / 2
    rw [htr, mul_one]; norm_num
  have hnot_mem :
      (1 / 2 : ℝ) ∉ (Matrix.isAlternating_zero (I := Fin 0) (R := ℝ)).subPfaffianRange := by
    rw [(Matrix.isAlternating_zero (I := Fin 0) (R := ℝ)).subPfaffianRange_fin_zero,
      AddSubgroup.mem_zmultiples_iff]
    rintro ⟨k, hk⟩; rw [zsmul_eq_mul, mul_one] at hk
    have h2 : (2 * k : ℤ) = 1 := by
      exact_mod_cast (show ((2 * k : ℤ) : ℝ) = (1 : ℝ) by push_cast; linarith)
    omega
  exact ⟨hnot_torus, hmem, hnot_mem, fun heq ↦ hnot_mem (heq ▸ hmem)⟩

private lemma isUnitalHomotopyEquiv_evalContinuousMap (E : Type*) [CStarAlgebra E]
    (t : unitInterval) : IsUnitalHomotopyEquiv (evalContinuousMap E t) := by
  let constHom : E →⋆ₐ[ℂ] C(unitInterval, E) :=
    { toFun := ContinuousMap.const unitInterval, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }
  let γ : unitInterval × unitInterval → unitInterval := fun p ↦
    ⟨(1 - (p.1 : ℝ)) * (t : ℝ) + (p.1 : ℝ) * (p.2 : ℝ),
      ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.2.2) t.2.1) (mul_nonneg p.1.2.1 p.2.2.1),
       by have h1 := mul_le_mul_of_nonneg_left t.2.2 (sub_nonneg.mpr p.1.2.2)
          have h2 := mul_le_mul_of_nonneg_left p.2.2.2 p.1.2.1; linarith⟩⟩
  have hγ_cont : Continuous γ :=
    Continuous.subtype_mk (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd))) _
  let H (s : unitInterval) : C(unitInterval, E) →⋆ₐ[ℂ] C(unitInterval, E) :=
    { toFun := fun f ↦ ⟨fun x ↦ f (γ (s, x)),
        f.continuous.comp (hγ_cont.comp (continuous_const.prodMk continuous_id))⟩,
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }
  refine ⟨constHom, ⟨H, fun f ↦
    (ContinuousMap.curry ⟨fun p ↦ f (γ p), f.continuous.comp hγ_cont⟩).continuous, ?_, ?_⟩, ?_⟩
  · ext f x; change f (γ (0, x)) = f t; congr 1; apply Subtype.ext; simp [γ]
  · ext f x; change f (γ (1, x)) = f x; congr 1; apply Subtype.ext; simp [γ]
  · rw [show (evalContinuousMap E t).comp constHom = StarAlgHom.id ℂ E by ext x; rfl]
    exact HomotopicStarAlgHom.refl _

private def compContinuousMap {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (hφ : Continuous φ) : C(unitInterval, A) →⋆ₐ[ℂ] C(unitInterval, B) :=
  { toFun := fun f ↦ ⟨fun t ↦ φ (f t), hφ.comp f.continuous⟩,
    map_one' := ContinuousMap.ext fun _ ↦ map_one φ,
    map_mul' := fun f g ↦ ContinuousMap.ext fun t ↦ map_mul φ (f t) (g t),
    map_zero' := ContinuousMap.ext fun _ ↦ map_zero φ,
    map_add' := fun f g ↦ ContinuousMap.ext fun t ↦ map_add φ (f t) (g t),
    commutes' := fun c ↦ ContinuousMap.ext fun _ ↦ φ.commutes c,
    map_star' := fun f ↦ ContinuousMap.ext fun t ↦ map_star φ (f t) }

private lemma elpw_base_case_of_starAlgEquiv_complex {E : Type} [CStarAlgebra E]
    (e : E ≃⋆ₐ[ℂ] ℂ) (hcont_to : Continuous e) :
    IsNoncommutativeTorusBundle (fun _ : unitInterval ↦ (0 : Matrix (Fin 0) (Fin 0) ℝ))
      C(unitInterval, E) (fun _ ↦ E) (evalContinuousMap E) ∧
      ∀ t : unitInterval,
        Function.Bijective (StarProjection.OrderedK0.map (evalContinuousMap E t)) := by
  have he_symm : ∀ c : ℂ, e.symm c = c • (1 : E) := fun c ↦ by
    conv_lhs => rw [show c = c • (1 : ℂ) by simp, map_smul, map_one]
  let ι := compContinuousMap e.symm.toStarAlgHom
    (by rw [show (e.symm.toStarAlgHom : ℂ → E) = fun c ↦ c • (1 : E) from funext he_symm]
        exact continuous_id.smul continuous_const)
  let ιInv := compContinuousMap e.toStarAlgHom hcont_to
  have htorusE : IsNoncommutativeTorus (0 : Matrix (Fin 0) (Fin 0) ℝ) E :=
    isNoncommutativeTorus_complex_zero.of_starAlgEquiv e.symm
  refine ⟨⟨continuous_const, fun _ ↦ Matrix.isAlternating_zero, fun _ ↦ htorusE,
    fun _ x ↦ ⟨ContinuousMap.const unitInterval x, rfl⟩,
    fun f ↦ f.continuous.norm, fun f hf ↦ ContinuousMap.ext hf, ι, Fin.elim0,
    fun f g ↦ ContinuousMap.ext fun t ↦ e.injective (by
      change e (e.symm (f t) * g t) = e (g t * e.symm (f t))
      rw [map_mul, map_mul, e.apply_symm_apply, mul_comm]),
    fun t f ↦ he_symm (f t), fun j ↦ j.elim0,
    fun D _ ι' _ _ _ ↦ ⟨ι'.comp ιInv,
      ⟨fun f ↦ congrArg ι' (ContinuousMap.ext fun t ↦ e.apply_symm_apply (f t)),
       fun j ↦ j.elim0⟩,
      fun Φ ⟨hΦ, _⟩ ↦ StarAlgHom.ext fun g ↦ by
        change Φ g = ι' (ιInv g); rw [← hΦ (ιInv g)]
        exact congrArg Φ (ContinuousMap.ext fun t ↦ (e.symm_apply_apply (g t)).symm)⟩,
    fun _ D _ v hv ↦ by
      obtain ⟨_, _, huniv⟩ := htorusE; obtain ⟨φ, _, huniq⟩ := huniv D v hv
      exact ⟨φ, fun j ↦ j.elim0, fun ψ _ ↦ huniq ψ fun j ↦ j.elim0⟩⟩,
    fun t ↦ (isUnitalHomotopyEquiv_evalContinuousMap E t).k0Map_bijective⟩

/-- **standard Lean axioms ELPW base case 1 ($C([0, 1], \mathbb{C})$, $n = 0$):** satisfies
`IsNoncommutativeTorusBundle` with bijective fiber evaluation on $K_0$ at every $t \in [0, 1]$. -/
theorem elpw_base_case_complex :
    let θ : unitInterval → Matrix (Fin 0) (Fin 0) ℝ := fun _ ↦ 0
    let ev : unitInterval → (C(unitInterval, ℂ) →⋆ₐ[ℂ] ℂ) := evalContinuousMap ℂ
    IsNoncommutativeTorusBundle θ C(unitInterval, ℂ) (fun _ ↦ ℂ) ev ∧
      ∀ t : unitInterval, Function.Bijective (StarProjection.OrderedK0.map (ev t)) :=
  elpw_base_case_of_starAlgEquiv_complex (StarAlgEquiv.refl ℂ ℂ) continuous_id

/-- **standard Lean axioms ELPW base case 2 ($C([0, 1], \mathrm{M}_1(\mathbb{C}))$, $n = 0$):**
satisfies
`IsNoncommutativeTorusBundle` with bijective fiber evaluation on $K_0$ at every $t \in [0, 1]$. -/
theorem elpw_base_case_cstarMatrix_one :
    let E := CStarMatrix (Fin 1) (Fin 1) ℂ
    let θ : unitInterval → Matrix (Fin 0) (Fin 0) ℝ := fun _ ↦ 0
    let ev : unitInterval → (C(unitInterval, E) →⋆ₐ[ℂ] E) := evalContinuousMap E
    IsNoncommutativeTorusBundle θ C(unitInterval, E) (fun _ ↦ E) ev ∧
      ∀ t : unitInterval, Function.Bijective (StarProjection.OrderedK0.map (ev t)) :=
  elpw_base_case_of_starAlgEquiv_complex (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm
    ((continuous_apply (0 : Fin 1)).comp ((continuous_apply (0 : Fin 1)).comp
      (CStarMatrix.ofMatrixL (m := Fin 1) (n := Fin 1) (A := ℂ)).symm.continuous))

/-- **Sharpness (under standard Lean axioms) counterexample for ELPW:** $B = C([0, 1], \mathbb{C})
\times \mathbb{C}$
with $\mathrm{ev}_t(f, z) = f(t)$ onto $A_t = \mathbb{C}$ satisfies every surjectivity,
continuity, and central $C([0, 1])$-action axiom yet fails fiber separation (hence
`IsNoncommutativeTorusBundle`) and fails injectivity of $K_0(\mathrm{ev}_t)$ for all $t$. -/
theorem elpw_sharpness_prod_complex :
    let θ : unitInterval → Matrix (Fin 0) (Fin 0) ℝ := fun _ ↦ 0
    let B := C(unitInterval, ℂ) × ℂ
    let ev : unitInterval → (B →⋆ₐ[ℂ] ℂ) :=
      fun t ↦ (evalContinuousMap ℂ t).comp (StarAlgHom.fst ℂ C(unitInterval, ℂ) ℂ)
    Continuous θ ∧ (∀ t, (θ t).IsAlternating) ∧ (∀ t, IsNoncommutativeTorus (θ t) ℂ) ∧
      (∀ t, Function.Surjective (ev t)) ∧ (∀ b : B, Continuous fun t ↦ ‖ev t b‖) ∧
      (∃ ι : C(unitInterval, ℂ) →⋆ₐ[ℂ] B,
        (∀ f b, ι f * b = b * ι f) ∧ ∀ t f, ev t (ι f) = f t • (1 : ℂ)) ∧
      ¬ IsNoncommutativeTorusBundle θ B (fun _ ↦ ℂ) ev ∧
      ∀ t : unitInterval, ¬ Function.Injective (StarProjection.OrderedK0.map (ev t)) := by
  dsimp only
  let B := C(unitInterval, ℂ) × ℂ
  let ev : unitInterval → (B →⋆ₐ[ℂ] ℂ) :=
    fun t ↦ (evalContinuousMap ℂ t).comp (StarAlgHom.fst ℂ C(unitInterval, ℂ) ℂ)
  let ι : C(unitInterval, ℂ) →⋆ₐ[ℂ] B :=
    { toFun := fun f ↦ (f, f 0), map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }
  refine ⟨continuous_const, fun _ ↦ Matrix.isAlternating_zero,
    fun _ ↦ isNoncommutativeTorus_complex_zero,
    fun _ z ↦ ⟨(ContinuousMap.const unitInterval z, 0), rfl⟩, fun b ↦ b.1.continuous.norm,
    ⟨ι, fun f b ↦ Prod.ext (mul_comm f b.1) (mul_comm (f 0) b.2),
      fun t f ↦ by change f t = f t • (1 : ℂ); simp⟩,
    fun hbundle ↦ one_ne_zero (congrArg Prod.snd
      (hbundle.eq_zero_of_ev_eq_zero (b := ((0 : C(unitInterval, ℂ)), (1 : ℂ))) fun _ ↦ rfl)),
    fun t hinj ↦ ?_⟩
  let g : StarProjection.OrderedK0 B :=
    StarProjection.OrderedK0.map (StarProjection.ProjectionMonoid.inrStarRingHom
      (A := C(unitInterval, ℂ)) (B := ℂ)) (StarProjection.k0Unit ℂ)
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    have hsnd := congrArg (StarProjection.OrderedK0.map
      (StarProjection.ProjectionMonoid.sndStarRingHom (A := C(unitInterval, ℂ)) (B := ℂ))) h0
    rw [← AddMonoidHom.comp_apply, ← StarProjection.OrderedK0.map_comp,
      show (StarProjection.ProjectionMonoid.sndStarRingHom (A := C(unitInterval, ℂ)) (B := ℂ)).comp
        (StarProjection.ProjectionMonoid.inrStarRingHom (A := C(unitInterval, ℂ)) (B := ℂ)) =
        NonUnitalStarRingHom.id ℂ by ext; rfl,
      StarProjection.OrderedK0.map_id, AddMonoidHom.id_apply, map_zero] at hsnd
    exact StarProjection.k0Unit_ne_zero_of_isStablyFinite StarProjection.isStablyFinite_complex hsnd
  have hmap_g : StarProjection.OrderedK0.map (ev t) g = 0 := by
    have hcomp : StarProjection.OrderedK0.map (ev t) g =
        StarProjection.OrderedK0.map ((NonUnitalStarRingHom.ofClass (ev t)).comp
          (StarProjection.ProjectionMonoid.inrStarRingHom (A := C(unitInterval, ℂ)) (B := ℂ)))
          (StarProjection.k0Unit ℂ) := by
      rw [StarProjection.OrderedK0.map_comp, AddMonoidHom.comp_apply]
      exact DFunLike.congr_fun (StarProjection.OrderedK0.map_congr fun _ ↦ rfl) g
    rw [hcomp, StarProjection.k0Unit_eq_k0OfLevelOne_one, StarProjection.OrderedK0.map_k0OfLevelOne]
    exact StarProjection.k0OfLevelOne_zero
  exact hg_ne (hinj (hmap_g.trans (map_zero _).symm))

end StandardAxiomsBaseCasesAndSharpness

/-! ### ELPW Bundle Rigidity & Elliott Noncommutative Torus Theorems -/

section NoncommutativeTorusTheorems

/-- **Echterhoff–Lück–Phillips–Walters (ELPW) bundle $K_0$-isomorphism theorem**
(Echterhoff–Lück–Phillips–Walters 2010, *J. Reine Angew. Math.* 639, 173–221): for any continuous
$[0, 1]$-bundle $B$ of $n$-dimensional noncommutative tori $A_{\theta(t)}$ with evaluation maps
$\mathrm{ev}_t : B \to^{\star}_1 A_t$, every fiber evaluation induces a group isomorphism
$K_0(\mathrm{ev}_t) : K_0(B) \xrightarrow{\sim} K_0(A_t)$. -/
theorem elpw_noncommutativeTorus_bundle_k0_bijective.{u}
    {n : ℕ} {θ : unitInterval → Matrix (Fin n) (Fin n) ℝ}
    {B : Type u} [CStarAlgebra B]
    {A : unitInterval → Type u} [∀ t, CStarAlgebra (A t)]
    {ev : ∀ t, B →⋆ₐ[ℂ] A t}
    (hbundle : IsNoncommutativeTorusBundle θ B A ev)
    (t : unitInterval) :
    Function.Bijective (StarProjection.OrderedK0.map (ev t)) := by
  obtain ⟨hθ, halt, _, _, _, _, ι, U, hcent, hevι, hrel, hunivB, hunivA⟩ := hbundle
  exact elpw_torusBundle_k0_bijective hθ (fun s i ↦ (halt s).diag_eq_zero i)
    (fun s i j ↦ (halt s).apply_symm i j) t (ev t) ι U (torusBundlePhase hθ)
    (fun j l s ↦ torusBundlePhase_apply hθ j l s) hcent (hevι t) hrel hunivB (hunivA t)

/-- **Elliott's noncommutative torus $K_0$-rank and sub-Pfaffian trace-range theorem**
(Elliott 1984, *Operator Algebras and Group Representations*, Vol. I, 157–184): for every
$n$-dimensional noncommutative torus $A_\theta$ with alternating matrix $\theta$, its $K_0$-group
is free abelian of rank $|\{s \subseteq \mathrm{Fin}\,n : |s|\text{ even}\}|$, and the $K_0$-trace
range of every canonical torus trace equals `hθ.subPfaffianRange`. -/
theorem elliott_noncommutativeTorus_k0_and_trace_range.{u}
    {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating)
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : IsNoncommutativeTorus θ A) :
    Nonempty (StarProjection.OrderedK0 A ≃+ ({s : Finset (Fin n) // Even s.card} → ℤ)) ∧
      ∀ (u : Fin n → unitary A), IsTwistedUnitaryFamily θ u →
        ∀ (τ : A →ₚ[ℂ] ℂ) (hτ : IsCanonicalTorusTrace u τ),
          AddMonoidHom.range hτ.1.k0TraceHom = hθ.subPfaffianRange := by
  obtain ⟨u₀, hu₀, huniv⟩ := hA
  obtain ⟨hK0, htr⟩ := elliott_k0_and_trace_range_aux hθ u₀ hu₀ huniv
  exact ⟨hK0, fun _ _ τ hτ ↦ htr τ hτ.1⟩

end NoncommutativeTorusTheorems

/-! ### Structural Corollaries for Torus Bundles and Noncommutative Tori -/

section NoncommutativeTorusCorollaries

private lemma addEquiv_linearIndependent_iff {ι G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (e : G₁ ≃+ G₂) (b : ι → G₁) :
    LinearIndependent ℤ (fun i ↦ e (b i)) ↔ LinearIndependent ℤ b := by
  let f : G₁ ≃ₗ[ℤ] G₂ := e.toIntLinearEquiv
  exact LinearMap.linearIndependent_iff f.toLinearMap f.ker

private lemma addEquiv_span_range_eq_top_iff {ι G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (e : G₁ ≃+ G₂) (b : ι → G₁) :
    Submodule.span ℤ (Set.range fun i ↦ e (b i)) = ⊤ ↔ Submodule.span ℤ (Set.range b) = ⊤ := by
  let f : G₁ ≃ₗ[ℤ] G₂ := e.toIntLinearEquiv
  have hrange : (Set.range fun i ↦ e (b i)) = f.toLinearMap '' Set.range b := by
    ext x; simp [Set.mem_image, f]
  rw [hrange, ← Submodule.map_span]
  refine ⟨fun h ↦ Submodule.eq_top_iff'.mpr fun x ↦ ?_,
    fun h ↦ Submodule.eq_top_iff'.mpr fun y ↦ ?_⟩
  · have hfx : f x ∈ Submodule.map f.toLinearMap (Submodule.span ℤ (Set.range b)) := by
      rw [h]; trivial
    obtain ⟨x', hx', hxx'⟩ := Submodule.mem_map.mp hfx; exact f.injective hxx' ▸ hx'
  · refine Submodule.mem_map.mpr ⟨f.symm y, ?_, f.apply_symm_apply y⟩; rw [h]; trivial

section ELPWCorollaries
universe u
variable {n : ℕ} {θ : unitInterval → Matrix (Fin n) (Fin n) ℝ} {B : Type u} [CStarAlgebra B]
  {A : unitInterval → Type u} [∀ t, CStarAlgebra (A t)] {ev : ∀ t, B →⋆ₐ[ℂ] A t}

/-- Fiber evaluation $K_0$-isomorphism $K_0(B) \simeq_+ K_0(A_t)$ for a continuous $[0, 1]$-bundle
of noncommutative tori. -/
noncomputable def elpwFiberEvalEquiv
    (hbundle : IsNoncommutativeTorusBundle θ B A ev) (t : unitInterval) :
    StarProjection.OrderedK0 B ≃+ StarProjection.OrderedK0 (A t) :=
  AddEquiv.ofBijective (StarProjection.OrderedK0.map (ev t))
    (elpw_noncommutativeTorus_bundle_k0_bijective hbundle t)

/-- Pointwise evaluation of `CStarAlgebra.elpwFiberEvalEquiv`. -/
@[simp]
theorem elpwFiberEvalEquiv_apply (hbundle : IsNoncommutativeTorusBundle θ B A ev)
    (t : unitInterval) (g : StarProjection.OrderedK0 B) :
    elpwFiberEvalEquiv hbundle t g = StarProjection.OrderedK0.map (ev t) g := rfl

/-- Canonical ELPW parallel transport $K_0(A_{t_0}) \simeq_+ K_0(A_{t_1})$ along a bundle. -/
noncomputable def elpwParallelTransport (hbundle : IsNoncommutativeTorusBundle θ B A ev)
    (t₀ t₁ : unitInterval) : StarProjection.OrderedK0 (A t₀) ≃+ StarProjection.OrderedK0 (A t₁) :=
  (elpwFiberEvalEquiv hbundle t₀).symm.trans (elpwFiberEvalEquiv hbundle t₁)

/-- Parallel transport maps the evaluation of a global $K_0$-class at $t_0$ to that at $t_1$. -/
@[simp]
theorem elpwParallelTransport_apply_ev (hbundle : IsNoncommutativeTorusBundle θ B A ev)
    (t₀ t₁ : unitInterval) (g : StarProjection.OrderedK0 B) :
    elpwParallelTransport hbundle t₀ t₁ (StarProjection.OrderedK0.map (ev t₀) g) =
      StarProjection.OrderedK0.map (ev t₁) g := by
  change (elpwFiberEvalEquiv hbundle t₁)
    ((elpwFiberEvalEquiv hbundle t₀).symm ((elpwFiberEvalEquiv hbundle t₀) g)) = _
  rw [AddEquiv.symm_apply_apply, elpwFiberEvalEquiv_apply]

/-- ELPW parallel transport preserves the distinguished $K_0$-unit class $[1]_0$. -/
@[simp]
theorem elpwParallelTransport_k0Unit (hbundle : IsNoncommutativeTorusBundle θ B A ev)
    (t₀ t₁ : unitInterval) :
    elpwParallelTransport hbundle t₀ t₁ (StarProjection.k0Unit (A t₀)) =
      StarProjection.k0Unit (A t₁) := by
  rw [← StarProjection.OrderedK0.map_k0Unit (ev t₀), elpwParallelTransport_apply_ev,
    StarProjection.OrderedK0.map_k0Unit (ev t₁)]

/-- Reflexivity of ELPW parallel transport. -/
@[simp]
theorem elpwParallelTransport_refl (hbundle : IsNoncommutativeTorusBundle θ B A ev)
    (t : unitInterval) :
    elpwParallelTransport hbundle t t = AddEquiv.refl (StarProjection.OrderedK0 (A t)) :=
  AddEquiv.ext fun x ↦ AddEquiv.apply_symm_apply (elpwFiberEvalEquiv hbundle t) x

/-- Symmetry (inversion) of ELPW parallel transport. -/
@[simp]
theorem elpwParallelTransport_symm (hbundle : IsNoncommutativeTorusBundle θ B A ev)
    (t₀ t₁ : unitInterval) :
    (elpwParallelTransport hbundle t₀ t₁).symm = elpwParallelTransport hbundle t₁ t₀ := rfl

/-- Transitivity (composition) of ELPW parallel transport. -/
@[simp]
theorem elpwParallelTransport_trans (hbundle : IsNoncommutativeTorusBundle θ B A ev)
    (t₀ t₁ t₂ : unitInterval) :
    (elpwParallelTransport hbundle t₀ t₁).trans (elpwParallelTransport hbundle t₁ t₂) =
      elpwParallelTransport hbundle t₀ t₂ := by
  ext x
  change (elpwFiberEvalEquiv hbundle t₂) ((elpwFiberEvalEquiv hbundle t₁).symm
    ((elpwFiberEvalEquiv hbundle t₁) ((elpwFiberEvalEquiv hbundle t₀).symm x))) = _
  rw [AddEquiv.symm_apply_apply]; rfl

/-- Three-way `List.TFAE` transferring a $\mathbb{Z}$-basis between $K_0(B)$ and any two fibers
$K_0(A_{t_0})$, $K_0(A_{t_1})$ of a continuous noncommutative torus bundle. -/
theorem elpw_basis_transfer_tfae (hbundle : IsNoncommutativeTorusBundle θ B A ev)
    {ι : Type*} (b : ι → StarProjection.OrderedK0 B) (t₀ t₁ : unitInterval) :
    List.TFAE
      [LinearIndependent ℤ b ∧ Submodule.span ℤ (Set.range b) = ⊤,
       LinearIndependent ℤ (fun i ↦ StarProjection.OrderedK0.map (ev t₀) (b i)) ∧
         Submodule.span ℤ (Set.range fun i ↦ StarProjection.OrderedK0.map (ev t₀) (b i)) = ⊤,
       LinearIndependent ℤ (fun i ↦ StarProjection.OrderedK0.map (ev t₁) (b i)) ∧
         Submodule.span ℤ (Set.range fun i ↦ StarProjection.OrderedK0.map (ev t₁) (b i)) = ⊤] := by
  tfae_have 1 ↔ 2 := (and_congr (addEquiv_linearIndependent_iff (elpwFiberEvalEquiv hbundle t₀) b)
    (addEquiv_span_range_eq_top_iff (elpwFiberEvalEquiv hbundle t₀) b)).symm
  tfae_have 1 ↔ 3 := (and_congr (addEquiv_linearIndependent_iff (elpwFiberEvalEquiv hbundle t₁) b)
    (addEquiv_span_range_eq_top_iff (elpwFiberEvalEquiv hbundle t₁) b)).symm
  tfae_finish

/-- Three-way `List.TFAE` transferring $\mathbb{Z}$-spanning between $K_0(B)$ and any two fibers
$K_0(A_{t_0})$, $K_0(A_{t_1})$ of a continuous noncommutative torus bundle. -/
theorem elpw_span_transfer_tfae (hbundle : IsNoncommutativeTorusBundle θ B A ev)
    {ι : Type*} (b : ι → StarProjection.OrderedK0 B) (t₀ t₁ : unitInterval) :
    List.TFAE
      [Submodule.span ℤ (Set.range b) = ⊤,
       Submodule.span ℤ (Set.range fun i ↦ StarProjection.OrderedK0.map (ev t₀) (b i)) = ⊤,
       Submodule.span ℤ (Set.range fun i ↦ StarProjection.OrderedK0.map (ev t₁) (b i)) = ⊤] := by
  tfae_have 1 ↔ 2 := (addEquiv_span_range_eq_top_iff (elpwFiberEvalEquiv hbundle t₀) b).symm
  tfae_have 1 ↔ 3 := (addEquiv_span_range_eq_top_iff (elpwFiberEvalEquiv hbundle t₁) b).symm
  tfae_finish
end ELPWCorollaries

section ElliottCorollaries
universe u
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma mem_subPfaffianRange_iff_exists_sum {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (r : ℝ) :
    r ∈ hθ.subPfaffianRange ↔
      ∃ c : {s : Finset (Fin n) // Even s.card} → ℤ,
        ∑ s : {s : Finset (Fin n) // Even s.card}, c s • hθ.principalSubPfaffian s.1 s.2 = r := by
  let I := {s : Finset (Fin n) // Even s.card}
  let p : I → ℝ := fun s ↦ hθ.principalSubPfaffian s.1 s.2
  have hset :
      {x : ℝ | ∃ (s : Finset (Fin n)) (hs : Even s.card), x = hθ.principalSubPfaffian s hs} =
        Set.range p := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_range, p]
    exact ⟨fun ⟨s, hs, hx⟩ ↦ ⟨⟨s, hs⟩, hx.symm⟩, fun ⟨⟨s, hs⟩, hx⟩ ↦ ⟨s, hs, hx.symm⟩⟩
  rw [Matrix.IsAlternating.subPfaffianRange_def, hset, ← Submodule.span_int_eq_addSubgroupClosure]
  exact Submodule.mem_span_range_iff_exists_fun ℤ

/-- Free abelian rank isomorphism $K_0(A_\theta) \simeq_+ \mathbb{Z}^{2^{n-1}}$ for $n \ge 1$. -/
theorem elliott_k0_equiv_fin_two_pow {n : ℕ} (hn : 1 ≤ n) {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (hA : IsNoncommutativeTorus θ A) :
    Nonempty (StarProjection.OrderedK0 A ≃+ (Fin (2 ^ (n - 1)) → ℤ)) := by
  obtain ⟨⟨e⟩, _⟩ := elliott_noncommutativeTorus_k0_and_trace_range hθ hA
  let σ := Finset.evenFinsetEquivFin hn
  exact ⟨e.trans ⟨⟨fun f i ↦ f (σ.symm i), fun g s ↦ g (σ s),
    fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩, fun _ _ ↦ rfl⟩⟩

/-- When the principal sub-Pfaffians of $\theta$ are $\mathbb{Z}$-linearly independent, the
$K_0$-trace homomorphism $K_0(\tau) : K_0(A_\theta) \to \mathbb{R}$ is injective. -/
theorem elliott_k0TraceHom_injective_of_linearIndependent_subPfaffian
    {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating) (hA : IsNoncommutativeTorus θ A)
    {u : Fin n → unitary A} (hu : IsTwistedUnitaryFamily θ u)
    {τ : A →ₚ[ℂ] ℂ} (hτ : IsCanonicalTorusTrace u τ)
    (hli : LinearIndependent ℤ
      (fun s : {s : Finset (Fin n) // Even s.card} ↦ hθ.principalSubPfaffian s.1 s.2)) :
    Function.Injective hτ.1.k0TraceHom := by
  let I := {s : Finset (Fin n) // Even s.card}
  obtain ⟨⟨e⟩, hrange_all⟩ := elliott_noncommutativeTorus_k0_and_trace_range hθ hA
  have hrange : AddMonoidHom.range hτ.1.k0TraceHom = hθ.subPfaffianRange := hrange_all u hu τ hτ
  let L : (I → ℤ) →ₗ[ℤ] ℝ :=
    { toFun := fun c ↦ ∑ s : I, c s • hθ.principalSubPfaffian s.1 s.2,
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib],
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    exact fun c hc ↦ funext (Fintype.linearIndependent_iff.mp hli c hc)
  let LtoSub : (I → ℤ) →+ hθ.subPfaffianRange :=
    ⟨⟨fun c ↦ ⟨L c, (mem_subPfaffianRange_iff_exists_sum hθ (L c)).mpr ⟨c, rfl⟩⟩,
      Subtype.ext (map_zero L)⟩, fun c₁ c₂ ↦ Subtype.ext (map_add L c₁ c₂)⟩
  let eSub : (I → ℤ) ≃+ hθ.subPfaffianRange := AddEquiv.ofBijective LtoSub
    ⟨fun _ _ h ↦ hL_inj (congrArg Subtype.val h), fun ⟨r, hr⟩ ↦
      let ⟨c, hc⟩ := (mem_subPfaffianRange_iff_exists_sum hθ r).mp hr; ⟨c, Subtype.ext hc⟩⟩
  let τSub : StarProjection.OrderedK0 A →+ hθ.subPfaffianRange :=
    ⟨⟨fun g ↦ ⟨hτ.1.k0TraceHom g, hrange ▸ AddMonoidHom.mem_range.mpr ⟨g, rfl⟩⟩,
      Subtype.ext (map_zero hτ.1.k0TraceHom)⟩,
      fun g₁ g₂ ↦ Subtype.ext (map_add hτ.1.k0TraceHom g₁ g₂)⟩
  have hτSub_surj : Function.Surjective τSub := fun ⟨r, hr⟩ ↦ by
    obtain ⟨g, hg⟩ := AddMonoidHom.mem_range.mp (hrange.symm ▸ hr); exact ⟨g, Subtype.ext hg⟩
  let endom : (I → ℤ) →ₗ[ℤ] (I → ℤ) :=
    (eSub.symm.toAddMonoidHom.comp (τSub.comp e.symm.toAddMonoidHom)).toIntLinearMap
  have hendom_inj := IsNoetherian.injective_of_surjective_endomorphism endom
    (eSub.symm.surjective.comp (hτSub_surj.comp e.symm.surjective))
  intro g₁ g₂ hg
  have he_eq : endom (e g₁) = endom (e g₂) := by
    change eSub.symm (τSub (e.symm (e g₁))) = eSub.symm (τSub (e.symm (e g₂)))
    rw [e.symm_apply_apply, e.symm_apply_apply]; exact congrArg eSub.symm (Subtype.ext hg)
  exact e.injective (hendom_inj he_eq)

/-- **Automatic $\mathbb{Z}$-basis criterion from sub-Pfaffian traces:** when the principal
sub-Pfaffians of $\theta$ are $\mathbb{Z}$-linearly independent, any family of $K_0$-classes in
$A_\theta$ whose canonical traces match the principal sub-Pfaffians forms a $\mathbb{Z}$-basis. -/
theorem elliott_isBasis_of_subPfaffian_traces
    {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating) (hA : IsNoncommutativeTorus θ A)
    {u : Fin n → unitary A} (hu : IsTwistedUnitaryFamily θ u)
    {τ : A →ₚ[ℂ] ℂ} (hτ : IsCanonicalTorusTrace u τ)
    (hli : LinearIndependent ℤ
      (fun s : {s : Finset (Fin n) // Even s.card} ↦ hθ.principalSubPfaffian s.1 s.2))
    (b : {s : Finset (Fin n) // Even s.card} → StarProjection.OrderedK0 A)
    (hb : ∀ s : {s : Finset (Fin n) // Even s.card},
      hτ.1.k0TraceHom (b s) = hθ.principalSubPfaffian s.1 s.2) :
    LinearIndependent ℤ b ∧ Submodule.span ℤ (Set.range b) = ⊤ := by
  let I := {s : Finset (Fin n) // Even s.card}
  have hinj := elliott_k0TraceHom_injective_of_linearIndependent_subPfaffian hθ hA hu hτ hli
  have hrange : AddMonoidHom.range hτ.1.k0TraceHom = hθ.subPfaffianRange :=
    (elliott_noncommutativeTorus_k0_and_trace_range hθ hA).2 u hu τ hτ
  refine ⟨Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_, eq_top_iff.mpr fun g _ ↦ ?_⟩
  · have hsum : ∑ s : I, c s • hθ.principalSubPfaffian s.1 s.2 = 0 := by
      have hmap := congrArg hτ.1.k0TraceHom hc
      rw [map_sum, map_zero] at hmap; simpa only [map_zsmul, hb] using hmap
    exact Fintype.linearIndependent_iff.mp hli c hsum
  · have hmem : hτ.1.k0TraceHom g ∈ hθ.subPfaffianRange :=
      hrange ▸ AddMonoidHom.mem_range.mpr ⟨g, rfl⟩
    obtain ⟨c, hc⟩ := (mem_subPfaffianRange_iff_exists_sum hθ (hτ.1.k0TraceHom g)).mp hmem
    have hg_eq : ∑ s : I, c s • b s = g :=
      hinj (by rw [map_sum]; simpa only [map_zsmul, hb] using hc)
    rw [← hg_eq]
    exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ (c s) (Submodule.subset_span ⟨s, rfl⟩)

/-- Explicit canonical trace ranges for low-dimensional noncommutative tori $A_\theta$ in
dimensions $n = 2, 3, 4$:
- $n = 2$: $\mathbb{Z} + \mathbb{Z}\,\theta_{01}$,
- $n = 3$: $\mathbb{Z} + \mathbb{Z}\,\theta_{01} + \mathbb{Z}\,\theta_{02} +
  \mathbb{Z}\,\theta_{12}$,
- $n = 4$: generated by $1$, the six entries $\theta_{ij}$ ($i < j$), and
  $\theta_{01}\theta_{23} - \theta_{02}\theta_{13} + \theta_{03}\theta_{12}$. -/
theorem elliott_trace_range_low_dim :
    (∀ {θ : Matrix (Fin 2) (Fin 2) ℝ}, θ.IsAlternating →
        ∀ {u : Fin 2 → unitary A}, IsTwistedUnitaryFamily θ u →
        ∀ {τ : A →ₚ[ℂ] ℂ} (hτ : IsCanonicalTorusTrace u τ),
        IsNoncommutativeTorus θ A →
        AddMonoidHom.range hτ.1.k0TraceHom = AddSubgroup.closure {(1 : ℝ), θ 0 1}) ∧
    (∀ {θ : Matrix (Fin 3) (Fin 3) ℝ}, θ.IsAlternating →
        ∀ {u : Fin 3 → unitary A}, IsTwistedUnitaryFamily θ u →
        ∀ {τ : A →ₚ[ℂ] ℂ} (hτ : IsCanonicalTorusTrace u τ),
        IsNoncommutativeTorus θ A →
        AddMonoidHom.range hτ.1.k0TraceHom =
          AddSubgroup.closure {(1 : ℝ), θ 0 1, θ 0 2, θ 1 2}) ∧
    (∀ {θ : Matrix (Fin 4) (Fin 4) ℝ}, θ.IsAlternating →
        ∀ {u : Fin 4 → unitary A}, IsTwistedUnitaryFamily θ u →
        ∀ {τ : A →ₚ[ℂ] ℂ} (hτ : IsCanonicalTorusTrace u τ),
        IsNoncommutativeTorus θ A →
        AddMonoidHom.range hτ.1.k0TraceHom =
          AddSubgroup.closure
            {(1 : ℝ), θ 0 1, θ 0 2, θ 0 3, θ 1 2, θ 1 3, θ 2 3,
              θ 0 1 * θ 2 3 - θ 0 2 * θ 1 3 + θ 0 3 * θ 1 2}) :=
  ⟨fun {_} hθ {_} hu {_} hτ hA ↦
      ((elliott_noncommutativeTorus_k0_and_trace_range hθ hA).2 _ hu _ hτ).trans
        hθ.subPfaffianRange_fin_two,
   fun {_} hθ {_} hu {_} hτ hA ↦
      ((elliott_noncommutativeTorus_k0_and_trace_range hθ hA).2 _ hu _ hτ).trans
        hθ.subPfaffianRange_fin_three,
   fun {_} hθ {_} hu {_} hτ hA ↦
      ((elliott_noncommutativeTorus_k0_and_trace_range hθ hA).2 _ hu _ hτ).trans
        hθ.subPfaffianRange_fin_four⟩

end ElliottCorollaries
end NoncommutativeTorusCorollaries
end CStarAlgebra
