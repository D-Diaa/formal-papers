module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Function

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Nat.Nth

/-!
# Infinite Tuple Subsequence Extraction and Two-Color Ramsey Theory

This module develops domain-agnostic infinite subsequence extraction for sequences of tuples and
the finite-color and two-color Infinite Ramsey Theorems for pairs on `ℕ`, proved under standard
Lean axioms:

1. **Single-sequence constant-or-injective extraction**: every sequence `f : ℕ → α` admits a
   strictly increasing subsequence `σ : ℕ → ℕ` along which `f ∘ σ` is either constant or injective
   (`PaperLib.Nat.exists_strictMono_const_or_injective`), yielding constant subsequences into
   finite targets (`PaperLib.Nat.exists_strictMono_const_of_finite`) and the singleton-or-infinite
   range dichotomy (`PaperLib.Nat.exists_strictMono_range_singleton_or_infinite`).
2. **Pairwise column-disjointness extraction**: every pair of injective sequences `f g : ℕ → α`
   (and hence every pair of arbitrary sequences `f g : ℕ → α`) admits a strictly increasing
   subsequence `σ : ℕ → ℕ` along which `f ∘ σ` and `g ∘ σ` either agree pointwise or have disjoint
   ranges (`PaperLib.Nat.exists_strictMono_eq_or_disjoint_range_of_injective`,
   `PaperLib.Nat.exists_strictMono_eq_or_disjoint_range`).
3. **Simultaneous tuple column extraction**: for any finite index type `ι` (and in particular
   `Fin n`), any sequence of tuples `d : ℕ → ι → α` admits a single strictly increasing subsequence
   `σ : ℕ → ℕ` along which every column is constant or injective and every pair of columns is
   either pointwise equal or range-disjoint (`PaperLib.Nat.exists_strictMono_columns_dichotomy`,
   `PaperLib.Nat.exists_strictMono_fin_columns_dichotomy`,
   `PaperLib.Nat.exists_strictMono_column_range_dichotomy`).
4. **Finite-color and two-color Infinite Ramsey Theorem on `ℕ`**: left-stabilized subsequence
   extraction (`PaperLib.Nat.exists_strictMono_left_monochromatic`), monochromatic upper-triangular
   pair extraction for finite palettes (`PaperLib.Nat.exists_strictMono_monochromatic_pairs`),
   distinct-pair extraction for symmetric colorings
   (`PaperLib.Nat.exists_strictMono_monochromatic_ne_of_symm`), and the two-color `Bool` and
   `Prop` specializations (`PaperLib.Nat.exists_strictMono_monochromatic_pairs_bool`,
   `PaperLib.Nat.exists_strictMono_monochromatic_pairs_prop`).
5. **Sharpness and separation witnesses**: infinite-palette counterexamples showing `[Finite γ]`
   cannot be dropped (`PaperLib.Nat.not_exists_strictMono_monochromatic_pairs_prod`,
   `PaperLib.Nat.not_exists_strictMono_monochromatic_pairs_fst`), asymmetry obstruction for `i ≠ j`
   (`PaperLib.Nat.not_exists_strictMono_monochromatic_ne_pairs_bool`), and concrete `3`-tuple
   separation and realization on `PaperLib.Nat.alternatingThreeTuple`.

## Main definitions

- `PaperLib.Nat.alternatingThreeTuple`: concrete `3`-tuple sequence `i ↦ (i % 2, i, ...)`
  combining a two-valued periodic column, an injective column, and an alternating hybrid column.

## Main results

- `PaperLib.Nat.exists_strictMono_const_or_injective`,
  `PaperLib.Nat.exists_strictMono_const_of_finite`,
  `PaperLib.Nat.exists_strictMono_range_singleton_or_infinite`: constant-or-injective subsequence
  extraction for a single sequence `ℕ → α` and range corollaries.
- `PaperLib.Nat.exists_strictMono_eq_or_disjoint_range_of_injective`,
  `PaperLib.Nat.exists_strictMono_eq_or_disjoint_range`: pointwise-equal or range-disjoint
  subsequence extraction for pairs of sequences `ℕ → α`.
- `PaperLib.Nat.exists_strictMono_columns_dichotomy`,
  `PaperLib.Nat.exists_strictMono_fin_columns_dichotomy`,
  `PaperLib.Nat.exists_strictMono_column_range_dichotomy`: simultaneous column dichotomy and range
  classification for sequences of finite tuples.
- `PaperLib.Nat.exists_strictMono_left_monochromatic`,
  `PaperLib.Nat.exists_strictMono_monochromatic_pairs`,
  `PaperLib.Nat.exists_strictMono_monochromatic_ne_of_symm`,
  `PaperLib.Nat.exists_strictMono_monochromatic_pairs_bool`,
  `PaperLib.Nat.exists_strictMono_monochromatic_pairs_prop`: finite-color and two-color Infinite
  Ramsey Theorems for pairs on `ℕ`.
- `PaperLib.Nat.not_exists_strictMono_monochromatic_pairs_prod`,
  `PaperLib.Nat.not_exists_strictMono_monochromatic_pairs_fst`,
  `PaperLib.Nat.not_exists_strictMono_monochromatic_ne_pairs_bool`,
  `PaperLib.Nat.alternatingThreeTuple_def`, `PaperLib.Nat.alternatingThreeTuple_zero`,
  `PaperLib.Nat.alternatingThreeTuple_one`, `PaperLib.Nat.alternatingThreeTuple_two`,
  `PaperLib.Nat.not_const_and_not_injective_alternatingThreeTuple_zero`,
  `PaperLib.Nat.not_const_and_not_injective_alternatingThreeTuple_two`,
  `PaperLib.Nat.not_eq_and_not_disjoint_alternatingThreeTuple_one_two`,
  `PaperLib.Nat.alternatingThreeTuple_even_pos_columns`,
  `PaperLib.Nat.exists_strictMono_alternatingThreeTuple_dichotomy`: sharpness and `3`-tuple
  separation witnesses proved under standard Lean axioms.

## References

- Frank P. Ramsey, *On a Problem of Formal Logic*, Proc. London Math. Soc. **s2-30** (1930),
  no. 1, 264–286, `doi:10.1112/plms/s2-30.1.264`.
- Ronald L. Graham, Bruce L. Rothschild, and Joel H. Spencer, *Ramsey Theory*, 2nd ed., John Wiley
  & Sons, New York, 1990, `ISBN 0-471-50046-1`.
- Béla Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors, and Combinatorial
  Probability*, Cambridge University Press, 1986, `ISBN 0-521-33703-8`.
- Reinhard Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics, vol. 173, Springer,
  2025, `doi:10.1007/978-3-662-70107-2`.
-/

public section

namespace PaperLib.Nat

/-! ### 1. Finite-Exclusion Subsequence Builder and Single-Sequence Extraction -/

private noncomputable def avoidStep {P : ℕ → Prop} {R : ℕ → ℕ → Prop}
    (hP : {n : ℕ | ¬ P n}.Finite) (hR : ∀ m : ℕ, {n : ℕ | ¬ R m n}.Finite)
    (F : Finset ℕ) : ℕ :=
  have hbad : ({n : ℕ | ¬ P n} ∪
      ⋃ m ∈ (F : Set ℕ), ({n : ℕ | ¬ R m n} ∪ (Finset.range (m + 1) : Set ℕ))).Finite :=
    hP.union <| F.finite_toSet.biUnion fun m _ ↦ (hR m).union (Finset.range (m + 1)).finite_toSet
  hbad.infinite_compl.nonempty.some

private lemma avoidStep_spec {P : ℕ → Prop} {R : ℕ → ℕ → Prop}
    (hP : {n : ℕ | ¬ P n}.Finite) (hR : ∀ m : ℕ, {n : ℕ | ¬ R m n}.Finite)
    (F : Finset ℕ) :
    P (avoidStep hP hR F) ∧
      ∀ m ∈ F, R m (avoidStep hP hR F) ∧ m < avoidStep hP hR F := by
  have hbad : ({n : ℕ | ¬ P n} ∪
      ⋃ m ∈ (F : Set ℕ), ({n : ℕ | ¬ R m n} ∪ (Finset.range (m + 1) : Set ℕ))).Finite :=
    hP.union <| F.finite_toSet.biUnion fun m _ ↦ (hR m).union (Finset.range (m + 1)).finite_toSet
  have hmem : avoidStep hP hR F ∈ ({n : ℕ | ¬ P n} ∪
      ⋃ m ∈ (F : Set ℕ), ({n : ℕ | ¬ R m n} ∪ (Finset.range (m + 1) : Set ℕ)))ᶜ :=
    hbad.infinite_compl.nonempty.some_mem
  rw [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion₂] at hmem
  push Not at hmem
  obtain ⟨hPn, hall⟩ := hmem
  rw [Set.mem_ofPred_eq, not_not] at hPn
  refine ⟨hPn, fun m hmF ↦ ?_⟩
  have hm := hall m hmF
  rw [Set.mem_union] at hm
  push Not at hm
  obtain ⟨hRmn, hgt⟩ := hm
  rw [Set.mem_ofPred_eq, not_not] at hRmn
  rw [Finset.mem_coe, Finset.mem_range, not_lt] at hgt
  exact ⟨hRmn, hgt⟩

private def iterFinset (step : Finset ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | k + 1 => insert (step (iterFinset step k)) (iterFinset step k)

private lemma step_mem_iterFinset (step : Finset ℕ → ℕ) {i k : ℕ} (hik : i < k) :
    step (iterFinset step i) ∈ iterFinset step k := by
  induction k with
  | zero => exact absurd hik (_root_.Nat.not_lt_zero i)
  | succ k ih =>
    obtain rfl | hlt := _root_.Nat.eq_or_lt_of_le (_root_.Nat.le_of_lt_succ hik)
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (ih hlt)

private lemma exists_strictMono_of_finite_bad {P : ℕ → Prop} {R : ℕ → ℕ → Prop}
    (hP : {n : ℕ | ¬ P n}.Finite) (hR : ∀ m : ℕ, {n : ℕ | ¬ R m n}.Finite) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ (∀ k : ℕ, P (σ k)) ∧ ∀ ⦃i k : ℕ⦄, i < k → R (σ i) (σ k) := by
  let step : Finset ℕ → ℕ := avoidStep hP hR
  let σ : ℕ → ℕ := fun k ↦ step (iterFinset step k)
  refine ⟨σ, fun i k hik ↦ ?_, fun k ↦ (avoidStep_spec hP hR (iterFinset step k)).1,
    fun i k hik ↦ ?_⟩
  · exact ((avoidStep_spec hP hR (iterFinset step k)).2 (σ i) (step_mem_iterFinset step hik)).2
  · exact ((avoidStep_spec hP hR (iterFinset step k)).2 (σ i) (step_mem_iterFinset step hik)).1

/-- Every sequence `f : ℕ → α` admits a strictly increasing subsequence `σ : ℕ → ℕ` along which
`f ∘ σ` is either constant or injective. -/
theorem exists_strictMono_const_or_injective {α : Type*} (f : ℕ → α) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ((∃ c : α, ∀ i, f (σ i) = c) ∨ Function.Injective (f ∘ σ)) := by
  classical
  by_cases hex : ∃ c : α, (Set.ofPred fun n ↦ f n = c).Infinite
  · obtain ⟨c, hc⟩ := hex
    exact ⟨_root_.Nat.nth (fun n ↦ f n = c), _root_.Nat.nth_strictMono hc,
      Or.inl ⟨c, _root_.Nat.nth_mem_of_infinite hc⟩⟩
  · push Not at hex
    obtain ⟨σ, hσ, -, hne⟩ := exists_strictMono_of_finite_bad (P := fun _ ↦ True)
      (R := fun m n ↦ f m ≠ f n) (by simp) (fun m ↦ by simpa [eq_comm] using hex (f m))
    refine ⟨σ, hσ, Or.inr fun i k hik ↦ ?_⟩
    rcases lt_trichotomy i k with hlt | rfl | hgt
    · exact absurd hik (hne hlt)
    · rfl
    · exact absurd hik.symm (hne hgt)

/-- Every sequence `f : ℕ → γ` into a finite type `γ` admits a strictly increasing subsequence
along which `f` is constant. -/
theorem exists_strictMono_const_of_finite {γ : Type*} [Finite γ] (f : ℕ → γ) :
    ∃ (σ : ℕ → ℕ) (b : γ), StrictMono σ ∧ ∀ i : ℕ, f (σ i) = b := by
  obtain ⟨σ, hσ, ⟨b, hb⟩ | hinj⟩ := exists_strictMono_const_or_injective f
  · exact ⟨σ, b, hσ, hb⟩
  · exact False.elim (not_injective_infinite_finite (f ∘ σ) hinj)

/-- Every sequence `f : ℕ → α` admits a strictly increasing subsequence `σ : ℕ → ℕ` whose range
`Set.range (f ∘ σ)` is either a singleton or infinite. -/
theorem exists_strictMono_range_singleton_or_infinite {α : Type*} (f : ℕ → α) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ c : α, Set.range (f ∘ σ) = {c}) ∨ (Set.range (f ∘ σ)).Infinite) := by
  obtain ⟨σ, hσ, ⟨c, hc⟩ | hinj⟩ := exists_strictMono_const_or_injective f
  · refine ⟨σ, hσ, Or.inl ⟨c, Set.ext fun x ↦ ⟨?_, ?_⟩⟩⟩
    · rintro ⟨i, rfl⟩
      exact Set.mem_singleton_iff.mpr (hc i)
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      exact ⟨0, (hc 0).trans hx.symm⟩
  · exact ⟨σ, hσ, Or.inr (Set.infinite_range_of_injective hinj)⟩

/-! ### 2. Pairwise Column-Disjointness Extraction -/

/-- Given two injective sequences `f g : ℕ → α`, there exists a strictly increasing subsequence
`σ : ℕ → ℕ` such that `f ∘ σ` and `g ∘ σ` are either pointwise equal or have disjoint ranges. -/
theorem exists_strictMono_eq_or_disjoint_range_of_injective {α : Type*} {f g : ℕ → α}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∀ i, f (σ i) = g (σ i)) ∨ Disjoint (Set.range (f ∘ σ)) (Set.range (g ∘ σ))) := by
  classical
  by_cases hinf : (Set.ofPred fun n ↦ f n = g n).Infinite
  · exact ⟨_root_.Nat.nth (fun n ↦ f n = g n), _root_.Nat.nth_strictMono hinf,
      Or.inl (_root_.Nat.nth_mem_of_infinite hinf)⟩
  · have hP : {n : ℕ | ¬ f n ≠ g n}.Finite := by
      simpa using Set.not_infinite.mp hinf
    have hR : ∀ m : ℕ, {n : ℕ | ¬ (f n ≠ g m ∧ g n ≠ f m)}.Finite := by
      intro m
      have hsub : {n : ℕ | ¬ (f n ≠ g m ∧ g n ≠ f m)} ⊆
          f ⁻¹' {g m} ∪ g ⁻¹' {f m} := by
        intro n hn
        rw [Set.mem_ofPred_eq] at hn
        push Not at hn
        by_cases hfg : f n = g m
        · exact Or.inl hfg
        · exact Or.inr (hn hfg)
      exact ((Set.subsingleton_singleton.preimage hf).finite.union
        (Set.subsingleton_singleton.preimage hg).finite).subset hsub
    obtain ⟨σ, hσ, hdiag, hoff⟩ := exists_strictMono_of_finite_bad hP hR
    refine ⟨σ, hσ, Or.inr (Set.disjoint_left.mpr ?_)⟩
    rintro x ⟨i, rfl⟩ ⟨j, hj⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hoff hij).2 hj
    · exact hdiag i hj.symm
    · exact (hoff hji).1 hj.symm

private lemma exists_strictMono_disjoint_of_const_of_injective {α : Type*} {f g : ℕ → α} {c : α}
    (hf : ∀ i, f i = c) (hg : Function.Injective g) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Disjoint (Set.range (f ∘ σ)) (Set.range (g ∘ σ)) := by
  classical
  by_cases hex : ∃ k₀ : ℕ, g k₀ = c
  · obtain ⟨k₀, hk₀⟩ := hex
    refine ⟨fun i ↦ i + (k₀ + 1), fun i j hij ↦ _root_.Nat.add_lt_add_right hij (k₀ + 1),
      Set.disjoint_left.mpr ?_⟩
    rintro x ⟨i, rfl⟩ ⟨j, hj⟩
    have hxc : f (i + (k₀ + 1)) = c := hf (i + (k₀ + 1))
    have hgk : g (j + (k₀ + 1)) = g k₀ := by
      change g (j + (k₀ + 1)) = f (i + (k₀ + 1)) at hj
      rw [hj, hxc, hk₀]
    have hne : j + (k₀ + 1) ≠ k₀ := by omega
    exact hne (hg hgk)
  · push Not at hex
    refine ⟨id, strictMono_id, Set.disjoint_left.mpr ?_⟩
    rintro x ⟨i, rfl⟩ ⟨j, hj⟩
    change g j = f i at hj
    exact hex j (hj.trans (hf i))

/-- Given any two sequences `f g : ℕ → α`, there exists a strictly increasing subsequence
`σ : ℕ → ℕ` such that `f ∘ σ` and `g ∘ σ` are either pointwise equal or have disjoint ranges. -/
theorem exists_strictMono_eq_or_disjoint_range {α : Type*} (f g : ℕ → α) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∀ i, f (σ i) = g (σ i)) ∨ Disjoint (Set.range (f ∘ σ)) (Set.range (g ∘ σ))) := by
  classical
  obtain ⟨σ₁, hσ₁, h₁⟩ := exists_strictMono_const_or_injective f
  obtain ⟨σ₂, hσ₂, h₂⟩ := exists_strictMono_const_or_injective (g ∘ σ₁)
  let τ : ℕ → ℕ := σ₁ ∘ σ₂
  have hτ : StrictMono τ := hσ₁.comp hσ₂
  rcases h₁ with ⟨c₁, hc₁⟩ | hinj₁
  · have hfτ : ∀ i, (f ∘ τ) i = c₁ := fun i ↦ hc₁ (σ₂ i)
    rcases h₂ with ⟨c₂, hc₂⟩ | hinj₂
    · by_cases hcc : c₁ = c₂
      · exact ⟨τ, hτ, Or.inl fun i ↦ (hfτ i).trans (hcc.trans (hc₂ i).symm)⟩
      · refine ⟨τ, hτ, Or.inr (Set.disjoint_left.mpr ?_)⟩
        rintro x ⟨i, rfl⟩ ⟨j, hj⟩
        exact hcc ((hfτ i).symm.trans (hj.symm.trans (hc₂ j)))
    · obtain ⟨σ₃, hσ₃, hdisj⟩ := exists_strictMono_disjoint_of_const_of_injective hfτ hinj₂
      exact ⟨τ ∘ σ₃, hτ.comp hσ₃, Or.inr hdisj⟩
  · have hinj₁' : Function.Injective (f ∘ τ) := hinj₁.comp hσ₂.injective
    rcases h₂ with ⟨c₂, hc₂⟩ | hinj₂
    · obtain ⟨σ₃, hσ₃, hdisj⟩ :=
        exists_strictMono_disjoint_of_const_of_injective (f := g ∘ τ) hc₂ hinj₁'
      exact ⟨τ ∘ σ₃, hτ.comp hσ₃, Or.inr hdisj.symm⟩
    · obtain ⟨σ₃, hσ₃, h₃⟩ := exists_strictMono_eq_or_disjoint_range_of_injective hinj₁' hinj₂
      exact ⟨τ ∘ σ₃, hτ.comp hσ₃, h₃⟩

/-! ### 3. Full Tuple Column Extraction Theorem -/

private lemma exists_strictMono_forall_fin {n : ℕ} {Q : Fin n → (ℕ → ℕ) → Prop}
    (hhered : ∀ (j : Fin n) ⦃σ ρ : ℕ → ℕ⦄, StrictMono ρ → Q j σ → Q j (σ ∘ ρ))
    (hextr : ∀ (j : Fin n) ⦃σ : ℕ → ℕ⦄, StrictMono σ → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Q j (σ ∘ ρ)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j : Fin n, Q j σ := by
  induction n with
  | zero => exact ⟨id, strictMono_id, fun j ↦ j.elim0⟩
  | succ n ih =>
    obtain ⟨σ₀, hσ₀, hQ₀⟩ := ih (Q := fun j ↦ Q j.castSucc)
      (fun j _ _ hρ hQ ↦ hhered j.castSucc hρ hQ)
      (fun j _ hσ ↦ hextr j.castSucc hσ)
    obtain ⟨ρ, hρ, hlast⟩ := hextr (Fin.last n) hσ₀
    refine ⟨σ₀ ∘ ρ, hσ₀.comp hρ, fun j ↦ ?_⟩
    induction j using Fin.lastCases with
    | last => exact hlast
    | cast k => exact hhered k.castSucc hρ (hQ₀ k)

private lemma exists_strictMono_forall_of_hereditary {κ : Type*} [Finite κ]
    {Q : κ → (ℕ → ℕ) → Prop}
    (hhered : ∀ (k : κ) ⦃σ ρ : ℕ → ℕ⦄, StrictMono ρ → Q k σ → Q k (σ ∘ ρ))
    (hextr : ∀ (k : κ) ⦃σ : ℕ → ℕ⦄, StrictMono σ → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Q k (σ ∘ ρ)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k : κ, Q k σ := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨σ, hσ, hQ⟩ := exists_strictMono_forall_fin (n := n) (Q := fun j ↦ Q (e.symm j))
    (fun j _ _ hρ h ↦ hhered (e.symm j) hρ h)
    (fun j _ h ↦ hextr (e.symm j) h)
  refine ⟨σ, hσ, fun k ↦ ?_⟩
  simpa using hQ (e k)

/-- **Tuple Column Extraction Theorem** (`Finite`-indexed form): for any finite index type `ι` and
any sequence of tuples `d : ℕ → ι → α`, there exists a strictly increasing subsequence `σ : ℕ → ℕ`
such that every column `i ↦ d (σ i) j` is either constant or injective, and every pair of columns
is either pointwise equal or has disjoint ranges. -/
theorem exists_strictMono_columns_dichotomy {α ι : Type*} [Finite ι] (d : ℕ → ι → α) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ j, (∃ c : α, ∀ i, d (σ i) j = c) ∨ Function.Injective (fun i ↦ d (σ i) j)) ∧
      (∀ j₁ j₂, (∀ i, d (σ i) j₁ = d (σ i) j₂) ∨
        Disjoint (Set.range fun i ↦ d (σ i) j₁) (Set.range fun i ↦ d (σ i) j₂)) := by
  let Q₁ : ι → (ℕ → ℕ) → Prop := fun j σ ↦
    (∃ c : α, ∀ i, d (σ i) j = c) ∨ Function.Injective (fun i ↦ d (σ i) j)
  have hhered₁ : ∀ (j : ι) ⦃σ ρ : ℕ → ℕ⦄, StrictMono ρ → Q₁ j σ → Q₁ j (σ ∘ ρ) := by
    rintro j σ ρ hρ (⟨c, hc⟩ | hinj)
    · exact Or.inl ⟨c, fun i ↦ hc (ρ i)⟩
    · exact Or.inr (hinj.comp hρ.injective)
  obtain ⟨σ₁, hσ₁, hQ₁⟩ := exists_strictMono_forall_of_hereditary (Q := Q₁) hhered₁
    (fun j σ _ ↦ exists_strictMono_const_or_injective (fun i ↦ d (σ i) j))
  let Q₂ : ι × ι → (ℕ → ℕ) → Prop := fun p τ ↦
    (∀ i, d (σ₁ (τ i)) p.1 = d (σ₁ (τ i)) p.2) ∨
      Disjoint (Set.range fun i ↦ d (σ₁ (τ i)) p.1) (Set.range fun i ↦ d (σ₁ (τ i)) p.2)
  have hhered₂ : ∀ (p : ι × ι) ⦃τ ρ : ℕ → ℕ⦄, StrictMono ρ → Q₂ p τ → Q₂ p (τ ∘ ρ) := by
    rintro p τ ρ _ (heq | hdisj)
    · exact Or.inl fun i ↦ heq (ρ i)
    · exact Or.inr <| hdisj.mono
        (Set.range_comp_subset_range ρ (fun i ↦ d (σ₁ (τ i)) p.1))
        (Set.range_comp_subset_range ρ (fun i ↦ d (σ₁ (τ i)) p.2))
  obtain ⟨σ₂, hσ₂, hQ₂⟩ := exists_strictMono_forall_of_hereditary (Q := Q₂) hhered₂
    (fun p τ _ ↦ exists_strictMono_eq_or_disjoint_range
      (fun i ↦ d (σ₁ (τ i)) p.1) (fun i ↦ d (σ₁ (τ i)) p.2))
  exact ⟨σ₁ ∘ σ₂, hσ₁.comp hσ₂, fun j ↦ hhered₁ j hσ₂ (hQ₁ j), fun j₁ j₂ ↦ hQ₂ (j₁, j₂)⟩

/-- **Tuple Column Extraction Theorem** (`Fin n` specialization): for any sequence of `n`-tuples
`d : ℕ → Fin n → α`, there exists a strictly increasing subsequence `σ : ℕ → ℕ` along which every
column is constant or injective and every pair of columns is pointwise equal or range-disjoint. -/
theorem exists_strictMono_fin_columns_dichotomy {α : Type*} {n : ℕ} (d : ℕ → Fin n → α) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ j, (∃ c : α, ∀ i, d (σ i) j = c) ∨ Function.Injective (fun i ↦ d (σ i) j)) ∧
      (∀ j₁ j₂, (∀ i, d (σ i) j₁ = d (σ i) j₂) ∨
        Disjoint (Set.range fun i ↦ d (σ i) j₁) (Set.range fun i ↦ d (σ i) j₂)) :=
  exists_strictMono_columns_dichotomy d

/-- **Tuple Column Range Dichotomy**: for any sequence of `n`-tuples `d : ℕ → Fin n → α`, there
exists a strictly increasing subsequence `σ : ℕ → ℕ` such that each column range is either a
singleton or infinite, any two column ranges are either equal or disjoint, and any two columns are
either pointwise equal or range-disjoint. -/
theorem exists_strictMono_column_range_dichotomy {α : Type*} {n : ℕ} (d : ℕ → Fin n → α) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ j : Fin n,
        (∃ c : α, Set.range (fun i ↦ d (σ i) j) = {c}) ∨
          (Set.range (fun i ↦ d (σ i) j)).Infinite) ∧
      (∀ j₁ j₂ : Fin n,
        Set.range (fun i ↦ d (σ i) j₁) = Set.range (fun i ↦ d (σ i) j₂) ∨
          Disjoint (Set.range (fun i ↦ d (σ i) j₁)) (Set.range (fun i ↦ d (σ i) j₂))) ∧
      (∀ j₁ j₂ : Fin n,
        (∀ i, d (σ i) j₁ = d (σ i) j₂) ∨
          Disjoint (Set.range (fun i ↦ d (σ i) j₁)) (Set.range (fun i ↦ d (σ i) j₂))) := by
  obtain ⟨σ, hσ, hcol, hpair⟩ := exists_strictMono_fin_columns_dichotomy d
  refine ⟨σ, hσ, fun j ↦ ?_, fun j₁ j₂ ↦ ?_, hpair⟩
  · rcases hcol j with ⟨c, hc⟩ | hinj
    · refine Or.inl ⟨c, Set.ext fun x ↦ ⟨?_, ?_⟩⟩
      · rintro ⟨i, rfl⟩
        exact Set.mem_singleton_iff.mpr (hc i)
      · intro hx
        rw [Set.mem_singleton_iff] at hx
        exact ⟨0, (hc 0).trans hx.symm⟩
    · exact Or.inr (Set.infinite_range_of_injective hinj)
  · rcases hpair j₁ j₂ with heq | hdisj
    · exact Or.inl (congrArg Set.range (funext heq))
    · exact Or.inr hdisj

/-! ### 4. Finite-Color and Two-Color Infinite Ramsey Theorem on `ℕ` -/

private noncomputable def ramseyTailSubseq {γ : Type*} [Finite γ] (c : ℕ → ℕ → γ)
    (φ : ℕ → ℕ) : ℕ → ℕ :=
  (exists_strictMono_const_of_finite (fun i ↦ c (φ 0) (φ (i + 1)))).choose

private noncomputable def ramseyPivotColor {γ : Type*} [Finite γ] (c : ℕ → ℕ → γ)
    (φ : ℕ → ℕ) : γ :=
  (exists_strictMono_const_of_finite (fun i ↦ c (φ 0) (φ (i + 1)))).choose_spec.choose

private lemma strictMono_ramseyTailSubseq {γ : Type*} [Finite γ] (c : ℕ → ℕ → γ) (φ : ℕ → ℕ) :
    StrictMono (ramseyTailSubseq c φ) :=
  (exists_strictMono_const_of_finite (fun i ↦ c (φ 0) (φ (i + 1)))).choose_spec.choose_spec.1

private lemma ramseyTailSubseq_color {γ : Type*} [Finite γ] (c : ℕ → ℕ → γ) (φ : ℕ → ℕ)
    (i : ℕ) : c (φ 0) (φ (ramseyTailSubseq c φ i + 1)) = ramseyPivotColor c φ :=
  (exists_strictMono_const_of_finite (fun i ↦ c (φ 0) (φ (i + 1)))).choose_spec.choose_spec.2 i

private noncomputable def ramseyPool {γ : Type*} [Finite γ] (c : ℕ → ℕ → γ) : ℕ → ℕ → ℕ
  | 0 => id
  | k + 1 => fun i ↦ ramseyPool c k (ramseyTailSubseq c (ramseyPool c k) i + 1)

private lemma strictMono_ramseyPool {γ : Type*} [Finite γ] (c : ℕ → ℕ → γ) :
    ∀ k : ℕ, StrictMono (ramseyPool c k)
  | 0 => strictMono_id
  | k + 1 => fun _ _ hij ↦ strictMono_ramseyPool c k
      (_root_.Nat.add_lt_add_right (strictMono_ramseyTailSubseq c (ramseyPool c k) hij) 1)

private lemma range_ramseyPool_subset {γ : Type*} [Finite γ] (c : ℕ → ℕ → γ) {k l : ℕ}
    (hkl : k ≤ l) : Set.range (ramseyPool c l) ⊆ Set.range (ramseyPool c k) := by
  induction l with
  | zero =>
    obtain rfl := _root_.Nat.eq_zero_of_le_zero hkl
    exact Set.Subset.rfl
  | succ l ih =>
    obtain rfl | hlt := _root_.Nat.eq_or_lt_of_le hkl
    · exact Set.Subset.rfl
    · refine Set.Subset.trans ?_ (ih (_root_.Nat.le_of_lt_succ hlt))
      rintro _ ⟨i, rfl⟩
      exact ⟨ramseyTailSubseq c (ramseyPool c l) i + 1, rfl⟩

/-- **Left-Stabilized Pair Extraction**: for any finite palette `γ` and binary coloring
`c : ℕ → ℕ → γ`, there exist a strictly increasing subsequence `σ : ℕ → ℕ` and a left-endpoint
color profile `col : ℕ → γ` such that `c (σ i) (σ j) = col i` whenever `i < j`. -/
theorem exists_strictMono_left_monochromatic {γ : Type*} [Finite γ] (c : ℕ → ℕ → γ) :
    ∃ (σ : ℕ → ℕ) (col : ℕ → γ), StrictMono σ ∧ ∀ ⦃i j : ℕ⦄, i < j → c (σ i) (σ j) = col i := by
  let σ : ℕ → ℕ := fun k ↦ ramseyPool c k 0
  let col : ℕ → γ := fun k ↦ ramseyPivotColor c (ramseyPool c k)
  have htail : ∀ ⦃i j : ℕ⦄, i < j →
      ∃ m : ℕ, ramseyPool c j 0 = ramseyPool c (i + 1) m := by
    intro i j hij
    obtain ⟨m, hm⟩ := range_ramseyPool_subset c (_root_.Nat.succ_le_of_lt hij) ⟨0, rfl⟩
    exact ⟨m, hm.symm⟩
  refine ⟨σ, col, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨m, hm⟩ := htail hij
    change ramseyPool c i 0 < ramseyPool c j 0
    rw [hm]
    exact strictMono_ramseyPool c i (_root_.Nat.succ_pos _)
  · obtain ⟨m, hm⟩ := htail hij
    change c (ramseyPool c i 0) (ramseyPool c j 0) = col i
    rw [hm]
    exact ramseyTailSubseq_color c (ramseyPool c i) m

/-- **Infinite Ramsey Theorem for Pairs** (finite-palette form): for any finite type `γ` and
binary coloring `c : ℕ → ℕ → γ`, there exist a strictly increasing subsequence `σ : ℕ → ℕ` and a
single color `b : γ` such that `c (σ i) (σ j) = b` for all `i < j`. -/
theorem exists_strictMono_monochromatic_pairs {γ : Type*} [Finite γ] (c : ℕ → ℕ → γ) :
    ∃ (σ : ℕ → ℕ) (b : γ), StrictMono σ ∧ ∀ ⦃i j : ℕ⦄, i < j → c (σ i) (σ j) = b := by
  obtain ⟨ψ, col, hψ, hcol⟩ := exists_strictMono_left_monochromatic c
  obtain ⟨ρ, b, hρ, hb⟩ := exists_strictMono_const_of_finite col
  exact ⟨ψ ∘ ρ, b, hψ.comp hρ, fun i j hij ↦ (hcol (hρ hij)).trans (hb i)⟩

/-- **Symmetric Infinite Ramsey Theorem for Pairs**: if `c : ℕ → ℕ → γ` into a finite type `γ` is
symmetric (`∀ i j, c i j = c j i`), then there exist a strictly increasing subsequence `σ : ℕ → ℕ`
and `b : γ` such that `c (σ i) (σ j) = b` for all distinct `i ≠ j`. -/
theorem exists_strictMono_monochromatic_ne_of_symm {γ : Type*} [Finite γ] {c : ℕ → ℕ → γ}
    (hsym : ∀ i j, c i j = c j i) :
    ∃ (σ : ℕ → ℕ) (b : γ), StrictMono σ ∧ ∀ ⦃i j : ℕ⦄, i ≠ j → c (σ i) (σ j) = b := by
  obtain ⟨σ, b, hσ, hb⟩ := exists_strictMono_monochromatic_pairs c
  refine ⟨σ, b, hσ, fun i j hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hb hij
  · rw [hsym (σ i) (σ j)]
    exact hb hji

/-- **Two-Color Infinite Ramsey Theorem for Pairs** (`Bool` form): every binary `Bool`-coloring
`c : ℕ → ℕ → Bool` admits a strictly increasing subsequence `σ : ℕ → ℕ` and `b : Bool` such that
`c (σ i) (σ j) = b` whenever `i < j`. -/
theorem exists_strictMono_monochromatic_pairs_bool (c : ℕ → ℕ → Bool) :
    ∃ (σ : ℕ → ℕ) (b : Bool), StrictMono σ ∧ ∀ ⦃i j : ℕ⦄, i < j → c (σ i) (σ j) = b :=
  exists_strictMono_monochromatic_pairs c

/-- **Two-Color Infinite Ramsey Theorem for Pairs** (`Prop` form): for every binary relation
`P : ℕ → ℕ → Prop`, there exists a strictly increasing subsequence `σ : ℕ → ℕ` along which either
`P (σ i) (σ j)` holds for all `i < j` or `¬ P (σ i) (σ j)` holds for all `i < j`. -/
theorem exists_strictMono_monochromatic_pairs_prop (P : ℕ → ℕ → Prop) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∀ ⦃i j : ℕ⦄, i < j → P (σ i) (σ j)) ∨ (∀ ⦃i j : ℕ⦄, i < j → ¬ P (σ i) (σ j))) := by
  classical
  obtain ⟨σ, b, hσ, hb⟩ := exists_strictMono_monochromatic_pairs_bool (fun i j ↦ decide (P i j))
  cases b with
  | false =>
    exact ⟨σ, hσ, Or.inr fun i j hij ↦ decide_eq_false_iff_not.mp (hb hij)⟩
  | true =>
    exact ⟨σ, hσ, Or.inl fun i j hij ↦ of_decide_eq_true (hb hij)⟩

/-! ### 5. Sharpness and `3`-Tuple Separation Witnesses -/

/-- **Sharpness of `[Finite γ]` via Pair Identity**: the infinite-palette coloring
`(i, j) ↦ (i, j) : ℕ × ℕ` admits no strictly increasing subsequence monochromatic on `i < j`. -/
theorem not_exists_strictMono_monochromatic_pairs_prod :
    ¬ ∃ (σ : ℕ → ℕ) (b : ℕ × ℕ), StrictMono σ ∧ ∀ ⦃i j : ℕ⦄, i < j → (σ i, σ j) = b := by
  rintro ⟨σ, b, hσ, hb⟩
  have h01 : (σ 0, σ 1) = b := hb _root_.Nat.zero_lt_one
  have h02 : (σ 0, σ 2) = b := hb (by omega : 0 < 2)
  have heq : σ 1 = σ 2 := congrArg Prod.snd (h01.trans h02.symm)
  exact (hσ _root_.Nat.one_lt_two).ne heq

/-- **Sharpness of `[Finite γ]` for Left-Stabilized Colorings**: even though `(i, j) ↦ i : ℕ`
already depends only on its left argument, it admits no strictly increasing subsequence
monochromatic on `i < j`. -/
theorem not_exists_strictMono_monochromatic_pairs_fst :
    ¬ ∃ (σ : ℕ → ℕ) (b : ℕ), StrictMono σ ∧ ∀ ⦃i j : ℕ⦄, i < j → σ i = b := by
  rintro ⟨σ, b, hσ, hb⟩
  have h0 : σ 0 = b := hb _root_.Nat.zero_lt_one
  have h1 : σ 1 = b := hb _root_.Nat.one_lt_two
  exact (hσ _root_.Nat.zero_lt_one).ne (h0.trans h1.symm)

/-- **Sharpness of `i < j` versus `i ≠ j` for Asymmetric `Bool` Colorings**: the order-orientation
coloring `decide (i < j)` admits no strictly increasing subsequence monochromatic on all distinct
pairs `i ≠ j`. -/
theorem not_exists_strictMono_monochromatic_ne_pairs_bool :
    ¬ ∃ (σ : ℕ → ℕ) (b : Bool), StrictMono σ ∧
      ∀ ⦃i j : ℕ⦄, i ≠ j → decide (σ i < σ j) = b := by
  rintro ⟨σ, b, hσ, hb⟩
  have h01 : decide (σ 0 < σ 1) = b := hb (by omega : 0 ≠ 1)
  have h10 : decide (σ 1 < σ 0) = b := hb (by omega : 1 ≠ 0)
  rw [decide_eq_true (hσ _root_.Nat.zero_lt_one)] at h01
  rw [decide_eq_false (_root_.Nat.not_lt_of_gt (hσ _root_.Nat.zero_lt_one))] at h10
  exact Bool.false_ne_true (h10.trans h01.symm)

/-- Concrete sequence of `3`-tuples `i ↦ (i % 2, i, if i % 2 = 0 then i else 0)` in `ℕ` combining a
two-valued periodic column, an injective column, and an alternating hybrid column. -/
def alternatingThreeTuple (i : ℕ) : Fin 3 → ℕ
  | 0 => i % 2
  | 1 => i
  | 2 => if i % 2 = 0 then i else 0

/-- Definitional unfolding of `PaperLib.Nat.alternatingThreeTuple` at coordinate `j : Fin 3`. -/
theorem alternatingThreeTuple_def (i : ℕ) (j : Fin 3) :
    alternatingThreeTuple i j =
      match j with
      | 0 => i % 2
      | 1 => i
      | 2 => if i % 2 = 0 then i else 0 := by
  rfl

/-- Column `0` of `PaperLib.Nat.alternatingThreeTuple i` evaluates to `i % 2`. -/
@[simp, grind =]
theorem alternatingThreeTuple_zero (i : ℕ) : alternatingThreeTuple i 0 = i % 2 := by
  rfl

/-- Column `1` of `PaperLib.Nat.alternatingThreeTuple i` evaluates to `i`. -/
@[simp, grind =]
theorem alternatingThreeTuple_one (i : ℕ) : alternatingThreeTuple i 1 = i := by
  rfl

/-- Column `2` of `PaperLib.Nat.alternatingThreeTuple i` evaluates to
`if i % 2 = 0 then i else 0`. -/
@[simp, grind =]
theorem alternatingThreeTuple_two (i : ℕ) :
    alternatingThreeTuple i 2 = if i % 2 = 0 then i else 0 := by
  rfl

/-- Before subsequence extraction, column `0` of `PaperLib.Nat.alternatingThreeTuple` is neither
constant nor injective. -/
theorem not_const_and_not_injective_alternatingThreeTuple_zero :
    (¬ ∃ c : ℕ, ∀ i, alternatingThreeTuple i 0 = c) ∧
      ¬ Function.Injective (fun i ↦ alternatingThreeTuple i 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h0 : 0 = c := hc 0
    have h1 : 1 = c := hc 1
    omega
  · intro hinj
    have h02 : alternatingThreeTuple 0 0 = alternatingThreeTuple 2 0 := rfl
    have hne : (0 : ℕ) ≠ 2 := by omega
    exact hne (hinj h02)

/-- Before subsequence extraction, column `2` of `PaperLib.Nat.alternatingThreeTuple` is neither
constant nor injective. -/
theorem not_const_and_not_injective_alternatingThreeTuple_two :
    (¬ ∃ c : ℕ, ∀ i, alternatingThreeTuple i 2 = c) ∧
      ¬ Function.Injective (fun i ↦ alternatingThreeTuple i 2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h0 : 0 = c := hc 0
    have h2 : 2 = c := hc 2
    omega
  · intro hinj
    have h01 : alternatingThreeTuple 0 2 = alternatingThreeTuple 1 2 := rfl
    exact _root_.Nat.zero_ne_one (hinj h01)

/-- Before subsequence extraction, columns `1` and `2` of `PaperLib.Nat.alternatingThreeTuple` are
neither pointwise equal nor range-disjoint. -/
theorem not_eq_and_not_disjoint_alternatingThreeTuple_one_two :
    (¬ ∀ i, alternatingThreeTuple i 1 = alternatingThreeTuple i 2) ∧
      ¬ Disjoint (Set.range fun i ↦ alternatingThreeTuple i 1)
        (Set.range fun i ↦ alternatingThreeTuple i 2) := by
  refine ⟨fun hall ↦ _root_.Nat.one_ne_zero (hall 1), fun hdisj ↦ ?_⟩
  have hmem1 : 2 ∈ Set.range fun i ↦ alternatingThreeTuple i 1 := ⟨2, rfl⟩
  have hmem2 : 2 ∈ Set.range fun i ↦ alternatingThreeTuple i 2 := ⟨2, rfl⟩
  exact Set.disjoint_left.mp hdisj hmem1 hmem2

/-- Along the strictly increasing positive-even subsequence `i ↦ 2 * (i + 1)`,
`PaperLib.Nat.alternatingThreeTuple` simultaneously exhibits a constant column `0`, injective
columns `1` and `2` that agree pointwise, and disjointness between the range of column `0` and the
shared range of columns `1` and `2`. -/
theorem alternatingThreeTuple_even_pos_columns :
    StrictMono (fun i : ℕ ↦ 2 * (i + 1)) ∧
      (∀ i : ℕ, alternatingThreeTuple (2 * (i + 1)) 0 = 0) ∧
      Function.Injective (fun i : ℕ ↦ alternatingThreeTuple (2 * (i + 1)) 1) ∧
      (∀ i : ℕ,
        alternatingThreeTuple (2 * (i + 1)) 1 = alternatingThreeTuple (2 * (i + 1)) 2) ∧
      Disjoint (Set.range fun i : ℕ ↦ alternatingThreeTuple (2 * (i + 1)) 0)
        (Set.range fun i : ℕ ↦ alternatingThreeTuple (2 * (i + 1)) 1) := by
  refine ⟨fun i j hij ↦ by dsimp only; omega, fun i ↦ by simp, fun i j hij ↦ ?_, fun i ↦ by simp,
    Set.disjoint_left.mpr ?_⟩
  · simp only [alternatingThreeTuple_one] at hij
    omega
  · rintro x ⟨i, rfl⟩ ⟨j, hj⟩
    simp only [alternatingThreeTuple_zero, _root_.Nat.mul_mod_right,
      alternatingThreeTuple_one] at hj
    omega

/-- Applying `PaperLib.Nat.exists_strictMono_fin_columns_dichotomy` to
`PaperLib.Nat.alternatingThreeTuple` yields a strictly increasing subsequence `σ : ℕ → ℕ` on which
column `0` is forced constant in `{0, 1}`, column `1` is forced injective, columns `0` and `1`
have disjoint ranges, and column `2` is either constant `0` (disjoint in range from column `1`) or
pointwise equal to column `1`. -/
theorem exists_strictMono_alternatingThreeTuple_dichotomy :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∃ c : ℕ, c < 2 ∧ ∀ i, alternatingThreeTuple (σ i) 0 = c) ∧
      Function.Injective (fun i ↦ alternatingThreeTuple (σ i) 1) ∧
      Disjoint (Set.range fun i ↦ alternatingThreeTuple (σ i) 0)
        (Set.range fun i ↦ alternatingThreeTuple (σ i) 1) ∧
      ((∀ i, alternatingThreeTuple (σ i) 2 = 0) ∨
        ∀ i, alternatingThreeTuple (σ i) 1 = alternatingThreeTuple (σ i) 2) := by
  obtain ⟨σ, hσ, hcol, hpair⟩ := exists_strictMono_fin_columns_dichotomy alternatingThreeTuple
  have hcol0 : ∃ c : ℕ, c < 2 ∧ ∀ i, alternatingThreeTuple (σ i) 0 = c := by
    rcases hcol 0 with ⟨c, hc⟩ | hinj0
    · refine ⟨c, ?_, hc⟩
      have h0 := hc 0
      simp only [alternatingThreeTuple_zero] at h0
      rw [← h0]
      exact _root_.Nat.mod_lt (σ 0) (by omega)
    · exfalso
      have h0 : alternatingThreeTuple (σ 0) 0 < 2 := _root_.Nat.mod_lt (σ 0) (by omega)
      have h1 : alternatingThreeTuple (σ 1) 0 < 2 := _root_.Nat.mod_lt (σ 1) (by omega)
      have h2 : alternatingThreeTuple (σ 2) 0 < 2 := _root_.Nat.mod_lt (σ 2) (by omega)
      have hne01 : alternatingThreeTuple (σ 0) 0 ≠ alternatingThreeTuple (σ 1) 0 :=
        fun h ↦ (by omega : (0 : ℕ) ≠ 1) (hinj0 h)
      have hne02 : alternatingThreeTuple (σ 0) 0 ≠ alternatingThreeTuple (σ 2) 0 :=
        fun h ↦ (by omega : (0 : ℕ) ≠ 2) (hinj0 h)
      have hne12 : alternatingThreeTuple (σ 1) 0 ≠ alternatingThreeTuple (σ 2) 0 :=
        fun h ↦ (by omega : (1 : ℕ) ≠ 2) (hinj0 h)
      omega
  have hinj1 : Function.Injective (fun i ↦ alternatingThreeTuple (σ i) 1) := hσ.injective
  have hdisj01 : Disjoint (Set.range fun i ↦ alternatingThreeTuple (σ i) 0)
      (Set.range fun i ↦ alternatingThreeTuple (σ i) 1) := by
    rcases hpair 0 1 with heq01 | hdisj
    · exfalso
      obtain ⟨c, -, hc⟩ := hcol0
      have heq0 : σ 0 = c := (heq01 0).symm.trans (hc 0)
      have heq1 : σ 1 = c := (heq01 1).symm.trans (hc 1)
      exact (hσ _root_.Nat.zero_lt_one).ne (heq0.trans heq1.symm)
    · exact hdisj
  refine ⟨σ, hσ, hcol0, hinj1, hdisj01, ?_⟩
  rcases hpair 1 2 with heq12 | hdisj12
  · exact Or.inr heq12
  · left
    intro i
    simp only [alternatingThreeTuple_two]
    split_ifs with heven
    · exfalso
      exact Set.disjoint_left.mp hdisj12 ⟨i, rfl⟩ ⟨i, by simp [heven]⟩
    · rfl

end PaperLib.Nat
