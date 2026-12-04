module

public import PaperLib.Analysis.SidonSet.RiderDerandomization
public import PaperLib.Analysis.SidonSet.Rudin
public import PaperLib.Analysis.SidonSet.Sharpness

/-!
# Pisier's Subgaussian $\Lambda(p)$ Characterization and Drury's Union Theorem

This module proves Pisier's 1978/1981 converse to Rudin's theorem unconditionally under standard
Lean axioms across arbitrary finite-dimensional tori `UnitAddTorus d = (ℝ / ℤ)^d`, yielding the
Rudin–Pisier characterization of Sidon sets and Drury's finite-union theorem:

1. **Zero-dimensional base case and single-exponent sharpness**:
   * `UnitAddTorus.isSidonSet_iff_hasSubgaussianLambda_fin_zero`: equivalence between
     `IsSidonSet` and `HasSubgaussianLambda` on `Fin 0 → ℤ`.
   * `UnitAddTorus.exists_infinite_isLambdaSetWith_four_not_isSidonSet`: existence of an infinite
     $\Lambda(4)$ set with constant `Real.sqrt 2` in `d → ℤ` (`[Nonempty d]`) that is not a Sidon
     set.
2. **Pisier's subgaussian $\Lambda(p)$ converse (`\label{thm:sidon-pisier}`)**:
   * Combining `PaperLib.Analysis.SidonSet.SubgaussianTail`,
     `PaperLib.Analysis.SidonSet.SteinhausContraction`, and
     `PaperLib.Analysis.SidonSet.RiderDerandomization` on `S \ {0}` with
     `UnitAddTorus.IsSidonSetWith.insert` at `0` yields:
     - `UnitAddTorus.HasSubgaussianLambdaWith.isSidonSetWith` (explicit Sidon constant)
     - `UnitAddTorus.HasSubgaussianLambda.isSidonSet` (for arbitrary `[Fintype d]`)
     - `UnitAddTorus.pisier_isSidonSet_of_hasSubgaussianLambda_fin` (for `Fin n → ℤ`).
3. **Rudin–Pisier equivalence and Drury's finite-union theorem**:
   * `UnitAddTorus.isSidonSet_iff_hasSubgaussianLambda`: Rudin–Pisier equivalence for arbitrary
     finite index types `d`.
   * `UnitAddTorus.IsSidonSet.union`, `UnitAddTorus.IsSidonSet.biUnion`,
     `UnitAddTorus.IsSidonSet.biUnion_finset`, `UnitAddTorus.IsSidonSet.iUnion`: Drury's 1970
     finite-union closure theorem for Sidon sets deduced via Minkowski union closure of subgaussian
     $\Lambda(p)$ sets.
   * `UnitAddTorus.not_hasSubgaussianLambda_evenOddPowFiveSumSet`: failure of subgaussian
     $\Lambda(p)$ growth on the $\Lambda(4)$ base-$5$ even–odd sumset.

## Main declarations

* `UnitAddTorus.isSidonSet_iff_hasSubgaussianLambda_fin_zero`
* `UnitAddTorus.exists_infinite_isLambdaSetWith_four_not_isSidonSet`
* `UnitAddTorus.HasSubgaussianLambdaWith.isSidonSetWith`
* `UnitAddTorus.HasSubgaussianLambda.isSidonSet`
* `UnitAddTorus.pisier_isSidonSet_of_hasSubgaussianLambda_fin`
* `UnitAddTorus.isSidonSet_iff_hasSubgaussianLambda`
* `UnitAddTorus.IsSidonSet.union`, `UnitAddTorus.IsSidonSet.biUnion`,
  `UnitAddTorus.IsSidonSet.biUnion_finset`, `UnitAddTorus.IsSidonSet.iUnion`
* `UnitAddTorus.not_hasSubgaussianLambda_evenOddPowFiveSumSet`
-/

public section

namespace UnitAddTorus

/-! ### 1. Zero-dimensional base case and $\Lambda(4)$ non-Sidon sharpness -/

section BaseAndSharpness

/-- **Zero-dimensional base case**: on `Fin 0 → ℤ`, `IsSidonSet` and `HasSubgaussianLambda` are
equivalent by finiteness of `Fin 0 → ℤ`. -/
theorem isSidonSet_iff_hasSubgaussianLambda_fin_zero (S : Set (Fin 0 → ℤ)) :
    IsSidonSet S ↔ HasSubgaussianLambda S :=
  (Set.toFinite S).isSidonSet_iff_hasSubgaussianLambda

/-- **Single-exponent sharpness**: for every nonempty finite index type `d`, there exists an
infinite subset `S ⊆ (d → ℤ)` that is a $\Lambda(4)$ set with constant `Real.sqrt 2` yet is not a
Sidon set. -/
theorem exists_infinite_isLambdaSetWith_four_not_isSidonSet {d : Type*} [Fintype d] [Nonempty d] :
    ∃ S : Set (d → ℤ), S.Infinite ∧ IsLambdaSetWith 4 S (Real.sqrt 2) ∧ ¬ IsSidonSet S :=
  let i₀ : d := Classical.arbitrary d
  ⟨evenOddPowFiveSumSet i₀, evenOddPowFiveSumSet_infinite i₀,
    isLambdaSetWith_four_evenOddPowFiveSumSet i₀, not_isSidonSet_evenOddPowFiveSumSet i₀⟩

end BaseAndSharpness

/-! ### 2. Pisier's subgaussian $\Lambda(p)$ converse theorem -/

section PisierConverse

/-- **Pisier's theorem (quantitative form)**: every subset `S ⊆ (d → ℤ)` satisfying
`HasSubgaussianLambdaWith S C` is a Sidon set with constant
`2 * riderSidonConst (steinhausSidonConst C) + 1`. -/
theorem HasSubgaussianLambdaWith.isSidonSetWith {d : Type*} [Fintype d] {S : Set (d → ℤ)}
    {C : ℝ} (hS : HasSubgaussianLambdaWith S C) :
    IsSidonSetWith S (2 * riderSidonConst (steinhausSidonConst C) + 1) := by
  have h0 : (0 : d → ℤ) ∉ S \ {0} := fun h ↦ h.2 rfl
  have hdiff : IsSidonSetWith (S \ {0}) (riderSidonConst (steinhausSidonConst C)) :=
    ((hS.mono_subset Set.sdiff_subset).steinhaus_random_sidon h0).isSidonSetWith
  have hins : IsSidonSetWith (insert (0 : d → ℤ) (S \ {0}))
      (2 * riderSidonConst (steinhausSidonConst C) + 1) :=
    hdiff.insert (riderSidonConst_pos _).le 0
  intro F hF c
  have hF' : (F : Set (d → ℤ)) ⊆ insert (0 : d → ℤ) (S \ {0}) := by
    intro ξ hξ
    have hξS : ξ ∈ S := hF hξ
    by_cases hzero : ξ = 0
    · exact hzero ▸ Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨hξS, hzero⟩
  exact hins F hF' c

/-- **Pisier's theorem (1978/1981)** for arbitrary finite index types `d`: every subset
`S ⊆ (d → ℤ)` with subgaussian $\Lambda(p)$ growth is a Sidon set. -/
theorem HasSubgaussianLambda.isSidonSet {d : Type*} [Fintype d] {S : Set (d → ℤ)}
    (hS : HasSubgaussianLambda S) : IsSidonSet S := by
  rcases hS with ⟨C, _, hSC⟩
  exact ⟨2 * riderSidonConst (steinhausSidonConst C) + 1,
    by linarith [riderSidonConst_pos (steinhausSidonConst C)], hSC.isSidonSetWith⟩

/-- **Pisier's theorem (1978/1981)** on `Fin n → ℤ`: every subset of `Fin n → ℤ` with subgaussian
$\Lambda(p)$ growth $O(\sqrt{p})$ is a Sidon set.

References:
* G. Pisier, *Ensembles de Sidon et processus gaussiens*, C. R. Acad. Sci. Paris Sér. A **286**
  (1978), 671–674.
* G. Pisier, *De nouvelles caractérisations des ensembles de Sidon*, in *Mathematical Analysis and
  Applications, Part B*, Adv. in Math. Suppl. Stud. **7B**, Academic Press (1981), 685–726,
  Theorem 2.1. -/
theorem pisier_isSidonSet_of_hasSubgaussianLambda_fin {n : ℕ} {S : Set (Fin n → ℤ)}
    (hS : HasSubgaussianLambda S) : IsSidonSet S :=
  hS.isSidonSet

end PisierConverse

/-! ### 3. Rudin–Pisier equivalence and Drury's finite-union theorem -/

section Corollaries

/-- **Rudin–Pisier characterization of Sidon sets**: for any finite index type `d`, a subset
`S ⊆ (d → ℤ)` is a Sidon set if and only if it satisfies the subgaussian $\Lambda(p)$ estimate
$\|P\|_{L^p} \le C \sqrt{p}\,\|P\|_{L^2}$ uniformly for all `p > 2`. -/
theorem isSidonSet_iff_hasSubgaussianLambda {d : Type*} [Fintype d] {S : Set (d → ℤ)} :
    IsSidonSet S ↔ HasSubgaussianLambda S :=
  ⟨IsSidonSet.hasSubgaussianLambda, HasSubgaussianLambda.isSidonSet⟩

/-- **Drury's union theorem (1970)**: the union of two Sidon sets in `d → ℤ` is a Sidon set. -/
theorem IsSidonSet.union {d : Type*} [Fintype d] {S T : Set (d → ℤ)}
    (hS : IsSidonSet S) (hT : IsSidonSet T) : IsSidonSet (S ∪ T) :=
  (hS.hasSubgaussianLambda.union hT.hasSubgaussianLambda).isSidonSet

/-- **Drury's theorem for finite indexed unions**: if `t : Set ι` is finite and each `S i` (`i ∈ t`)
is a Sidon set in `d → ℤ`, then `⋃ i ∈ t, S i` is a Sidon set. -/
theorem IsSidonSet.biUnion {d : Type*} [Fintype d] {ι : Type*} {t : Set ι} (ht : t.Finite)
    {S : ι → Set (d → ℤ)} (hS : ∀ i ∈ t, IsSidonSet (S i)) :
    IsSidonSet (⋃ i ∈ t, S i) :=
  (HasSubgaussianLambda.biUnion ht fun i hi ↦ (hS i hi).hasSubgaussianLambda).isSidonSet

/-- **Drury's theorem for `Finset`-indexed unions**: the union over `t : Finset ι` of Sidon sets in
`d → ℤ` is a Sidon set. -/
theorem IsSidonSet.biUnion_finset {d : Type*} [Fintype d] {ι : Type*} (t : Finset ι)
    {S : ι → Set (d → ℤ)} (hS : ∀ i ∈ t, IsSidonSet (S i)) :
    IsSidonSet (⋃ i ∈ t, S i) :=
  IsSidonSet.biUnion t.finite_toSet hS

/-- **Drury's theorem for finite-type indexed unions**: an indexed union over `[Finite ι]` of Sidon
sets in `d → ℤ` is a Sidon set. -/
theorem IsSidonSet.iUnion {d : Type*} [Fintype d] {ι : Type*} [Finite ι]
    {S : ι → Set (d → ℤ)} (hS : ∀ i, IsSidonSet (S i)) :
    IsSidonSet (Set.iUnion S) :=
  (HasSubgaussianLambda.iUnion fun i ↦ (hS i).hasSubgaussianLambda).isSidonSet

/-- The $\Lambda(4)$ witness `UnitAddTorus.evenOddPowFiveSumSet i₀` does not satisfy the
subgaussian $\Lambda(p)$ growth estimate. -/
theorem not_hasSubgaussianLambda_evenOddPowFiveSumSet {d : Type*} [Fintype d] (i₀ : d) :
    ¬ HasSubgaussianLambda (evenOddPowFiveSumSet i₀) :=
  fun h ↦ not_isSidonSet_evenOddPowFiveSumSet i₀ h.isSidonSet

end Corollaries

end UnitAddTorus
