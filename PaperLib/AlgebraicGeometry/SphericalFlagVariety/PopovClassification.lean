module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTable
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic.Basic
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic.GenericTransitivity
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTypeA
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTypeB
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTypeC
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTypeD
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTypeE6
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTypeE7
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTypeE8
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTypeF4
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTypeG2

/-!
# Popov's Maximal-Parabolic Generic Multi-Transitivity Classification

This module proves V. L. Popov's classification of generically $n$-transitive actions of split
simple algebraic groups on maximal-parabolic flag varieties over algebraically closed fields of
characteristic zero for `TauCeti.DynkinType.ChevalleyDatum`, together with its corollaries:
diagram-opposition invariance, the monotonicity filter for arbitrary parabolic subgroups,
non-maximal exclusion filters across every Cartan--Killing family
($B_l$, $C_l$, $D_l$, $E_6$, $E_7$, $E_8$, $F_4$, $G_2$), and exact closed-form formulas for the
generic transitivity degree `flagGenericTransitivityDeg`.

Under standard Lean axioms, root-combinatorial table predicates and finite-field sharpness
witnesses live in
`PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTable` and
`PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic`.

## Main declarations

Under `TauCeti.DynkinType.ChevalleyDatum`:
- Main classification theorem: `popov_maximalParabolic_genericTransitivity_iff`.
- Core corollaries:
  `isGenericallyTransitiveOnFlag_maximal_three_iff_inSphericalMaximalList`,
  `isGenericallyTransitiveOnFlag_maximal_diagramOpposition_iff`,
  `inPopovMaximalParabolicTable_of_notMem_of_isGenericallyTransitiveOnFlag`.
- Non-maximal parabolic exclusion filters across all Dynkin types:
  `not_isGenericallyTransitiveOnFlag_ge_four_of_BCD`,
  `compl_subset_endpoints_of_BC_three`, `compl_subset_spherical_of_D_three`,
  `le_four_and_compl_subset_endpoints_of_E6`, `eq_three_and_maximal_seven_of_E7`,
  `not_isGenericallyTransitiveOnFlag_of_E8_F4_G2`.
- Generic transitivity degree formulas:
  `flagGenericTransitivityDeg_maximal_ge_two_and_diagramOpposition`,
  `flagGenericTransitivityDeg_maximal_eq_two_of_not_inSphericalMaximalList`,
  `flagGenericTransitivityDeg_maximal_nonA_spherical`,
  `flagGenericTransitivityDeg_maximal_A`,
  `flagGenericTransitivityDeg_maximal_A_endpoints`.
-/

public section

universe u

open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic

namespace TauCeti.DynkinType.ChevalleyDatum

/-! ### Popov's Maximal-Parabolic Classification and Core Corollaries -/

section CoreClassification

/-- **Popov's maximal-parabolic generic multi-transitivity classification**
(V. L. Popov, *Generically multiple transitive algebraic group actions*, in *Algebraic Groups and
Homogeneous Spaces*, Tata Inst. Fund. Res. Stud. Math. 19, 2007):
over an algebraically closed field $K$ of characteristic $0$, a split simple algebraic group $G_D$
of valid Dynkin type $t$ acts generically $n$-transitively on the maximal-parabolic flag variety
$G_D / P_{\{i\}^c}$ (omitting Bourbaki simple root $i + 1$) if and only if $n \le 2$ or
$(t, n, i + 1)$ lies in Popov's table `TauCeti.DynkinType.InPopovMaximalParabolicTable`. -/
theorem popov_maximalParabolic_genericTransitivity_iff
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i : Fin t.rank) (n : ℕ) :
    IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔
      n ≤ 2 ∨ t.InPopovMaximalParabolicTable n (i.1 + 1) := by
  cases t with
  | A l => exact PopovProof.popov_typeA_iff D K i n
  | B l => exact PopovProof.popov_typeB_iff ht D K i n
  | C l => exact PopovProof.popov_typeC_iff ht D K i n
  | D l => exact PopovProof.popov_typeD_iff ht D K i n
  | E6 => exact PopovProof.popov_typeE6_iff D K i n
  | E7 => exact PopovProof.popov_typeE7_iff D K i n
  | E8 => exact PopovProof.popov_typeE8_iff D K i n
  | F4 => exact PopovProof.popov_typeF4_iff D K i n
  | G2 => exact PopovProof.popov_typeG2_iff D K i n

/-- Over an algebraically closed field $K$ of characteristic $0$, a maximal-parabolic flag variety
$G_D(K) / P_{\{i\}^c}(K)$ is generically $3$-transitive if and only if $(t, i + 1)$ lies in the
Littelmann--Stembridge spherical maximal parabolic list. -/
theorem isGenericallyTransitiveOnFlag_maximal_three_iff_inSphericalMaximalList
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i : Fin t.rank) :
    IsGenericallyTransitiveOnFlag D K ({i}ᶜ) 3 ↔
      t.InSphericalMaximalList (i.1 + 1) := by
  rw [D.popov_maximalParabolic_genericTransitivity_iff K i 3,
    inPopovMaximalParabolicTable_three_iff_inSphericalMaximalList]
  exact ⟨fun h ↦ h.resolve_left (by decide), Or.inr⟩

/-- Generic $n$-transitivity on maximal-parabolic flag varieties over an algebraically closed
characteristic-$0$ field $K$ is invariant under the Bourbaki Dynkin diagram opposition involution
$-w_0$. -/
theorem isGenericallyTransitiveOnFlag_maximal_diagramOpposition_iff
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i : Fin t.rank) (n : ℕ) :
    IsGenericallyTransitiveOnFlag D K ({t.diagramOpposition i}ᶜ) n ↔
      IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n := by
  rw [D.popov_maximalParabolic_genericTransitivity_iff K _ n,
    D.popov_maximalParabolic_genericTransitivity_iff K i n,
    inPopovMaximalParabolicTable_diagramOpposition_iff]

/-- **Parabolic monotonicity filter**: if $G_D(K)$ acts generically $n$-transitively on
$(G_D(K) / P_J(K))^n$ with $n \ge 3$ over an algebraically closed characteristic-$0$ field $K$, then
every simple root $i \notin J$ omitted by $P_J$ lies in both `InPopovMaximalParabolicTable` and
`InSphericalMaximalList`. -/
theorem inPopovMaximalParabolicTable_of_notMem_of_isGenericallyTransitiveOnFlag
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin t.rank)} {n : ℕ} (hn : 3 ≤ n)
    (hgen : IsGenericallyTransitiveOnFlag D K J n)
    {i : Fin t.rank} (hi : i ∉ J) :
    t.InPopovMaximalParabolicTable n (i.1 + 1) ∧ t.InSphericalMaximalList (i.1 + 1) := by
  have hsub : J ⊆ ({i}ᶜ : Set (Fin t.rank)) := fun j hj hji ↦ hi (hji ▸ hj)
  have htab : t.InPopovMaximalParabolicTable n (i.1 + 1) :=
    ((D.popov_maximalParabolic_genericTransitivity_iff K i n).mp
      (isGenericallyTransitiveOnFlag_mono_parabolic D hsub hgen)).resolve_left (by omega)
  exact ⟨htab, inPopovMaximalParabolicTable_imp_inSphericalMaximalList htab⟩

end CoreClassification

/-! ### Non-Maximal Exclusion Filters Across All Dynkin Types -/

section NonMaximalFilters

/-- In types $B_l$, $C_l$, and $D_l$, no proper standard parabolic subgroup ($J \ne \mathrm{univ}$)
admits a generically $n$-transitive action on $(G_D(K) / P_J(K))^n$ for $n \ge 4$. -/
theorem not_isGenericallyTransitiveOnFlag_ge_four_of_BCD
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (htype : (∃ l, t = .B l) ∨ (∃ l, t = .C l) ∨ (∃ l, t = .D l))
    {J : Set (Fin t.rank)} (hJ : J ≠ Set.univ)
    {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsGenericallyTransitiveOnFlag D K J n := by
  intro hgen
  obtain ⟨i, hi, _⟩ := exists_notMem_and_subset_compl_singleton_of_ne_univ hJ
  have htab :=
    (D.inPopovMaximalParabolicTable_of_notMem_of_isGenericallyTransitiveOnFlag
      (by omega) hgen hi).1
  rcases htype with ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rw [inPopovMaximalParabolicTable_B] at htab; omega
  · rw [inPopovMaximalParabolicTable_C] at htab; omega
  · rw [inPopovMaximalParabolicTable_D] at htab; omega

/-- In types $B_l$ and $C_l$, if $G_D(K)$ acts generically $n$-transitively on $(G_D(K) / P_J(K))^n$
for $n \ge 3$, then every simple root omitted by $J$ is an endpoint node $1$ or $l$. -/
theorem compl_subset_endpoints_of_BC_three
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {l : ℕ} (htype : t = .B l ∨ t = .C l)
    {J : Set (Fin t.rank)} {n : ℕ} (hn : 3 ≤ n)
    (hgen : IsGenericallyTransitiveOnFlag D K J n) :
    ∀ i ∉ J, i.1 + 1 = 1 ∨ i.1 + 1 = l := by
  intro i hi
  have htab :=
    (D.inPopovMaximalParabolicTable_of_notMem_of_isGenericallyTransitiveOnFlag hn hgen hi).1
  rcases htype with rfl | rfl
  · exact ((inPopovMaximalParabolicTable_B l n (i.1 + 1)).mp htab).2.2
  · exact ((inPopovMaximalParabolicTable_C l n (i.1 + 1)).mp htab).2.2

/-- In type $D_l$, if $G_D(K)$ acts generically $n$-transitively on $(G_D(K) / P_J(K))^n$ for
$n \ge 3$, then every simple root omitted by $J$ lies in $\{1, l - 1, l\}$. -/
theorem compl_subset_spherical_of_D_three
    {l : ℕ} {ht : (DynkinType.D l).Valid} (D : ChevalleyDatum (.D l) ht)
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin (DynkinType.D l).rank)} {n : ℕ} (hn : 3 ≤ n)
    (hgen : IsGenericallyTransitiveOnFlag D K J n) :
    ∀ i ∉ J, i.1 + 1 = 1 ∨ i.1 + 1 = l - 1 ∨ i.1 + 1 = l := by
  intro i hi
  have htab :=
    (D.inPopovMaximalParabolicTable_of_notMem_of_isGenericallyTransitiveOnFlag hn hgen hi).1
  exact ((inPopovMaximalParabolicTable_D l n (i.1 + 1)).mp htab).2.2

/-- In type $E_6$, if $G_D(K)$ acts generically $n$-transitively on $(G_D(K) / P_J(K))^n$ for a
proper standard parabolic ($J \ne \mathrm{univ}$) and $n \ge 3$, then $n \le 4$ and every omitted
simple root $i \notin J$ is an endpoint node $1$ or $6$. -/
theorem le_four_and_compl_subset_endpoints_of_E6
    {ht : DynkinType.E6.Valid} (D : ChevalleyDatum .E6 ht)
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin DynkinType.E6.rank)} (hJ : J ≠ Set.univ)
    {n : ℕ} (hn : 3 ≤ n) (hgen : IsGenericallyTransitiveOnFlag D K J n) :
    n ≤ 4 ∧ ∀ i ∉ J, i.1 + 1 = 1 ∨ i.1 + 1 = 6 := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · obtain ⟨i, hi, _⟩ := exists_notMem_and_subset_compl_singleton_of_ne_univ hJ
    have htab :=
      (D.inPopovMaximalParabolicTable_of_notMem_of_isGenericallyTransitiveOnFlag hn hgen hi).1
    rw [inPopovMaximalParabolicTable_E6] at htab
    omega
  · have htab :=
      (D.inPopovMaximalParabolicTable_of_notMem_of_isGenericallyTransitiveOnFlag hn hgen hi).1
    exact ((inPopovMaximalParabolicTable_E6 n (i.1 + 1)).mp htab).2

/-- In type $E_7$, if $G_D(K)$ acts generically $n$-transitively on $(G_D(K) / P_J(K))^n$ for a
proper standard parabolic ($J \ne \mathrm{univ}$) and $n \ge 3$, then $n = 3$ and $J$ is the
maximal parabolic subset omitting Bourbaki node $7$ (index `6`). -/
theorem eq_three_and_maximal_seven_of_E7
    {ht : DynkinType.E7.Valid} (D : ChevalleyDatum .E7 ht)
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin DynkinType.E7.rank)} (hJ : J ≠ Set.univ)
    {n : ℕ} (hn : 3 ≤ n) (hgen : IsGenericallyTransitiveOnFlag D K J n) :
    n = 3 ∧ J = ({⟨6, by decide⟩}ᶜ : Set (Fin DynkinType.E7.rank)) := by
  have huniq : ∀ j : Fin DynkinType.E7.rank, j ∉ J → n = 3 ∧ j = ⟨6, by decide⟩ := fun j hj ↦ by
    have htab :=
      (D.inPopovMaximalParabolicTable_of_notMem_of_isGenericallyTransitiveOnFlag hn hgen hj).1
    have ⟨hn3, h7⟩ := (inPopovMaximalParabolicTable_E7 n (j.1 + 1)).mp htab
    exact ⟨hn3, Fin.ext (by dsimp only; omega)⟩
  obtain ⟨i₀, hi₀, _⟩ := exists_notMem_and_subset_compl_singleton_of_ne_univ hJ
  have ⟨hn3, hi₀6⟩ := huniq i₀ hi₀
  have h6 : (⟨6, by decide⟩ : Fin DynkinType.E7.rank) ∉ J := hi₀6 ▸ hi₀
  refine ⟨hn3, ?_⟩
  ext j
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun hj hjeq ↦ h6 (hjeq ▸ hj), fun hjne ↦ by_contra fun hj ↦ hjne (huniq j hj).2⟩

/-- In types $E_8$, $F_4$, and $G_2$, no proper standard parabolic subgroup ($J \ne \mathrm{univ}$)
admits a generically $n$-transitive action on $(G_D(K) / P_J(K))^n$ for $n \ge 3$. -/
theorem not_isGenericallyTransitiveOnFlag_of_E8_F4_G2
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (htype : t = .E8 ∨ t = .F4 ∨ t = .G2)
    {J : Set (Fin t.rank)} (hJ : J ≠ Set.univ)
    {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsGenericallyTransitiveOnFlag D K J n := by
  intro hgen
  obtain ⟨i, hi, _⟩ := exists_notMem_and_subset_compl_singleton_of_ne_univ hJ
  have htab :=
    (D.inPopovMaximalParabolicTable_of_notMem_of_isGenericallyTransitiveOnFlag hn hgen hi).1
  rcases htype with rfl | rfl | rfl
  · exact not_inPopovMaximalParabolicTable_E8 n (i.1 + 1) htab
  · exact not_inPopovMaximalParabolicTable_F4 n (i.1 + 1) htab
  · exact not_inPopovMaximalParabolicTable_G2 n (i.1 + 1) htab

end NonMaximalFilters

/-! ### Exact Generic Transitivity Degree Formulas -/

section GenericTransitivityDegree

/-- Every maximal-parabolic flag variety over an algebraically closed characteristic-$0$ field $K$
has generic transitivity degree at least $2$, and this degree is invariant under the Bourbaki
diagram opposition involution $-w_0$. -/
theorem flagGenericTransitivityDeg_maximal_ge_two_and_diagramOpposition
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i : Fin t.rank) :
    (2 : ℕ∞) ≤ flagGenericTransitivityDeg D K ({i}ᶜ) ∧
      flagGenericTransitivityDeg D K ({t.diagramOpposition i}ᶜ) =
        flagGenericTransitivityDeg D K ({i}ᶜ) := by
  refine ⟨le_flagGenericTransitivityDeg D K
    ((D.popov_maximalParabolic_genericTransitivity_iff K i 2).mpr (Or.inl le_rfl)), ?_⟩
  exact le_antisymm
    ((flagGenericTransitivityDeg_le_iff D K).mpr fun n hn ↦ le_flagGenericTransitivityDeg D K
      ((D.isGenericallyTransitiveOnFlag_maximal_diagramOpposition_iff K i n).mp hn))
    ((flagGenericTransitivityDeg_le_iff D K).mpr fun n hn ↦ le_flagGenericTransitivityDeg D K
      ((D.isGenericallyTransitiveOnFlag_maximal_diagramOpposition_iff K i n).mpr hn))

/-- For any maximal-parabolic node $i$ outside the Littelmann--Stembridge spherical maximal
parabolic list (in particular, every node in types $E_8$, $F_4$, and $G_2$), the generic
transitivity degree of $G_D(K) / P_{\{i\}^c}(K)$ equals $2$. -/
theorem flagGenericTransitivityDeg_maximal_eq_two_of_not_inSphericalMaximalList
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {i : Fin t.rank} (hi : ¬ t.InSphericalMaximalList (i.1 + 1)) :
    flagGenericTransitivityDeg D K ({i}ᶜ) = 2 := by
  refine le_antisymm ?_
    (D.flagGenericTransitivityDeg_maximal_ge_two_and_diagramOpposition K i).1
  refine (flagGenericTransitivityDeg_le_iff D K).mpr fun n hn ↦ ?_
  rcases (D.popov_maximalParabolic_genericTransitivity_iff K i n).mp hn with hle | htab
  · exact Nat.cast_le.mpr hle
  · exact absurd (inPopovMaximalParabolicTable_imp_inSphericalMaximalList htab) hi

/-- Exact generic transitivity degree for every spherical maximal-parabolic flag variety outside
type $A_l$:
- $3$ for $(B_l, \{1, l\})$, $(C_l, \{1, l\})$, $(D_l, \{1, l - 1, l\})$, and $(E_7, 7)$;
- $4$ for $(E_6, \{1, 6\})$. -/
theorem flagGenericTransitivityDeg_maximal_nonA_spherical
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {i : Fin t.rank} (hi : t.InSphericalMaximalList (i.1 + 1))
    (hnonA : ∀ l, t ≠ .A l) :
    flagGenericTransitivityDeg D K ({i}ᶜ) = if t = .E6 then 4 else 3 := by
  have hmax : ({i}ᶜ : Set (Fin t.rank)) ≠ Set.univ :=
    ne_univ_of_isMaximalParabolicSubset (isMaximalParabolicSubset_compl_singleton i)
  cases t with
  | A l => exact absurd rfl (hnonA l)
  | B l =>
    simp only [reduceCtorEq, ↓reduceIte]
    refine le_antisymm
      ((flagGenericTransitivityDeg_le_iff D K).mpr fun _ hn ↦ (Nat.cast_le (n := 3)).mpr <| by
        by_contra hgt
        exact D.not_isGenericallyTransitiveOnFlag_ge_four_of_BCD K
          (Or.inl ⟨l, rfl⟩) hmax (by omega) hn)
      (le_flagGenericTransitivityDeg D K
        ((D.isGenericallyTransitiveOnFlag_maximal_three_iff_inSphericalMaximalList K i).mpr hi))
  | C l =>
    simp only [reduceCtorEq, ↓reduceIte]
    refine le_antisymm
      ((flagGenericTransitivityDeg_le_iff D K).mpr fun _ hn ↦ (Nat.cast_le (n := 3)).mpr <| by
        by_contra hgt
        exact D.not_isGenericallyTransitiveOnFlag_ge_four_of_BCD K
          (Or.inr (Or.inl ⟨l, rfl⟩)) hmax (by omega) hn)
      (le_flagGenericTransitivityDeg D K
        ((D.isGenericallyTransitiveOnFlag_maximal_three_iff_inSphericalMaximalList K i).mpr hi))
  | D l =>
    simp only [reduceCtorEq, ↓reduceIte]
    refine le_antisymm
      ((flagGenericTransitivityDeg_le_iff D K).mpr fun _ hn ↦ (Nat.cast_le (n := 3)).mpr <| by
        by_contra hgt
        exact D.not_isGenericallyTransitiveOnFlag_ge_four_of_BCD K
          (Or.inr (Or.inr ⟨l, rfl⟩)) hmax (by omega) hn)
      (le_flagGenericTransitivityDeg D K
        ((D.isGenericallyTransitiveOnFlag_maximal_three_iff_inSphericalMaximalList K i).mpr hi))
  | E6 =>
    simp only [↓reduceIte]
    have hi' : i.1 + 1 = 1 ∨ i.1 + 1 = 6 := (inSphericalMaximalList_E6 _).mp hi
    refine le_antisymm
      ((flagGenericTransitivityDeg_le_iff D K).mpr fun n hn ↦ (Nat.cast_le (n := 4)).mpr <| by
        by_cases h3 : 3 ≤ n
        · exact (D.le_four_and_compl_subset_endpoints_of_E6 hmax h3 hn).1
        · omega)
      (le_flagGenericTransitivityDeg D K
        ((D.popov_maximalParabolic_genericTransitivity_iff K i 4).mpr
          (Or.inr ((inPopovMaximalParabolicTable_E6 4 (i.1 + 1)).mpr ⟨Or.inr rfl, hi'⟩))))
  | E7 =>
    simp only [reduceCtorEq, ↓reduceIte]
    refine le_antisymm
      ((flagGenericTransitivityDeg_le_iff D K).mpr fun n hn ↦ (Nat.cast_le (n := 3)).mpr <| by
        by_cases h3 : 3 ≤ n
        · exact le_of_eq (D.eq_three_and_maximal_seven_of_E7 hmax h3 hn).1
        · omega)
      (le_flagGenericTransitivityDeg D K
        ((D.isGenericallyTransitiveOnFlag_maximal_three_iff_inSphericalMaximalList K i).mpr hi))
  | E8 => exact absurd hi (not_inSphericalMaximalList_E8 _)
  | F4 => exact absurd hi (not_inSphericalMaximalList_F4 _)
  | G2 => exact absurd hi (not_inSphericalMaximalList_G2 _)

/-- In type $A_l$, the maximal-parabolic flag variety (Grassmannian $\mathrm{Gr}(i + 1, l + 1)$)
at Bourbaki node $i + 1$ has exact generic transitivity degree
$\lfloor ((l + 1)^2 - 1) / ((i + 1)(l - i)) \rfloor$. -/
theorem flagGenericTransitivityDeg_maximal_A
    {l : ℕ} {ht : (DynkinType.A l).Valid} (D : ChevalleyDatum (.A l) ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i : Fin (DynkinType.A l).rank) :
    flagGenericTransitivityDeg D K ({i}ᶜ) =
      ((((l + 1) ^ 2 - 1) / ((i.1 + 1) * (l - i.1)) : ℕ) : ℕ∞) := by
  have hl : 1 ≤ l := valid_A.mp ht
  have hi_lt : i.1 < l := i.2
  have hp_pos : 0 < (i.1 + 1) * (l - i.1) := Nat.mul_pos (by omega) (by omega)
  have hsub : l + 1 - (i.1 + 1) = l - i.1 := by omega
  have h3tab : (DynkinType.A l).InPopovMaximalParabolicTable 3 (i.1 + 1) :=
    inPopovMaximalParabolicTable_three_iff_inSphericalMaximalList.mpr
      ((inSphericalMaximalList_A l (i.1 + 1)).mpr ⟨hl, by omega, by omega⟩)
  have h3lt : 3 * ((i.1 + 1) * (l - i.1)) < (l + 1) ^ 2 := by
    have hlt := ((inPopovMaximalParabolicTable_A l 3 (i.1 + 1)).mp h3tab).2.2.2.2
    rw [hsub, mul_assoc] at hlt
    exact hlt
  set d : ℕ := ((l + 1) ^ 2 - 1) / ((i.1 + 1) * (l - i.1))
  have hd3 : 3 ≤ d := (Nat.le_div_iff_mul_le hp_pos).mpr (by omega)
  have hd_lt : d * ((i.1 + 1) * (l - i.1)) < (l + 1) ^ 2 := by
    have hle : d * ((i.1 + 1) * (l - i.1)) ≤ (l + 1) ^ 2 - 1 :=
      (Nat.le_div_iff_mul_le hp_pos).mp le_rfl
    have hsq : 1 ≤ (l + 1) ^ 2 := by nlinarith
    omega
  refine le_antisymm ?_ ?_
  · refine (flagGenericTransitivityDeg_le_iff D K).mpr fun n hn ↦ Nat.cast_le.mpr ?_
    rcases (D.popov_maximalParabolic_genericTransitivity_iff K i n).mp hn with hle2 | htab
    · omega
    · have hlt := ((inPopovMaximalParabolicTable_A l n (i.1 + 1)).mp htab).2.2.2.2
      rw [hsub, mul_assoc] at hlt
      exact (Nat.le_div_iff_mul_le hp_pos).mpr (by omega)
  · refine le_flagGenericTransitivityDeg D K
      ((D.popov_maximalParabolic_genericTransitivity_iff K i d).mpr (Or.inr ?_))
    rw [inPopovMaximalParabolicTable_A, hsub, mul_assoc]
    exact ⟨hl, hd3, by omega, by omega, hd_lt⟩

/-- In type $A_l$, the maximal-parabolic flag varieties at the endpoint nodes $i = 0$
(projective space $\mathbb{P}^l$) and $i = l - 1$ (dual projective space $(\mathbb{P}^l)^\vee$)
both have exact generic transitivity degree $l + 2$. -/
theorem flagGenericTransitivityDeg_maximal_A_endpoints
    {l : ℕ} {ht : (DynkinType.A l).Valid} (D : ChevalleyDatum (.A l) ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    flagGenericTransitivityDeg D K
        ({(⟨0, valid_A.mp ht⟩ : Fin (DynkinType.A l).rank)}ᶜ) = (l : ℕ∞) + 2 ∧
      flagGenericTransitivityDeg D K
        ({(⟨l - 1, Nat.sub_lt (valid_A.mp ht) Nat.one_pos⟩ : Fin (DynkinType.A l).rank)}ᶜ) =
        (l : ℕ∞) + 2 := by
  have hl : 0 < l := valid_A.mp ht
  have hfirst : flagGenericTransitivityDeg D K
      ({(⟨0, hl⟩ : Fin (DynkinType.A l).rank)}ᶜ) = (l : ℕ∞) + 2 := by
    rw [D.flagGenericTransitivityDeg_maximal_A K ⟨0, hl⟩]
    have hdiv : ((l + 1) ^ 2 - 1) / ((0 + 1) * (l - 0)) = l + 2 := by
      have hnum : (l + 1) ^ 2 - 1 = (l + 2) * l := by
        have : (l + 1) ^ 2 = (l + 2) * l + 1 := by ring
        omega
      rw [hnum, zero_add, one_mul, Nat.sub_zero, Nat.mul_div_cancel _ hl]
    rw [hdiv, Nat.cast_add, Nat.cast_ofNat]
  refine ⟨hfirst, ?_⟩
  have hrev : (DynkinType.A l).diagramOpposition ⟨0, hl⟩ =
      ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩ := by
    apply Fin.ext
    simp [diagramOpposition_A, Fin.val_rev]
  rw [← hrev, (D.flagGenericTransitivityDeg_maximal_ge_two_and_diagramOpposition K ⟨0, hl⟩).2,
    hfirst]

end GenericTransitivityDegree

end TauCeti.DynkinType.ChevalleyDatum
