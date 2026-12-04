module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SylowMetacyclic

import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherRealization
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.SonnInduction
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Schacher's Global Admissibility Theorem and Sonn's Rational Solvable Criterion

This module proves both Schacher's global admissibility theorem (1968) and J. Sonn's rational
solvable admissibility theorem (1983) unconditionally under standard Lean axioms (via
`PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherRealization` and
`PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.SonnInduction`), and derives
their principal division-algebra, normalized crossed-product, fixed-field descent, and rational
realization corollaries from the (under standard Lean axioms) infrastructure of
`PaperLib.NumberTheory.GlobalBrauerAdmissibility.SylowMetacyclic`.

1. **Schacher's global admissibility theorem** (`exists_numberField_isBrauerAdmissibleGroup`,
   proved unconditionally under standard Lean axioms): every finite group $G$ is $K$-admissible
   over some
   algebraic number field $K$. The proof combines local pro-$p$ realization via Demushkin groups
   over $p$-adic extensions of sufficiently large degree, Krasner's lemma, weak approximation,
   and three-place Frobenius cycle-type realization of $S_{|G|}$.
2. **Sonn's rational solvable admissibility theorem**
   (`isBrauerAdmissibleGroup_rat_of_hasMetacyclicSylowSubgroups` and
   `isBrauerAdmissibleGroup_rat_iff_hasMetacyclicSylowSubgroups`, proved unconditionally under
   standard Lean axioms
   ): a finite solvable group $G$ is $\mathbb{Q}$-admissible if and only if every Sylow subgroup
   of $G$ is metacyclic. Necessity follows from
   `IsBrauerAdmissibleGroup.hasMetacyclicSylowSubgroups_rat`; sufficiency combines idelic
   Shafarevich–Sonn split abelian-by-coprime realization, explicit Kummer realizations over $C_3$,
   $S_3$, $A_4$, and $S_4$ for $\{2, 3\}$-groups, and strong induction along largest odd prime
   Sylow complements.
3. **Corollaries** (all proved unconditionally under standard Lean axioms):
   - Over suitable number fields: maximal-subfield embeddings into central division algebras,
     normalized division crossed products, simple number-field fixed-field subgroup descent, and
     simultaneous chain realizations with telescoping relative-index degrees.
   - Over $\mathbb{Q}$: central division algebra and normalized crossed-product realizations for
     all finite solvable Sylow-metacyclic groups; $\mathbb{Q}$-admissibility of all finite
     metacyclic groups, finite dihedral groups $D_n$ ($n \ge 1$), rank-at-most-two finite abelian
     groups $\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ ($m, n \ge 1$), and $S_3$; the
     exact equivalence with metacyclicity for all finite $p$-groups; and
     $\mathbb{Q}$-admissibility of $S_4$ together with its simultaneous fixed-field tower and
     individual simple number fields of degrees $2$, $6$, and $12$ realizing $A_4$, $V_4$, and
     $\langle (0\,1)(2\,3) \rangle$.

## Main declarations

- `TauCeti.Algebra.exists_numberField_isBrauerAdmissibleGroup`:
  Schacher's global admissibility theorem (proved under standard Lean axioms).
- `TauCeti.Algebra.isBrauerAdmissibleGroup_rat_of_hasMetacyclicSylowSubgroups`:
  sufficiency direction of Sonn's rational solvable admissibility theorem (proved in Lean with
  standard axioms).
- `TauCeti.Algebra.exists_numberField_centralDivisionRing_of_finite`,
  `TauCeti.Algebra.exists_numberField_normalized_crossedProduct_isDivision`,
  `TauCeti.Algebra.exists_numberField_fixedField_subgroup`,
  `TauCeti.Algebra.exists_numberField_chain_fixedField`:
  division-algebra, normalized crossed-product, simple fixed-field descent, and subgroup-chain
  corollaries of Schacher's global admissibility theorem (proved under standard Lean axioms).
- `TauCeti.Algebra.isBrauerAdmissibleGroup_rat_iff_hasMetacyclicSylowSubgroups`,
  `TauCeti.Algebra.exists_rat_centralDivisionRing_of_hasMetacyclicSylowSubgroups`,
  `TauCeti.Algebra.exists_rat_normalized_crossedProduct_isDivision_of_hasMetacyclicSylowSubgroups`,
  `TauCeti.Algebra.isBrauerAdmissibleGroup_rat_of_isMetacyclic`,
  `TauCeti.Algebra.isBrauerAdmissibleGroup_rat_dihedralGroup`,
  `TauCeti.Algebra.isBrauerAdmissibleGroup_rat_multiplicative_zmod_prod`,
  `TauCeti.Algebra.isBrauerAdmissibleGroup_rat_perm_fin_three`,
  `TauCeti.Algebra.isBrauerAdmissibleGroup_rat_iff_isMetacyclic_of_isPGroup`:
  Sonn's biconditional characterization and realizations for metacyclic, dihedral, rank-two
  abelian, $S_3$, and finite $p$-groups (proved under standard Lean axioms).
- `TauCeti.Algebra.isBrauerAdmissibleGroup_rat_perm_fin_four`,
  `TauCeti.Algebra.exists_quadratic_numberField_alternating_fin_four`,
  `TauCeti.Algebra.exists_sextic_numberField_klein_fin_four`,
  `TauCeti.Algebra.exists_degree_twelve_numberField_doubleSwap_fin_four`,
  `TauCeti.Algebra.exists_isGalois_rat_perm_fin_four_chain`:
  $\mathbb{Q}$-admissibility of $S_4$ and its rational fixed-field tower for $A_4$, $V_4$, and
  $\langle (0\,1)(2\,3) \rangle$ (proved under standard Lean axioms).
-/

public section

namespace TauCeti.Algebra

universe u v

/-! ### standard Lean axioms Galois fixed-field transport helpers -/

private theorem isBrauerAdmissibleGroup_fixedField_map
    {F M : Type v} [Field F] [Field M] [_root_.Algebra F M] [hFM : IsBrauerAdmissibleExtension F M]
    {G : Type u} [Group G] (e : G ≃* (M ≃ₐ[F] M)) (H : Subgroup G) :
    IsBrauerAdmissibleGroup (IntermediateField.fixedField (H.map e.toMonoidHom)) H := by
  let H' : Subgroup (M ≃ₐ[F] M) := H.map e.toMonoidHom
  have hH' : IsBrauerAdmissibleGroup (IntermediateField.fixedField H') H' :=
    IsBrauerAdmissibleExtension.isBrauerAdmissibleGroup_fixedField (hKL := hFM) H'
  let eH : H' ≃* H := (H.equivMapOfInjective e.toMonoidHom e.injective).symm
  exact IsBrauerAdmissibleGroup.of_ringEquiv_of_mulEquiv (hG := hH') (RingEquiv.refl _) eH

private theorem exists_numberField_extension_of_isBrauerAdmissibleGroup
    (K : Type) [Field K] [NumberField K] {G : Type u} [Group G] [hG : IsBrauerAdmissibleGroup K G] :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : _root_.Algebra K M)
      (_ : FiniteDimensional K M) (_ : IsGalois K M),
      IsBrauerAdmissibleExtension K M ∧ Nonempty (G ≃* (M ≃ₐ[K] M)) := by
  obtain ⟨M, hMf, hMa, hM, ⟨e₀⟩⟩ := hG.exists_extension
  let _ := hMf; let _ := hMa
  have _ : FiniteDimensional K M := hM.finiteDimensional
  have _ : IsGalois K M := hM.isGalois
  have _ : NumberField M := NumberField.of_module_finite K M
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hM,
    ⟨e₀.symm⟩⟩

private theorem exists_rat_numberField_extension_of_isBrauerAdmissibleGroup
    {G : Type u} [Group G] [hG : IsBrauerAdmissibleGroup ℚ G] :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M),
      IsBrauerAdmissibleExtension ℚ M ∧ Nonempty (G ≃* (M ≃ₐ[ℚ] M)) := by
  obtain ⟨M, hMf, hMa, hM, ⟨e₀⟩⟩ := hG.exists_extension
  let _ := hMf
  have hfin : FiniteDimensional ℚ M :=
    @IsBrauerAdmissibleExtension.finiteDimensional ℚ M _ _ hMa hM
  have _ : NumberField M := @NumberField.of_module_finite ℚ M _ _ _ hMa hfin
  have hEq : hMa = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst hEq
  exact ⟨M, inferInstance, inferInstance, hM, ⟨e₀.symm⟩⟩

/-! ### Schacher's theorem (1968) and Sonn's theorem (1983) -/

/-- **Schacher's global admissibility theorem**: every finite group `G` is `K`-admissible over
some algebraic number field `K`. -/
theorem exists_numberField_isBrauerAdmissibleGroup (G : Type u) [Group G] [Finite G] :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsBrauerAdmissibleGroup K G :=
  exists_numberField_isBrauerAdmissibleGroup_proof G

/-- **Sonn's rational solvable admissibility theorem (sufficiency)**: every finite solvable group
`G` whose Sylow subgroups are all metacyclic is `ℚ`-admissible. -/
theorem isBrauerAdmissibleGroup_rat_of_hasMetacyclicSylowSubgroups
    (G : Type u) [Group G] [Finite G] [Group.IsSolvable G]
    [Group.HasMetacyclicSylowSubgroups G] :
    IsBrauerAdmissibleGroup ℚ G :=
  SchacherSonnProof.isBrauerAdmissibleGroup_rat_of_sylow_metacyclic G

/-! ### Consequences of Schacher's global admissibility theorem -/

/-- Every finite group `G` arises as the Galois group of a finite Galois extension `M/K` of
number fields such that `M` embeds over `K` as a maximal subfield (`finrank K M = deg K D`) of a
finite-dimensional central division `K`-algebra `D`. -/
theorem exists_numberField_centralDivisionRing_of_finite (G : Type u) [Group G] [Finite G] :
    ∃ (K M : Type) (_ : Field K) (_ : NumberField K) (_ : Field M) (_ : NumberField M)
      (_ : _root_.Algebra K M) (_ : FiniteDimensional K M) (_ : IsGalois K M),
      Nonempty (G ≃* (M ≃ₐ[K] M)) ∧
      ∃ (D : Type) (_ : DivisionRing D) (_ : _root_.Algebra K D)
        (_ : _root_.Algebra.IsCentral K D) (_ : FiniteDimensional K D) (_ : M →ₐ[K] D),
        Module.finrank K M = deg K D := by
  obtain ⟨K, hKf, hKnf, hKG⟩ := exists_numberField_isBrauerAdmissibleGroup G
  let _ := hKf; let _ := hKnf
  obtain ⟨M, hMf, hMnf, hMa, hMfin, hMgal, hM, ⟨e⟩⟩ :=
    exists_numberField_extension_of_isBrauerAdmissibleGroup K (G := G)
  exact ⟨K, M, hKf, hKnf, hMf, hMnf, hMa, hMfin, hMgal, ⟨e⟩, hM.exists_centralDivisionRing⟩

/-- Every finite group `G` arises as the Galois group of a finite Galois extension `M/K` of
number fields admitting a normalized `2`-cocycle `c : TwoCocycle K M` whose crossed-product
`K`-algebra `CrossedProduct c` has every nonzero element invertible. -/
theorem exists_numberField_normalized_crossedProduct_isDivision
    (G : Type u) [Group G] [Finite G] :
    ∃ (K M : Type) (_ : Field K) (_ : NumberField K) (_ : Field M) (_ : NumberField M)
      (_ : _root_.Algebra K M) (_ : FiniteDimensional K M) (_ : IsGalois K M),
      Nonempty (G ≃* (M ≃ₐ[K] M)) ∧
      ∃ c : TwoCocycle K M, c.IsNormalized ∧ ∀ z : CrossedProduct c, z ≠ 0 → IsUnit z := by
  obtain ⟨K, hKf, hKnf, hKG⟩ := exists_numberField_isBrauerAdmissibleGroup G
  let _ := hKf; let _ := hKnf
  obtain ⟨M, hMf, hMnf, hMa, hMfin, hMgal, hM, ⟨e⟩⟩ :=
    exists_numberField_extension_of_isBrauerAdmissibleGroup K (G := G)
  exact ⟨K, M, hKf, hKnf, hMf, hMnf, hMa, hMfin, hMgal, ⟨e⟩,
    isBrauerAdmissibleExtension_iff_exists_normalized_twoCocycle_isUnit.mp hM⟩

/-- For any finite group `G` and subgroup `H : Subgroup G`, there exist an algebraic number field
`K` over which `G` is admissible and a simple finite number-field extension `L/K` of degree
`H.index` over which `H` is admissible. -/
theorem exists_numberField_fixedField_subgroup {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) :
    ∃ (K L : Type) (_ : Field K) (_ : NumberField K) (_ : Field L) (_ : NumberField L)
      (_ : _root_.Algebra K L) (_ : FiniteDimensional K L),
      IsBrauerAdmissibleGroup K G ∧
      Module.finrank K L = H.index ∧
      (∃ α : L, IntermediateField.adjoin K {α} = ⊤) ∧
      IsBrauerAdmissibleGroup L H := by
  obtain ⟨K, hKf, hKnf, hKG⟩ := exists_numberField_isBrauerAdmissibleGroup G
  let _ := hKf; let _ := hKnf
  obtain ⟨L, hLf, hLnf, hLa, hLfin, hdeg, hprim, hLH⟩ :=
    exists_numberField_fixedField_of_isBrauerAdmissibleGroup K H
  exact ⟨K, L, hKf, hKnf, hLf, hLnf, hLa, hLfin, hKG, hdeg, hprim, hLH⟩

/-- For any finite group `G` and ascending subgroup chain `C 0 ≤ C 1 ≤ ... ≤ C k = ⊤`, there exist
a finite Galois number-field extension `M/K`, an isomorphism `e : G ≃* (M ≃ₐ[K] M)`, and a
normalized `2`-cocycle `c : TwoCocycle K M` defining a division crossed product such that for
every `i ≤ k`, the fixed field of `(C i).map e` is a simple extension of `K` of degree equal to the
telescoping product of relative indices and realizes `C i` as a Brauer-admissible group. -/
theorem exists_numberField_chain_fixedField {G : Type u} [Group G] [Finite G]
    (C : ℕ → Subgroup G) {k : ℕ} (hmono : ∀ j < k, C j ≤ C (j + 1)) (htop : C k = ⊤) :
    ∃ (K M : Type) (_ : Field K) (_ : NumberField K) (_ : Field M) (_ : NumberField M)
      (_ : _root_.Algebra K M) (_ : FiniteDimensional K M) (_ : IsGalois K M)
      (e : G ≃* (M ≃ₐ[K] M)),
      (∃ c : TwoCocycle K M, c.IsNormalized ∧ ∀ z : CrossedProduct c, z ≠ 0 → IsUnit z) ∧
      ∀ i ≤ k,
        Module.finrank K (IntermediateField.fixedField ((C i).map e.toMonoidHom)) =
          (∏ j ∈ Finset.Ico i k, (C j).relIndex (C (j + 1))) ∧
        (∃ α : IntermediateField.fixedField ((C i).map e.toMonoidHom),
          IntermediateField.adjoin K {α} = ⊤) ∧
        IsBrauerAdmissibleGroup (IntermediateField.fixedField ((C i).map e.toMonoidHom)) (C i) := by
  obtain ⟨K, hKf, hKnf, hKG⟩ := exists_numberField_isBrauerAdmissibleGroup G
  let _ := hKf; let _ := hKnf
  obtain ⟨M, hMf, hMnf, hMa, hMfin, hMgal, hM, ⟨e⟩⟩ :=
    exists_numberField_extension_of_isBrauerAdmissibleGroup K (G := G)
  exact ⟨K, M, hKf, hKnf, hMf, hMnf, hMa, hMfin, hMgal, e,
    isBrauerAdmissibleExtension_iff_exists_normalized_twoCocycle_isUnit.mp hM,
    fun i hi ↦ ⟨finrank_fixedField_map_chain_eq_prod_relIndex e C hmono htop hi,
      Field.exists_primitive_element K (IntermediateField.fixedField ((C i).map e.toMonoidHom)),
      isBrauerAdmissibleGroup_fixedField_map e (C i)⟩⟩

/-! ### Consequences of Sonn's rational solvable admissibility theorem -/

/-- **Sonn's characterization of `ℚ`-admissible finite solvable groups**: a finite solvable group
`G` is `ℚ`-admissible if and only if every Sylow subgroup of `G` is metacyclic. -/
theorem isBrauerAdmissibleGroup_rat_iff_hasMetacyclicSylowSubgroups
    (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] :
    IsBrauerAdmissibleGroup ℚ G ↔ Group.HasMetacyclicSylowSubgroups G :=
  ⟨fun h ↦ @IsBrauerAdmissibleGroup.hasMetacyclicSylowSubgroups_rat _ _ h,
    fun _ ↦ isBrauerAdmissibleGroup_rat_of_hasMetacyclicSylowSubgroups G⟩

/-- Every finite solvable group `G` with metacyclic Sylow subgroups arises as the Galois group of
a finite Galois number field `M/ℚ` embedding over `ℚ` as a maximal subfield
(`finrank ℚ M = deg ℚ D`) of a finite-dimensional central division `ℚ`-algebra `D`. -/
theorem exists_rat_centralDivisionRing_of_hasMetacyclicSylowSubgroups
    (G : Type u) [Group G] [Finite G] [Group.IsSolvable G]
    [Group.HasMetacyclicSylowSubgroups G] :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsGalois ℚ M),
      Nonempty (G ≃* (M ≃ₐ[ℚ] M)) ∧
      ∃ (D : Type) (_ : DivisionRing D) (_ : _root_.Algebra ℚ D)
        (_ : _root_.Algebra.IsCentral ℚ D) (_ : FiniteDimensional ℚ D) (_ : M →ₐ[ℚ] D),
        Module.finrank ℚ M = deg ℚ D := by
  have _ : IsBrauerAdmissibleGroup ℚ G :=
    isBrauerAdmissibleGroup_rat_of_hasMetacyclicSylowSubgroups G
  obtain ⟨M, hMf, hMnf, hM, ⟨e⟩⟩ :=
    exists_rat_numberField_extension_of_isBrauerAdmissibleGroup (G := G)
  let _ := hMf; let _ := hMnf
  have _ : IsGalois ℚ M := hM.isGalois
  exact ⟨M, inferInstance, inferInstance, inferInstance, ⟨e⟩, hM.exists_centralDivisionRing⟩

/-- Every finite solvable group `G` with metacyclic Sylow subgroups arises as the Galois group of
a finite Galois number field `M/ℚ` admitting a normalized `2`-cocycle `c : TwoCocycle ℚ M` whose
crossed-product `ℚ`-algebra `CrossedProduct c` has every nonzero element invertible. -/
theorem exists_rat_normalized_crossedProduct_isDivision_of_hasMetacyclicSylowSubgroups
    (G : Type u) [Group G] [Finite G] [Group.IsSolvable G]
    [Group.HasMetacyclicSylowSubgroups G] :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsGalois ℚ M),
      Nonempty (G ≃* (M ≃ₐ[ℚ] M)) ∧
      ∃ c : TwoCocycle ℚ M, c.IsNormalized ∧ ∀ z : CrossedProduct c, z ≠ 0 → IsUnit z := by
  have _ : IsBrauerAdmissibleGroup ℚ G :=
    isBrauerAdmissibleGroup_rat_of_hasMetacyclicSylowSubgroups G
  obtain ⟨M, hMf, hMnf, hM, ⟨e⟩⟩ :=
    exists_rat_numberField_extension_of_isBrauerAdmissibleGroup (G := G)
  let _ := hMf; let _ := hMnf
  have _ : IsGalois ℚ M := hM.isGalois
  exact ⟨M, inferInstance, inferInstance, inferInstance, ⟨e⟩,
    isBrauerAdmissibleExtension_iff_exists_normalized_twoCocycle_isUnit.mp hM⟩

/-- Every finite metacyclic group `G` is `ℚ`-admissible. -/
theorem isBrauerAdmissibleGroup_rat_of_isMetacyclic
    (G : Type u) [Group G] [Finite G] [Group.IsMetacyclic G] :
    IsBrauerAdmissibleGroup ℚ G :=
  isBrauerAdmissibleGroup_rat_of_hasMetacyclicSylowSubgroups G

/-- Every finite dihedral group `DihedralGroup n` (`n ≠ 0`) is `ℚ`-admissible. -/
theorem isBrauerAdmissibleGroup_rat_dihedralGroup {n : ℕ} [NeZero n] :
    IsBrauerAdmissibleGroup ℚ (DihedralGroup n) :=
  isBrauerAdmissibleGroup_rat_of_isMetacyclic (DihedralGroup n)

/-- Every finite abelian group of rank at most `2`, namely `Multiplicative (ZMod m × ZMod n)` for
nonzero `m` and `n`, is `ℚ`-admissible. -/
theorem isBrauerAdmissibleGroup_rat_multiplicative_zmod_prod
    (m n : ℕ) [NeZero m] [NeZero n] :
    IsBrauerAdmissibleGroup ℚ (Multiplicative (ZMod m × ZMod n)) :=
  isBrauerAdmissibleGroup_rat_of_isMetacyclic (Multiplicative (ZMod m × ZMod n))

/-- The symmetric group `Equiv.Perm (Fin 3)` of order `6` is `ℚ`-admissible. -/
theorem isBrauerAdmissibleGroup_rat_perm_fin_three :
    IsBrauerAdmissibleGroup ℚ (Equiv.Perm (Fin 3)) :=
  isBrauerAdmissibleGroup_rat_of_isMetacyclic (Equiv.Perm (Fin 3))

/-- For every prime `p`, a finite `p`-group `G` is `ℚ`-admissible if and only if `G` is
metacyclic. -/
theorem isBrauerAdmissibleGroup_rat_iff_isMetacyclic_of_isPGroup
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G) :
    IsBrauerAdmissibleGroup ℚ G ↔ Group.IsMetacyclic G := by
  have _ : Group.IsNilpotent G := hG.isNilpotent
  rw [isBrauerAdmissibleGroup_rat_iff_hasMetacyclicSylowSubgroups,
    Group.hasMetacyclicSylowSubgroups_iff_of_isPGroup hG]

/-! ### Rational admissibility of `S₄` and its fixed-field tower -/

/-- The symmetric group `Equiv.Perm (Fin 4)` of order `24` is `ℚ`-admissible. -/
theorem isBrauerAdmissibleGroup_rat_perm_fin_four :
    IsBrauerAdmissibleGroup ℚ (Equiv.Perm (Fin 4)) := by
  have _ : Group.IsSolvable (Equiv.Perm (Fin 4)) :=
    Equiv.Perm.isSolvable (by simp : Nat.card (Fin 4) ≤ 4)
  exact isBrauerAdmissibleGroup_rat_of_hasMetacyclicSylowSubgroups (Equiv.Perm (Fin 4))

/-- There exists a simple quadratic number field `Z₃/ℚ` over which `alternatingGroup (Fin 4)` is
admissible. -/
theorem exists_quadratic_numberField_alternating_fin_four :
    ∃ (Z₃ : Type) (_ : Field Z₃) (_ : NumberField Z₃),
      Module.finrank ℚ Z₃ = 2 ∧
      (∃ α : Z₃, IntermediateField.adjoin ℚ {α} = ⊤) ∧
      IsBrauerAdmissibleGroup Z₃ (alternatingGroup (Fin 4)) := by
  have _ : IsBrauerAdmissibleGroup ℚ (Equiv.Perm (Fin 4)) :=
    isBrauerAdmissibleGroup_rat_perm_fin_four
  simpa only [alternatingGroup.index_eq_two (α := Fin 4)] using
    exists_rat_numberField_fixedField_of_isBrauerAdmissibleGroup (alternatingGroup (Fin 4))

/-- There exists a simple sextic number field `Z₂/ℚ` over which the Klein four-subgroup
`TauCeti.symmetricGroupFourMatchingHom.ker` of `S₄` is admissible. -/
theorem exists_sextic_numberField_klein_fin_four :
    ∃ (Z₂ : Type) (_ : Field Z₂) (_ : NumberField Z₂),
      Module.finrank ℚ Z₂ = 6 ∧
      (∃ α : Z₂, IntermediateField.adjoin ℚ {α} = ⊤) ∧
      IsBrauerAdmissibleGroup Z₂ TauCeti.symmetricGroupFourMatchingHom.ker := by
  have _ : IsBrauerAdmissibleGroup ℚ (Equiv.Perm (Fin 4)) :=
    isBrauerAdmissibleGroup_rat_perm_fin_four
  simpa only [index_ker_symmetricGroupFourMatchingHom] using
    exists_rat_numberField_fixedField_of_isBrauerAdmissibleGroup
      TauCeti.symmetricGroupFourMatchingHom.ker

/-- There exists a simple degree-`12` number field `Z₁/ℚ` over which the cyclic order-`2`
subgroup `Subgroup.zpowers (TauCeti.symmetricGroupFourMatching 0)` of `S₄` is admissible. -/
theorem exists_degree_twelve_numberField_doubleSwap_fin_four :
    ∃ (Z₁ : Type) (_ : Field Z₁) (_ : NumberField Z₁),
      Module.finrank ℚ Z₁ = 12 ∧
      (∃ α : Z₁, IntermediateField.adjoin ℚ {α} = ⊤) ∧
      IsBrauerAdmissibleGroup Z₁ (Subgroup.zpowers (TauCeti.symmetricGroupFourMatching 0)) := by
  have _ : IsBrauerAdmissibleGroup ℚ (Equiv.Perm (Fin 4)) :=
    isBrauerAdmissibleGroup_rat_perm_fin_four
  simpa only [index_zpowers_symmetricGroupFourMatching_zero] using
    exists_rat_numberField_fixedField_of_isBrauerAdmissibleGroup
      (Subgroup.zpowers (TauCeti.symmetricGroupFourMatching 0))

/-- **Simultaneous rational `S₄` realization and fixed-field tower**: there exist a Galois number
field `M/ℚ`, an isomorphism `e : Equiv.Perm (Fin 4) ≃* (M ≃ₐ[ℚ] M)`, and a normalized `2`-cocycle
`c : TwoCocycle ℚ M` defining a division crossed product such that every subgroup `H ≤ S₄` has
simple fixed field `M^{e(H)}` of degree `[S₄ : H]` over `ℚ` over which `H` is admissible, and the
fixed fields of `A₄`, `V₄`, and `⟨(0 1)(2 3)⟩` have degrees `2`, `6`, and `12` over `ℚ`. -/
theorem exists_isGalois_rat_perm_fin_four_chain :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsGalois ℚ M)
      (e : Equiv.Perm (Fin 4) ≃* (M ≃ₐ[ℚ] M)),
      (∃ c : TwoCocycle ℚ M, c.IsNormalized ∧ ∀ z : CrossedProduct c, z ≠ 0 → IsUnit z) ∧
      (∀ H : Subgroup (Equiv.Perm (Fin 4)),
        Module.finrank ℚ (IntermediateField.fixedField (H.map e.toMonoidHom)) = H.index ∧
        (∃ α : IntermediateField.fixedField (H.map e.toMonoidHom),
          IntermediateField.adjoin ℚ {α} = ⊤) ∧
        IsBrauerAdmissibleGroup (IntermediateField.fixedField (H.map e.toMonoidHom)) H) ∧
      Module.finrank ℚ
        (IntermediateField.fixedField ((alternatingGroup (Fin 4)).map e.toMonoidHom)) = 2 ∧
      Module.finrank ℚ
        (IntermediateField.fixedField
          (TauCeti.symmetricGroupFourMatchingHom.ker.map e.toMonoidHom)) = 6 ∧
      Module.finrank ℚ
        (IntermediateField.fixedField
          ((Subgroup.zpowers (TauCeti.symmetricGroupFourMatching 0)).map e.toMonoidHom)) = 12 := by
  have _ : IsBrauerAdmissibleGroup ℚ (Equiv.Perm (Fin 4)) :=
    isBrauerAdmissibleGroup_rat_perm_fin_four
  obtain ⟨M, hMf, hMnf, hM, ⟨e⟩⟩ :=
    exists_rat_numberField_extension_of_isBrauerAdmissibleGroup (G := Equiv.Perm (Fin 4))
  let _ := hMf; let _ := hMnf
  have _ : IsGalois ℚ M := hM.isGalois
  exact ⟨M, inferInstance, inferInstance, inferInstance, e,
    isBrauerAdmissibleExtension_iff_exists_normalized_twoCocycle_isUnit.mp hM,
    fun H ↦ ⟨finrank_fixedField_map_eq_index e H,
      Field.exists_primitive_element ℚ (IntermediateField.fixedField (H.map e.toMonoidHom)),
      isBrauerAdmissibleGroup_fixedField_map e H⟩,
    finrank_fixedField_alternating_perm_fin_four e,
    finrank_fixedField_klein_perm_fin_four e,
    finrank_fixedField_doubleSwap_perm_fin_four e⟩

end TauCeti.Algebra
