module

public import PaperLib.NumberTheory.NumberField.CohenLenstra.Basic
public import PaperLib.NumberTheory.NumberField.NumberFieldCounting.Defs
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import PaperLib.NumberTheory.NumberField.FixedDegreeHermite

/-!
# $\ell$-Primary Class Groups, Malle's Exponent, Extension Counting, and Conjectures

This module develops class-group $\ell$-primary torsion, exact Malle $a$-invariants and exponents
on canonical permutation carriers, Hermite--Minkowski finiteness and polynomial upper bounds for
abstract Galois extension counting, equivalence with canonical permutation Galois extension
counting for regular permutation groups, and canonical open-conjecture `Prop` predicates for the
imaginary quadratic Cohen--Lenstra heuristic under standard Lean axioms:
1. `NumberField.lPrimaryClassGroup` and `NumberField.natCard_lPrimaryClassGroup`: the
   $\ell$-primary ideal class subgroup $\mathrm{Cl}(K)[\ell^\infty]$ has order
   $\ell^{v_\ell(h(K))}$.
2. `Equiv.Perm.one_le_permIndex_of_ne_one`, `Subgroup.malleA_regularPermSubgroup_prime`, and
   `Subgroup.malleA_top`: exact minimal positive indices $a_{\mathbb{N}}(C_p) = p - 1$ and
   $a_{\mathbb{N}}(S_n) = 1$ ($n \ge 2$) on `Subgroup.malleA` and `Subgroup.regularPermSubgroup`.
3. `NumberField.abstractGaloisExtensionSet`, `NumberField.abstractGaloisExtensionCount`,
   Hermite--Minkowski finiteness, effective polynomial upper bound
   $N_{\mathrm{Gal}}(K, \Gamma; X) \le C X^B$, trivial-group witness
   $N_{\mathrm{Gal}}(K, 1; X) = 1$, and equivalence with canonical
   `NumberField.galoisExtensionCount` for regular permutation groups.
4. Canonical open-conjecture `Prop` predicates `NumberField.CohenLenstraImagQuadConjectureAt`
   and `NumberField.CohenLenstraImagQuadConjecture`.

## Main declarations

* `NumberField.lPrimaryClassGroup`, `NumberField.mem_lPrimaryClassGroup_iff`,
  `NumberField.natCard_lPrimaryClassGroup`.
* `Equiv.Perm.one_le_permIndex_of_ne_one`, `Subgroup.malleA_regularPermSubgroup_prime`,
  `Subgroup.malleA_top`.
* `NumberField.abstractGaloisExtensionSet`, `NumberField.abstractGaloisExtensionSet_def`,
  `NumberField.abstractGaloisExtensionCount`, `NumberField.abstractGaloisExtensionCount_def`,
  `NumberField.finite_abstractGaloisExtensionSet`,
  `NumberField.exists_abstractGaloisExtensionCount_le_pow`,
  `NumberField.abstractGaloisExtensionCount_punit`,
  `NumberField.galoisExtensionCount_eq_abstractGaloisExtensionCount_of_regular`.
* `NumberField.negFundDiscrCount`, `NumberField.negFundDiscrCount_def`,
  `NumberField.negFundDiscrClassGroupCount`, `NumberField.negFundDiscrClassGroupCount_def`,
  `NumberField.CohenLenstraImagQuadConjectureAt`, `NumberField.CohenLenstraImagQuadConjecture`.
-/

public section
noncomputable section

open IntermediateField IsDedekindDomain NumberField TauCeti

namespace NumberField

/-- The **$\ell$-primary ideal class subgroup**
$\mathrm{Cl}(K)[\ell^\infty] = \{c \in \mathrm{Cl}(K) \mid \exists m \ge 0,\,c^{\ell^m} = 1\}$. -/
def lPrimaryClassGroup (K : Type*) [Field K] (ℓ : ℕ) :
    Subgroup (ClassGroup (𝓞 K)) where
  carrier := {c | ∃ m : ℕ, c ^ (ℓ ^ m) = 1}
  one_mem' := by exact ⟨0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by
      rw [mul_pow, pow_add, pow_mul, ha, one_pow, one_mul, mul_comm (ℓ ^ a), pow_mul, hb, one_pow]⟩
  inv_mem' := by rintro _ ⟨a, ha⟩; exact ⟨a, by rw [inv_pow, ha, inv_one]⟩

@[simp, grind =]
theorem mem_lPrimaryClassGroup_iff {K : Type*} [Field K] {ℓ : ℕ}
    {c : ClassGroup (𝓞 K)} : c ∈ lPrimaryClassGroup K ℓ ↔ ∃ m : ℕ, c ^ (ℓ ^ m) = 1 := Iff.rfl

/-- For any prime $\ell$, $\mathrm{Cl}(K)[\ell^\infty]$ is a finite abelian $\ell$-group of order
$\ell^{v_\ell(h(K))}$. -/
theorem natCard_lPrimaryClassGroup (K : Type*) [Field K] [NumberField K] {ℓ : ℕ} (hℓ : ℓ.Prime) :
    IsPGroup ℓ (lPrimaryClassGroup K ℓ) ∧
      Nat.card (lPrimaryClassGroup K ℓ) = ℓ ^ padicValNat ℓ (NumberField.classNumber K) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hpgrp : IsPGroup ℓ (lPrimaryClassGroup K ℓ) := fun ⟨c, m, hm⟩ ↦ ⟨m, Subtype.ext hm⟩
  refine ⟨hpgrp, ?_⟩
  let P : Sylow ℓ (ClassGroup (𝓞 K)) := Classical.arbitrary _
  have hPnorm : P.Normal := P.toSubgroup.normal_of_isMulCommutative
  have heq : lPrimaryClassGroup K ℓ = P.toSubgroup :=
    le_antisymm (hpgrp.le_sylow_of_normal P) fun c hc ↦
      let ⟨m, hm⟩ := P.isPGroup ⟨c, hc⟩
      ⟨m, congrArg Subtype.val hm⟩
  rw [heq, P.card_eq_multiplicity, Nat.card_eq_fintype_card, ← NumberField.classNumber,
    Nat.factorization_def _ hℓ, ← Nat.padicValNat_def]

end NumberField

namespace Equiv.Perm

open PaperLib.Equiv.Perm

/-- Every non-identity permutation in $S_n$ has permutation index at least $1$. -/
theorem one_le_permIndex_of_ne_one {n : ℕ} {g : Perm (Fin n)} (hg : g ≠ 1) :
    1 ≤ permIndex g :=
  permIndex_pos_of_ne_one hg

end Equiv.Perm

namespace Subgroup

open PaperLib.Subgroup PaperLib.Equiv.Perm

/-- **Malle $a$-invariant of a regular cyclic subgroup $C_p \hookrightarrow S_p$** ($p$ prime):
$a_{\mathbb{N}}(C_p) = p - 1$ for any regular permutation embedding of `Multiplicative (ZMod p)`
into `Equiv.Perm (Fin p)`. -/
theorem malleA_regularPermSubgroup_prime {p : ℕ} (hp : p.Prime)
    (e : Multiplicative (ZMod p) ≃ Fin (Nat.card (Multiplicative (ZMod p)))) :
    PaperLib.Subgroup.malleA (regularPermSubgroup e) = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let m : ℕ := Nat.card (Multiplicative (ZMod p))
  have hm_eq : m = p := by
    change Nat.card (Multiplicative (ZMod p)) = p
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card p]
  let φ : Multiplicative (ZMod p) →* Equiv.Perm (Fin m) :=
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom (Multiplicative (ZMod p)) _)
  have hstep (a : Multiplicative (ZMod p)) (y : Fin m) :
      e.symm ((φ a) y) = a * e.symm y := by
    change e.symm (e (a * e.symm y)) = a * e.symm y
    exact e.symm_apply_apply _
  have hperm : ∀ g : Equiv.Perm (Fin m), g ∈ regularPermSubgroup e → g ≠ 1 →
      PaperLib.Equiv.Perm.permIndex g = p - 1 := fun g hg_mem hg ↦ by
    obtain ⟨a, ha_eq⟩ := hg_mem
    have ha : a ≠ 1 := fun h1 ↦ hg (ha_eq ▸ h1 ▸ map_one φ)
    have ha_add : a.toAdd ≠ 0 := fun h0 ↦ ha (Additive.toMul.injective h0)
    have hsame : ∀ x y : Fin m, g.SameCycle x y := fun x y ↦ by
      let k : ℕ := ((e.symm y).toAdd * (a.toAdd)⁻¹ - (e.symm x).toAdd * (a.toAdd)⁻¹).val
      refine ⟨(k : ℤ), ?_⟩
      rw [zpow_natCast, ← ha_eq, ← map_pow]
      apply e.symm.injective
      rw [hstep (a ^ k) x]
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, sub_mul, mul_assoc,
        mul_assoc, inv_mul_cancel₀ ha_add, mul_one, mul_one, sub_add_cancel]
    have : Nonempty (Fin m) := ⟨e 1⟩
    rw [PaperLib.Equiv.Perm.permIndex_def, TauCeti.orbitCount_eq_one_of_forall_sameCycle hsame,
      hm_eq]
  let a₁ : Multiplicative (ZMod p) := .ofAdd 1
  have hg₀_ne : φ a₁ ≠ 1 := fun h1 ↦ by
    have h0 := congrArg e.symm (Equiv.Perm.congr_fun h1 (e 1))
    rw [hstep a₁ (e 1), e.symm_apply_apply, Equiv.Perm.coe_one, id_eq,
      e.symm_apply_apply] at h0
    have h0' := congrArg Multiplicative.toAdd h0
    rw [toAdd_mul, toAdd_one, add_zero, toAdd_ofAdd] at h0'
    exact one_ne_zero h0'
  have hle : PaperLib.Subgroup.malleA (regularPermSubgroup e) ≤ p - 1 :=
    (hperm (φ a₁) ⟨a₁, rfl⟩ hg₀_ne) ▸
      malleA_le_permIndex (G := regularPermSubgroup e) ⟨a₁, rfl⟩ hg₀_ne
  obtain ⟨g, hg_mem, hg_ne, hg_eq⟩ := exists_mem_malleASet_eq
    (U := (regularPermSubgroup e : Set (Equiv.Perm (Fin m)))) ⟨φ a₁, ⟨a₁, rfl⟩, hg₀_ne⟩
  exact le_antisymm hle (le_of_eq ((hperm g hg_mem hg_ne).symm.trans hg_eq))

/-- **Malle $a$-invariant of $S_n$ ($n \ge 2$)**: $a_{\mathbb{N}}(S_n) = 1$. -/
@[simp]
theorem malleA_top {n : ℕ} (hn : 2 ≤ n) :
    PaperLib.Subgroup.malleA (⊤ : Subgroup (Equiv.Perm (Fin n))) = 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let τ : Equiv.Perm (Fin n) := Equiv.swap i₀ i₁
  have hτ1 : τ ≠ 1 := fun h ↦ h01 (by simpa [τ] using (Equiv.Perm.congr_fun h i₀).symm)
  have htop_ne : (⊤ : Subgroup (Equiv.Perm (Fin n))) ≠ ⊥ :=
    ne_bot_iff_exists_ne_one.mpr ⟨⟨τ, trivial⟩, Subtype.coe_ne_coe.mp hτ1⟩
  exact le_antisymm
    (PaperLib.Equiv.Perm.permIndex_swap h01 ▸ malleA_le_permIndex (G := ⊤) trivial hτ1)
    (malleA_pos htop_ne)

end Subgroup

namespace NumberField

open PaperLib.NumberField

/-- Set $\mathcal{E}_{\mathrm{Gal}}(K, \Gamma; X)$ of finite Galois extensions
$L \subseteq K^{\mathrm{sep}}$ with $\mathrm{Gal}(L/K) \simeq \Gamma$ and
$N_{K/\mathbb{Q}}(\mathfrak{d}_{L/K}) \le X$. -/
@[expose] def abstractGaloisExtensionSet (K : Type*) [Field K] [NumberField K] (Γ : Type*)
    [Group Γ] (X : ℝ) : Set (IntermediateField K (SeparableClosure K)) :=
  {L | ∃ (hfin : FiniteDimensional K L) (_ : IsGalois K L),
    Nonempty (Gal(L/K) ≃* Γ) ∧
    ((@intermediateRelDiscrNorm K _ _ L hfin : ℕ) : ℝ) ≤ X}

/-- Definitional expansion of `NumberField.abstractGaloisExtensionSet`. -/
theorem abstractGaloisExtensionSet_def (K : Type*) [Field K] [NumberField K]
    (Γ : Type*) [Group Γ] (X : ℝ) :
    abstractGaloisExtensionSet K Γ X =
      {L : IntermediateField K (SeparableClosure K) |
        ∃ (hfin : FiniteDimensional K L) (_ : IsGalois K L),
        Nonempty (Gal(L/K) ≃* Γ) ∧
        ((@intermediateRelDiscrNorm K _ _ L hfin : ℕ) : ℝ) ≤ X} := rfl

/-- Counting function
$N_{\mathrm{Gal}}(K, \Gamma; X) = |\mathcal{E}_{\mathrm{Gal}}(K, \Gamma; X)|$. -/
@[expose] def abstractGaloisExtensionCount (K : Type*) [Field K] [NumberField K] (Γ : Type*)
    [Group Γ] (X : ℝ) : ℕ :=
  (abstractGaloisExtensionSet K Γ X).ncard

/-- Definitional expansion of `NumberField.abstractGaloisExtensionCount`. -/
theorem abstractGaloisExtensionCount_def (K : Type*) [Field K] [NumberField K]
    (Γ : Type*) [Group Γ] (X : ℝ) :
    abstractGaloisExtensionCount K Γ X = (abstractGaloisExtensionSet K Γ X).ncard := rfl

private lemma natAbs_discr_eq_pow_mul_absNorm_relDiscr {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    (NumberField.discr L).natAbs =
      (NumberField.discr K).natAbs ^ Module.finrank K L *
        Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L)) := by
  have _ : IsScalarTower ℤ (𝓞 K) (𝓞 L) := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h := congrArg Ideal.absNorm (TauCeti.relDiscr_tower (A := ℤ) (B := 𝓞 K) (C := 𝓞 L))
  rw [← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
    TauCeti.NumberField.relDiscr_int_ringOfIntegers L,
    TauCeti.NumberField.relDiscr_int_ringOfIntegers K, map_mul, map_pow, Ideal.relNorm_int,
    ← Int.span_natAbs (NumberField.discr L), ← Int.span_natAbs (NumberField.discr K),
    Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton,
    Ideal.absNorm_span_singleton, Algebra.norm_natCast, Algebra.norm_natCast,
    Algebra.norm_natCast, Module.finrank_self, pow_one, pow_one, pow_one, Int.natAbs_natCast,
    Int.natAbs_natCast, Int.natAbs_natCast] at h
  exact h

private abbrev boundedDegExtSet (K : Type*) [Field K] [NumberField K] (m : ℕ) (X : ℝ) :
    Set (IntermediateField K (SeparableClosure K)) :=
  {M | ∃ (hfin : FiniteDimensional K M), Module.finrank K M ≤ m ∧
    ((@intermediateRelDiscrNorm K _ _ M hfin : ℕ) : ℝ) ≤ X}

private lemma subset_hermite_image (K : Type*) [Field K] [NumberField K] (m : ℕ) (X : ℝ) :
    let d := Module.finrank ℚ K * m
    let DK : ℝ := (((NumberField.discr K).natAbs ^ m : ℕ) : ℝ)
    ∃ f : boundedDegExtSet K m X →
      {F : IntermediateField ℚ (SeparableClosure K) // FiniteDimensional ℚ F},
      Function.Injective f ∧
      Set.range f ⊆ {F | Module.finrank ℚ F.1 ≤ d ∧
        have : _root_.NumberField F.1 := @NumberField.mk _ _ inferInstance F.2
        ((NumberField.discr F.1).natAbs : ℝ) ≤ DK * X} := by
  intro d DK
  have _ : IsScalarTower ℚ K (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  refine ⟨fun u ↦
    ⟨u.1.restrictScalars ℚ, by
      rcases u.2 with ⟨hfin, _, _⟩
      let _ : FiniteDimensional K u.1 := hfin
      let _ : IsScalarTower ℚ K (u.1 : IntermediateField K (SeparableClosure K)) :=
        IsScalarTower.of_algebraMap_eq fun q ↦ Subtype.ext <| by
          change algebraMap ℚ (SeparableClosure K) q =
            algebraMap K (SeparableClosure K) (algebraMap ℚ K q)
          exact IsScalarTower.algebraMap_apply ℚ K (SeparableClosure K) q
      exact @Module.Finite.trans ℚ K u.1 _ _ _ _ _ _ _ inferInstance hfin⟩,
    fun u₁ u₂ h ↦ Subtype.ext <| IntermediateField.ext fun x ↦
      SetLike.ext_iff.mp (congrArg Subtype.val h) x, ?_⟩
  rintro _ ⟨⟨M, hfin, hdeg, hX⟩, rfl⟩
  let _ : FiniteDimensional K M := hfin
  let _ : NumberField M := numberFieldOfIntermediateField K M
  have hX' : (Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 M)) : ℝ) ≤ X := by
    simpa [intermediateRelDiscrNorm_def] using hX
  have _ : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  refine ⟨?_, ?_⟩
  · change Module.finrank ℚ M ≤ Module.finrank ℚ K * m
    rw [← Module.finrank_mul_finrank ℚ K M]; exact Nat.mul_le_mul_left _ hdeg
  · change ((NumberField.discr M).natAbs : ℝ) ≤ DK * X
    rw [natAbs_discr_eq_pow_mul_absNorm_relDiscr (K := K) (L := M), Nat.cast_mul]
    by_cases hX0 : 0 ≤ X
    · have hDK : (((NumberField.discr K).natAbs ^ Module.finrank K M : ℕ) : ℝ) ≤ DK :=
        Nat.cast_le.mpr (Nat.pow_le_pow_right
          (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))) hdeg)
      exact mul_le_mul hDK hX' (Nat.cast_nonneg _) (by positivity)
    · exfalso
      have hpos : 0 < Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 M)) :=
        Ideal.absNorm_pos_of_nonZeroDivisors ⟨_, mem_nonZeroDivisors_of_ne_zero
          TauCeti.relDiscr_ne_bot⟩
      have : (1 : ℝ) ≤ (Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 M)) : ℝ) :=
        Nat.one_le_cast.mpr hpos
      linarith

/-- **Hermite--Minkowski finiteness of `abstractGaloisExtensionSet`** for every group $\Gamma$
(empty when $\Gamma$ is infinite). -/
theorem finite_abstractGaloisExtensionSet (K : Type*) [Field K] [NumberField K]
    (Γ : Type*) [Group Γ] (X : ℝ) :
    (abstractGaloisExtensionSet K Γ X).Finite := by
  obtain ⟨f, hfinj, hfrange⟩ := subset_hermite_image K (Nat.card Γ) X
  have hfinT := PaperLib.NumberField.finite_setOf_finrank_le_natAbs_discr_le (SeparableClosure K)
    (Module.finrank ℚ K * Nat.card Γ)
    ((((NumberField.discr K).natAbs ^ Nat.card Γ : ℕ) : ℝ) * X)
  have : Finite (boundedDegExtSet K (Nat.card Γ) X) := by
    have : Finite _ := hfinT.to_subtype
    exact Finite.of_injective (Set.codRestrict f _ fun u ↦ hfrange ⟨u, rfl⟩)
      fun a b h ↦ hfinj (congrArg Subtype.val h)
  refine Set.toFinite (boundedDegExtSet K (Nat.card Γ) X) |>.subset
    fun L ⟨hfin, _, ⟨e⟩, hX⟩ ↦ ⟨hfin, ?_, hX⟩
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv]

/-- **Polynomial upper bound on `abstractGaloisExtensionCount`** depending only on $K$ and
$|\Gamma|$. -/
theorem exists_abstractGaloisExtensionCount_le_pow (K : Type*) [Field K] [NumberField K]
    (Γ : Type*) [Group Γ] [Finite Γ] :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      (abstractGaloisExtensionCount K Γ X : ℝ) ≤ C * X ^ B := by
  have hΓ : 1 ≤ Nat.card Γ := Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr ⟨⟨1⟩, inferInstance⟩)
  set d := Module.finrank ℚ K * Nat.card Γ
  have hd : 1 ≤ d := Nat.mul_pos Module.finrank_pos hΓ
  set DK : ℝ := (((NumberField.discr K).natAbs ^ Nat.card Γ : ℕ) : ℝ)
  have hDK1 : 1 ≤ DK :=
    Nat.one_le_cast.mpr (Nat.one_le_pow _ _
      (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))))
  set C₀ : ℝ := ((2 * ((2 ^ d + 2) ^ d * d.choose (d / 2)) + 3) ^ (d + 1) * d : ℝ)
  refine ⟨C₀ * DK ^ (d * (d + 1)), d * (d + 1), by positivity, fun X hX ↦ ?_⟩
  obtain ⟨f, hfinj, hfrange⟩ := subset_hermite_image K (Nat.card Γ) X
  have hsub : abstractGaloisExtensionSet K Γ X ⊆ boundedDegExtSet K (Nat.card Γ) X :=
    fun L ⟨hfin, _, ⟨e⟩, hXL⟩ ↦
      ⟨hfin, by rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv], hXL⟩
  have hfinT :=
    PaperLib.NumberField.finite_setOf_finrank_le_natAbs_discr_le (SeparableClosure K) d (DK * X)
  have hfinD : (boundedDegExtSet K (Nat.card Γ) X).Finite := by
    have : Finite _ := hfinT.to_subtype
    have : Finite (boundedDegExtSet K (Nat.card Γ) X) :=
      Finite.of_injective (Set.codRestrict f _ fun u ↦ hfrange ⟨u, rfl⟩)
        fun a b h ↦ hfinj (congrArg Subtype.val h)
    exact Set.toFinite _
  have hncard_le : abstractGaloisExtensionCount K Γ X ≤
      {F : {F : IntermediateField ℚ (SeparableClosure K) // FiniteDimensional ℚ F} |
        Module.finrank ℚ F.1 ≤ d ∧
        have : _root_.NumberField F.1 := @NumberField.mk _ _ inferInstance F.2
        ((NumberField.discr F.1).natAbs : ℝ) ≤ DK * X}.ncard := by
    refine (Set.ncard_le_ncard hsub hfinD).trans ?_
    have heq : (boundedDegExtSet K (Nat.card Γ) X).ncard = (Set.range f).ncard := by
      rw [Set.ncard_def, Set.ncard_def]
      exact Nat.card_congr (Equiv.ofInjective f hfinj)
    exact heq ▸ Set.ncard_le_ncard hfrange hfinT
  calc (abstractGaloisExtensionCount K Γ X : ℝ)
      ≤ _ := by exact_mod_cast hncard_le
    _ ≤ C₀ * (DK * X) ^ (d * (d + 1)) :=
        PaperLib.NumberField.ncard_setOf_finrank_le_natAbs_discr_le_le_pow (SeparableClosure K) d
          (one_le_mul_of_one_le_of_one_le hDK1 hX)
    _ = (C₀ * DK ^ (d * (d + 1))) * X ^ (d * (d + 1)) := by
        simp only [C₀]; rw [mul_pow]; ring

/-- For the trivial group $\Gamma = 1$ (`PUnit`) and $X \ge 1$,
`abstractGaloisExtensionCount K PUnit X = 1`. -/
@[simp, grind =]
theorem abstractGaloisExtensionCount_punit (K : Type*) [Field K] [NumberField K]
    {X : ℝ} (hX : 1 ≤ X) :
    abstractGaloisExtensionCount K PUnit X = 1 := by
  have hset : abstractGaloisExtensionSet K PUnit X = {⊥} := by
    ext L; simp only [abstractGaloisExtensionSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hfin, hgal, ⟨e⟩, _⟩ ↦ ?_, fun hL ↦ ?_⟩
    · refine IntermediateField.finrank_eq_one_iff.mp ?_
      rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv, Nat.card_unique]
    · subst hL
      let B : IntermediateField K (SeparableClosure K) := ⊥
      have hsub : Subsingleton Gal(B/K) :=
        ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ by
          obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp x.2
          have hx : x = algebraMap K B k := Subtype.ext hk.symm
          rw [hx, σ.commutes, τ.commutes]⟩
      let eqvUnit : Gal(B/K) ≃* PUnit :=
        { toFun := fun _ ↦ PUnit.unit, invFun := fun _ ↦ 1
          left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      refine ⟨inferInstance, inferInstance, ⟨eqvUnit⟩, ?_⟩
      let _ : NumberField B := numberFieldOfIntermediateField K B
      have hbot_eq : NumberField.discr B = NumberField.discr K :=
        NumberField.discr_eq_discr_of_algEquiv B
          ((IntermediateField.botEquiv K (SeparableClosure K)).restrictScalars ℚ)
      have htower := natAbs_discr_eq_pow_mul_absNorm_relDiscr (K := K) (L := B)
      rw [hbot_eq, IntermediateField.finrank_bot, pow_one] at htower
      have hne : (NumberField.discr K).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)
      have habs : Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 B)) = 1 :=
        mul_left_cancel₀ hne (htower.symm.trans (mul_one _).symm)
      rw [intermediateRelDiscrNorm_def]
      simpa [B, habs] using hX
  rw [abstractGaloisExtensionCount, hset, Set.ncard_singleton]

/-- When $G \le S_n$ acts regularly ($G$ transitive and $|G| = n$), the canonical
`NumberField.galoisExtensionCount K hn G X` coincides with `abstractGaloisExtensionCount K G X`. -/
theorem galoisExtensionCount_eq_abstractGaloisExtensionCount_of_regular
    (K : Type*) [Field K] [NumberField K] {n : ℕ} (hn : 0 < n)
    (G : Subgroup (Equiv.Perm (Fin n))) [MulAction.IsPretransitive G (Fin n)]
    (hreg : Nat.card G = n) (X : ℝ) :
    galoisExtensionCount K hn G X = abstractGaloisExtensionCount K G X := by
  classical
  suffices galoisExtensionSetBounded K hn G X = abstractGaloisExtensionSet K G X by
    rw [galoisExtensionCount_def, abstractGaloisExtensionCount, this]
  ext M
  rw [mem_galoisExtensionSetBounded_iff]
  refine ⟨fun ⟨hL, hX⟩ ↦ ?_, fun ⟨hfin, hgal, ⟨f⟩, hX⟩ ↦ ?_⟩
  · obtain ⟨π, rfl⟩ := (hasGaloisClosureGroup_def K hn G M).mp hL
    have hopen := ContinuousSurjection.isOpen_comap π (PaperLib.Subgroup.pointStab hn G)
    have hfix : (π.fixedFieldOfSubgroup (PaperLib.Subgroup.pointStab hn G)).fixingSubgroup =
        (PaperLib.Subgroup.pointStab hn G).comap π.toMonoidHom :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ hopen⟩
    have hcard_pointStab : Nat.card (PaperLib.Subgroup.pointStab hn G) = 1 := by
      have hstab_eq : PaperLib.Subgroup.pointStab hn G =
          MulAction.stabilizer G (⟨0, hn⟩ : Fin n) := by
        ext g; simp [PaperLib.Subgroup.mem_pointStab_iff, MulAction.mem_stabilizer_iff]; rfl
      have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G (⟨0, hn⟩ : Fin n)
      simp only [← Nat.card_eq_fintype_card] at hmul
      have horb : Nat.card (MulAction.orbit G (⟨0, hn⟩ : Fin n)) = n := by
        rw [MulAction.orbit_eq_univ G (⟨0, hn⟩ : Fin n), Nat.card_congr (Equiv.Set.univ (Fin n)),
          Nat.card_eq_fintype_card, Fintype.card_fin]
      rw [horb, hreg, ← hstab_eq] at hmul
      exact mul_left_cancel₀ hn.ne' (hmul.trans (mul_one n).symm)
    have hsub_pointStab : Subsingleton (PaperLib.Subgroup.pointStab hn G) :=
      Nat.card_eq_one_iff_unique.mp hcard_pointStab |>.1
    have hpointStab_bot : PaperLib.Subgroup.pointStab hn G = ⊥ := Subgroup.eq_bot_of_subsingleton _
    have hcomap_eq : (PaperLib.Subgroup.pointStab hn G).comap π.toMonoidHom =
        π.toMonoidHom.ker := by
      rw [hpointStab_bot]; ext x; simp
    have hfix_ker : (π.fixedFieldOfSubgroup (PaperLib.Subgroup.pointStab hn G)).fixingSubgroup =
        π.toMonoidHom.ker :=
      hfix.trans hcomap_eq
    have hgal : IsGalois K (π.fixedFieldOfSubgroup (PaperLib.Subgroup.pointStab hn G)) :=
      (InfiniteGalois.normal_iff_isGalois _).mp (hfix_ker ▸ π.toMonoidHom.normal_ker)
    have hgal_eqv : Gal(π.fixedFieldOfSubgroup (PaperLib.Subgroup.pointStab hn G)/K) ≃* G :=
      (TauCeti.quotientFixingSubgroupEquiv K (SeparableClosure K) _).toMulEquiv.symm.trans <|
        (QuotientGroup.quotientMulEquivOfEq hfix_ker).trans <|
          (QuotientGroup.quotientKerEquivRange π.toMonoidHom).trans <|
            MulEquiv.subgroupCongr (MonoidHom.range_eq_top.mpr π.surjective) |>.trans
              Subgroup.topEquiv
    exact ⟨inferInstance, hgal, ⟨hgal_eqv⟩, hX⟩
  · let _ : FiniteDimensional K M := hfin
    let _ : IsGalois K M := hgal
    let i₀ : Fin n := ⟨0, hn⟩
    let orb : G → Fin n := fun g ↦ g.1 i₀
    have horb_bij : Function.Bijective orb :=
      (Fintype.bijective_iff_surjective_and_card orb).mpr
        ⟨fun i ↦ MulAction.exists_smul_eq G i₀ i, by
          rw [← Nat.card_eq_fintype_card, hreg, Fintype.card_fin]⟩
    let e : G ≃ Fin n := Equiv.ofBijective orb horb_bij
    have he_one : e 1 = i₀ := rfl
    let πMon : AbsoluteGaloisGroup K →* G :=
      f.toMonoidHom.comp
        ((TauCeti.quotientFixingSubgroupEquiv K (SeparableClosure K) M).toMonoidHom.comp
          (QuotientGroup.mk' M.fixingSubgroup))
    have hker_πMon : πMon.ker = M.fixingSubgroup := by
      ext τ
      simp only [πMon, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        QuotientGroup.mk'_apply, EmbeddingLike.map_eq_one_iff, QuotientGroup.eq_one_iff]
    have hopen_πMon : IsOpen (πMon.ker : Set (AbsoluteGaloisGroup K)) :=
      hker_πMon ▸ M.fixingSubgroup_isOpen
    have hsurj_πMon : Function.Surjective πMon :=
      f.surjective.comp
        ((TauCeti.quotientFixingSubgroupEquiv K (SeparableClosure K) M).surjective.comp
          QuotientGroup.mk_surjective)
    let π : ContinuousSurjection K G :=
      { toMonoidHom := πMon
        isOpen_ker := hopen_πMon
        surjective := hsurj_πMon }
    have hstab_bot : PaperLib.Subgroup.pointStab hn G = ⊥ := by
      ext g
      rw [PaperLib.Subgroup.mem_pointStab_iff, Subgroup.mem_bot]
      change e g = i₀ ↔ g = 1
      rw [← he_one]
      exact e.injective.eq_iff
    have hcomap_π : (PaperLib.Subgroup.pointStab hn G).comap π.toMonoidHom =
        M.fixingSubgroup := by
      rw [hstab_bot, ← hker_πMon]; ext x; simp [π]
    have hfix_M : π.fixedFieldOfSubgroup (PaperLib.Subgroup.pointStab hn G) = M := by
      rw [ContinuousSurjection.fixedFieldOfSubgroup_def, hcomap_π]
      exact InfiniteGalois.fixedField_fixingSubgroup M
    exact ⟨(hasGaloisClosureGroup_def K hn G M).mpr ⟨π, hfix_M⟩, hX⟩

private lemma not_isSquare_of_neg {D : ℤ} (hD : D < 0) : ¬ IsSquare D := by
  rintro ⟨r, rfl⟩; nlinarith [mul_self_nonneg r]

/-- Count of negative fundamental discriminants $D < 0$ with $|D| \le X$. -/
@[expose] def negFundDiscrCount (X : ℝ) : ℕ :=
  {D : ℤ | D < 0 ∧ Int.IsFundamentalDiscr D ∧ (D.natAbs : ℝ) ≤ X}.ncard

/-- Definitional expansion of `NumberField.negFundDiscrCount`. -/
theorem negFundDiscrCount_def (X : ℝ) :
    negFundDiscrCount X =
      {D : ℤ | D < 0 ∧ Int.IsFundamentalDiscr D ∧ (D.natAbs : ℝ) ≤ X}.ncard := rfl

/-- Count of negative fundamental discriminants $D < 0$ with $|D| \le X$ whose $p$-primary
imaginary quadratic class group is isomorphic to $A$. -/
@[expose] def negFundDiscrClassGroupCount (p : ℕ) (A : Type*) [AddCommGroup A] (X : ℝ) : ℕ :=
  {D : ℤ | ∃ hneg : D < 0, Int.IsFundamentalDiscr D ∧ (D.natAbs : ℝ) ≤ X ∧
    (let : Fact (¬ IsSquare D) := ⟨not_isSquare_of_neg hneg⟩
     Nonempty (Additive (lPrimaryClassGroup (QuadraticAlgebra ℚ (D : ℚ) 0) p) ≃+ A))}.ncard

/-- Definitional expansion of `NumberField.negFundDiscrClassGroupCount`. -/
theorem negFundDiscrClassGroupCount_def (p : ℕ) (A : Type*) [AddCommGroup A] (X : ℝ) :
    negFundDiscrClassGroupCount p A X =
      {D : ℤ | ∃ hneg : D < 0, Int.IsFundamentalDiscr D ∧ (D.natAbs : ℝ) ≤ X ∧
        (let : Fact (¬ IsSquare D) := ⟨not_isSquare_of_neg hneg⟩
         Nonempty (Additive (lPrimaryClassGroup (QuadraticAlgebra ℚ (D : ℚ) 0) p) ≃+ A))}.ncard :=
  rfl

/-- **Imaginary quadratic Cohen--Lenstra conjecture at an odd prime $p$**
(Cohen and Lenstra, *Number Theory, Noordwijkerhout 1983*, Lecture Notes in Math. **1068**,
Springer, 1984, pp. 33--62). -/
@[expose] def CohenLenstraImagQuadConjectureAt.{u} (p : ℕ) : Prop :=
  ∀ (A : Type u) [AddCommGroup A] [Finite A], IsAddPGroup p A →
    Filter.Tendsto
      (fun X : ℝ ↦ (negFundDiscrClassGroupCount p A X : ℝ) / (negFundDiscrCount X : ℝ))
      Filter.atTop (nhds (PaperLib.NumberTheory.CohenLenstra.cohenLenstraWeight p A))

theorem cohenLenstraImagQuadConjectureAt_def.{u} (p : ℕ) :
    CohenLenstraImagQuadConjectureAt.{u} p =
      ∀ (A : Type u) [AddCommGroup A] [Finite A], IsAddPGroup p A →
        Filter.Tendsto
          (fun X : ℝ ↦ (negFundDiscrClassGroupCount p A X : ℝ) / (negFundDiscrCount X : ℝ))
          Filter.atTop (nhds (PaperLib.NumberTheory.CohenLenstra.cohenLenstraWeight p A)) := rfl

@[simp, grind =]
theorem cohenLenstraImagQuadConjectureAt_iff.{u} (p : ℕ) :
    CohenLenstraImagQuadConjectureAt.{u} p ↔
      ∀ (A : Type u) [AddCommGroup A] [Finite A], IsAddPGroup p A →
        Filter.Tendsto
          (fun X : ℝ ↦ (negFundDiscrClassGroupCount p A X : ℝ) / (negFundDiscrCount X : ℝ))
          Filter.atTop
          (nhds (PaperLib.NumberTheory.CohenLenstra.cohenLenstraWeight p A)) := Iff.rfl

/-- **Imaginary quadratic Cohen--Lenstra conjecture** across all odd primes $p$
(Cohen and Lenstra, Lecture Notes in Math. **1068**, Springer, 1984, pp. 33--62). -/
@[expose] def CohenLenstraImagQuadConjecture.{u} : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → CohenLenstraImagQuadConjectureAt.{u} p

theorem cohenLenstraImagQuadConjecture_def.{u} :
    CohenLenstraImagQuadConjecture.{u} =
      ∀ p : ℕ, p.Prime → Odd p → CohenLenstraImagQuadConjectureAt.{u} p := rfl

@[simp, grind =]
theorem cohenLenstraImagQuadConjecture_iff.{u} :
    CohenLenstraImagQuadConjecture.{u} ↔
      ∀ p : ℕ, p.Prime → Odd p → CohenLenstraImagQuadConjectureAt.{u} p := Iff.rfl

end NumberField
