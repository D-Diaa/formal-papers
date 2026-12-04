module

public import PaperLib.GroupTheory.FiniteSimpleGroup.FactorizationIndex.CoreFree
public import PaperLib.GroupTheory.FiniteSimpleGroup.ScottLemma
public import PaperLib.Meta.Megatheorem
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.GroupTheory.FreeGroup.Basic

import PaperLib.GroupTheory.FiniteSimpleGroup.Classification
import PaperLib.GroupTheory.FiniteSimpleGroup.OutAutBounds.MinimalIndex
import PaperLib.GroupTheory.FiniteSimpleGroup.OuterAutomorphismStructure
import PaperLib.GroupTheory.LimitGroup.Baumslag
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Outer Automorphism Bounds, Direct-Power Automorphisms, and Fixed-Point-Free Automorphisms

This module develops direct-power automorphism and outer-automorphism structure and cardinality
formulas under standard Lean axioms, states Rowley's canonical
Classification-of-Finite-Simple-Groups missing-pillar theorem on fixed-point-free automorphisms,
deduces both the Holt–Tracey outer-automorphism minimal-index bound
`PaperLib.Group.three_mul_card_outAut_le_two_mul_minimalProperIndex` and Fawcett's cubic
outer-automorphism bound `PaperLib.Group.card_outAut_cubed_lt_card` as `@[megatheorem_corollary]`
theorems from `PaperLib.GroupTheory.FiniteSimpleGroup.OutAutBounds.MinimalIndex`,
`PaperLib.GroupTheory.FiniteSimpleGroup.OuterAutomorphismStructure`, and
`PaperLib.GroupTheory.FiniteSimpleGroup.Classification` together with their
`@[megatheorem_corollary]` consequences, and establishes base-case and hypothesis-sharpness
witnesses under standard Lean axioms on involutive automorphisms, `alternatingGroup (Fin 5)`,
`alternatingGroup (Fin 6)`, `FreeGroup (Fin 2)`, `Multiplicative (ZMod 5)`, and direct powers of
`alternatingGroup (Fin 5)`:

1. **Direct-power automorphism and outer-automorphism structure (standard Lean axioms)**:
   coordinate-permutation splitting `PaperLib.MulAut.coordPermLift` of `MulAut.coordPermHom`,
   kernel identification `(MulAut.coordPermHom).ker ≃* (Fin n → MulAut T)` via `MulAut.coordAut`,
   containment `MulAut.innerAut (Fin n → T) ≤ (MulAut.coordPermHom).ker` with induced outer
   coordinate-permutation quotient `PaperLib.MulAut.OutAut.coordPermHom`, and exact finite
   cardinalities `|\mathrm{Aut}(T^n)| = |\mathrm{Aut}(T)|^n n!`, `|\mathrm{Inn}(T^n)| = |T|^n`,
   `|\mathrm{Aut}(T)| = |\mathrm{Out}(T)| \cdot |T|`, and
   `|\mathrm{Out}(T^n)| = |\mathrm{Out}(T)|^n n!`.
2. **Canonical missing-pillar megatheorem and `@[megatheorem_corollary]` consequences**:
   Rowley's fixed-point-free automorphism solvability theorem
   (`PaperLib.Group.isSolvable_of_fixedPointFree_mulAut`), the deduced Holt–Tracey
   outer-automorphism minimal-index bound `3 |\mathrm{Out}(S)| ≤ 2 m(S)`
   (`PaperLib.Group.three_mul_card_outAut_le_two_mul_minimalProperIndex`), and the deduced Fawcett
   cubic bound `|\mathrm{Out}(S)|^3 < |S|` (`PaperLib.Group.card_outAut_cubed_lt_card`), with
   fixed-point existence on simple and almost simple groups, strict inequality
   `|\mathrm{Out}(S)| < m(S)`, and prime-power valuation excess
   `3 v_p(|\mathrm{Out}(S)|) < v_p(|S|)`.
3. **Unmarked base cases and hypothesis-sharpness counterexamples (standard Lean axioms)**:
   commutativity and solvability for finite groups with a fixed-point-free involutive automorphism;
   exact invariants `|A_5| = 60`, `m(A_5) = 5`, and `|\mathrm{Out}(A_5)| = 2` on $A_5$; exotic
   outer automorphism construction on $S_6$ and $A_6$ via the affine Frobenius subgroup of order
   $20$ in $\mathrm{Sym}(\mathbb{Z}/5\mathbb{Z})$, proving `m(A_6) = 6` and
   `4 ≤ |\mathrm{Out}(A_6)|` (refuting strict `<` in the Holt–Tracey bound); fixed-point-free
   involutive swap automorphism on the non-solvable infinite group `FreeGroup (Fin 2)`; and
   refutation of both outer-automorphism bounds on the abelian simple group
   `Multiplicative (ZMod 5)` and on non-simple characteristically simple direct powers of $A_5$.

## Main declarations

- **Direct-power automorphisms (standard Lean axioms)**: `PaperLib.MulAut.coordPermLift`,
  `PaperLib.MulAut.coordPermHom_coordPermLift`, `PaperLib.MulAut.coordPermHom_surjective`,
  `PaperLib.MulAut.innerAut_finPi_le_ker_coordPermHom`,
  `PaperLib.MulAut.kerCoordPermHomMulEquiv`, `PaperLib.MulAut.OutAut.coordPermHom`,
  `PaperLib.Subgroup.center_finPi_eq_bot`, `PaperLib.MulAut.natCard_finPi`,
  `PaperLib.MulAut.natCard_innerAut_of_isNonabelianSimple`,
  `PaperLib.MulAut.natCard_innerAut_finPi`,
  `PaperLib.MulAut.natCard_eq_natCard_outAut_mul_natCard`, `PaperLib.MulAut.natCard_outAut_finPi`.
- **Canonical megatheorem**: `PaperLib.Group.isSolvable_of_fixedPointFree_mulAut`.
- **Megatheorem corollaries**:
  `PaperLib.Group.three_mul_card_outAut_le_two_mul_minimalProperIndex`,
  `PaperLib.Group.card_outAut_cubed_lt_card`,
  `PaperLib.Group.not_fixedPointFree_mulAut_of_isNonabelianSimple`,
  `PaperLib.Group.exists_ne_one_apply_eq_of_isNonabelianSimple`,
  `PaperLib.Group.not_fixedPointFree_mulAut_of_isAlmostSimple`,
  `PaperLib.Group.card_outAut_lt_minimalProperIndex`,
  `PaperLib.Group.card_outAut_lt_index_of_lt_top`,
  `PaperLib.Group.exists_prime_dvd_card_padicValNat_gt_three_mul_outAut`,
  `PaperLib.alternatingGroup.natCard_outAut_fin_six`.
- **Base cases and sharpness witnesses (standard Lean axioms)**:
  `PaperLib.Group.isCommutative_and_isSolvable_of_fixedPointFree_involutive`,
  `PaperLib.Group.isCommutative_and_isSolvable_of_fixedPointFree_sq_eq_one`,
  `PaperLib.Subgroup.card_dvd_index_factorial_of_isSimpleGroup`,
  `PaperLib.Group.minimalProperIndex_alternatingGroup_fin_five`,
  `PaperLib.alternatingGroup.natCard_mulAut_fin_five`,
  `PaperLib.alternatingGroup.natCard_outAut_fin_five`,
  `PaperLib.alternatingGroup.outAut_bounds_fin_five`,
  `PaperLib.Group.instIsNonabelianSimpleAlternatingGroupFinSix`,
  `PaperLib.Equiv.Perm.natCard_alternatingGroup_fin_six`,
  `PaperLib.Group.minimalProperIndex_alternatingGroup_fin_six`,
  `PaperLib.Subgroup.isAlmostSimpleSocle_alternatingGroup_fin_six`,
  `PaperLib.alternatingGroup.four_le_natCard_outAut_fin_six`,
  `PaperLib.alternatingGroup.not_three_mul_card_outAut_lt_two_mul_minimalProperIndex_fin_six`,
  `PaperLib.FreeGroup.fixedPointFree_and_involutive_freeGroupCongr_swap_fin_two`,
  `PaperLib.Group.minimalProperIndex_multiplicative_zmod_five`,
  `PaperLib.Group.natCard_outAut_multiplicative_zmod_five`,
  `PaperLib.Group.outAut_sharpness_multiplicative_zmod_five`,
  `PaperLib.Group.outAut_sharpness_finPi_alternatingGroup_fin_five`.
-/

public section

namespace PaperLib

open scoped Pointwise

universe u

/-! ### 1. Direct-Power Automorphism and Outer-Automorphism Structure and Cardinality -/

section DirectPowerAutomorphisms

namespace MulAut

open _root_.MulAut

/-- Group homomorphism $\mathrm{Sym}(n) \to \mathrm{Aut}(G^n)$ acting on coordinates by
$(\sigma \cdot f)(j) = f(\sigma^{-1}(j))$. -/
@[expose] def coordPermLift (G : Type*) [Group G] {n : ℕ} :
    Equiv.Perm (Fin n) →* MulAut (Fin n → G) where
  toFun σ :=
    { toFun := fun f j ↦ f (σ⁻¹ j)
      invFun := fun f j ↦ f (σ j)
      left_inv := fun f ↦ funext fun j ↦ by simp
      right_inv := fun f ↦ funext fun j ↦ by simp
      map_mul' := fun _ _ ↦ rfl }
  map_one' := MulEquiv.ext fun _ ↦ rfl
  map_mul' σ τ := MulEquiv.ext fun f ↦ funext fun j ↦ by
    change f ((σ * τ)⁻¹ j) = f (τ⁻¹ (σ⁻¹ j))
    rw [mul_inv_rev, Equiv.Perm.mul_apply]

/-- Pointwise evaluation of `MulAut.coordPermLift` on a coordinate tuple `f : Fin n → G`. -/
@[simp, grind =]
theorem coordPermLift_apply {G : Type*} [Group G] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : Fin n → G) (j : Fin n) :
    coordPermLift G σ f j = f (σ⁻¹ j) := rfl

/-- Pointwise evaluation of `(MulAut.coordPermLift G σ).symm` on `f : Fin n → G`. -/
@[simp, grind =]
theorem coordPermLift_symm_apply {G : Type*} [Group G] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : Fin n → G) (j : Fin n) :
    (coordPermLift G σ).symm f j = f (σ j) := rfl

private lemma coordPermLift_mulSingle {G : Type*} [Group G] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin n) (g : G) :
    coordPermLift G σ (MonoidHom.mulSingle (fun _ : Fin n ↦ G) i g) =
      MonoidHom.mulSingle (fun _ : Fin n ↦ G) (σ i) g := by
  ext j
  rw [coordPermLift_apply, MonoidHom.mulSingle_apply, MonoidHom.mulSingle_apply]
  by_cases hji : j = σ i
  · subst hji; simp
  · have hne : σ⁻¹ j ≠ i := fun h ↦ hji (by rw [← h]; simp)
    change Pi.mulSingle (M := fun _ : Fin n ↦ G) i g (σ⁻¹ j) =
      Pi.mulSingle (M := fun _ : Fin n ↦ G) (σ i) g j
    rw [Pi.mulSingle_eq_of_ne hne, Pi.mulSingle_eq_of_ne hji]

/-- For nonabelian simple $T$, `MulAut.coordPermLift T` is a right inverse to
`MulAut.coordPermHom`. -/
@[simp, grind =]
theorem coordPermHom_coordPermLift {T : Type*} [Group T] [Group.IsNonabelianSimple T] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    coordPermHom (coordPermLift T σ) = σ := by
  refine Equiv.ext fun i ↦ Subgroup.coordFactor_injective_finPi (T := T) ?_
  change (MonoidHom.mulSingle (fun _ : Fin n ↦ T) (coordPermHom (coordPermLift T σ) i)).range =
    (MonoidHom.mulSingle (fun _ : Fin n ↦ T) (σ i)).range
  rw [← map_coordFactor_coordPermHom]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, (coordPermLift_mulSingle σ i t).symm⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨MonoidHom.mulSingle (fun _ : Fin n ↦ T) i t, ⟨t, rfl⟩, coordPermLift_mulSingle σ i t⟩

/-- For nonabelian simple $T$ and every $n \in \mathbb{N}$,
`MulAut.coordPermHom : MulAut (Fin n → T) →* Equiv.Perm (Fin n)` is surjective. -/
theorem coordPermHom_surjective (T : Type*) [Group T] [Group.IsNonabelianSimple T] (n : ℕ) :
    Function.Surjective (coordPermHom (T := T) (k := n)) :=
  fun σ ↦ ⟨coordPermLift T σ, coordPermHom_coordPermLift σ⟩

/-- Every inner automorphism of `Fin n → T` fixes each coordinate factor and therefore lies in the
kernel of `MulAut.coordPermHom`. -/
theorem innerAut_finPi_le_ker_coordPermHom (T : Type*) [Group T] [Group.IsNonabelianSimple T]
    (n : ℕ) :
    innerAut (Fin n → T) ≤ (coordPermHom (T := T) (k := n)).ker := by
  rintro _ ⟨g, rfl⟩
  rw [MonoidHom.mem_ker]
  refine Equiv.ext fun i ↦ Subgroup.coordFactor_injective_finPi (T := T) ?_
  change (MonoidHom.mulSingle (fun _ : Fin n ↦ T) (coordPermHom (conj g) i)).range =
    (MonoidHom.mulSingle (fun _ : Fin n ↦ T) i).range
  rw [← map_coordFactor_coordPermHom]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨g i * t * (g i)⁻¹, funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simp [conj_apply]
    · simp [conj_apply, hji]
  · rintro _ ⟨t, rfl⟩
    refine ⟨MonoidHom.mulSingle (fun _ : Fin n ↦ T) i ((g i)⁻¹ * t * g i), ⟨_, rfl⟩,
      funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simp [conj_apply, mul_assoc]
    · simp [conj_apply, hji]

private lemma piCongrRight_mem_ker_coordPermHom {T : Type*} [Group T] [Group.IsNonabelianSimple T]
    {n : ℕ} (φ : Fin n → MulAut T) :
    MulEquiv.piCongrRight φ ∈ (coordPermHom (T := T) (k := n)).ker := by
  rw [MonoidHom.mem_ker]
  refine Equiv.ext fun i ↦ Subgroup.coordFactor_injective_finPi (T := T) ?_
  change (MonoidHom.mulSingle (fun _ : Fin n ↦ T)
      (coordPermHom (MulEquiv.piCongrRight φ) i)).range =
    (MonoidHom.mulSingle (fun _ : Fin n ↦ T) i).range
  rw [← map_coordFactor_coordPermHom]
  have hmul : ∀ t : T, MulEquiv.piCongrRight φ (MonoidHom.mulSingle (fun _ : Fin n ↦ T) i t) =
      MonoidHom.mulSingle (fun _ : Fin n ↦ T) i (φ i t) := fun t ↦ funext fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨φ i t, (hmul t).symm⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨MonoidHom.mulSingle (fun _ : Fin n ↦ T) i ((φ i).symm t), ⟨_, rfl⟩, by
      change MulEquiv.piCongrRight φ _ = _
      rw [hmul, MulEquiv.apply_symm_apply]⟩

/-- Group isomorphism identifying the coordinate-fixing subgroup
`(MulAut.coordPermHom (T := T) (k := n)).ker` with `Fin n → MulAut T` via `MulAut.coordAut`
(D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Springer, 1996). -/
@[expose] noncomputable def kerCoordPermHomMulEquiv (T : Type*) [Group T]
    [Group.IsNonabelianSimple T] (n : ℕ) :
    (coordPermHom (T := T) (k := n)).ker ≃* (Fin n → MulAut T) where
  toFun α := coordAut α.1
  invFun φ := ⟨MulEquiv.piCongrRight φ, by exact piCongrRight_mem_ker_coordPermHom φ⟩
  left_inv α := Subtype.ext <| MulEquiv.ext fun f ↦ funext fun j ↦ by
    have hker : coordPermHom α.1 = 1 := α.2
    have heq := apply_eq_coordAut α.1 f j
    rw [hker, inv_one, Equiv.Perm.one_apply] at heq
    exact heq.symm
  right_inv φ := funext fun i ↦ MulEquiv.ext fun t ↦ by
    have hker : coordPermHom (MulEquiv.piCongrRight φ) = 1 :=
      piCongrRight_mem_ker_coordPermHom φ
    have heq := apply_coordPermHom (MulEquiv.piCongrRight φ)
      (MonoidHom.mulSingle (fun _ : Fin n ↦ T) i t) i
    rw [hker, Equiv.Perm.one_apply] at heq
    simpa using heq.symm
  map_mul' α β := funext fun i ↦ by
    have hβ : coordPermHom β.1 = 1 := β.2
    change coordAut (α.1 * β.1) i = coordAut α.1 i * coordAut β.1 i
    rw [coordAut_mul, hβ, Equiv.Perm.one_apply]

/-- Pointwise evaluation of `PaperLib.MulAut.kerCoordPermHomMulEquiv` as `MulAut.coordAut`. -/
@[simp, grind =]
theorem kerCoordPermHomMulEquiv_apply {T : Type*} [Group T] [Group.IsNonabelianSimple T] {n : ℕ}
    (α : (coordPermHom (T := T) (k := n)).ker) (i : Fin n) :
    kerCoordPermHomMulEquiv T n α i = coordAut α.1 i := rfl

/-- Evaluation of `(PaperLib.MulAut.kerCoordPermHomMulEquiv T n).symm` in `MulAut (Fin n → T)` as
`MulEquiv.piCongrRight`. -/
@[simp, grind =]
theorem kerCoordPermHomMulEquiv_symm_coe {T : Type*} [Group T] [Group.IsNonabelianSimple T] {n : ℕ}
    (φ : Fin n → MulAut T) :
    ((kerCoordPermHomMulEquiv T n).symm φ : MulAut (Fin n → T)) = MulEquiv.piCongrRight φ := rfl

namespace OutAut

/-- Canonical quotient homomorphism $\mathrm{Out}(T^n) \to \mathrm{Sym}(n)$ descending
`MulAut.coordPermHom` modulo inner automorphisms of `Fin n → T`. -/
@[expose] noncomputable def coordPermHom (T : Type*) [Group T] [Group.IsNonabelianSimple T]
    (n : ℕ) :
    _root_.MulAut.OutAut (Fin n → T) →* Equiv.Perm (Fin n) :=
  QuotientGroup.lift (_root_.MulAut.innerAut (Fin n → T))
    (_root_.MulAut.coordPermHom (T := T) (k := n))
    (PaperLib.MulAut.innerAut_finPi_le_ker_coordPermHom T n)

/-- Definitional unfolding of `PaperLib.MulAut.OutAut.coordPermHom`. -/
theorem coordPermHom_def (T : Type*) [Group T] [Group.IsNonabelianSimple T] (n : ℕ) :
    coordPermHom T n =
      QuotientGroup.lift (_root_.MulAut.innerAut (Fin n → T))
        (_root_.MulAut.coordPermHom (T := T) (k := n))
        (PaperLib.MulAut.innerAut_finPi_le_ker_coordPermHom T n) := rfl

/-- Evaluation of `PaperLib.MulAut.OutAut.coordPermHom` on the outer class of
`α : MulAut (Fin n → T)`. -/
@[simp, grind =]
theorem coordPermHom_mk {T : Type*} [Group T] [Group.IsNonabelianSimple T] {n : ℕ}
    (α : MulAut (Fin n → T)) :
    coordPermHom T n (QuotientGroup.mk α) = _root_.MulAut.coordPermHom α := rfl

/-- `PaperLib.MulAut.OutAut.coordPermHom T n` is surjective for every nonabelian simple group $T$
and $n \in \mathbb{N}$. -/
theorem coordPermHom_surjective (T : Type*) [Group T] [Group.IsNonabelianSimple T] (n : ℕ) :
    Function.Surjective (coordPermHom T n) :=
  fun σ ↦ ⟨QuotientGroup.mk (PaperLib.MulAut.coordPermLift T σ),
    PaperLib.MulAut.coordPermHom_coordPermLift σ⟩

end OutAut

end MulAut

/-- The center of any direct power `Fin n → T` of a nonabelian simple group $T$ is trivial. -/
@[simp]
theorem Subgroup.center_finPi_eq_bot (T : Type*) [Group T] [hT : Group.IsNonabelianSimple T]
    (n : ℕ) :
    Subgroup.center (Fin n → T) = ⊥ := by
  refine eq_bot_iff.mpr fun f hf ↦ Subgroup.mem_bot.mpr <| funext fun i ↦ ?_
  have hZ : f i ∈ Subgroup.center T := Subgroup.mem_center_iff.mpr fun t ↦ by
    have hc := congrFun (Subgroup.mem_center_iff.mp hf
      (MonoidHom.mulSingle (fun _ : Fin n ↦ T) i t)) i
    simpa using hc
  rwa [hT.center_eq_bot, Subgroup.mem_bot] at hZ

namespace MulAut

open _root_.MulAut

private noncomputable def innerAutEquivOfCenterEqBot {G : Type*} [Group G]
    (hZ : Subgroup.center G = ⊥) :
    G ≃* innerAut G :=
  QuotientGroup.quotientBot.symm.trans <|
    (QuotientGroup.quotientMulEquivOfEq hZ.symm).trans (quotientCenterMulEquivInnerAut G)

/-- For a finite nonabelian simple group $T$ and $n \in \mathbb{N}$,
`Nat.card (MulAut (Fin n → T)) = Nat.card (MulAut T) ^ n * n.factorial`
(D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Springer, 1996). -/
theorem natCard_finPi (T : Type*) [Group T] [Group.IsNonabelianSimple T] (n : ℕ) :
    Nat.card (MulAut (Fin n → T)) = Nat.card (MulAut T) ^ n * n.factorial := by
  let φ := coordPermHom (T := T) (k := n)
  have hmul := Subgroup.card_mul_index φ.ker
  have hker : Nat.card φ.ker = Nat.card (MulAut T) ^ n := by
    rw [Nat.card_congr (kerCoordPermHomMulEquiv T n).toEquiv, Nat.card_pi]
    simp [Finset.prod_const]
  have hidx : φ.ker.index = n.factorial := by
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ
        (coordPermHom_surjective T n)).toEquiv,
      Nat.card_perm, Nat.card_fin]
  rw [← hmul, hker, hidx]

/-- For any nonabelian simple group $T$, `Nat.card (MulAut.innerAut T) = Nat.card T`. -/
theorem natCard_innerAut_of_isNonabelianSimple (T : Type*) [Group T] [Group.IsNonabelianSimple T] :
    Nat.card (innerAut T) = Nat.card T :=
  (Nat.card_congr (innerAutEquivOfCenterEqBot Group.IsNonabelianSimple.center_eq_bot).toEquiv).symm

/-- For a nonabelian simple group $T$ and $n \in \mathbb{N}$,
`Nat.card (MulAut.innerAut (Fin n → T)) = Nat.card T ^ n`. -/
theorem natCard_innerAut_finPi (T : Type*) [Group T] [Group.IsNonabelianSimple T] (n : ℕ) :
    Nat.card (innerAut (Fin n → T)) = Nat.card T ^ n := by
  rw [← Nat.card_congr (innerAutEquivOfCenterEqBot (Subgroup.center_finPi_eq_bot T n)).toEquiv,
    Nat.card_pi]
  simp [Finset.prod_const]

/-- For a nonabelian simple group $T$,
`Nat.card (MulAut T) = Nat.card (MulAut.OutAut T) * Nat.card T`. -/
theorem natCard_eq_natCard_outAut_mul_natCard (T : Type*) [Group T]
    [Group.IsNonabelianSimple T] :
    Nat.card (MulAut T) = Nat.card (OutAut T) * Nat.card T := by
  have hmul := Subgroup.card_mul_index (innerAut T)
  rw [natCard_innerAut_of_isNonabelianSimple T, Subgroup.index_eq_card] at hmul
  change Nat.card T * Nat.card (OutAut T) = Nat.card (MulAut T) at hmul
  rw [← hmul, mul_comm]

/-- For a finite nonabelian simple group $T$ and $n \in \mathbb{N}$,
`Nat.card (MulAut.OutAut (Fin n → T)) = Nat.card (MulAut.OutAut T) ^ n * n.factorial`. -/
theorem natCard_outAut_finPi (T : Type*) [Group T] [Finite T] [Group.IsNonabelianSimple T]
    (n : ℕ) :
    Nat.card (OutAut (Fin n → T)) = Nat.card (OutAut T) ^ n * n.factorial := by
  have hmul := Subgroup.card_mul_index (innerAut (Fin n → T))
  rw [natCard_innerAut_finPi T n, Subgroup.index_eq_card, natCard_finPi T n,
    natCard_eq_natCard_outAut_mul_natCard T] at hmul
  change Nat.card T ^ n * Nat.card (OutAut (Fin n → T)) =
    (Nat.card (OutAut T) * Nat.card T) ^ n * n.factorial at hmul
  have hrhs : (Nat.card (OutAut T) * Nat.card T) ^ n * n.factorial =
      Nat.card T ^ n * (Nat.card (OutAut T) ^ n * n.factorial) := by ring
  rw [hrhs] at hmul
  exact Nat.eq_of_mul_eq_mul_left (pow_pos Nat.card_pos n) hmul

end MulAut

end DirectPowerAutomorphisms

/-! ### 2. Canonical CFSG Megatheorems and Corollaries -/

section OutAutAndFixedPointFreeMegatheorems

/-- **Rowley's Fixed-Point-Free Automorphism Theorem**: every finite group $G$ admitting a
fixed-point-free automorphism $\alpha \in \mathrm{Aut}(G)$ is solvable.

Reference: P. Rowley, *Finite groups admitting a fixed-point-free automorphism group*, J. Algebra
**174** (1995), 724–727. -/
megatheorem Group.isSolvable_of_fixedPointFree_mulAut {G : Type u} [Group G] [Finite G]
    (α : MulAut G) (hα : MonoidHom.FixedPointFree α) : Group.IsSolvable G

/-- **Holt–Tracey Outer Automorphism vs. Minimal Proper Index Bound**: for every finite nonabelian
simple group $S$, $3 |\mathrm{Out}(S)| \le 2 m(S)$, where $m(S)$ is the minimal proper subgroup
index `Group.minimalProperIndex S` (with equality attained at $S = A_6$).

Reference: D. F. Holt and G. Tracey, *Minimal sized generating sets of permutation groups*,
J. Algebra **703** (2026), 128–139. -/
@[megatheorem_corollary]
theorem Group.three_mul_card_outAut_le_two_mul_minimalProperIndex (S : Type u) [Group S]
    [Finite S] [Group.IsNonabelianSimple S] :
    3 * Nat.card (MulAut.OutAut S) ≤ 2 * Group.minimalProperIndex S := by
  obtain ⟨i, hi, ⟨e⟩⟩ := TauCeti.exists_cfsgIndex_not_isCyclicFamily_of_isNonabelianSimple S
  rw [Nat.card_congr (MulAut.OutAut.congr e).toEquiv,
    PaperLib.GroupTheory.FiniteSimpleGroup.natCard_outAut_eq_expectedOutAutOrder i,
    e.minimalProperIndex_eq]
  open PaperLib.GroupTheory.FiniteSimpleGroup in
  exact three_mul_expectedOutAutOrder_le_two_mul_minimalProperIndex i hi

/-- **Fawcett's Cubic Outer Automorphism Bound**: for every finite nonabelian simple group $S$,
$|\mathrm{Out}(S)|^3 < |S|$.

Reference: J. B. Fawcett, *The base size of a primitive diagonal group*, J. Algebra **375**
(2013), 302–321. -/
@[megatheorem_corollary]
theorem Group.card_outAut_cubed_lt_card (S : Type u) [Group S] [Finite S]
    [Group.IsNonabelianSimple S] :
    Nat.card (MulAut.OutAut S) ^ 3 < Nat.card S := by
  obtain ⟨i, hi, ⟨e⟩⟩ := TauCeti.exists_cfsgIndex_not_isCyclicFamily_of_isNonabelianSimple S
  rw [Nat.card_congr (MulAut.OutAut.congr e).toEquiv, Nat.card_congr e.toEquiv,
    PaperLib.GroupTheory.FiniteSimpleGroup.natCard_outAut_eq_expectedOutAutOrder i,
    i.natCard_group_eq_expectedOrder]
  open PaperLib.GroupTheory.FiniteSimpleGroup in
  exact expectedOutAutOrder_cubed_lt_expectedOrder_of_not_isCyclicFamily i hi

/-- Corollary of `Group.isSolvable_of_fixedPointFree_mulAut`: no automorphism of a finite
nonabelian simple group is fixed-point-free. -/
@[megatheorem_corollary]
theorem Group.not_fixedPointFree_mulAut_of_isNonabelianSimple {S : Type u} [Group S] [Finite S]
    [Group.IsNonabelianSimple S] (α : MulAut S) :
    ¬ MonoidHom.FixedPointFree α :=
  fun hα ↦ Group.IsNonabelianSimple.not_isSolvable (Group.isSolvable_of_fixedPointFree_mulAut α hα)

/-- Corollary of `Group.isSolvable_of_fixedPointFree_mulAut`: every automorphism of a finite
nonabelian simple group fixes at least one non-identity element. -/
@[megatheorem_corollary]
theorem Group.exists_ne_one_apply_eq_of_isNonabelianSimple {S : Type u} [Group S] [Finite S]
    [Group.IsNonabelianSimple S] (α : MulAut S) :
    ∃ s : S, s ≠ 1 ∧ α s = s := by
  have hnot := Group.not_fixedPointFree_mulAut_of_isNonabelianSimple α
  change ¬ ∀ g : S, α g = g → g = 1 at hnot
  push Not at hnot
  obtain ⟨s, hs_eq, hs_ne⟩ := hnot
  exact ⟨s, hs_ne, hs_eq⟩

/-- Corollary of `Group.isSolvable_of_fixedPointFree_mulAut`: no automorphism of a finite almost
simple group is fixed-point-free. -/
@[megatheorem_corollary]
theorem Group.not_fixedPointFree_mulAut_of_isAlmostSimple {G : Type u} [Group G] [Finite G]
    [Group.IsAlmostSimple G] (α : MulAut G) :
    ¬ MonoidHom.FixedPointFree α :=
  fun hα ↦ Group.IsAlmostSimple.not_isSolvable (Group.isSolvable_of_fixedPointFree_mulAut α hα)

/-- Corollary of `Group.three_mul_card_outAut_le_two_mul_minimalProperIndex`: for every finite
nonabelian simple group $S$, $|\mathrm{Out}(S)| < m(S)$. -/
@[megatheorem_corollary]
theorem Group.card_outAut_lt_minimalProperIndex (S : Type u) [Group S] [Finite S]
    [Group.IsNonabelianSimple S] :
    Nat.card (MulAut.OutAut S) < Group.minimalProperIndex S := by
  have hpos : 0 < Nat.card (MulAut.OutAut S) := Nat.card_pos
  have hle := Group.three_mul_card_outAut_le_two_mul_minimalProperIndex S
  omega

/-- Corollary of `Group.card_outAut_lt_minimalProperIndex`: every proper subgroup $H < S$ of a
finite nonabelian simple group $S$ has index strictly greater than $|\mathrm{Out}(S)|$. -/
@[megatheorem_corollary]
theorem Group.card_outAut_lt_index_of_lt_top {S : Type u} [Group S] [Finite S]
    [Group.IsNonabelianSimple S] {H : Subgroup S} (hH : H < ⊤) :
    Nat.card (MulAut.OutAut S) < H.index :=
  (Group.card_outAut_lt_minimalProperIndex S).trans_le (Group.minimalProperIndex_le_index hH)

/-- Corollary of `Group.card_outAut_cubed_lt_card`: for every finite nonabelian simple group $S$,
there exists a prime $p \mid |S|$ whose $p$-adic valuation in $|S|$ strictly exceeds
$3 v_p(|\mathrm{Out}(S)|)$. -/
@[megatheorem_corollary]
theorem Group.exists_prime_dvd_card_padicValNat_gt_three_mul_outAut (S : Type u) [Group S]
    [Finite S] [Group.IsNonabelianSimple S] :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card S ∧
      3 * padicValNat p (Nat.card (MulAut.OutAut S)) < padicValNat p (Nat.card S) := by
  by_contra hno
  push Not at hno
  let q := Nat.card (MulAut.OutAut S)
  let N := Nat.card S
  have hq_pos : 0 < q := Nat.card_pos
  have hN_pos : 0 < N := Nat.card_pos
  have hq3_pos : 0 < q ^ 3 := pow_pos hq_pos 3
  have hfac : N.factorization ≤ (q ^ 3).factorization := fun p ↦ by
    by_cases hp : p.Prime
    · by_cases hdvd : p ∣ N
      · rw [Nat.factorization_def N hp, ← Nat.padicValNat_def, Nat.factorization_pow,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.factorization_def q hp,
          ← Nat.padicValNat_def]
        exact hno p hp hdvd
      · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime N hp]
      exact Nat.zero_le _
  have hdvd : N ∣ q ^ 3 := (Nat.factorization_le_iff_dvd hN_pos.ne' hq3_pos.ne').mp hfac
  exact absurd (Nat.le_of_dvd hq3_pos hdvd) (not_le_of_gt (Group.card_outAut_cubed_lt_card S))

end OutAutAndFixedPointFreeMegatheorems

/-! ### 3. Base Cases under Standard Lean Axioms: Involutive Automorphisms and $A_5$ -/

section BaseCases

/-- Base case of Rowley's theorem under standard Lean axioms: every finite group admitting a
fixed-point-free involutive automorphism is commutative and solvable (Burnside). -/
theorem Group.isCommutative_and_isSolvable_of_fixedPointFree_involutive {G : Type*} [Group G]
    [Finite G] (α : MulAut G) (hα : MonoidHom.FixedPointFree α) (hinv : Function.Involutive α) :
    IsMulCommutative G ∧ Group.IsSolvable G := by
  let _ : CommGroup G := hα.commGroupOfInvolutive hinv
  exact ⟨inferInstance, inferInstance⟩

/-- Order-$2$ formulation of `Group.isCommutative_and_isSolvable_of_fixedPointFree_involutive`: if
$\alpha \in \mathrm{Aut}(G)$ on finite $G$ is fixed-point-free with $\alpha^2 = 1$, then $G$ is
commutative and solvable. -/
theorem Group.isCommutative_and_isSolvable_of_fixedPointFree_sq_eq_one {G : Type*} [Group G]
    [Finite G] (α : MulAut G) (hα : MonoidHom.FixedPointFree α) (hsq : α ^ 2 = 1) :
    IsMulCommutative G ∧ Group.IsSolvable G :=
  Group.isCommutative_and_isSolvable_of_fixedPointFree_involutive α hα fun g ↦ by
    simpa [sq, MulAut.mul_apply] using MulEquiv.congr_fun hsq g

/-- For any finite simple group $G$ and proper subgroup $H < \top$, $|G|$ divides $[G : H]!$. -/
theorem Subgroup.card_dvd_index_factorial_of_isSimpleGroup {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] {H : Subgroup G} (hH : H < ⊤) :
    Nat.card G ∣ H.index.factorial := by
  let φ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
  let q₀ : G ⧸ H := QuotientGroup.mk (1 : G)
  have hker_ne_top : φ.ker ≠ ⊤ := fun htop ↦ hH.ne <| top_unique fun g _ ↦ by
    have hg1 : φ g = 1 := MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top g)
    have hg : g • q₀ = q₀ := DFunLike.congr_fun hg1 q₀
    change QuotientGroup.mk (g * 1) = QuotientGroup.mk (1 : G) at hg
    rw [mul_one] at hg
    have hmem : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp hg
    simpa using H.inv_mem hmem
  have hinj : Function.Injective φ :=
    (MonoidHom.ker_eq_bot_iff φ).mp
      ((Subgroup.Normal.eq_bot_or_eq_top φ.ker).resolve_right hker_ne_top)
  rw [Subgroup.index_eq_card H, ← Nat.card_perm, Nat.card_congr (Equiv.ofInjective φ hinj)]
  exact Subgroup.card_subgroup_dvd_card φ.range

/-- The minimal proper subgroup index of $A_5$ equals $5$. -/
theorem Group.minimalProperIndex_alternatingGroup_fin_five :
    Group.minimalProperIndex (alternatingGroup (Fin 5)) = 5 := by
  have := Equiv.Perm.isPretransitive_alternatingGroup_fin_five
  let S := MulAction.stabilizer (alternatingGroup (Fin 5)) (0 : Fin 5)
  have hS_idx : S.index = 5 := by
    rw [Subgroup.index_eq_card,
      ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (alternatingGroup (Fin 5))
        (0 : Fin 5)),
      MulAction.orbit_eq_univ (alternatingGroup (Fin 5)) (0 : Fin 5),
      Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
  have hS_lt : S < ⊤ := lt_top_iff_ne_top.mpr fun h ↦ by
    rw [h, Subgroup.index_top] at hS_idx; omega
  have hle : Group.minimalProperIndex (alternatingGroup (Fin 5)) ≤ 5 := by
    have := Group.minimalProperIndex_le_index hS_lt
    omega
  obtain ⟨H, hHlt, hHidx⟩ :=
    Group.exists_lt_top_index_eq_minimalProperIndex (alternatingGroup (Fin 5))
  have hdvd := Subgroup.card_dvd_index_factorial_of_isSimpleGroup hHlt
  rw [Equiv.Perm.natCard_alternatingGroup_fin_five, hHidx] at hdvd
  by_contra hne
  have hlt5 : Group.minimalProperIndex (alternatingGroup (Fin 5)) ≤ 4 := by omega
  have hfac_le : (Group.minimalProperIndex (alternatingGroup (Fin 5))).factorial ≤ 24 :=
    (Nat.factorial_le hlt5).trans (by decide)
  have h60_le := Nat.le_of_dvd (Nat.factorial_pos _) hdvd
  omega

namespace alternatingGroup

private lemma cycleType_eq_five_of_orderOf_eq_five {σ : Equiv.Perm (Fin 5)}
    (hord : orderOf σ = 5) : σ.cycleType = {5} := by
  have hlcm : σ.cycleType.lcm = 5 := σ.lcm_cycleType.trans hord
  have hsum_le : σ.cycleType.sum ≤ 5 :=
    σ.sum_cycleType.le.trans ((Finset.card_le_univ _).trans (by simp))
  have hex5 : 5 ∈ σ.cycleType := by
    by_contra hnot5
    have hdvd12 : σ.cycleType.lcm ∣ 12 := Multiset.lcm_dvd.mpr fun m hm ↦ by
      have h2 : 2 ≤ m := Equiv.Perm.two_le_of_mem_cycleType hm
      have hm_le : m ≤ 5 := (Multiset.le_sum_of_mem hm).trans hsum_le
      have hm_ne : m ≠ 5 := fun heq ↦ hnot5 (heq ▸ hm)
      have hm_le4 : m ≤ 4 := by omega
      interval_cases m <;> decide
    rw [hlcm] at hdvd12
    exact absurd hdvd12 (by decide)
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hex5
  rw [ht, Multiset.sum_cons] at hsum_le
  have ht0 : t = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hx2 : 2 ≤ x := Equiv.Perm.two_le_of_mem_cycleType (ht ▸ Multiset.mem_cons_of_mem hx)
    have hxt : x ≤ t.sum := Multiset.le_sum_of_mem hx
    omega
  rw [ht, ht0]; rfl

/-- The automorphism group of $A_5$ has cardinality $120$. -/
theorem natCard_mulAut_fin_five :
    Nat.card (MulAut (alternatingGroup (Fin 5))) = 120 := by
  let g₅ : alternatingGroup (Fin 5) :=
    ⟨finRotate 5, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let g₂ : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hrot_ord : orderOf (finRotate 5) = 5 := by
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    exact orderOf_eq_prime (by decide : (finRotate 5) ^ 5 = 1)
      fun h1 ↦ absurd (Equiv.congr_fun h1 0) (by decide)
  let C := Subgroup.closure ({g₅, g₂} : Set (alternatingGroup (Fin 5)))
  have hC_top : C = ⊤ := by
    let c₅ : C := ⟨g₅, Subgroup.subset_closure (by simp)⟩
    let c₂ : C := ⟨g₂, Subgroup.subset_closure (by simp)⟩
    let c₃ : C := c₅ * c₂
    have hord5 : orderOf c₅ = 5 := by
      have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      refine orderOf_eq_prime (Subtype.ext (Subtype.ext (by decide : (finRotate 5) ^ 5 = 1)))
        fun h1 ↦ absurd (congrArg (fun x : C ↦ (x.1 : Equiv.Perm (Fin 5)) 0) h1) (by decide)
    have hord2 : orderOf c₂ = 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      refine orderOf_eq_prime
        (Subtype.ext (Subtype.ext
          (by decide : (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3) ^ 2 = 1)))
        fun h1 ↦ absurd (congrArg (fun x : C ↦ (x.1 : Equiv.Perm (Fin 5)) 0) h1) (by decide)
    have hord3 : orderOf c₃ = 3 := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      refine orderOf_eq_prime
        (Subtype.ext (Subtype.ext
          (by decide : (finRotate 5 * (Equiv.swap 0 1 * Equiv.swap 2 3)) ^ 3 = 1)))
        fun h1 ↦ absurd (congrArg (fun x : C ↦ (x.1 : Equiv.Perm (Fin 5)) 0) h1) (by decide)
    have h5 : 5 ∣ Nat.card C := by have h := orderOf_dvd_natCard c₅; rwa [hord5] at h
    have h2 : 2 ∣ Nat.card C := by have h := orderOf_dvd_natCard c₂; rwa [hord2] at h
    have h3 : 3 ∣ Nat.card C := by have h := orderOf_dvd_natCard c₃; rwa [hord3] at h
    have h6 : 6 ∣ Nat.card C := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 h3
    have h30 : 30 ∣ Nat.card C := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h6 h5
    have hC_ge : 30 ≤ Nat.card C := Nat.le_of_dvd Nat.card_pos h30
    have hm := Subgroup.card_mul_index C
    rw [Equiv.Perm.natCard_alternatingGroup_fin_five] at hm
    by_contra hne
    have hlt : C < ⊤ := lt_top_iff_ne_top.mpr hne
    have hidx_ge : 5 ≤ C.index := by
      have hi := Group.minimalProperIndex_le_index hlt
      rwa [Group.minimalProperIndex_alternatingGroup_fin_five] at hi
    nlinarith
  let M := MulAut (alternatingGroup (Fin 5))
  let Stab := MulAction.stabilizer M g₅
  let Orb := MulAction.orbit M g₅
  have hm_aut := Subgroup.card_mul_index Stab
  rw [Subgroup.index_eq_card,
    ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer M g₅)] at hm_aut
  let Z := Subgroup.zpowers (finRotate 5)
  have hQZ_card : Nat.card (Equiv.Perm (Fin 5) ⧸ Z) = 24 := by
    rw [← Subgroup.index_eq_card]
    have hm := Subgroup.card_mul_index Z
    rw [Nat.card_zpowers, hrot_ord, Nat.card_perm, Nat.card_fin] at hm
    have h5f : (5 : ℕ).factorial = 120 := by decide
    rw [h5f] at hm; omega
  have hg₅_pow : g₅ ^ 5 = 1 := Subtype.ext (by decide : (finRotate 5) ^ 5 = 1)
  have hg₅_ne : g₅ ≠ 1 := fun h ↦
    absurd (congrArg (fun x : alternatingGroup (Fin 5) ↦ (x : Equiv.Perm (Fin 5)) 0) h) (by decide)
  have horb_conj : ∀ x : Orb, ∃ π : Equiv.Perm (Fin 5),
      π * finRotate 5 * π⁻¹ = (x.1 : Equiv.Perm (Fin 5)) := fun x ↦ by
    obtain ⟨α, hα⟩ := x.2
    have hx_pow : (x.1 : Equiv.Perm (Fin 5)) ^ 5 = 1 := by
      have h : x.1 ^ 5 = 1 := by
        rw [← hα]; change α g₅ ^ 5 = 1; rw [← map_pow, hg₅_pow, map_one]
      exact congrArg Subtype.val h
    have hx_ne : (x.1 : Equiv.Perm (Fin 5)) ≠ 1 := fun h1 ↦
      hg₅_ne <| α.injective <| by
        have hα_eq : α g₅ = x.1 := hα
        change α g₅ = α 1
        rw [map_one, hα_eq]
        exact Subtype.ext h1
    have hx_ord : orderOf (x.1 : Equiv.Perm (Fin 5)) = 5 := by
      have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      exact orderOf_eq_prime hx_pow hx_ne
    have hct : (finRotate 5).cycleType = (x.1 : Equiv.Perm (Fin 5)).cycleType :=
      (cycleType_eq_five_of_orderOf_eq_five hrot_ord).trans
        (cycleType_eq_five_of_orderOf_eq_five hx_ord).symm
    exact isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr hct)
  let f_orb : Orb → Equiv.Perm (Fin 5) ⧸ Z := fun x ↦ QuotientGroup.mk (horb_conj x).choose
  have hf_orb_inj : Function.Injective f_orb := fun x₁ x₂ hq ↦ by
    let π₁ := (horb_conj x₁).choose
    let π₂ := (horb_conj x₂).choose
    have hπ₁ : π₁ * finRotate 5 * π₁⁻¹ = (x₁.1 : Equiv.Perm (Fin 5)) := (horb_conj x₁).choose_spec
    have hπ₂ : π₂ * finRotate 5 * π₂⁻¹ = (x₂.1 : Equiv.Perm (Fin 5)) := (horb_conj x₂).choose_spec
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.eq.mp hq)
    have hcomm : Commute (π₁⁻¹ * π₂) (finRotate 5) := by
      rw [← hk]; exact (Commute.refl (finRotate 5)).zpow_left k
    have heq_perm : (x₁.1 : Equiv.Perm (Fin 5)) = (x₂.1 : Equiv.Perm (Fin 5)) := by
      rw [← hπ₁, ← hπ₂]
      have hc : π₁⁻¹ * π₂ * finRotate 5 = finRotate 5 * (π₁⁻¹ * π₂) := hcomm.eq
      calc π₁ * finRotate 5 * π₁⁻¹
          = π₁ * (finRotate 5 * (π₁⁻¹ * π₂)) * π₂⁻¹ := by group
        _ = π₁ * (π₁⁻¹ * π₂ * finRotate 5) * π₂⁻¹ := by rw [← hc]
        _ = π₂ * finRotate 5 * π₂⁻¹ := by group
    exact Subtype.ext (Subtype.ext heq_perm)
  have horb_le : Nat.card Orb ≤ 24 :=
    hQZ_card ▸ Nat.card_le_card_of_injective f_orb hf_orb_inj
  let S₂ : Finset (Equiv.Perm (Fin 5)) :=
    Finset.univ.filter fun σ ↦ σ * σ = 1 ∧ σ ≠ 1 ∧ (finRotate 5 * σ) ^ 3 = 1
  have hS₂_card : S₂.card = 5 := by decide
  have hg₂_pow : g₂ * g₂ = 1 :=
    Subtype.ext (by decide :
      (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3) * (Equiv.swap 0 1 * Equiv.swap 2 3) = 1)
  have hg₂_ne : g₂ ≠ 1 := fun h ↦
    absurd (congrArg (fun x : alternatingGroup (Fin 5) ↦ (x : Equiv.Perm (Fin 5)) 0) h) (by decide)
  have hg₅₂_pow : (g₅ * g₂) ^ 3 = 1 :=
    Subtype.ext (by decide : (finRotate 5 * (Equiv.swap 0 1 * Equiv.swap 2 3)) ^ 3 = 1)
  let f_stab : Stab → S₂ := fun β ↦ ⟨(β.1 g₂ : Equiv.Perm (Fin 5)), by
    have hβ₅ : β.1 g₅ = g₅ := β.2
    have hy_pow : β.1 g₂ * β.1 g₂ = 1 := by rw [← map_mul, hg₂_pow, map_one]
    have hy_ne : (β.1 g₂ : Equiv.Perm (Fin 5)) ≠ 1 := fun h1 ↦
      hg₂_ne <| β.1.injective <| by rw [map_one]; exact Subtype.ext h1
    have hy_prod : (β.1 g₅ * β.1 g₂) ^ 3 = 1 := by
      rw [← map_mul, ← map_pow, hg₅₂_pow, map_one]
    rw [hβ₅] at hy_prod
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val hy_pow, hy_ne,
      congrArg Subtype.val hy_prod⟩⟩
  have hf_stab_inj : Function.Injective f_stab := fun β₁ β₂ heq ↦ by
    have hval : (f_stab β₁ : Equiv.Perm (Fin 5)) = (f_stab β₂ : Equiv.Perm (Fin 5)) :=
      congrArg Subtype.val heq
    have h₂ : β₁.1 g₂ = β₂.1 g₂ := Subtype.ext hval
    have h₅ : β₁.1 g₅ = β₂.1 g₅ := (β₁.2 : β₁.1 g₅ = g₅).trans (β₂.2 : β₂.1 g₅ = g₅).symm
    refine Subtype.ext <| MulEquiv.ext fun x ↦ ?_
    have hxC : x ∈ C := hC_top ▸ Subgroup.mem_top x
    exact Subgroup.closure_induction
      (fun z hz ↦ by
        rcases Set.mem_insert_iff.mp hz with rfl | hz'
        · exact h₅
        · rw [Set.mem_singleton_iff.mp hz']; exact h₂)
      (by rw [map_one, map_one])
      (fun a b _ _ ha hb ↦ by rw [map_mul, map_mul, ha, hb])
      (fun a _ ha ↦ by rw [map_inv, map_inv, ha]) hxC
  have hstab_le : Nat.card Stab ≤ 5 := by
    have h := Nat.card_le_card_of_injective f_stab hf_stab_inj
    have hcard_S₂ : Nat.card ↥S₂ = 5 :=
      Nat.card_eq_fintype_card.trans ((Fintype.card_coe S₂).trans hS₂_card)
    exact h.trans_eq hcard_S₂
  have hle120 : Nat.card (MulAut (alternatingGroup (Fin 5))) ≤ 120 := by
    change Nat.card M ≤ 120
    rw [← hm_aut]; nlinarith
  have hge120 : 120 ≤ Nat.card (MulAut (alternatingGroup (Fin 5))) := by
    have hge := Nat.card_le_card_of_injective
      Subgroup.isAlmostSimpleSocle_alternatingGroup_fin_five.conjHom
      Subgroup.isAlmostSimpleSocle_alternatingGroup_fin_five.conjHom_injective
    rw [Nat.card_perm, Nat.card_fin] at hge
    exact (by decide : 120 ≤ (5 : ℕ).factorial).trans hge
  exact le_antisymm hle120 hge120

/-- The outer automorphism group of $A_5$ has cardinality $2$. -/
theorem natCard_outAut_fin_five :
    Nat.card (MulAut.OutAut (alternatingGroup (Fin 5))) = 2 := by
  have hm := MulAut.natCard_eq_natCard_outAut_mul_natCard (alternatingGroup (Fin 5))
  rw [natCard_mulAut_fin_five, Equiv.Perm.natCard_alternatingGroup_fin_five] at hm
  omega

/-- Base-case summary on $A_5$ under standard Lean axioms: $|A_5| = 60$, $m(A_5) = 5$, and
$|\mathrm{Out}(A_5)| = 2$, verifying $3 |\mathrm{Out}(A_5)| \le 2 m(A_5)$,
$|\mathrm{Out}(A_5)| < m(A_5)$, and $|\mathrm{Out}(A_5)|^3 < |A_5|$. -/
theorem outAut_bounds_fin_five :
    Nat.card (alternatingGroup (Fin 5)) = 60 ∧
      Group.minimalProperIndex (alternatingGroup (Fin 5)) = 5 ∧
      Nat.card (MulAut.OutAut (alternatingGroup (Fin 5))) = 2 ∧
      3 * Nat.card (MulAut.OutAut (alternatingGroup (Fin 5))) ≤
        2 * Group.minimalProperIndex (alternatingGroup (Fin 5)) ∧
      Nat.card (MulAut.OutAut (alternatingGroup (Fin 5))) <
        Group.minimalProperIndex (alternatingGroup (Fin 5)) ∧
      Nat.card (MulAut.OutAut (alternatingGroup (Fin 5))) ^ 3 <
        Nat.card (alternatingGroup (Fin 5)) := by
  rw [Equiv.Perm.natCard_alternatingGroup_fin_five,
    Group.minimalProperIndex_alternatingGroup_fin_five, natCard_outAut_fin_five]
  refine ⟨rfl, rfl, rfl, by decide, by decide, by decide⟩

end alternatingGroup

end BaseCases

/-! ### 4. Exotic Outer Automorphism of $S_6$ and $A_6$ and Holt–Tracey Equality Witness -/

section AlternatingSixSharpness

namespace Group

open _root_.Group

/-- The alternating group $A_6$ on $6$ letters is a nonabelian simple group. -/
instance instIsNonabelianSimpleAlternatingGroupFinSix :
    IsNonabelianSimple (alternatingGroup (Fin 6)) := by
  have : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
  exact ⟨fun hc ↦ by
    have hle := alternatingGroup.isMulCommutative_iff_card_le_three.mp hc; simp at hle⟩

end Group

/-- The alternating group $A_6$ has cardinality $360$. -/
theorem Equiv.Perm.natCard_alternatingGroup_fin_six :
    Nat.card (alternatingGroup (Fin 6)) = 360 := by
  have hmul := Subgroup.card_mul_index (alternatingGroup (Fin 6))
  rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_fin] at hmul
  have h6 : (6 : ℕ).factorial = 720 := by decide
  rw [h6] at hmul
  omega

private lemma isPretransitive_alternatingGroup_fin_six :
    MulAction.IsPretransitive (alternatingGroup (Fin 6)) (Fin 6) where
  exists_smul_eq x y := by
    by_cases hxy : x = y
    · subst hxy; exact ⟨1, rfl⟩
    · let S : Finset (Fin 6) := (Finset.univ.erase x).erase y
      have hyx : y ≠ x := Ne.symm hxy
      have hS_pos : 0 < S.card := by
        rw [Finset.card_erase_of_mem (by simp [hyx]),
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
        decide
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hS_pos
      have hzx : z ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)
      have hzy : z ≠ y := Finset.ne_of_mem_erase hz
      let σ : Equiv.Perm (Fin 6) := Equiv.swap y z * Equiv.swap x z
      have hσ : σ ∈ alternatingGroup (Fin 6) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hzy.symm,
          Equiv.Perm.sign_swap hzx.symm]
        decide
      refine ⟨⟨σ, hσ⟩, ?_⟩
      change (Equiv.swap y z * Equiv.swap x z) x = y
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- The minimal proper subgroup index of $A_6$ equals $6$. -/
theorem Group.minimalProperIndex_alternatingGroup_fin_six :
    Group.minimalProperIndex (alternatingGroup (Fin 6)) = 6 := by
  have := isPretransitive_alternatingGroup_fin_six
  let S := MulAction.stabilizer (alternatingGroup (Fin 6)) (0 : Fin 6)
  have hS_idx : S.index = 6 := by
    rw [Subgroup.index_eq_card,
      ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (alternatingGroup (Fin 6))
        (0 : Fin 6)),
      MulAction.orbit_eq_univ (alternatingGroup (Fin 6)) (0 : Fin 6),
      Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
  have hS_lt : S < ⊤ := lt_top_iff_ne_top.mpr fun h ↦ by
    rw [h, Subgroup.index_top] at hS_idx; omega
  have hle : Group.minimalProperIndex (alternatingGroup (Fin 6)) ≤ 6 := by
    have := Group.minimalProperIndex_le_index hS_lt
    omega
  obtain ⟨H, hHlt, hHidx⟩ :=
    Group.exists_lt_top_index_eq_minimalProperIndex (alternatingGroup (Fin 6))
  have hdvd := Subgroup.card_dvd_index_factorial_of_isSimpleGroup hHlt
  rw [Equiv.Perm.natCard_alternatingGroup_fin_six, hHidx] at hdvd
  by_contra hne
  have hlt6 : Group.minimalProperIndex (alternatingGroup (Fin 6)) ≤ 5 := by omega
  have hfac_le : (Group.minimalProperIndex (alternatingGroup (Fin 6))).factorial ≤ 120 :=
    (Nat.factorial_le hlt6).trans (by decide)
  have h360_le := Nat.le_of_dvd (Nat.factorial_pos _) hdvd
  omega

/-- In $\mathrm{Sym}(6)$, the alternating subgroup $A_6$ is an almost-simple socle. -/
theorem Subgroup.isAlmostSimpleSocle_alternatingGroup_fin_six :
    (alternatingGroup (Fin 6)).IsAlmostSimpleSocle := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  by_contra hne
  have hle : alternatingGroup (Fin 6) ≤
      Subgroup.centralizer (alternatingGroup (Fin 6) : Set (Equiv.Perm (Fin 6))) :=
    Equiv.Perm.alternatingGroup_le_of_normal (by simp) ((Subgroup.nontrivial_iff_ne_bot _).mpr hne)
  exact Group.IsNonabelianSimple.not_isMulCommutative (G := alternatingGroup (Fin 6)) <|
    .of_comm fun a b ↦ Subtype.ext ((Subgroup.mem_centralizer_iff.mp (hle b.2)) a.1 a.2)

namespace alternatingGroup

private def affPermZModFive (u : (ZMod 5)ˣ) (b : ZMod 5) : Equiv.Perm (ZMod 5) where
  toFun x := (u : ZMod 5) * x + b
  invFun y := (↑u⁻¹ : ZMod 5) * (y - b)
  left_inv x := by simp [← mul_assoc]
  right_inv y := by simp [← mul_assoc]

private def frobeniusSubgroupZModFive : Subgroup (Equiv.Perm (ZMod 5)) where
  carrier := {σ | ∃ (u : (ZMod 5)ˣ) (b : ZMod 5), σ = affPermZModFive u b}
  one_mem' := ⟨1, 0, Equiv.ext fun x ↦ by simp [affPermZModFive]⟩
  mul_mem' := by
    rintro _ _ ⟨u₁, b₁, rfl⟩ ⟨u₂, b₂, rfl⟩
    refine ⟨u₁ * u₂, (u₁ : ZMod 5) * b₂ + b₁, Equiv.ext fun x ↦ ?_⟩
    simp [affPermZModFive, mul_add, mul_assoc, add_assoc]
  inv_mem' := by
    rintro _ ⟨u, b, rfl⟩
    refine ⟨u⁻¹, -((↑u⁻¹ : ZMod 5) * b), Equiv.ext fun x ↦ ?_⟩
    change (↑u⁻¹ : ZMod 5) * (x - b) = (↑u⁻¹ : ZMod 5) * x + -((↑u⁻¹ : ZMod 5) * b)
    rw [sub_eq_add_neg, mul_add, mul_neg]

private lemma natCard_frobeniusSubgroupZModFive :
    Nat.card frobeniusSubgroupZModFive = 20 := by
  let e : ((ZMod 5)ˣ × ZMod 5) ≃ frobeniusSubgroupZModFive :=
    Equiv.ofBijective (fun p ↦ ⟨affPermZModFive p.1 p.2, ⟨p.1, p.2, rfl⟩⟩)
      ⟨fun ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ h ↦ by
        have h0 := Equiv.congr_fun (congrArg Subtype.val h) 0
        have hb : b₁ = b₂ := by simpa [affPermZModFive] using h0
        subst hb
        have h1 := Equiv.congr_fun (congrArg Subtype.val h) 1
        have hu : (u₁ : ZMod 5) = (u₂ : ZMod 5) := by simpa [affPermZModFive] using h1
        exact Prod.ext (Units.ext hu) rfl,
      fun ⟨_, u, b, hσ⟩ ↦ ⟨(u, b), Subtype.ext hσ.symm⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.card_zmod]
  decide

private lemma odd_mem_frobeniusSubgroupZModFive :
    ∃ f ∈ frobeniusSubgroupZModFive, Equiv.Perm.sign f = -1 := by
  let u₀ : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  refine ⟨affPermZModFive u₀ 0, ⟨u₀, 0, rfl⟩, ?_⟩
  have heq : affPermZModFive u₀ 0 =
      Equiv.swap (1 : ZMod 5) 2 * (Equiv.swap 2 4 * Equiv.swap 4 3) := by
    ext x; fin_cases x <;> decide
  rw [heq, map_mul, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  decide

private instance instCharacteristicAlternatingGroupFinSix :
    (alternatingGroup (Fin 6)).Characteristic := by
  refine Subgroup.characteristic_iff_map_eq.mpr fun α ↦ ?_
  let M := (alternatingGroup (Fin 6)).map α.toMonoidHom
  have hM_norm : M.Normal := α.normal_map_iff.mpr inferInstance
  have hM_card : Nat.card M = Nat.card (alternatingGroup (Fin 6)) :=
    (Nat.card_congr (α.subgroupMap (alternatingGroup (Fin 6))).toEquiv).symm
  have hM_nt : Nontrivial M := by
    rw [← Finite.one_lt_card_iff_nontrivial, hM_card, Equiv.Perm.natCard_alternatingGroup_fin_six]
    decide
  have hle : alternatingGroup (Fin 6) ≤ M :=
    Equiv.Perm.alternatingGroup_le_of_normal (by simp) hM_nt
  exact (Subgroup.eq_of_le_of_card_ge hle (le_of_eq hM_card)).symm

/-- Unconditional lower bound under standard Lean axioms: $4 \le |\mathrm{Out}(A_6)|$, proved by
constructing the exotic outer automorphism of $\mathrm{Sym}(6)$ from the coset action on the image
of the transitive degree-$6$ representation of $\mathrm{Sym}(\mathbb{Z}/5\mathbb{Z})$ modulo its
order-$20$ affine Frobenius subgroup. -/
theorem four_le_natCard_outAut_fin_six :
    4 ≤ Nat.card (MulAut.OutAut (alternatingGroup (Fin 6))) := by
  have : Nontrivial (ZMod 5) := ⟨0, 1, by decide⟩
  let G₅ := Equiv.Perm (ZMod 5)
  let F := frobeniusSubgroupZModFive
  have hG₅_card : Nat.card G₅ = 120 := by
    rw [Nat.card_perm, Nat.card_zmod]; decide
  have hA₅_card : Nat.card (alternatingGroup (ZMod 5)) = 60 := by
    have hm := Subgroup.card_mul_index (alternatingGroup (ZMod 5))
    rw [alternatingGroup.index_eq_two, hG₅_card] at hm; omega
  have hF_idx : F.index = 6 := by
    have hm := Subgroup.card_mul_index F
    rw [natCard_frobeniusSubgroupZModFive, hG₅_card] at hm; omega
  have hQF_card : Nat.card (G₅ ⧸ F) = 6 := Subgroup.index_eq_card F ▸ hF_idx
  let e₆ : (G₅ ⧸ F) ≃ Fin 6 := Finite.equivFinOfCardEq hQF_card
  let permE₆ : Equiv.Perm (G₅ ⧸ F) ≃* Equiv.Perm (Fin 6) :=
    ⟨Equiv.permCongr e₆, fun _ _ ↦ Equiv.permCongr_mul _ _ _⟩
  let ψ : G₅ →* Equiv.Perm (Fin 6) :=
    permE₆.toMonoidHom.comp (MulAction.toPermHom G₅ (G₅ ⧸ F))
  have hψ_inj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    by_contra hne
    have hA_le : alternatingGroup (ZMod 5) ≤ ψ.ker :=
      Equiv.Perm.alternatingGroup_le_of_normal (by rw [Nat.card_zmod])
        ((Subgroup.nontrivial_iff_ne_bot _).mpr hne)
    have hker_le_F : ψ.ker ≤ F := fun g hg ↦ by
      let q₁ : G₅ ⧸ F := QuotientGroup.mk (1 : G₅)
      have hfix := Equiv.congr_fun (MonoidHom.mem_ker.mp hg) (e₆ q₁)
      change e₆ (g • e₆.symm (e₆ q₁)) = e₆ q₁ at hfix
      rw [e₆.symm_apply_apply] at hfix
      have hmem : g⁻¹ * 1 ∈ F := QuotientGroup.eq.mp (e₆.injective hfix)
      simpa using F.inv_mem hmem
    have hcard_le := Subgroup.card_le_of_le (hA_le.trans hker_le_F)
    rw [hA₅_card, natCard_frobeniusSubgroupZModFive] at hcard_le
    omega
  let M : Subgroup (Equiv.Perm (Fin 6)) := ψ.range
  have hM_card : Nat.card M = 120 := by
    let eψ : G₅ ≃ M := Equiv.ofBijective ψ.rangeRestrict
      ⟨fun a b h ↦ hψ_inj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
    rw [← Nat.card_congr eψ, hG₅_card]
  have hS₆_card : Nat.card (Equiv.Perm (Fin 6)) = 720 := by
    rw [Nat.card_perm, Nat.card_fin]; decide
  have hM_idx : M.index = 6 := by
    have hm := Subgroup.card_mul_index M
    rw [hM_card, hS₆_card] at hm; omega
  have hQM_card : Nat.card (Equiv.Perm (Fin 6) ⧸ M) = 6 := Subgroup.index_eq_card M ▸ hM_idx
  let eM : (Equiv.Perm (Fin 6) ⧸ M) ≃ Fin 6 := Finite.equivFinOfCardEq hQM_card
  let permEM : Equiv.Perm (Equiv.Perm (Fin 6) ⧸ M) ≃* Equiv.Perm (Fin 6) :=
    ⟨Equiv.permCongr eM, fun _ _ ↦ Equiv.permCongr_mul _ _ _⟩
  let φ_hom : Equiv.Perm (Fin 6) →* Equiv.Perm (Fin 6) :=
    permEM.toMonoidHom.comp (MulAction.toPermHom (Equiv.Perm (Fin 6))
      (Equiv.Perm (Fin 6) ⧸ M))
  have hφ_inj : Function.Injective φ_hom := by
    rw [← MonoidHom.ker_eq_bot_iff]
    by_contra hne
    have hA_le : alternatingGroup (Fin 6) ≤ φ_hom.ker :=
      Equiv.Perm.alternatingGroup_le_of_normal (by simp)
        ((Subgroup.nontrivial_iff_ne_bot _).mpr hne)
    have hker_le_M : φ_hom.ker ≤ M := fun g hg ↦ by
      let q₁ : Equiv.Perm (Fin 6) ⧸ M := QuotientGroup.mk (1 : Equiv.Perm (Fin 6))
      have hfix := Equiv.congr_fun (MonoidHom.mem_ker.mp hg) (eM q₁)
      change eM (g • eM.symm (eM q₁)) = eM q₁ at hfix
      rw [eM.symm_apply_apply] at hfix
      have hmem : g⁻¹ * 1 ∈ M := QuotientGroup.eq.mp (eM.injective hfix)
      simpa using M.inv_mem hmem
    have hcard_le := Subgroup.card_le_of_le (hA_le.trans hker_le_M)
    rw [Equiv.Perm.natCard_alternatingGroup_fin_six, hM_card] at hcard_le
    omega
  let φ : MulAut (Equiv.Perm (Fin 6)) :=
    MulEquiv.ofBijective φ_hom ⟨hφ_inj, Finite.injective_iff_surjective.mp hφ_inj⟩
  let φ_A : MulAut (alternatingGroup (Fin 6)) :=
    MulAut.characteristic (alternatingGroup (Fin 6)) φ
  have hψ_even : ∀ a ∈ alternatingGroup (ZMod 5), ψ a ∈ alternatingGroup (Fin 6) := by
    let sgn : alternatingGroup (ZMod 5) →* ℤˣ :=
      Equiv.Perm.sign.comp (ψ.comp (alternatingGroup (ZMod 5)).subtype)
    have hsSimp : IsSimpleGroup (alternatingGroup (ZMod 5)) :=
      alternatingGroup.isSimpleGroup (by rw [Nat.card_zmod])
    have hker_top : sgn.ker = ⊤ :=
      (Subgroup.Normal.eq_bot_or_eq_top sgn.ker).resolve_left fun hbot ↦ by
        have hinj := (MonoidHom.ker_eq_bot_iff sgn).mp hbot
        have hle := Nat.card_le_card_of_injective sgn hinj
        have hu_card : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
        rw [hA₅_card, hu_card] at hle; omega
    intro a ha
    have hmem : (⟨a, ha⟩ : alternatingGroup (ZMod 5)) ∈ sgn.ker :=
      hker_top ▸ Subgroup.mem_top _
    exact Equiv.Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp hmem)
  have htrans_A₅ : ∀ x y : Fin 6, ∃ a ∈ alternatingGroup (ZMod 5), ψ a x = y := fun x y ↦ by
    obtain ⟨f₀, hf₀F, hf₀_odd⟩ := odd_mem_frobeniusSubgroupZModFive
    obtain ⟨g₁, hg₁⟩ := QuotientGroup.mk_surjective (e₆.symm x)
    obtain ⟨g₂, hg₂⟩ := QuotientGroup.mk_surjective (e₆.symm y)
    let g : G₅ := g₂ * g₁⁻¹
    have hgx : ψ g x = y := by
      change e₆ (g • e₆.symm x) = y
      rw [← hg₁]
      change e₆ (QuotientGroup.mk (g₂ * g₁⁻¹ * g₁)) = y
      rw [inv_mul_cancel_right, hg₂, e₆.apply_symm_apply]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hs1 | hsm1
    · exact ⟨g, Equiv.Perm.mem_alternatingGroup.mpr hs1, hgx⟩
    · let g' : G₅ := g * (g₁ * f₀ * g₁⁻¹)
      have hs_g' : Equiv.Perm.sign g' =
          Equiv.Perm.sign g *
            (Equiv.Perm.sign g₁ * Equiv.Perm.sign f₀ * (Equiv.Perm.sign g₁)⁻¹) := by
        simp [g']
      have hg'_even : g' ∈ alternatingGroup (ZMod 5) := by
        rw [Equiv.Perm.mem_alternatingGroup, hs_g', hsm1, hf₀_odd]
        have : ∀ u : ℤˣ, u * (-1) * u⁻¹ = -1 := fun u ↦ by
          rcases Int.units_eq_one_or u with rfl | rfl <;> decide
        rw [this]; decide
      have hg'x : ψ g' x = y := by
        rw [map_mul, Equiv.Perm.mul_apply]
        suffices hfix : ψ (g₁ * f₀ * g₁⁻¹) x = x by rw [hfix, hgx]
        change e₆ ((g₁ * f₀ * g₁⁻¹) • e₆.symm x) = x
        rw [← hg₁]
        change e₆ (QuotientGroup.mk (g₁ * f₀ * g₁⁻¹ * g₁)) = x
        have hcan : g₁ * f₀ * g₁⁻¹ * g₁ = g₁ * f₀ := by group
        have hcos : (QuotientGroup.mk (g₁ * f₀) : G₅ ⧸ F) = QuotientGroup.mk g₁ :=
          QuotientGroup.eq.mpr (by simpa [mul_assoc] using F.inv_mem hf₀F)
        rw [hcan, hcos, hg₁, e₆.apply_symm_apply]
      exact ⟨g', hg'_even, hg'x⟩
  let hSoc₆ := Subgroup.isAlmostSimpleSocle_alternatingGroup_fin_six
  have hnot_conj : φ_A ∉ hSoc₆.conjHom.range := by
    rintro ⟨π, hπ⟩
    let qM : Equiv.Perm (Fin 6) ⧸ M := QuotientGroup.mk (1 : Equiv.Perm (Fin 6))
    let x₀ : Fin 6 := eM qM
    let z : Fin 6 := π⁻¹ x₀
    let z' : Fin 6 := if z = 0 then 1 else 0
    have hzz' : z' ≠ z := by
      by_cases h : z = 0
      · simp [z', h]
      · simp [z', h, Ne.symm h]
    obtain ⟨a, haA, haz⟩ := htrans_A₅ z z'
    let b : alternatingGroup (Fin 6) := ⟨ψ a, hψ_even a haA⟩
    have hbM : (b : Equiv.Perm (Fin 6)) ∈ M := ⟨a, rfl⟩
    have hφ_fix : (φ_A b : Equiv.Perm (Fin 6)) x₀ = x₀ := by
      change φ (b : Equiv.Perm (Fin 6)) x₀ = x₀
      change eM ((b : Equiv.Perm (Fin 6)) • eM.symm (eM qM)) = x₀
      rw [eM.symm_apply_apply]
      exact congrArg eM (QuotientGroup.eq.mpr (by simpa using M.inv_mem hbM))
    have hconj_eq : (φ_A b : Equiv.Perm (Fin 6)) = π * (b : Equiv.Perm (Fin 6)) * π⁻¹ := by
      rw [← hπ]; rfl
    rw [hconj_eq] at hφ_fix
    have hbz : (b : Equiv.Perm (Fin 6)) z = z :=
      π.injective (by simpa [z, Equiv.Perm.mul_apply] using hφ_fix)
    exact hzz' (haz.symm.trans hbz)
  let K := hSoc₆.quotientToOutAut.range
  have hK_card : Nat.card K = 2 := by
    let eK : (Equiv.Perm (Fin 6) ⧸ alternatingGroup (Fin 6)) ≃ K :=
      Equiv.ofBijective hSoc₆.quotientToOutAut.rangeRestrict
        ⟨fun a b h ↦ hSoc₆.quotientToOutAut_injective (congrArg Subtype.val h),
          hSoc₆.quotientToOutAut.rangeRestrict_surjective⟩
    rw [← Nat.card_congr eK, ← Subgroup.index_eq_card, alternatingGroup.index_eq_two]
  have hnot_K : MulAut.outAutMk (alternatingGroup (Fin 6)) φ_A ∉ K := by
    rintro ⟨q, hq⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [hSoc₆.quotientToOutAut_mk] at hq
    obtain ⟨s, hs⟩ := MulAut.outAutMk_eq_iff.mp hq
    apply hnot_conj
    refine ⟨s.1 * g, MulEquiv.ext fun x ↦ Subtype.ext ?_⟩
    have hsx := congrArg Subtype.val (hs x)
    simpa [mul_assoc] using hsx.symm
  have hK_idx_ne1 : K.index ≠ 1 := fun h1 ↦
    hnot_K ((Subgroup.index_eq_one.mp h1) ▸ Subgroup.mem_top _)
  have hK_idx_pos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hm := Subgroup.card_mul_index K
  rw [hK_card] at hm
  omega

/-- Equality witness for `Group.three_mul_card_outAut_le_two_mul_minimalProperIndex` in Lean with
standard axioms: at $S = A_6$, the strict inequality $3 |\mathrm{Out}(A_6)| < 2 m(A_6)$ is false. -/
theorem not_three_mul_card_outAut_lt_two_mul_minimalProperIndex_fin_six :
    ¬ (3 * Nat.card (MulAut.OutAut (alternatingGroup (Fin 6))) <
      2 * Group.minimalProperIndex (alternatingGroup (Fin 6))) := by
  have h4 := four_le_natCard_outAut_fin_six
  rw [Group.minimalProperIndex_alternatingGroup_fin_six]
  omega

/-- Combining the unconditional lower bound `4 ≤ |\mathrm{Out}(A_6)|` and `m(A_6) = 6` with the
Holt–Tracey upper bound yields `|\mathrm{Out}(A_6)| = 4`. -/
@[megatheorem_corollary]
theorem natCard_outAut_fin_six :
    Nat.card (MulAut.OutAut (alternatingGroup (Fin 6))) = 4 := by
  have h4 := four_le_natCard_outAut_fin_six
  have hle := Group.three_mul_card_outAut_le_two_mul_minimalProperIndex (alternatingGroup (Fin 6))
  rw [Group.minimalProperIndex_alternatingGroup_fin_six] at hle
  omega

end alternatingGroup

end AlternatingSixSharpness

/-! ### 5. Hypothesis-Sharpness Counterexamples under standard Lean axioms -/

section SharpnessCounterexamples

private lemma isReduced_map_prod_first {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    ∀ {L : List (α × Bool)}, FreeGroup.IsReduced L →
      FreeGroup.IsReduced (L.map fun p ↦ (f p.1, p.2))
  | [], _ => FreeGroup.IsReduced.nil
  | [_], _ => by simp [FreeGroup.IsReduced]
  | a :: b :: tl, h => by
    rw [List.map_cons, List.map_cons, FreeGroup.isReduced_cons_cons]
    rw [FreeGroup.isReduced_cons_cons] at h
    exact ⟨fun heq ↦ h.1 (hf heq), isReduced_map_prod_first hf h.2⟩

/-- Sharpness of `[Finite G]` in Rowley's theorem and its involutive base case (Lean with standard
axioms): `FreeGroup.freeGroupCongr (Equiv.swap (0 : Fin 2) 1)` is a fixed-point-free involutive
automorphism of `FreeGroup (Fin 2)`, while `FreeGroup (Fin 2)` is not solvable. -/
theorem FreeGroup.fixedPointFree_and_involutive_freeGroupCongr_swap_fin_two :
    let α : MulAut (FreeGroup (Fin 2)) := FreeGroup.freeGroupCongr (Equiv.swap (0 : Fin 2) 1)
    MonoidHom.FixedPointFree α ∧ Function.Involutive α ∧
      ¬ Group.IsSolvable (FreeGroup (Fin 2)) := by
  let e : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1
  let α : MulAut (FreeGroup (Fin 2)) := FreeGroup.freeGroupCongr e
  refine ⟨fun w hw ↦ ?_, fun w ↦ ?_, FreeGroup.not_isSolvable_fin_two⟩
  · have hmw : α w = FreeGroup.mk (w.toWord.map fun p ↦ (e p.1, p.2)) := by
      conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
      rfl
    have hred : FreeGroup.IsReduced (w.toWord.map fun p ↦ (e p.1, p.2)) :=
      isReduced_map_prod_first e.injective FreeGroup.isReduced_toWord
    have htw : (α w).toWord = w.toWord.map fun p ↦ (e p.1, p.2) := by
      rw [hmw, FreeGroup.toWord_mk, hred.reduce_eq]
    rw [hw] at htw
    cases hL : w.toWord with
    | nil =>
      rw [← FreeGroup.mk_toWord (x := w), hL]
      rfl
    | cons hd tl =>
      rcases hd with ⟨i, b⟩
      rw [hL, List.map_cons] at htw
      have he_fix : e i = i := (congrArg Prod.fst (List.cons.inj htw).1).symm
      fin_cases i <;> exact absurd he_fix (by decide)
  · have he2 : e.trans e = Equiv.refl (Fin 2) :=
      Equiv.ext fun x ↦ Equiv.swap_apply_self 0 1 x
    change FreeGroup.freeGroupCongr e (FreeGroup.freeGroupCongr e w) = w
    rw [← MulEquiv.trans_apply, FreeGroup.freeGroupCongr_trans, he2,
      FreeGroup.freeGroupCongr_refl, MulEquiv.refl_apply]

/-- The minimal proper subgroup index of `Multiplicative (ZMod 5)` equals $5$. -/
theorem Group.minimalProperIndex_multiplicative_zmod_five :
    Group.minimalProperIndex (Multiplicative (ZMod 5)) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hcard : Nat.card (Multiplicative (ZMod 5)) = 5 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 5)
  have : Nontrivial (Multiplicative (ZMod 5)) :=
    (Finite.one_lt_card_iff_nontrivial).mp (by omega)
  have hle : Group.minimalProperIndex (Multiplicative (ZMod 5)) ≤ 5 := by
    have h := Group.minimalProperIndex_le_index
      (bot_lt_top : (⊥ : Subgroup (Multiplicative (ZMod 5))) < ⊤)
    rwa [Subgroup.index_bot, hcard] at h
  obtain ⟨H, hHlt, hHidx⟩ :=
    Group.exists_lt_top_index_eq_minimalProperIndex (Multiplicative (ZMod 5))
  have hdvd : H.index ∣ 5 := ⟨Nat.card H, by rw [mul_comm, Subgroup.card_mul_index, hcard]⟩
  have hne1 : H.index ≠ 1 := fun h1 ↦ hHlt.ne (Subgroup.index_eq_one.mp h1)
  rcases Nat.prime_five.eq_one_or_self_of_dvd H.index hdvd with h1 | h5
  · exact (hne1 h1).elim
  · exact hHidx.symm.trans h5

/-- The outer automorphism group of `Multiplicative (ZMod 5)` has cardinality $4$. -/
theorem Group.natCard_outAut_multiplicative_zmod_five :
    Nat.card (MulAut.OutAut (Multiplicative (ZMod 5))) = 4 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hcyc : IsCyclic (Multiplicative (ZMod 5)) :=
    (Group.IsPrimeCyclicSimple.isCyclic ⟨5, Nat.prime_five, ⟨MulEquiv.refl _⟩⟩)
  rw [Nat.card_congr (MulAut.outAutMulEquivOfCommGroup (Multiplicative (ZMod 5))).toEquiv,
    IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  decide

/-- Sharpness of `[Group.IsNonabelianSimple S]` in the Holt–Tracey and Fawcett bounds (Lean with
standard axioms): `Multiplicative (ZMod 5)` is a finite abelian simple group for which
$3 |\mathrm{Out}(S)| = 12 > 10 = 2 m(S)$ and $|\mathrm{Out}(S)|^3 = 64 > 5 = |S|$. -/
theorem Group.outAut_sharpness_multiplicative_zmod_five :
    IsSimpleGroup (Multiplicative (ZMod 5)) ∧
      2 * Group.minimalProperIndex (Multiplicative (ZMod 5)) <
        3 * Nat.card (MulAut.OutAut (Multiplicative (ZMod 5))) ∧
      Nat.card (Multiplicative (ZMod 5)) <
        Nat.card (MulAut.OutAut (Multiplicative (ZMod 5))) ^ 3 := by
  have hsim : IsSimpleGroup (Multiplicative (ZMod 5)) :=
    Group.IsPrimeCyclicSimple.isSimpleGroup ⟨5, Nat.prime_five, ⟨MulEquiv.refl _⟩⟩
  have hcard : Nat.card (Multiplicative (ZMod 5)) = 5 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 5)
  rw [Group.minimalProperIndex_multiplicative_zmod_five,
    Group.natCard_outAut_multiplicative_zmod_five, hcard]
  exact ⟨hsim, by decide, by decide⟩

/-- Sharpness of simplicity among finite nonabelian characteristically simple groups (Lean with
standard axioms): for direct powers of $A_5$, `Fin 2 → alternatingGroup (Fin 5)` has
$|\mathrm{Out}(A_5^2)| = 8$ and $m(A_5^2) \le 5$ (violating $3 |\mathrm{Out}| \le 2 m$), while
`Fin 4 → alternatingGroup (Fin 5)` has $|\mathrm{Out}(A_5^4)|^3 = 384^3 > 60^4 = |A_5^4|$. -/
theorem Group.outAut_sharpness_finPi_alternatingGroup_fin_five :
    2 * Group.minimalProperIndex (Fin 2 → alternatingGroup (Fin 5)) <
        3 * Nat.card (MulAut.OutAut (Fin 2 → alternatingGroup (Fin 5))) ∧
      Nat.card (Fin 4 → alternatingGroup (Fin 5)) <
        Nat.card (MulAut.OutAut (Fin 4 → alternatingGroup (Fin 5))) ^ 3 := by
  have hout2 : Nat.card (MulAut.OutAut (Fin 2 → alternatingGroup (Fin 5))) = 8 := by
    rw [MulAut.natCard_outAut_finPi, alternatingGroup.natCard_outAut_fin_five]
    decide
  have hout4 : Nat.card (MulAut.OutAut (Fin 4 → alternatingGroup (Fin 5))) = 384 := by
    rw [MulAut.natCard_outAut_finPi, alternatingGroup.natCard_outAut_fin_five]
    decide
  have hcard4 : Nat.card (Fin 4 → alternatingGroup (Fin 5)) = 12960000 := by
    rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Equiv.Perm.natCard_alternatingGroup_fin_five]
    decide
  have := Equiv.Perm.isPretransitive_alternatingGroup_fin_five
  let ev0 : (Fin 2 → alternatingGroup (Fin 5)) →* alternatingGroup (Fin 5) :=
    Pi.evalMonoidHom (fun _ : Fin 2 ↦ alternatingGroup (Fin 5)) 0
  have hev0_surj : Function.Surjective ev0 :=
    fun x ↦ ⟨fun _ ↦ x, rfl⟩
  let S := (MulAction.stabilizer (alternatingGroup (Fin 5)) (0 : Fin 5)).comap ev0
  have hS_idx : S.index = 5 := by
    rw [Subgroup.index_comap_of_surjective _ hev0_surj, Subgroup.index_eq_card,
      ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (alternatingGroup (Fin 5))
        (0 : Fin 5)),
      MulAction.orbit_eq_univ (alternatingGroup (Fin 5)) (0 : Fin 5),
      Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
  have hS_lt : S < ⊤ := lt_top_iff_ne_top.mpr fun h ↦ by
    rw [h, Subgroup.index_top] at hS_idx; omega
  have hle5 : Group.minimalProperIndex (Fin 2 → alternatingGroup (Fin 5)) ≤ 5 := by
    have := Group.minimalProperIndex_le_index hS_lt
    omega
  rw [hout2, hout4, hcard4]
  exact ⟨by omega, by decide⟩

end SharpnessCounterexamples

end PaperLib
