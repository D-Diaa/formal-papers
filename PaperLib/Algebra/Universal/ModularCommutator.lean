module

public import PaperLib.Algebra.Universal.ModularCommutator.Basic

/-!
# Freese–McKenzie Modular Commutator Uniqueness, Product Factorability, and Agliano's Theorem

This module builds on `PaperLib.Algebra.Universal.ModularCommutator.Basic` to complete
Freese–McKenzie modular commutator theory and product congruence factorability over
`FirstOrder.Language`:

- **Freese–McKenzie uniqueness**: `CongruenceOpFamily`, `commutatorOpFamily`, `botOpFamily`,
  `IsFreeseMcKenzieCompat`, `IsFreeseMcKenzieFixedPoint`, fixed-point minimality
  (`isLeast_commutator_fixedPoint`), maximality (`isGreatest_commutatorOpFamily`), and unique
  maximality (`existsUnique_isGreatest_freeseMcKenzieCompat`) on congruence-modular varieties.
- **Finite product commutators, Freese–McKenzie factorability TFAE, and Agliano's theorem**:
  finite product commutator formula (`Congruence.commutator_pi`), four-way factorability
  equivalence (`IsEquationalVariety.commutator_top_tfae`, `commutator_top_classHSP_tfae`),
  Agliano's semidegenerate theorem (`commutator_top_eq_top_of_isSemidegenerateClass`,
  `hasFactorablePiCongruences_of_isSemidegenerateClass`,
  `hasFactorableProdCongruences_of_isSemidegenerateClass`), and the congruence-distributive
  specialization (`hasFactorablePiCongruences_of_isCongruenceDistributiveClass`,
  `hasFactorableProdCongruences_of_isCongruenceDistributiveClass`).
- **Separation witnesses**: `BoolXor` (diagonal congruence `ker boolXorAddHom`, non-factorable,
  non-semidegenerate), `BoolLat` (factorable yet non-semidegenerate, with `botOpFamily ≠
  commutatorOpFamily`), and `ZMod 2` over `FirstOrder.Language.ring` (congruence-modular,
  semidegenerate, and factorable, with `botOpFamily ≠ commutatorOpFamily`).

## Main declarations

- `FirstOrder.Language.CongruenceOpFamily`, `FirstOrder.Language.commutatorOpFamily`,
  `FirstOrder.Language.botOpFamily`, `FirstOrder.Language.IsFreeseMcKenzieCompat`,
  `FirstOrder.Language.isFreeseMcKenzieCompat_botOpFamily`,
  `FirstOrder.Language.IsFreeseMcKenzieFixedPoint`,
  `FirstOrder.Language.isLeast_commutator_fixedPoint`,
  `FirstOrder.Language.isGreatest_commutatorOpFamily`,
  `FirstOrder.Language.existsUnique_isGreatest_freeseMcKenzieCompat`.
- `FirstOrder.Language.Congruence.commutator_pi`,
  `FirstOrder.Language.IsEquationalVariety.commutator_top_tfae`,
  `FirstOrder.Language.commutator_top_classHSP_tfae`,
  `FirstOrder.Language.IsEquationalVariety.hasFactorablePiCongruences_of_commutator_top`,
  `FirstOrder.Language.commutator_top_eq_top_of_isSemidegenerateClass`,
  `FirstOrder.Language.hasFactorablePiCongruences_of_isSemidegenerateClass`,
  `FirstOrder.Language.hasFactorableProdCongruences_of_isSemidegenerateClass`,
  `FirstOrder.Language.hasFactorablePiCongruences_of_isCongruenceDistributiveClass`,
  `FirstOrder.Language.hasFactorableProdCongruences_of_isCongruenceDistributiveClass`.
- `FirstOrder.Language.map_diagonalCongruence_boolXor_eq_ker_boolXorAddHom`,
  `FirstOrder.Language.not_exists_prod_eq_ker_boolXorAddHom`,
  `FirstOrder.Language.not_hasFactorableProdCongruences_boolXor`,
  `FirstOrder.Language.not_isSemidegenerateClass_classHSP_boolXor`,
  `FirstOrder.Language.diagonalCongruence_top_top_boolLat`,
  `FirstOrder.Language.hasFactorablePiCongruences_classHSP_boolLat`,
  `FirstOrder.Language.not_isSemidegenerateClass_classHSP_boolLat`,
  `FirstOrder.Language.botOpFamily_ne_commutatorOpFamily_boolLat`,
  `FirstOrder.Language.zmod2DayTerms`, `FirstOrder.Language.isDayTermSeqOn_zmod2`,
  `FirstOrder.Language.isCongruenceModularClass_classHSP_zmod2`,
  `FirstOrder.Language.isSemidegenerateClass_classHSP_zmod2`,
  `FirstOrder.Language.hasFactorablePiCongruences_classHSP_zmod2`,
  `FirstOrder.Language.botOpFamily_ne_commutatorOpFamily_zmod2`.
-/

@[expose] public section

universe u v w w'

open CategoryTheory (Bundled)

namespace FirstOrder.Language

/-! ### Freese–McKenzie Uniqueness on Congruence-Modular Varieties -/

section FreeseMcKenzieUniqueness

/-- A family of binary congruence operations `c_M : Con(M) × Con(M) → Con(M)` indexed across a
class `V` of bundled `L`-structures. -/
abbrev CongruenceOpFamily {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure)) :
    Type (max u v (w + 1)) :=
  ∀ M : V, L.Congruence M.1 → L.Congruence M.1 → L.Congruence M.1

/-- The canonical term-condition commutator operation family `(α, β) ↦ α.commutator β` on `V`. -/
def commutatorOpFamily {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure)) :
    CongruenceOpFamily V :=
  fun _ α β ↦ α.commutator β

/-- Definitional unfolding of `commutatorOpFamily V`. -/
theorem commutatorOpFamily_def {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure)) :
    commutatorOpFamily V = fun _ α β ↦ α.commutator β := rfl

/-- Evaluation of `commutatorOpFamily V` at `M : V` and congruences `α, β`. -/
@[simp, grind =] theorem commutatorOpFamily_apply {L : Language.{u, v}}
    (V : Set (Bundled.{w} L.Structure)) (M : V) (α β : L.Congruence M.1) :
    commutatorOpFamily V M α β = α.commutator β := rfl

/-- The constant-bottom congruence operation family `(α, β) ↦ ⊥` on `V`. -/
def botOpFamily {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure)) :
    CongruenceOpFamily V :=
  fun _ _ _ ↦ ⊥

/-- Definitional unfolding of `botOpFamily V`. -/
theorem botOpFamily_def {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure)) :
    botOpFamily V = fun _ _ _ ↦ ⊥ := rfl

/-- Evaluation of `botOpFamily V` at `M : V` and congruences `α, β`. -/
@[simp, grind =] theorem botOpFamily_apply {L : Language.{u, v}}
    (V : Set (Bundled.{w} L.Structure)) (M : V) (α β : L.Congruence M.1) :
    botOpFamily V M α β = ⊥ := rfl

/-- Freese–McKenzie compatibility for a family `c : CongruenceOpFamily V`: sub-meet bound
`c_M(α, β) ≤ α ⊓ β` and surjective pullback compatibility across `M, N : V`. -/
def IsFreeseMcKenzieCompat {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure))
    (c : CongruenceOpFamily V) : Prop :=
  (∀ (M : V) (α β : L.Congruence M.1), c M α β ≤ α ⊓ β) ∧
  ∀ (M N : V) (φ : M.1 →[L] N.1), Function.Surjective φ →
    ∀ α β : L.Congruence M.1,
      (c N ((α ⊔ Congruence.ker φ).map φ) ((β ⊔ Congruence.ker φ).map φ)).comap φ ≤
        c M α β ⊔ Congruence.ker φ

/-- Definitional unfolding of `IsFreeseMcKenzieCompat V c`. -/
theorem isFreeseMcKenzieCompat_def {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure))
    (c : CongruenceOpFamily V) : IsFreeseMcKenzieCompat V c =
      ((∀ (M : V) (α β : L.Congruence M.1), c M α β ≤ α ⊓ β) ∧
       ∀ (M N : V) (φ : M.1 →[L] N.1), Function.Surjective φ →
         ∀ α β : L.Congruence M.1,
           (c N ((α ⊔ Congruence.ker φ).map φ) ((β ⊔ Congruence.ker φ).map φ)).comap φ ≤
             c M α β ⊔ Congruence.ker φ) := rfl

/-- Characterization of `IsFreeseMcKenzieCompat V c`. -/
@[grind =] theorem isFreeseMcKenzieCompat_iff {L : Language.{u, v}}
    {V : Set (Bundled.{w} L.Structure)} {c : CongruenceOpFamily V} :
    IsFreeseMcKenzieCompat V c ↔
      (∀ (M : V) (α β : L.Congruence M.1), c M α β ≤ α ⊓ β) ∧
      ∀ (M N : V) (φ : M.1 →[L] N.1), Function.Surjective φ →
        ∀ α β : L.Congruence M.1,
          (c N ((α ⊔ Congruence.ker φ).map φ) ((β ⊔ Congruence.ker φ).map φ)).comap φ ≤
            c M α β ⊔ Congruence.ker φ := Iff.rfl

/-- `botOpFamily V` satisfies `IsFreeseMcKenzieCompat V` for every class `V`. -/
theorem isFreeseMcKenzieCompat_botOpFamily {L : Language.{u, v}}
    (V : Set (Bundled.{w} L.Structure)) : IsFreeseMcKenzieCompat V (botOpFamily V) :=
  ⟨fun _ _ _ ↦ bot_le, fun _ _ φ _ _ _ ↦ by
    simp only [botOpFamily_apply, bot_sup_eq, Congruence.ker_def, le_rfl]⟩

/-- Fixed-point property of a congruence `μ ≤ α ⊓ β` on `M` with respect to surjective
homomorphisms `φ : M →[L] N` into members `N ∈ V`. -/
def IsFreeseMcKenzieFixedPoint {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure))
    {M : Bundled.{w} L.Structure} (α β μ : L.Congruence M) : Prop :=
  μ ≤ α ⊓ β ∧
  ∀ N ∈ V, ∀ (φ : M →[L] N), Function.Surjective φ →
    μ ⊔ Congruence.ker φ =
      (((α ⊔ Congruence.ker φ).map φ).commutator ((β ⊔ Congruence.ker φ).map φ)).comap φ

/-- Definitional unfolding of `IsFreeseMcKenzieFixedPoint V α β μ`. -/
theorem isFreeseMcKenzieFixedPoint_def {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure))
    {M : Bundled.{w} L.Structure} (α β μ : L.Congruence M) :
    IsFreeseMcKenzieFixedPoint V α β μ =
      (μ ≤ α ⊓ β ∧
       ∀ N ∈ V, ∀ (φ : M →[L] N), Function.Surjective φ →
         μ ⊔ Congruence.ker φ =
           (((α ⊔ Congruence.ker φ).map φ).commutator
             ((β ⊔ Congruence.ker φ).map φ)).comap φ) := rfl

/-- Characterization of `IsFreeseMcKenzieFixedPoint V α β μ`. -/
@[grind =] theorem isFreeseMcKenzieFixedPoint_iff {L : Language.{u, v}}
    {V : Set (Bundled.{w} L.Structure)} {M : Bundled.{w} L.Structure} {α β μ : L.Congruence M} :
    IsFreeseMcKenzieFixedPoint V α β μ ↔
      μ ≤ α ⊓ β ∧
      ∀ N ∈ V, ∀ (φ : M →[L] N), Function.Surjective φ →
        μ ⊔ Congruence.ker φ =
          (((α ⊔ Congruence.ker φ).map φ).commutator
            ((β ⊔ Congruence.ker φ).map φ)).comap φ := Iff.rfl

/-- **Freese–McKenzie Fixed-Point Minimality**: for any congruence-modular variety `classHSP K`
over an algebraic language `L`, `M ∈ classHSP K`, and `α, β : L.Congruence M`, `α.commutator β` is
the least congruence `μ` satisfying `IsFreeseMcKenzieFixedPoint (classHSP K) α β μ`. -/
theorem isLeast_commutator_fixedPoint {L : Language.{u, v}} [L.IsAlgebraic]
    {K : Set (Bundled.{max u w} L.Structure)} (hmod : IsCongruenceModularClass (classHSP K))
    {M : Bundled.{max u w} L.Structure} (hM : M ∈ classHSP K) (α β : L.Congruence M) :
    IsLeast {μ : L.Congruence M | IsFreeseMcKenzieFixedPoint (classHSP K) α β μ}
      (α.commutator β) := by
  obtain ⟨_, _, hm⟩ := (isCongruenceModularClass_classHSP_iff K).mp hmod
  have hmM := hm.isDayTermSeqOn_of_mem_classHSP hM
  refine ⟨⟨Congruence.commutator_le_inf α β, fun _ _ φ hφ ↦
    hmM.commutator_sup_ker_eq_comap_of_surjective hφ α β⟩, fun μ ⟨_, hμ⟩ ↦ ?_⟩
  have hid := hμ M hM (Hom.id L M) Function.surjective_id
  rw [(Congruence.ker_eq_bot_iff (Hom.id L M)).mpr Function.injective_id, sup_bot_eq, sup_bot_eq,
    sup_bot_eq, Congruence.map_id, Congruence.map_id, Congruence.comap_id] at hid
  exact hid.ge

private lemma substructure_mem_classHSP {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)}
    {M : Bundled.{w} L.Structure} (hM : M ∈ classHSP K) (S : L.Substructure M) :
    Bundled.of (c := L.Structure) S ∈ classHSP K := by
  rw [← classS_classHSP K]
  exact mem_classS_of_embedding hM S.subtype

/-- **Freese–McKenzie Maximality**: over an algebraic language `L`, on any congruence-modular
variety `classHSP K`, `commutatorOpFamily (classHSP K)` is the greatest family satisfying
`IsFreeseMcKenzieCompat (classHSP K)`. -/
theorem isGreatest_commutatorOpFamily {L : Language.{u, v}} [L.IsAlgebraic]
    {K : Set (Bundled.{max u w} L.Structure)} (hmod : IsCongruenceModularClass (classHSP K)) :
    IsGreatest {c : CongruenceOpFamily (classHSP K) | IsFreeseMcKenzieCompat (classHSP K) c}
      (commutatorOpFamily (classHSP K)) := by
  obtain ⟨_, _, hm⟩ := (isCongruenceModularClass_classHSP_iff K).mp hmod
  refine ⟨⟨fun _ α β ↦ Congruence.commutator_le_inf α β, fun M _ φ hφ α β ↦
    ((hm.isDayTermSeqOn_of_mem_classHSP M.2).commutator_sup_ker_eq_comap_of_surjective hφ α β).ge⟩,
    fun c hc M α β ↦ ?_⟩
  let S : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure) α.substructure
  have hS : S ∈ classHSP K :=
    substructure_mem_classHSP (prod_mem_classHSP M.2 M.2) α.substructure
  have hmM := hm.isDayTermSeqOn_of_mem_classHSP M.2
  have _ : IsModularLattice (L.Congruence α.substructure) :=
    (hmM.substructure α).isCongruenceModular
  let κ₁ := Congruence.ker α.fstHom
  let κ₂ := Congruence.ker α.sndHom
  let Δ := α.diagonalCongruence β
  let θ₀ := Δ ⊓ κ₁
  let Q : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure) θ₀.Quotient
  have hQ : Q ∈ classHSP K := quotient_mem_classHSP hS θ₀
  let g₁ : Q →[L] M.1 := θ₀.lift α.fstHom inf_le_right
  have hg₁_surj : Function.Surjective g₁ :=
    (Congruence.surjective_lift_iff inf_le_right).mpr α.fstHom_surjective
  have hg₁_comp : g₁.comp θ₀.quotMk = α.fstHom := θ₀.lift_comp_quotMk α.fstHom inf_le_right
  have hker_g₁ : Congruence.ker g₁ = κ₁.map θ₀.quotMk := by
    have hcom : (Congruence.ker g₁).comap θ₀.quotMk = κ₁ := by
      rw [Congruence.ker_def, ← Congruence.comap_comp, hg₁_comp, ← Congruence.ker_def]
    rw [← Congruence.map_comap_of_surjective θ₀.quotMk_surjective (Congruence.ker g₁), hcom]
  let αQ := (κ₂ ⊔ θ₀).map θ₀.quotMk
  let βQ := Δ.map θ₀.quotMk
  have hαQ_map : (αQ ⊔ Congruence.ker g₁).map g₁ = α := by
    rw [Congruence.map_sup_ker, ← Congruence.map_comp, hg₁_comp, Congruence.map_sup,
      Congruence.map_ker_sndHom_fstHom,
      eq_bot_iff.mpr (Congruence.map_le_iff.mpr (inf_le_right : θ₀ ≤ κ₁)), sup_bot_eq]
  have hβQ_map : (βQ ⊔ Congruence.ker g₁).map g₁ = β := by
    rw [Congruence.map_sup_ker, ← Congruence.map_comp, hg₁_comp,
      Congruence.map_diagonalCongruence_fstHom]
  have hstep1 : (c M α β).comap g₁ ≤ (αQ ⊓ βQ) ⊔ Congruence.ker g₁ := by
    have hstep0 := hc.2 ⟨Q, hQ⟩ M g₁ hg₁_surj αQ βQ
    rw [hαQ_map, hβQ_map] at hstep0
    exact hstep0.trans (sup_le_sup_right (hc.1 ⟨Q, hQ⟩ αQ βQ) _)
  have hcom_le : (c M α β).comap α.fstHom ≤ (κ₂ ⊓ Δ) ⊔ κ₁ := by
    have hαQ_com : αQ.comap θ₀.quotMk = κ₂ ⊔ θ₀ :=
      Congruence.comap_map_of_surjective_of_ker_le θ₀.quotMk_surjective
        (θ₀.ker_quotMk.trans_le le_sup_right)
    have hβQ_com : βQ.comap θ₀.quotMk = Δ :=
      Congruence.comap_map_of_surjective_of_ker_le θ₀.quotMk_surjective
        (θ₀.ker_quotMk.trans_le inf_le_left)
    have hker_com : (Congruence.ker g₁).comap θ₀.quotMk = κ₁ := by
      rw [hker_g₁]; exact Congruence.comap_map_of_surjective_of_ker_le θ₀.quotMk_surjective
        (θ₀.ker_quotMk.trans_le inf_le_right)
    have hrhs : ((αQ ⊓ βQ) ⊔ Congruence.ker g₁).comap θ₀.quotMk = ((κ₂ ⊔ θ₀) ⊓ Δ) ⊔ κ₁ := by
      have hker_le : Congruence.ker θ₀.quotMk ≤ ((κ₂ ⊔ θ₀) ⊓ Δ) ⊔ κ₁ :=
        θ₀.ker_quotMk.trans_le (inf_le_right.trans le_sup_right)
      rw [← Congruence.comap_map_of_surjective_of_ker_le θ₀.quotMk_surjective hker_le,
        Congruence.map_sup, ← hker_com, Congruence.map_comap_of_surjective θ₀.quotMk_surjective,
        ← hαQ_com, ← hβQ_com, ← Congruence.comap_inf,
        Congruence.map_comap_of_surjective θ₀.quotMk_surjective]
    have hpull := Congruence.comap_mono θ₀.quotMk hstep1
    rw [← Congruence.comap_comp, hg₁_comp, hrhs, sup_comm κ₂ θ₀,
      sup_inf_assoc_of_le κ₂ (inf_le_left : θ₀ ≤ Δ), sup_assoc] at hpull
    exact hpull.trans (sup_le (inf_le_right.trans le_sup_right) le_rfl)
  have hmap_le : c M α β ≤ (κ₂ ⊓ Δ).map α.fstHom := by
    have h := Congruence.map_mono α.fstHom hcom_le
    rwa [Congruence.map_comap_of_surjective α.fstHom_surjective, Congruence.map_sup_ker] at h
  have hswap_eq : (κ₂ ⊓ Δ).map α.fstHom = (Δ ⊓ κ₁).map α.sndHom := by
    rw [← α.sndHom_comp_swapEquiv, Congruence.map_comp]
    congr 1
    rw [Congruence.map_equiv_toHom, map_inf, ← Congruence.map_equiv_toHom,
      ← Congruence.map_equiv_toHom, Congruence.map_diagonalCongruence_swapEquiv, inf_comm]
    congr 1
    refine le_antisymm
      (Congruence.map_le_iff.mpr fun p q h ↦ by simpa [κ₁, κ₂] using h)
      (fun p q h ↦ ?_)
    have hswap : κ₂ (α.swapEquiv p) (α.swapEquiv q) := by simpa [κ₁, κ₂] using h
    simpa using Congruence.rel_map_of_rel (φ := α.swapEquiv.toHom) hswap
  rw [commutatorOpFamily_apply, hmM.commutator_eq_map_snd_diagonalCongruence_inf_ker_fst,
    ← hswap_eq]
  exact hmap_le

/-- **Freese–McKenzie Uniqueness**: over an algebraic language `L`, on any congruence-modular
variety `classHSP K`, there is a unique greatest family satisfying `IsFreeseMcKenzieCompat`. -/
theorem existsUnique_isGreatest_freeseMcKenzieCompat {L : Language.{u, v}} [L.IsAlgebraic]
    {K : Set (Bundled.{max u w} L.Structure)} (hmod : IsCongruenceModularClass (classHSP K)) :
    ∃! c : CongruenceOpFamily (classHSP K),
      IsGreatest {c' : CongruenceOpFamily (classHSP K) | IsFreeseMcKenzieCompat (classHSP K) c'}
        c :=
  ⟨commutatorOpFamily (classHSP K), isGreatest_commutatorOpFamily hmod,
    fun _ hc ↦ hc.unique (isGreatest_commutatorOpFamily hmod)⟩

end FreeseMcKenzieUniqueness

/-! ### Finite Product Commutators, Factorability TFAE, and Agliano's Theorem -/

section ProductCommutatorAndAgliano

namespace Congruence

section FiniteProductCommutator

variable {L : Language.{u, v}} {ι : Type*} {A : ι → Type*} [∀ i, L.Structure (A i)]

private def outsideEqCong (i : ι) : L.Congruence (∀ j, A j) :=
  ⨅ (j : ι) (_ : j ≠ i), ker (Hom.proj L A j)

private lemma outsideEqCong_rel (i : ι) {x y : ∀ j, A j} :
    outsideEqCong (L := L) (A := A) i x y ↔ ∀ j, j ≠ i → x j = y j := by
  simp [outsideEqCong]

private lemma pi_eq_iSup_outsideEq [Finite ι] (α : ∀ i, L.Congruence (A i)) :
    pi α = ⨆ i, (α i).comap (Hom.proj L A i) ⊓ outsideEqCong i := by
  cases nonempty_fintype ι
  refine le_antisymm ?_ (iSup_le fun i x y ⟨hi, hne⟩ ↦ (pi_rel α).mpr fun j ↦ ?_)
  · intro x y hxy
    classical
    suffices ∀ s : Finset ι,
        (⨆ i, (α i).comap (Hom.proj L A i) ⊓ outsideEqCong i) x
          (fun j ↦ if j ∈ s then y j else x j) by
      simpa using this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (⨆ i, (α i).comap (Hom.proj L A i) ⊓ outsideEqCong i).refl x
    | @insert a s ha ih =>
      refine (⨆ i, (α i).comap (Hom.proj L A i) ⊓ outsideEqCong i).trans ih ?_
      refine le_iSup (fun i ↦ (α i).comap (Hom.proj L A i) ⊓ outsideEqCong i) a ⟨?_, ?_⟩
      · simpa [ha] using (pi_rel α).mp hxy a
      · change outsideEqCong a _ _
        rw [outsideEqCong_rel]; intro j hja; simp [hja]
  · by_cases hji : j = i
    · subst hji; exact hi
    · rw [(outsideEqCong_rel i).mp hne j hji]; exact (α j).refl _

private lemma shift_update_of_isDayTermSeqOn {n : ℕ} {m : Fin (n + 1) → L.Term (Fin 4)}
    (hmPi : IsDayTermSeqOn L (∀ j, A j) m) (δ : L.Congruence (∀ j, A j)) [DecidableEq ι]
    (i : ι) {a b : A i} {w' : ∀ j, A j}
    (h : δ (Function.update w' i a) (Function.update w' i b)) (w : ∀ j, A j) :
    δ (Function.update w i a) (Function.update w i b) :=
  hmPi.shiftRel (ρ := ker (Hom.proj L A i)) (β := outsideEqCong i) (γ := δ)
    (ker (Hom.proj L A i)).refl (fun _ _ h' ↦ (ker (Hom.proj L A i)).symm h')
    (fun t _ _ h' ↦ (ker (Hom.proj L A i)).realize_term_equiv t h')
    (fun u v h₁ h₂ ↦ by
      have heq : u = v := funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; exact h₁
        · exact (outsideEqCong_rel i).mp h₂ j hj
      exact heq ▸ δ.refl u)
    (by simp : Hom.proj L A i (Function.update w i a) = Hom.proj L A i (Function.update w' i a))
    (by simp : Hom.proj L A i (Function.update w' i b) = Hom.proj L A i (Function.update w i b))
    ((outsideEqCong_rel i).mpr fun j hj ↦ by simp [hj])
    h
    ((outsideEqCong_rel i).mpr fun j hj ↦ by simp [hj])

private lemma lift_polyOp_coord (c₀ : ∀ j, A j) (i : ι) {k : ℕ}
    {t : A i → (Fin k → A i) → A i} (ht : IsPolyOp L t) :
    ∃ T : (∀ j, A j) → (Fin k → ∀ j, A j) → (∀ j, A j),
      IsPolyOp L T ∧
      (∀ x u, T x u i = t (x i) (fun r ↦ u r i)) ∧
      (∀ j, j ≠ i → ∀ x u v, (∀ r, u r j = v r j) → T x u j = T x v j) := by
  classical
  induction ht with
  | fst => exact ⟨fun x _ ↦ x, .fst, fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩
  | proj r => exact ⟨fun _ u ↦ u r, .proj r, fun _ _ ↦ rfl, fun _ _ _ _ _ huv ↦ huv r⟩
  | const d =>
    exact ⟨fun _ _ ↦ Function.update c₀ i d, .const _, fun _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ rfl⟩
  | funMap f _ ih =>
    choose G hG hGi hGne using ih
    refine ⟨fun x u ↦ Structure.funMap f (fun l ↦ G l x u), .funMap f hG, fun x u ↦ ?_,
      fun j hji x u v huv ↦ ?_⟩
    · dsimp only; rw [pi_funMap_apply]
      exact congrArg (Structure.funMap f) (funext fun l ↦ hGi l x u)
    · dsimp only; rw [pi_funMap_apply, pi_funMap_apply]
      exact congrArg (Structure.funMap f) (funext fun l ↦ hGne l j hji x u v huv)

/-- **Finite Product Commutator Formula**: for any finite index type `ι` and family `(A i)` sharing
a common Day term sequence `m`, `[∏ i, α i, ∏ i, β i] = ∏ i, [α i, β i]`. -/
theorem commutator_pi [Finite ι] {n : ℕ} {m : Fin (n + 1) → L.Term (Fin 4)}
    (hm : ∀ i, IsDayTermSeqOn L (A i) m) (α β : ∀ i, L.Congruence (A i)) :
    (pi α).commutator (pi β) = pi fun i ↦ (α i).commutator (β i) := by
  by_cases hne : ∀ i, Nonempty (A i)
  · have hmPi : IsDayTermSeqOn L (∀ j, A j) m := IsDayTermSeqOn.pi hm
    refine le_antisymm ?_ ?_
    · rw [pi_def (fun i ↦ (α i).commutator (β i)), le_iInf_iff]
      intro i
      rw [← map_le_iff]
      exact (map_commutator_le (Hom.proj L A i) (pi α) (pi β)).trans
        (by rw [map_pi_proj, map_pi_proj])
    · classical
      let δ := (pi α).commutator (pi β)
      let c₀ : ∀ j, A j := fun j ↦ Classical.choice (hne j)
      rw [pi_eq_iSup_outsideEq]
      refine iSup_le fun i ↦ ?_
      let δi : L.Congruence (A i) :=
        { toSetoid :=
            { r := fun a b ↦ ∃ w : ∀ j, A j, δ (Function.update w i a) (Function.update w i b)
              iseqv :=
                ⟨fun a ↦ ⟨c₀, δ.refl _⟩,
                 fun ⟨w, hw⟩ ↦ ⟨w, δ.symm hw⟩,
                 fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ ↦
                   ⟨w₁, δ.trans h₁ (shift_update_of_isDayTermSeqOn hmPi δ i h₂ w₁)⟩⟩ }
          fun_equiv' := fun {_} f {a b} hab ↦ by
            have hstep : ∀ r, δ (Function.update c₀ i (a r)) (Function.update c₀ i (b r)) :=
              fun r ↦ let ⟨w, hw⟩ := hab r; shift_update_of_isDayTermSeqOn hmPi δ i hw c₀
            have hfun := δ.fun_equiv f hstep
            let w' : ∀ j, A j := fun j ↦ Structure.funMap f fun _ ↦ c₀ j
            have hupd (x : Fin _ → A i) :
                Structure.funMap f (fun r ↦ Function.update c₀ i (x r)) =
                  Function.update w' i (Structure.funMap f x) := funext fun j ↦ by
              rw [pi_funMap_apply]
              by_cases hj : j = i
              · subst hj; simp
              · simp [w', hj]
            rw [hupd a, hupd b] at hfun
            exact ⟨w', hfun⟩ }
      have hCi : CentralizesMod L (α i) (β i) δi := by
        intro k t ht a b hab u v huv hta
        obtain ⟨T, hT, hTi, hTne⟩ := lift_polyOp_coord c₀ i ht
        let xa := Function.update c₀ i a
        let xb := Function.update c₀ i b
        let U : Fin k → ∀ j, A j := fun r ↦ Function.update c₀ i (u r)
        let V : Fin k → ∀ j, A j := fun r ↦ Function.update c₀ i (v r)
        have hxa_xb : pi α xa xb := by
          rw [pi_rel]; intro j; by_cases hj : j = i
          · subst hj; simpa [xa, xb] using hab
          · simp [xa, xb, hj, (α j).refl]
        have hUV : ∀ r, pi β (U r) (V r) := fun r ↦ by
          rw [pi_rel]; intro j; by_cases hj : j = i
          · subst hj; simpa [U, V] using huv r
          · simp [U, V, hj, (β j).refl]
        have heq_upd (x : A i) (y : Fin k → A i) (Y : Fin k → ∀ j, A j)
            (hY : ∀ r, Y r = Function.update c₀ i (y r)) :
            T (Function.update c₀ i x) Y =
              Function.update (T (Function.update c₀ i x) U) i (t x y) := funext fun j ↦ by
          by_cases hj : j = i
          · subst hj; simp [hTi, hY]
          · simp only [Function.update_of_ne hj]
            exact hTne j hj _ Y U fun r ↦ by simp [hY r, U, hj]
        have hTa_rel : δ (T xa U) (T xa V) := by
          rcases hta with ⟨w, hw⟩
          have h1 : T xa U = Function.update (T xa U) i (t a u) :=
            heq_upd a u U fun _ ↦ rfl
          have h2 : T xa V = Function.update (T xa U) i (t a v) :=
            heq_upd a v V fun _ ↦ rfl
          rw [h1, h2]
          exact shift_update_of_isDayTermSeqOn hmPi δ i hw (T xa U)
        have hTb_rel := centralizesMod_commutator (pi α) (pi β) k T hT hxa_xb hUV hTa_rel
        have h1 : T xb U = Function.update (T xb U) i (t b u) :=
          heq_upd b u U fun _ ↦ rfl
        have h2 : T xb V = Function.update (T xb U) i (t b v) :=
          heq_upd b v V fun _ ↦ rfl
        rw [h1, h2] at hTb_rel
        exact ⟨T xb U, hTb_rel⟩
      have hle : (α i).commutator (β i) ≤ δi := commutator_le_of_centralizesMod hCi
      intro x y ⟨hcomm, hout⟩
      obtain ⟨w, hw⟩ := hle hcomm
      have hx : Function.update x i (x i) = x := Function.update_eq_self i x
      have hy : Function.update x i (y i) = y := funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, (outsideEqCong_rel i).mp hout j hj]
      rw [← hx, ← hy]
      exact shift_update_of_isDayTermSeqOn hmPi δ i hw x
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    have : IsEmpty (∀ j, A j) := ⟨fun f ↦ hi.false (f i)⟩
    exact Subsingleton.elim _ _

end FiniteProductCommutator

end Congruence

section FactorabilityTFAEAndAgliano

private lemma hasFactorablePiCongruences_of_commutator_top_right {L : Language.{u, v}}
    {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, L.Structure (A i)]
    {n : ℕ} {m : Fin (n + 1) → L.Term (Fin 4)} (hm : ∀ i, IsDayTermSeqOn L (A i) m)
    (htop : ∀ θ : L.Congruence (∀ i, A i), θ.commutator ⊤ = θ) :
    HasFactorablePiCongruences L A := by
  by_cases hne : ∀ i, Nonempty (A i)
  · intro θ
    have hmP : IsDayTermSeqOn L (∀ i, A i) m := IsDayTermSeqOn.pi hm
    let κ : ι → L.Congruence (∀ i, A i) := fun i ↦ Congruence.ker (Hom.proj L A i)
    let θi : ∀ i, L.Congruence (A i) := fun i ↦ (θ ⊔ κ i).map (Hom.proj L A i)
    let α : L.Congruence (∀ i, A i) := Congruence.pi θi
    have hα_eq : α = ⨅ i, (θ ⊔ κ i) := by
      change Congruence.pi θi = ⨅ i, (θ ⊔ κ i)
      rw [Congruence.pi_def]
      exact iInf_congr fun i ↦ Congruence.comap_map_of_surjective_of_ker_le
        (Congruence.proj_surjective i) le_sup_right
    have hθ_le : θ ≤ α := hα_eq ▸ le_iInf fun _ ↦ le_sup_left
    let η : ι → L.Congruence (∀ i, A i) := fun i ↦ Congruence.outsideEqCong (L := L) (A := A) i
    have hη_sup : (⨆ i, η i) = ⊤ := by
      have hpi := Congruence.pi_eq_iSup_outsideEq (L := L) (A := A) (fun _ ↦ ⊤)
      simpa only [Congruence.pi_top, Congruence.comap_top, top_inf_eq] using hpi.symm
    have hκη : ∀ i, κ i ⊓ η i = ⊥ := fun i ↦ Congruence.ext fun x y ↦
      ⟨fun ⟨hi, hne⟩ ↦ funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; exact hi
        · exact (Congruence.outsideEqCong_rel i).mp hne j hj,
       fun h ↦ h ▸ ⟨(κ i).refl x, (η i).refl x⟩⟩
    have hα_le : α ≤ θ := by
      calc α = α.commutator ⊤ := (htop α).symm
        _ = α.commutator (⨆ i, η i) := by rw [hη_sup]
        _ = ⨆ i, α.commutator (η i) := hmP.commutator_iSup_right α η
        _ ≤ θ := iSup_le fun i ↦ by
          have hle_i : α ≤ θ ⊔ κ i := hα_eq ▸ iInf_le _ i
          calc α.commutator (η i) ≤ (θ ⊔ κ i).commutator (η i) :=
                Congruence.commutator_mono hle_i le_rfl
            _ = θ.commutator (η i) ⊔ (κ i).commutator (η i) := hmP.commutator_sup_left θ (κ i) (η i)
            _ ≤ θ := sup_le (Congruence.commutator_le_left θ (η i))
                ((Congruence.commutator_le_inf (κ i) (η i)).trans (by rw [hκη i]; exact bot_le))
    exact ⟨θi, le_antisymm hθ_le hα_le⟩
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    have : IsEmpty (∀ j, A j) := ⟨fun f ↦ hi.false (f i)⟩
    exact fun θ ↦ ⟨fun _ ↦ ⊥, Subsingleton.elim _ _⟩

private lemma commutator_top_right_of_equiv {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N)
    {n : ℕ} {m : Fin (n + 1) → L.Term (Fin 4)} (hm : IsDayTermSeqOn L M m)
    (hM : ∀ θ : L.Congruence M, θ.commutator ⊤ = θ) (ψ : L.Congruence N) :
    ψ.commutator ⊤ = ψ := by
  have h := hm.map_commutator_sup_ker_of_surjective (φ := e.toHom) e.surjective (ψ.comap e.toHom) ⊤
  rw [(Congruence.ker_eq_bot_iff e.toHom).mpr e.injective, sup_bot_eq, sup_bot_eq, sup_bot_eq,
    Congruence.map_comap_of_surjective (φ := e.toHom) e.surjective,
    show (⊤ : L.Congruence M).map e.toHom = ⊤ from by
      rw [← Congruence.comap_top e.toHom,
        Congruence.map_comap_of_surjective (φ := e.toHom) e.surjective],
    hM (ψ.comap e.toHom), Congruence.map_comap_of_surjective (φ := e.toHom) e.surjective] at h
  exact h.symm

/-- **Freese–McKenzie Factorability Equivalences (TFAE)**: over an algebraic language `L`, for any
congruence-modular equational variety `V` in universe `max u w`, the following four conditions are
equivalent:
1. `[⊤_M, ⊤_M]_M = ⊤_M` for all `M ∈ V`;
2. `[θ, ⊤_M]_M = θ` for all `M ∈ V` and `θ : L.Congruence M`;
3. every finite indexed product in `V` has factorable congruences;
4. every binary product in `V` has factorable congruences. -/
theorem IsEquationalVariety.commutator_top_tfae {L : Language.{u, v}} [L.IsAlgebraic]
    {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V)
    (hmod : IsCongruenceModularClass V) :
    List.TFAE
      [∀ M ∈ V, (⊤ : L.Congruence M).commutator ⊤ = ⊤,
       ∀ M ∈ V, ∀ θ : L.Congruence M, θ.commutator ⊤ = θ,
       ∀ (ι : Type (max u w)) [Finite ι] (M : ι → Bundled.{max u w} L.Structure),
         (∀ i, M i ∈ V) → HasFactorablePiCongruences L (fun i ↦ (M i : Type (max u w))),
       ∀ M₁ ∈ V, ∀ M₂ ∈ V, HasFactorableProdCongruences L M₁ M₂] := by
  obtain ⟨_, _, hm⟩ := hV.isCongruenceModularClass_iff.mp hmod
  tfae_have 1 → 2 := fun h1 M hM θ ↦ by
    have hS : Bundled.of (c := L.Structure) θ.substructure ∈ V :=
      hV.substructure_mem (hV.prod_mem hM hM) θ.substructure
    let Δ := θ.diagonalCongruence ⊤
    let κ₁ := Congruence.ker θ.fstHom
    let κ₂ := Congruence.ker θ.sndHom
    have hQ : Bundled.of (c := L.Structure) Δ.Quotient ∈ V := hV.quotient_mem hS Δ
    have hmS : IsDayTermSeqOn L θ.substructure _ := hm _ hS
    have hκ₁_map : (κ₁ ⊔ Congruence.ker Δ.quotMk).map Δ.quotMk = ⊤ := by
      rw [Congruence.ker_quotMk, sup_comm, Congruence.diagonalCongruence_sup_ker_fstHom,
        Congruence.comap_top, ← Congruence.comap_top Δ.quotMk,
        Congruence.map_comap_of_surjective Δ.quotMk_surjective]
    have hκ₂_map : (κ₂ ⊔ Congruence.ker Δ.quotMk).map Δ.quotMk = ⊤ := by
      rw [Congruence.ker_quotMk, sup_comm, Congruence.diagonalCongruence_sup_ker_sndHom,
        Congruence.comap_top, ← Congruence.comap_top Δ.quotMk,
        Congruence.map_comap_of_surjective Δ.quotMk_surjective]
    have hκ_comm : κ₁.commutator κ₂ = ⊥ :=
      le_bot_iff.mp ((Congruence.commutator_le_inf κ₁ κ₂).trans
        (Congruence.ker_fstHom_inf_ker_sndHom θ).le)
    have hΔ_top : Δ = ⊤ := by
      have hpers := hmS.commutator_sup_ker_eq_comap_of_surjective Δ.quotMk_surjective κ₁ κ₂
      rw [hκ₁_map, hκ₂_map, hκ_comm, bot_sup_eq, Congruence.ker_quotMk, h1 _ hQ,
        Congruence.comap_top] at hpers
      exact hpers
    rw [(hm M hM).commutator_eq_map_snd_diagonalCongruence_inf_ker_fst]
    change (Δ ⊓ κ₁).map θ.sndHom = θ
    rw [hΔ_top, top_inf_eq, Congruence.map_ker_fstHom_sndHom]
  tfae_have 2 → 3 := fun h2 ι _ M hM ↦
    hasFactorablePiCongruences_of_commutator_top_right (fun i ↦ hm _ (hM i))
      (h2 _ (hV.pi_mem hM))
  tfae_have 3 → 4 := fun h3 M₁ hM₁ M₂ hM₂ θ ↦ by
    let fam : ULift.{max u w} Bool → Bundled.{max u w} L.Structure :=
      fun b ↦ if b.down then M₁ else M₂
    have hfam : ∀ b, fam b ∈ V := fun ⟨b⟩ ↦ by cases b <;> assumption
    let e : (M₁ × M₂) ≃[L] ∀ b : ULift.{max u w} Bool, fam b :=
      ⟨⟨fun p b ↦ match b with | ⟨true⟩ => p.1 | ⟨false⟩ => p.2, fun g ↦ (g ⟨true⟩, g ⟨false⟩),
        fun _ ↦ rfl, fun g ↦ funext fun ⟨b⟩ ↦ by cases b <;> rfl⟩,
       fun _ _ ↦ funext fun ⟨b⟩ ↦ by cases b <;> rfl,
       fun _ _ ↦ ⟨fun h ↦ ⟨h ⟨true⟩, h ⟨false⟩⟩, fun ⟨h₁, h₂⟩ ⟨b⟩ ↦ by cases b; exacts [h₂, h₁]⟩⟩
    obtain ⟨ψ, hψ⟩ := h3 (ULift.{max u w} Bool) fam hfam (θ.comap e.symm.toHom)
    refine ⟨ψ ⟨true⟩, ψ ⟨false⟩, Congruence.ext fun p q ↦ ?_⟩
    have hrel : θ p q ↔ (Congruence.pi ψ) (e p) (e q) := by
      rw [← hψ, Congruence.comap_rel, Equiv.coe_toHom, e.symm_apply_apply, e.symm_apply_apply]
    rw [hrel, Congruence.pi_rel, Congruence.prod_rel]
    exact ⟨fun h ↦ ⟨h ⟨true⟩, h ⟨false⟩⟩, fun ⟨h₁, h₂⟩ ⟨b⟩ ↦ by cases b; exacts [h₂, h₁]⟩
  tfae_have 4 → 1 := fun h4 M hM ↦ by
    let e := Congruence.topSubstructureEquivProd L M
    let Δ := (⊤ : L.Congruence M).diagonalCongruence ⊤
    obtain ⟨ψ₁, ψ₂, hψ⟩ := h4 M hM M hM (Δ.comap e.symm.toHom)
    have hψ₂ : ψ₂ = ⊤ := eq_top_iff.mpr fun a b _ ↦ by
      have hdiag : (ψ₁.prod ψ₂) (a, a) (b, b) := by
        rw [← hψ]; exact Congruence.diagonalCongruence_diagEmbedding (α := ⊤) (β := ⊤) trivial
      exact hdiag.2
    refine eq_top_iff.mpr fun a b _ ↦ (hm M hM).commutator_rel_iff_diagonalCongruence.mpr
      ⟨trivial, ?_⟩
    have hpair : (ψ₁.prod ψ₂) (a, a) (a, b) := ⟨ψ₁.refl a, hψ₂ ▸ trivial⟩
    rwa [← hψ] at hpair
  tfae_finish

/-- Freese–McKenzie four-way factorability equivalence specialized to `classHSP K`. -/
theorem commutator_top_classHSP_tfae {L : Language.{u, v}} [L.IsAlgebraic]
    {K : Set (Bundled.{max u w} L.Structure)} (hmod : IsCongruenceModularClass (classHSP K)) :
    List.TFAE
      [∀ M ∈ classHSP K, (⊤ : L.Congruence M).commutator ⊤ = ⊤,
       ∀ M ∈ classHSP K, ∀ θ : L.Congruence M, θ.commutator ⊤ = θ,
       ∀ (ι : Type (max u w)) [Finite ι] (M : ι → Bundled.{max u w} L.Structure),
         (∀ i, M i ∈ classHSP K) → HasFactorablePiCongruences L (fun i ↦ (M i : Type (max u w))),
       ∀ M₁ ∈ classHSP K, ∀ M₂ ∈ classHSP K, HasFactorableProdCongruences L M₁ M₂] :=
  (isEquationalVariety_classHSP K).commutator_top_tfae hmod

/-- Universe-polymorphic finite indexed product factorability from `∀ M ∈ V, [⊤, ⊤]_M = ⊤` on a
congruence-modular equational variety `V`. -/
theorem IsEquationalVariety.hasFactorablePiCongruences_of_commutator_top {L : Language.{u, v}}
    [L.IsAlgebraic] {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V)
    (hmod : IsCongruenceModularClass V) (htop : ∀ M ∈ V, (⊤ : L.Congruence M).commutator ⊤ = ⊤)
    {ι : Type*} [Finite ι] (M : ι → Bundled.{max u w} L.Structure) (hM : ∀ i, M i ∈ V) :
    HasFactorablePiCongruences L (fun i ↦ (M i : Type (max u w))) := by
  cases nonempty_fintype ι
  obtain ⟨_, _, hm⟩ := hV.isCongruenceModularClass_iff.mp hmod
  have h2 : ∀ A ∈ V, ∀ θ : L.Congruence A, θ.commutator ⊤ = θ :=
    ((hV.commutator_top_tfae hmod).out 1 2).mp htop
  let e : ULift.{max u w} (Fin (Fintype.card ι)) ≃ ι :=
    _root_.Equiv.ulift.trans (Fintype.equivFin ι).symm
  let M' : ULift.{max u w} (Fin (Fintype.card ι)) → Bundled.{max u w} L.Structure := fun k ↦ M (e k)
  let iso : (∀ k, M' k) ≃[L] ∀ i, M i := Equiv.piCongrLeft' (fun i ↦ (M i : Type (max u w))) e
  have hM'_mem : Bundled.of (c := L.Structure) (∀ k, M' k) ∈ V := hV.pi_mem fun k ↦ hM (e k)
  exact hasFactorablePiCongruences_of_commutator_top_right (fun i ↦ hm _ (hM i))
    (commutator_top_right_of_equiv iso (hm _ hM'_mem) (h2 _ hM'_mem))

/-- **Agliano's Theorem (top commutator)**: over an algebraic language `L`, if `classHSP K` is both
congruence-modular and semidegenerate, then `[⊤, ⊤]_M = ⊤` for every `M ∈ classHSP K`. -/
theorem commutator_top_eq_top_of_isSemidegenerateClass {L : Language.{u, v}} [L.IsAlgebraic]
    {K : Set (Bundled.{max u w} L.Structure)} (hmod : IsCongruenceModularClass (classHSP K))
    (hsemi : IsSemidegenerateClass (classHSP K)) {M : Bundled.{max u w} L.Structure}
    (hM : M ∈ classHSP K) : (⊤ : L.Congruence M).commutator ⊤ = ⊤ := by
  obtain ⟨_, _, hm⟩ := (isCongruenceModularClass_classHSP_iff K).mp hmod
  let δ := (⊤ : L.Congruence M).commutator ⊤
  let A : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure) δ.Quotient
  have hA : A ∈ classHSP K := quotient_mem_classHSP hM δ
  have hA_abelian : (⊤ : L.Congruence A).commutator ⊤ = ⊥ := by
    apply Congruence.comap_injective_of_surjective δ.quotMk_surjective
    rw [(hm.isDayTermSeqOn_of_mem_classHSP hM).comap_commutator_of_surjective δ.quotMk_surjective,
      Congruence.comap_top, Congruence.ker_quotMk, sup_idem, ← Congruence.ker_def,
      Congruence.ker_quotMk]
  rw [← Congruence.subsingleton_quotient_iff]
  by_cases hne : Nonempty A
  · rcases hne with ⟨a₀⟩
    let S : Bundled.{max u w} L.Structure :=
      Bundled.of (c := L.Structure) (⊤ : L.Congruence A).substructure
    have hS : S ∈ classHSP K :=
      substructure_mem_classHSP (prod_mem_classHSP hA hA) (⊤ : L.Congruence A).substructure
    let Δ := (⊤ : L.Congruence A).diagonalCongruence ⊤
    let Q : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure) Δ.Quotient
    have hQ : Q ∈ classHSP K := quotient_mem_classHSP hS Δ
    let D : L.Substructure Q :=
      (Δ.quotMk.comp (⊤ : L.Congruence A).diagEmbedding.toHom).range
    have hD_ne : (D : Set Q).Nonempty := ⟨Δ.quotMk ((⊤ : L.Congruence A).diagEmbedding a₀), a₀, rfl⟩
    have hD_sub : Subsingleton D := ⟨by
      rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
      exact Subtype.ext <| Congruence.quotMk_eq_iff.mpr
        (Congruence.diagonalCongruence_diagEmbedding (α := ⊤) (β := ⊤) trivial)⟩
    have hQ_sub : Subsingleton Q := hsemi Q hQ D hD_ne hD_sub
    have hΔ_top : Δ = ⊤ := (Congruence.subsingleton_quotient_iff Δ).mp hQ_sub
    refine ⟨fun x y ↦ ?_⟩
    have hΔxy : Δ ((⊤ : L.Congruence A).diagEmbedding x) ⟨(x, y), trivial⟩ := by
      rw [hΔ_top]; trivial
    have hrel : (⊤ : L.Congruence A).commutator ⊤ x y :=
      (hm.isDayTermSeqOn_of_mem_classHSP hA).commutator_rel_iff_diagonalCongruence.mpr
        ⟨trivial, hΔxy⟩
    rw [hA_abelian] at hrel
    exact Congruence.bot_rel.mp hrel
  · have : IsEmpty δ.Quotient := not_nonempty_iff.mp hne
    infer_instance

/-- **Agliano's Theorem (product factorability)**: over an algebraic language `L`, if `classHSP K`
is both congruence-modular and semidegenerate, then every finite indexed product in `classHSP K`
has factorable congruences. -/
theorem hasFactorablePiCongruences_of_isSemidegenerateClass {L : Language.{u, v}} [L.IsAlgebraic]
    {K : Set (Bundled.{max u w} L.Structure)} (hmod : IsCongruenceModularClass (classHSP K))
    (hsemi : IsSemidegenerateClass (classHSP K)) {ι : Type*} [Finite ι]
    (M : ι → Bundled.{max u w} L.Structure) (hM : ∀ i, M i ∈ classHSP K) :
    HasFactorablePiCongruences L (fun i ↦ (M i : Type (max u w))) :=
  (isEquationalVariety_classHSP K).hasFactorablePiCongruences_of_commutator_top hmod
    (fun _ hA ↦ commutator_top_eq_top_of_isSemidegenerateClass hmod hsemi hA) M hM

/-- **Agliano's Theorem (binary factorability)**: if `classHSP K` is congruence-modular and
semidegenerate, then every binary product `M₁ × M₂` in `classHSP K` has factorable congruences. -/
theorem hasFactorableProdCongruences_of_isSemidegenerateClass {L : Language.{u, v}} [L.IsAlgebraic]
    {K : Set (Bundled.{max u w} L.Structure)} (hmod : IsCongruenceModularClass (classHSP K))
    (hsemi : IsSemidegenerateClass (classHSP K)) {M₁ M₂ : Bundled.{max u w} L.Structure}
    (hM₁ : M₁ ∈ classHSP K) (hM₂ : M₂ ∈ classHSP K) : HasFactorableProdCongruences L M₁ M₂ := by
  have h4 : ∀ A ∈ classHSP K, ∀ B ∈ classHSP K, HasFactorableProdCongruences L A B :=
    ((commutator_top_classHSP_tfae hmod).out 1 4).mp
      fun _ hA ↦ commutator_top_eq_top_of_isSemidegenerateClass hmod hsemi hA
  exact h4 M₁ hM₁ M₂ hM₂

/-- **Distributive Product Factorability**: over an algebraic language `L`, if `classHSP K` is
congruence-distributive, then every finite indexed product in `classHSP K` has factorable
congruences. -/
theorem hasFactorablePiCongruences_of_isCongruenceDistributiveClass {L : Language.{u, v}}
    [L.IsAlgebraic] {K : Set (Bundled.{max u w} L.Structure)}
    (hdist : IsCongruenceDistributiveClass (classHSP K)) {ι : Type*} [Finite ι]
    (M : ι → Bundled.{max u w} L.Structure) (hM : ∀ i, M i ∈ classHSP K) :
    HasFactorablePiCongruences L (fun i ↦ (M i : Type (max u w))) :=
  (isEquationalVariety_classHSP K).hasFactorablePiCongruences_of_commutator_top
    hdist.isCongruenceModularClass
    (fun A hA ↦ by
      rw [commutator_eq_inf_of_isCongruenceDistributiveClass hdist hA, top_inf_eq])
    M hM

/-- Binary product factorability in every congruence-distributive variety `classHSP K`. -/
theorem hasFactorableProdCongruences_of_isCongruenceDistributiveClass {L : Language.{u, v}}
    [L.IsAlgebraic] {K : Set (Bundled.{max u w} L.Structure)}
    (hdist : IsCongruenceDistributiveClass (classHSP K)) {M₁ M₂ : Bundled.{max u w} L.Structure}
    (hM₁ : M₁ ∈ classHSP K) (hM₂ : M₂ ∈ classHSP K) : HasFactorableProdCongruences L M₁ M₂ := by
  have h4 : ∀ A ∈ classHSP K, ∀ B ∈ classHSP K, HasFactorableProdCongruences L A B :=
    ((commutator_top_classHSP_tfae hdist.isCongruenceModularClass).out 1 4).mp fun A hA ↦ by
      rw [commutator_eq_inf_of_isCongruenceDistributiveClass hdist hA, top_inf_eq]
  exact h4 M₁ hM₁ M₂ hM₂

end FactorabilityTFAEAndAgliano

end ProductCommutatorAndAgliano

/-! ### Separation Witnesses: `BoolXor`, `BoolLat`, and `ZMod 2` -/

section SeparationWitnesses

/-- Local `CompatibleRing` instance equipping `ZMod 2` with its canonical `Language.ring`
structure inside this witness section. -/
@[instance_reducible] local instance instCompatibleRingZMod2ModComm :
    FirstOrder.Ring.CompatibleRing (ZMod 2) :=
  FirstOrder.Ring.compatibleRingOfRing (ZMod 2)

/-- On `BoolXor`, pushing `Δ_{⊤, ⊤}` across `topSubstructureEquivProd` yields
`Congruence.ker boolXorAddHom`. -/
theorem map_diagonalCongruence_boolXor_eq_ker_boolXorAddHom :
    ((⊤ : binLanguage.Congruence BoolXor).diagonalCongruence ⊤).map
        (Congruence.topSubstructureEquivProd binLanguage BoolXor).toHom =
      Congruence.ker boolXorAddHom := by
  let Δ := ((⊤ : binLanguage.Congruence BoolXor).diagonalCongruence ⊤).map
    (Congruence.topSubstructureEquivProd binLanguage BoolXor).toHom
  refine le_antisymm ?_ ?_
  · rw [Congruence.map_le_iff, Congruence.diagonalCongruence_le_iff]
    intro ⟨a⟩ ⟨b⟩ _
    change boolXorAddHom (⟨a⟩, ⟨a⟩) = boolXorAddHom (⟨b⟩, ⟨b⟩)
    cases a <;> cases b <;> rfl
  · have h01 : Δ (⟨false⟩, ⟨false⟩) (⟨true⟩, ⟨true⟩) :=
      Congruence.rel_map_of_rel (φ := (Congruence.topSubstructureEquivProd _ _).toHom)
        (Congruence.diagonalCongruence_diagEmbedding (α := ⊤) (β := ⊤)
          (u := BoolXor.ofBool false) (v := BoolXor.ofBool true) trivial)
    have hshift : Δ (⟨false⟩, ⟨true⟩) (⟨true⟩, ⟨false⟩) :=
      Δ.fun_equiv binOp
        (x := ![(⟨false⟩, ⟨false⟩), (⟨false⟩, ⟨true⟩)])
        (y := ![(⟨true⟩, ⟨true⟩), (⟨false⟩, ⟨true⟩)]) fun i ↦ by
          fin_cases i; exacts [h01, Δ.refl _]
    rintro ⟨⟨a₁⟩, ⟨b₁⟩⟩ ⟨⟨a₂⟩, ⟨b₂⟩⟩ hker
    have hxor : (a₁ != b₁) = (a₂ != b₂) := congrArg BoolXor.toBool hker
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂
    all_goals first
      | exact Δ.refl _ | exact h01 | exact Δ.symm h01
      | exact hshift | exact Δ.symm hshift | (exfalso; revert hxor; decide)

/-- `Congruence.ker boolXorAddHom` is not a product congruence on `BoolXor × BoolXor`. -/
theorem not_exists_prod_eq_ker_boolXorAddHom :
    ¬ ∃ (θ₁ θ₂ : binLanguage.Congruence BoolXor),
      Congruence.ker boolXorAddHom = θ₁.prod θ₂ := by
  rintro ⟨θ₁, θ₂, h⟩
  have h11 : (θ₁.prod θ₂) (⟨false⟩, ⟨false⟩) (⟨true⟩, ⟨true⟩) := by rw [← h]; rfl
  have h01 : Congruence.ker boolXorAddHom (⟨false⟩, ⟨false⟩) (⟨false⟩, ⟨true⟩) := by
    rw [h]; exact ⟨θ₁.refl _, h11.2⟩
  exact Bool.false_ne_true (congrArg BoolXor.toBool h01)

/-- Negative witness: `BoolXor × BoolXor` does not have factorable congruences. -/
theorem not_hasFactorableProdCongruences_boolXor :
    ¬ HasFactorableProdCongruences binLanguage BoolXor BoolXor :=
  fun h ↦ not_exists_prod_eq_ker_boolXorAddHom (h (Congruence.ker boolXorAddHom))

/-- Negative witness: `classHSP {Bundled.of BoolXor}` is not semidegenerate (`{⟨false⟩}` is a
singleton substructure). -/
theorem not_isSemidegenerateClass_classHSP_boolXor :
    ¬ IsSemidegenerateClass (classHSP {Bundled.of (c := binLanguage.Structure) BoolXor}) := by
  intro hsemi
  let S : binLanguage.Substructure BoolXor :=
    { carrier := {⟨false⟩}
      fun_mem := fun {n} f x hx ↦ by
        match n, f with
        | 2, PUnit.unit =>
          have h0 : x 0 = ⟨false⟩ := hx 0
          have h1 : x 1 = ⟨false⟩ := hx 1
          change BoolXor.ofBool ((x 0).toBool != (x 1).toBool) = ⟨false⟩
          rw [h0, h1]; rfl }
  have hsub := hsemi (Bundled.of (c := binLanguage.Structure) BoolXor)
    (subset_classHSP _ (Set.mem_singleton _)) S ⟨⟨false⟩, rfl⟩
    ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ Subtype.ext (ha.trans hb.symm)⟩
  exact Bool.false_ne_true (congrArg BoolXor.toBool (hsub.elim ⟨false⟩ ⟨true⟩))

/-- Positive witness: every finite indexed product in `classHSP {Bundled.of BoolLat}` has
factorable congruences. -/
theorem hasFactorablePiCongruences_classHSP_boolLat {ι : Type*} [Finite ι]
    (M : ι → Bundled.{0} latLanguage.Structure)
    (hM : ∀ i, M i ∈ classHSP {Bundled.of (c := latLanguage.Structure) BoolLat}) :
    HasFactorablePiCongruences latLanguage (fun i ↦ (M i : Type 0)) :=
  hasFactorablePiCongruences_of_isCongruenceDistributiveClass
    isCongruenceDistributiveClass_classHSP_boolLat M hM

/-- On `BoolLat`, the diagonal congruence `Δ_{⊤, ⊤}` equals `⊤`. -/
theorem diagonalCongruence_top_top_boolLat :
    (⊤ : latLanguage.Congruence BoolLat).diagonalCongruence ⊤ = ⊤ := by
  let V := classHSP {Bundled.of (c := latLanguage.Structure) BoolLat}
  have hdist := isCongruenceDistributiveClass_classHSP_boolLat
  have hmem : Bundled.of (c := latLanguage.Structure) BoolLat ∈ V :=
    subset_classHSP _ (Set.mem_singleton _)
  let Δ := (⊤ : latLanguage.Congruence BoolLat).diagonalCongruence ⊤
  let e := Congruence.topSubstructureEquivProd latLanguage BoolLat
  obtain ⟨ψ₁, ψ₂, hψ⟩ := hasFactorableProdCongruences_of_isCongruenceDistributiveClass
    hdist hmem hmem (Δ.comap e.symm.toHom)
  have hψ_top : ψ₁ = ⊤ ∧ ψ₂ = ⊤ := by
    have h01 : (ψ₁.prod ψ₂) (⟨false⟩, ⟨false⟩) (⟨true⟩, ⟨true⟩) := by
      rw [← hψ]; exact Congruence.diagonalCongruence_diagEmbedding (α := ⊤) (β := ⊤) trivial
    refine ⟨eq_top_iff.mpr fun ⟨a⟩ ⟨b⟩ _ ↦ ?_, eq_top_iff.mpr fun ⟨a⟩ ⟨b⟩ _ ↦ ?_⟩
    · cases a <;> cases b; exacts [ψ₁.refl _, h01.1, ψ₁.symm h01.1, ψ₁.refl _]
    · cases a <;> cases b; exacts [ψ₂.refl _, h01.2, ψ₂.symm h01.2, ψ₂.refl _]
  exact eq_top_iff.mpr fun p q _ ↦ by
    have hrel : (ψ₁.prod ψ₂) (e p) (e q) := by rw [hψ_top.1, hψ_top.2]; exact ⟨trivial, trivial⟩
    rwa [← hψ, Congruence.comap_rel, Equiv.coe_toHom, e.symm_apply_apply,
      e.symm_apply_apply] at hrel

/-- Negative witness separating factorability from semidegeneracy: `classHSP {Bundled.of BoolLat}`
is not semidegenerate (`{⟨false⟩}` is a singleton substructure). -/
theorem not_isSemidegenerateClass_classHSP_boolLat :
    ¬ IsSemidegenerateClass (classHSP {Bundled.of (c := latLanguage.Structure) BoolLat}) := by
  intro hsemi
  let S : latLanguage.Substructure BoolLat :=
    { carrier := {⟨false⟩}
      fun_mem := fun {_} f x hx ↦ by
        cases f with
        | inf =>
          have h0 : x 0 = ⟨false⟩ := hx 0; have h1 : x 1 = ⟨false⟩ := hx 1
          rw [BoolLat.funMap_inf, h0, h1]; rfl
        | sup =>
          have h0 : x 0 = ⟨false⟩ := hx 0; have h1 : x 1 = ⟨false⟩ := hx 1
          rw [BoolLat.funMap_sup, h0, h1]; rfl }
  have hsub := hsemi (Bundled.of (c := latLanguage.Structure) BoolLat)
    (subset_classHSP _ (Set.mem_singleton _)) S ⟨⟨false⟩, rfl⟩
    ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ Subtype.ext (ha.trans hb.symm)⟩
  exact Bool.false_ne_true (congrArg BoolLat.toBool (hsub.elim ⟨false⟩ ⟨true⟩))

/-- Separation refuting Freese–McKenzie uniqueness without maximality: on `classHSP {BoolLat}`,
`botOpFamily` satisfies `IsFreeseMcKenzieCompat` yet differs from `commutatorOpFamily`. -/
theorem botOpFamily_ne_commutatorOpFamily_boolLat :
    botOpFamily (classHSP {Bundled.of (c := latLanguage.Structure) BoolLat}) ≠
      commutatorOpFamily (classHSP {Bundled.of (c := latLanguage.Structure) BoolLat}) := by
  intro heq
  have hmem : Bundled.of (c := latLanguage.Structure) BoolLat ∈
      classHSP {Bundled.of (c := latLanguage.Structure) BoolLat} :=
    subset_classHSP _ (Set.mem_singleton _)
  have hval := congrFun (congrFun (congrFun heq ⟨_, hmem⟩) ⊤) ⊤
  rw [botOpFamily_apply, commutatorOpFamily_apply,
    commutator_eq_inf_of_isCongruenceDistributiveClass
      isCongruenceDistributiveClass_classHSP_boolLat hmem, top_inf_eq] at hval
  exact (Congruence.bot_ne_top_iff.mpr (inferInstance : Nontrivial BoolLat)) hval

/-- Length-`2` Day shifting terms `(x₀, (x₁ + x₂) + x₃, x₃)` over `FirstOrder.Language.ring`. -/
def zmod2DayTerms : Fin 3 → Language.ring.Term (Fin 4)
  | 0 => Term.var 0
  | 1 => (Term.var 1 + Term.var 2) + Term.var 3
  | 2 => Term.var 3

/-- `zmod2DayTerms` forms a Day shifting term sequence on `ZMod 2` over `Language.ring`. -/
theorem isDayTermSeqOn_zmod2 : IsDayTermSeqOn Language.ring (ZMod 2) zmod2DayTerms := by
  refine ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun i x y ↦ ?_, fun i hi x w ↦ ?_,
    fun i hi x y w ↦ ?_⟩
  · fin_cases i
    · rfl
    · change (y + y) + x = x; revert x y; decide
    · rfl
  · fin_cases i
    · change x = (x + w) + w; revert x w; decide
    · exact (Nat.not_even_one hi).elim
  · fin_cases i
    · exact (Nat.not_odd_zero hi).elim
    · change (y + y) + w = w; revert y w; decide

/-- Over `Language.ring`, `classHSP {Bundled.of (ZMod 2)}` is congruence-modular. -/
theorem isCongruenceModularClass_classHSP_zmod2 :
    IsCongruenceModularClass (classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)}) :=
  (isCongruenceModularClass_classHSP_iff.{0, 0, 0} _).mpr
    ⟨2, zmod2DayTerms, by rintro A rfl; exact isDayTermSeqOn_zmod2⟩

/-- Over `Language.ring`, `classHSP {Bundled.of (ZMod 2)}` is semidegenerate (witnessed by zero-one
terms `0` and `1`). -/
theorem isSemidegenerateClass_classHSP_zmod2 :
    IsSemidegenerateClass (classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)}) := by
  have hsub :
      classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)} ⊆ commRingClass.{0} := by
    conv_rhs => rw [isEquationalVariety_iff_eq_classHSP.mp isEquationalVariety_commRingClass.{0}]
    exact classHSP_mono (Set.singleton_subset_iff.mpr
      (mem_commRingClass_iff.mpr ⟨(inferInstance : CommRing (ZMod 2)), rfl⟩))
  refine HasZeroOneTerms.isSemidegenerateClass
    ⟨1, fun _ ↦ (0 : Language.ring.Term Unit), fun _ ↦ (1 : Language.ring.Term Unit), ?_⟩
  rintro ⟨R, str⟩ hM w x y h01
  obtain ⟨instCR, hstr⟩ := mem_commRingClass_iff.mp (hsub hM)
  change CommRing R at instCR
  change (@FirstOrder.Ring.compatibleRingOfRing R
    instCR.toAdd instCR.toMul instCR.toNeg instCR.toOne instCR.toZero).toStructure = str at hstr
  subst hstr
  let _ : CommRing R := instCR
  let _ : FirstOrder.Ring.CompatibleRing R :=
    @FirstOrder.Ring.compatibleRingOfRing R
      instCR.toAdd instCR.toMul instCR.toNeg instCR.toOne instCR.toZero
  have h01' : (0 : R) = 1 := by simpa using h01 0
  calc x = 1 * x := (one_mul x).symm
    _ = 0 * x := by rw [← h01']
    _ = 0 := zero_mul x
    _ = 0 * y := (zero_mul y).symm
    _ = 1 * y := by rw [h01']
    _ = y := one_mul y

/-- Positive witness: every finite indexed product in `classHSP {Bundled.of (ZMod 2)}` over
`Language.ring` has factorable congruences (via Agliano's theorem). -/
theorem hasFactorablePiCongruences_classHSP_zmod2 {ι : Type*} [Finite ι]
    (M : ι → Bundled.{0} Language.ring.Structure)
    (hM : ∀ i, M i ∈ classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)}) :
    HasFactorablePiCongruences Language.ring (fun i ↦ (M i : Type 0)) :=
  hasFactorablePiCongruences_of_isSemidegenerateClass
    isCongruenceModularClass_classHSP_zmod2 isSemidegenerateClass_classHSP_zmod2 M hM

/-- Separation refuting Freese–McKenzie uniqueness without maximality: on
`classHSP {Bundled.of (ZMod 2)}`, `botOpFamily` differs from `commutatorOpFamily`. -/
theorem botOpFamily_ne_commutatorOpFamily_zmod2 :
    botOpFamily (classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)}) ≠
      commutatorOpFamily (classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)}) := by
  intro heq
  have hmem : Bundled.of (c := Language.ring.Structure) (ZMod 2) ∈
      classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)} :=
    subset_classHSP _ (Set.mem_singleton _)
  have hval := congrFun (congrFun (congrFun heq ⟨_, hmem⟩) ⊤) ⊤
  rw [botOpFamily_apply, commutatorOpFamily_apply,
    commutator_top_eq_top_of_isSemidegenerateClass
      isCongruenceModularClass_classHSP_zmod2 isSemidegenerateClass_classHSP_zmod2 hmem] at hval
  exact (Congruence.bot_ne_top_iff.mpr (inferInstance : Nontrivial (ZMod 2))) hval

end SeparationWitnesses

end FirstOrder.Language
